"""根拠 → 局面の状態、子からの導出、「最も浅いものだけ」の印。"""
from . import ledger as L
from .board import FULL, HEX, blob, canon, children, path, play, preds, split, tmask, unblob

_BATCH = 20000


def settle(con, keys=None):
    """ev から pos の val・marks を決める。keys が None なら全部。"""
    if keys is None:
        cur = con.execute("SELECT key,kind,val,solver,seq FROM ev ORDER BY key")
    else:
        def gen():
            for k in keys:
                yield from con.execute("SELECT key,kind,val,solver,seq FROM ev WHERE key=?", (blob(k),))
        cur = gen()
    w = con.cursor()
    last, rows, seq = None, [], None

    def flush():
        if last is None:
            return
        v, m = L.summarize(rows)
        w.execute("INSERT INTO pos(key,n,seq,val,marks) VALUES(?,?,?,?,?) ON CONFLICT(key) DO UPDATE SET val=excluded.val,marks=excluded.marks",
                  (last, len(seq), seq, v, m))
    for k, kind, val, solver, s in cur:
        if k != last:
            flush()
            last, rows, seq = k, [], s
        rows.append((kind, val, solver))
    flush()


def add_prefixes(con, log=lambda s: None, seqs=None):
    """手順の途中の局面も pos に入れる(導いた値の置き場と、木をたどる足場になる)。戻り値 新しい鍵。"""
    seen, new, rows = set(), [], []
    it = (s for (s,) in con.execute("SELECT DISTINCT seq FROM ev")) if seqs is None else iter(seqs)
    for s in it:
        for n in range(len(s) - 1, -1, -1):
            p = s[:n]
            if p in seen:
                break
            seen.add(p)
            k = canon(*play(p))[0]
            rows.append((blob(k), n, p))
            if seqs is not None:
                new.append(k)
        if len(rows) >= _BATCH:
            con.executemany("INSERT OR IGNORE INTO pos(key,n,seq) VALUES(?,?,?)", rows)
            rows.clear()
    con.executemany("INSERT OR IGNORE INTO pos(key,n,seq) VALUES(?,?,?)", rows)
    return new


def combine(n, kids):
    """手番の石数 n と、子 [(柱, 値, 強さ)](値 None は不明)から (値, 弱い根拠の強さ, 手)。"""
    if not kids:
        return None, None, None
    white = n & 1
    best = None
    win = "W" if white else "B"
    for c, v, r in kids:
        if v == win and (best is None or r > best[1]):
            best = (win, r, HEX[c])
    if best:
        return best
    if white:
        # 白は、負けない子が 1 つあれば「黒勝ちでない」
        known = all(v in ("B", "D") for _, v, _ in kids)
        cand = [(r, c, v) for c, v, r in kids if v in ("N", "D")]
        if cand:
            if known:
                return "D", min(r for _, _, r in kids), None
            r, c, v = max(cand, key=lambda x: (x[0], -x[1]))
            return "N", r, HEX[c]
        if all(v == "B" for _, v, _ in kids):
            return "B", min(r for _, _, r in kids), None
        return None, None, None
    if all(v in ("W", "N", "D") for _, v, _ in kids):
        low = min(r for _, _, r in kids)
        if all(v == "W" for _, v, _ in kids):
            return "W", low, None
        if all(v in ("W", "D") for _, v, _ in kids):
            return "D", low, None
        return "N", low, None
    return None, None, None


def derive_all(con, log=lambda s: None):
    """石数の多いほうから、全部の pos について子から値を導く。"""
    eff = {}
    for n in range(64, -1, -1):
        rows = con.execute("SELECT key,val,marks FROM pos WHERE n=?", (n,)).fetchall()
        if not rows:
            continue
        ups = []
        for kb, val, marks in rows:
            k = unblob(kb)
            b, w = split(k)
            dv, db, dm = _from_kids(b, w, n, eff)
            e = L.effective(val, marks, dv, db)
            if e[0] in ("B", "N", "W", "D"):
                eff[k] = e
            if dv is not None or e[0] == "C":
                ups.append((dv, db, dm, int(e[0] == "C"), kb))
        con.executemany("UPDATE pos SET dval=?,dbase=?,dmv=?,conflict=? WHERE key=?", ups)
        log(f"導出: {n} 石 {len(rows)} 局面、うち子から値が出た {len(ups)}")
    return eff


def _from_kids(b, w, n, eff):
    kids = []
    for c, nb, nw, end in children(b, w):
        if end:
            kids.append((c, end, 5))
        else:
            e = eff.get(canon(nb, nw)[0])
            kids.append((c, e[0], e[1]) if e else (c, None, 0))
    return combine(n, kids)


class _DbEff:
    """derive_all の eff の代わりに、その都度 DB を引く(少しだけ直すとき用)。"""
    def __init__(self, con):
        self.con = con

    def get(self, k):
        r = self.con.execute("SELECT val,marks,dval,dbase FROM pos WHERE key=?", (blob(k),)).fetchone()
        if not r:
            return None
        e = L.effective(*r)
        return e if e[0] in ("B", "N", "W", "D") else None


def derive_some(con, keys):
    """keys の局面と、その手前(pos にあるもの)を導き直す。"""
    eff = _DbEff(con)
    todo = {}
    for k in keys:
        b, w = split(k)
        todo.setdefault((b | w).bit_count(), set()).add(k)
    changed = set()
    for n in range(64, -1, -1):
        for k in todo.pop(n, ()):
            b, w = split(k)
            old = con.execute("SELECT val,marks,dval,dbase,conflict FROM pos WHERE key=?", (blob(k),)).fetchone()
            if old is None:
                continue
            dv, db, dm = _from_kids(b, w, n, eff)
            e = L.effective(old[0], old[1], dv, db)
            con.execute("UPDATE pos SET dval=?,dbase=?,dmv=?,conflict=? WHERE key=?", (dv, db, dm, int(e[0] == "C"), blob(k)))
            changed.add(k)
            for pb, pw in preds(b, w):
                pk = canon(pb, pw)[0]
                if pk not in changed and con.execute("SELECT 1 FROM pos WHERE key=?", (blob(pk),)).fetchone():
                    todo.setdefault(n - 1, set()).add(pk)
    return changed


# ---- 最も浅いものだけ ----
class SubsetIndex:
    """登録した局面(8 対称とも)のうち、ある局面に石が含まれるものを速く探す。マス × 色ごとのビット列で引く。"""

    def __init__(self):
        self.has = [0] * 128
        self.items = []
        self.total = 0
        self.n = 0

    def add_level(self, keys):
        add = [[] for _ in range(128)]
        for k in keys:
            b, w = split(k)
            seen = set()
            for i in range(8):
                t = (tmask(b, i), tmask(w, i))
                if t in seen:
                    continue
                seen.add(t)
                j = len(self.items)
                self.items.append((t[0], t[1], k))
                v = t[0] << 64 | t[1]
                while v:
                    low = v & -v
                    add[low.bit_length() - 1].append(j)
                    v ^= low
        size = (len(self.items) + 8) // 8
        for f, js in enumerate(add):
            if js:
                ba = bytearray(size)
                for j in js:
                    ba[j >> 3] |= 1 << (j & 7)
                self.has[f] |= int.from_bytes(ba, "little")
        self.total = (1 << len(self.items)) - 1

    def within(self, k):
        """k に含まれる登録済みの局面 (黒, 白, 鍵) を順に返す。"""
        m = self.total
        v = ~k & ((1 << 128) - 1)
        has = self.has
        while v and m:
            low = v & -v
            m &= ~has[low.bit_length() - 1]
            v ^= low
        while m:
            low = m & -m
            yield self.items[low.bit_length() - 1]
            m ^= low


KNOWN = "conflict=0 AND (val IN ('B','N','W','D') OR dval IS NOT NULL)"


def mark_minimal(con, log=lambda s: None):
    """分かっている局面のうち、それより浅い既知の局面から合法な手順で来られるものを除いた残りに印を付ける。
    minimal  … 既知の局面すべてで数える。
    minimal2 … 手番の側が次の 1 手で 4 連にできる局面を、数にも「浅い既知の局面」にも入れない。"""
    levels = [[unblob(k) for (k,) in con.execute(f"SELECT key FROM pos WHERE n=? AND {KNOWN}", (n,))] for n in range(65)]
    return (_mark(con, "minimal", levels, log),
            _mark(con, "minimal2", [[k for k in ks if not wins_now(*split(k))] for ks in levels], log))


def wins_now(b, w):
    """手番の側が、次の 1 手で 4 連にできるか。"""
    me = "W" if (b | w).bit_count() & 1 else "B"
    return any(e == me for _, _, _, e in children(b, w))


def _mark(con, col, levels, log):
    con.execute(f"UPDATE pos SET {col}=0 WHERE {col}<>0")
    idx = SubsetIndex()
    total = 0
    near = set()            # 1 手前が「既知、または既知から来られる」と分かっている局面を速く落とすための控え
    for n, keys in enumerate(levels):
        cur, mins = set(), []
        for k in keys:
            b, w = split(k)
            hid = any(canon(pb, pw)[0] in near for pb, pw in preds(b, w))
            if not hid:
                hid = any(path(qb, qw, b, w) is not None for qb, qw, _ in idx.within(k))
            cur.add(k)
            if not hid:
                mins.append(k)
        near = cur
        con.executemany(f"UPDATE pos SET {col}=1 WHERE key=?", [(blob(k),) for k in mins])
        idx.add_level(mins)
        total += len(mins)
        if keys:
            log(f"{'最も浅い局面' if col == 'minimal' else '最も浅い局面(すぐ 4 連を除く)'}: {n} 石 {len(mins)} / 既知 {len(keys)}")
    return total


def mark_minimal_some(con, keys):
    """keys の局面だけが変わったあとの付け直し(mark_minimal と同じ結果になる)。
    印の付いた局面から来られるかだけを見ればよい(合法な手順はつなげられるので、浅い既知の局面は、必ずどれか 1 つの印の付いた局面から来られる)。"""
    now = []
    for k in keys:
        known = con.execute(f"SELECT 1 FROM pos WHERE key=? AND {KNOWN}", (blob(k),)).fetchone()
        r = con.execute("SELECT n,minimal,minimal2 FROM pos WHERE key=?", (blob(k),)).fetchone()
        if known:
            now.append((r[0], k))
        elif r and (r[1] or r[2]):              # 印の付いた局面が食い違いで使えなくなった: 隠れていたものが出てくるので全部やり直す
            return mark_minimal(con)
    for col in ("minimal", "minimal2"):
        cur = {unblob(k): n for k, n in con.execute(f"SELECT key,n FROM pos WHERE {col}=1")}
        for n, k in sorted(now):
            if k in cur or col == "minimal2" and wins_now(*split(k)):
                continue
            if any(m < n and _leads(q, k) for q, m in cur.items()):
                continue
            for q in [q for q, m in cur.items() if m > n and _leads(k, q)]:
                del cur[q]
                con.execute(f"UPDATE pos SET {col}=0 WHERE key=?", (blob(q),))
            cur[k] = n
            con.execute(f"UPDATE pos SET {col}=1 WHERE key=?", (blob(k),))


def _leads(a, b):
    """局面 a(8 対称のどれか)から b へ合法な手順で来られるか。"""
    (ab, aw), (bb, bw) = split(a), split(b)
    return any(not (tmask(ab, i) & ~bb or tmask(aw, i) & ~bw) and path(tmask(ab, i), tmask(aw, i), bb, bw) is not None for i in range(8))
