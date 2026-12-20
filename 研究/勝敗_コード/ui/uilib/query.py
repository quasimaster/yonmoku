"""台帳の検索。入力の手順の向きに直して返す。"""
import functools
import json

from . import ledger as L
from . import derive, paths
from .board import HEX, INV, PERMS, blob, canon, children, height, path, play, split, tmask, unblob, won

VERB = {"B": "黒勝ち", "N": "黒勝ちでない", "W": "白勝ち", "D": "引き分け", "C": "食い違い"}


def marks_of(m):
    return [L.MARK_CODE[b] for b in L.MARK_CODE if m & b]


def describe(row, live=None):
    """pos の 1 行 (val,marks,dval,dbase,conflict) または その場の導出 live=(値, 強さ) → 画面に出す状態。"""
    if row is None:
        row = (None, 0, None, None, 0)
    val, marks, dval, dbase, conf = row
    if dval is None and live and live[0]:
        dval, dbase = live[0], live[1]
    v, r = L.effective(val, marks, dval, dbase)
    derived = v is not None and v != "C" and (val is None or (val == "N" and v in ("W", "D")))
    if v == "C" or conf:
        st, lab = "conflict", "食い違い"
    elif v:
        st = v
        if derived:
            how = f"導出(いちばん弱い根拠: {L.RANK_LABEL[r]})"
        elif marks & L.LEAN:
            how = "Lean 検証済み"
        elif marks & L.STRICT:
            how = "厳密(2 系統一致)"
        elif marks & L.CHECKED:
            how = "検査済"
        elif marks & L.SINGLE:
            how = "探索器 1 系統"
        else:
            how = "未検査の木の記録"
        lab = f"{VERB[v]}・{how}"
    elif marks & L.CAND:
        st, lab = "cand", "未決(黒の候補の範囲で消えた)"
    elif marks & L.CANDW:
        st, lab = "cand", "未決(白の候補の範囲で消えた)"
    elif marks & L.TIMEOUT:
        st, lab = "timeout", "未決(時間切れ)"
    else:
        st, lab = "none", "記録なし"
    return {"state": st, "label": lab, "value": v, "direct": val, "marks": marks_of(marks), "derived": derived, "dval": dval,
            "basis": L.RANK_LABEL.get(r) if v else None, "dbasis": L.RANK_LABEL.get(dbase) if dval else None}


class Ledger:
    def __init__(self, con):
        self.con = con
        self.memo = {}

    def row(self, k):
        return self.con.execute("SELECT val,marks,dval,dbase,conflict FROM pos WHERE key=?", (blob(k),)).fetchone()

    def eff(self, b, w, depth):
        """(値, 強さ)。台帳に無ければ、その場で depth 手先まで見て導く。"""
        k = canon(b, w)[0]
        r = self.row(k)
        e = L.effective(*r[:4]) if r else (None, 0)
        if e[0] == "C":
            return None, 0
        if e[0] or depth <= 0:
            return e
        m = self.memo.get((k, depth))
        if m is None:
            m = self.memo[(k, depth)] = self.live(b, w, depth)[:2]
        return m

    def live(self, b, w, depth):
        kids = []
        for c, nb, nw, end in children(b, w):
            v, r = (end, 5) if end else self.eff(nb, nw, depth - 1)
            kids.append((c, v, r or 0))
        return derive.combine((b | w).bit_count(), kids)


def position(con, seq):
    """手順 seq の局面の状態・根拠・16 の子。"""
    b, w = play(seq)
    n = len(seq)
    led = Ledger(con)
    k, idx = canon(b, w)
    over = "B" if won(b) else "W" if won(w) else "D" if n == 64 else None
    row = led.row(k)
    out = {"seq": seq, "n": n, "turn": "黒" if n % 2 == 0 else "白", "key": f"{k:032x}", "over": over, "in_ledger": row is not None}
    if over:
        out["status"] = {"state": over, "label": f"{VERB[over]}・終局", "value": over, "direct": None, "marks": ["rule"], "derived": False}
        out["children"], out["evidence"], out["ancestors"], out["evidence_total"] = [], [], [], 0
        return out
    live = led.live(b, w, 2)
    out["status"] = describe(row, live)
    d = con.execute("SELECT dmv,minimal FROM pos WHERE key=?", (blob(k),)).fetchone()
    mv = None
    if d and d[0]:
        mv = HEX[INV[idx][HEX.index(d[0])]]
    elif live[2]:
        mv = live[2]
    out["derived_move"] = mv if out["status"].get("dval") else None
    out["minimal"] = bool(d and d[1])
    # 子
    kids = []
    for c, nb, nw, end in children(b, w):
        kid = {"move": HEX[c], "x": c % 4 + 1, "y": c // 4 + 1, "z": height(b | w, c) + 1}
        if end:
            kid.update(state=end, label=f"{VERB[end]}・{'4 連' if end != 'D' else '満杯'}", value=end, marks=["rule"], derived=False, over=True)
        else:
            r = led.row(canon(nb, nw)[0])
            kid.update(describe(r, led.live(nb, nw, 1) if not (r and r[2]) else None))
        kids.append(kid)
    out["children"] = kids
    # 根拠(入力の向きに直す)
    ev = []
    q = con.execute("SELECT e.id,e.kind,e.val,e.solver,f.path,e.line,e.cnt,e.seq,e.mv,e.nodes,e.sec,e.lim FROM ev e JOIN file f ON f.id=e.file WHERE e.key=? ORDER BY e.id",
                    (blob(k),))
    for i, kind, val, solver, fp, line, cnt, s, m, nodes, sec, lim in q:
        si = canon(*play(s))[1]
        conv = {HEX[c]: HEX[INV[idx][PERMS[si][c]]] for c in range(16)}
        ev.append({"kind": kind, "val": val, "solver": solver, "file": fp, "line": line, "count": cnt, "orig_seq": s, "seq": "".join(conv[x] for x in s),
                   "same": s == seq, "move": "".join(conv[x] for x in m) if m else m, "orig_move": m, "nodes": nodes, "sec": sec, "limit": lim, "text": ev_text(kind, val)})
    order = {"L": -1, "T": 0, "R": 1, "W": 2, "P": 3, "X": 4, "Y": 4, "C": 5, "E": 5}
    ev.sort(key=lambda e: (order.get(e["kind"], 9), e["val"] == -1, -(e["limit"] or 0)))
    out["evidence_total"] = len(ev)
    out["evidence"] = ev[:60]
    # 手前の既知の局面
    anc = []
    for i in range(n):
        r = led.row(canon(*play(seq[:i]))[0])
        if r:
            x = describe(r)
            if x["value"]:
                anc.append({"seq": seq[:i], "n": i, "state": x["state"], "label": x["label"]})
    out["ancestors"] = anc
    return out


def ev_text(kind, val):
    return {"R": {1: "黒勝ち", 0: "黒勝ちでない", -1: "時間切れ(未決)"}, "W": {1: "白勝ち", 0: "白勝ちでない", -1: "白勝ちかは時間切れ"},
            "L": {1: "Lean の検査に合格(黒勝ち)", 0: "Lean の検査に合格(黒勝ちでない)"},
            "T": {1: "検査に合格した木の節点(黒勝ち)", 0: "検査に合格した木の節点(黒勝ちでない)"},
            "P": {1: "木が閉じたという記録", 0: "木が閉じたという記録(黒勝ちでない)"}}.get(kind, {}).get(val) or {
        "X": "黒の候補の範囲で消えた", "Y": "白の候補の範囲で消えた", "C": "黒の候補の手", "E": "白の候補の手"}.get(kind, kind)


# ---- 一覧 ----
EFFV = "CASE WHEN conflict<>0 OR val='C' THEN 'C' WHEN val IS NULL OR (val='N' AND dval IN ('W','D')) THEN dval ELSE val END"


def _where(f):
    w, a = [], []
    if not f.get("deep"):
        w.append("minimal2=1" if f.get("skip4") else "minimal=1")
    if f.get("nmin") is not None:
        w.append("n>=?")
        a.append(f["nmin"])
    if f.get("nmax") is not None:
        w.append("n<=?")
        a.append(f["nmax"])
    st = f.get("state")
    if st in ("B", "N", "W", "D", "C"):
        w.append(f"({EFFV})=?")
        a.append(st)
    elif st == "NWD":
        w.append(f"({EFFV}) IN ('N','W','D')")
    elif st == "open":
        w.append(f"({EFFV}) IS NULL AND marks<>0")
    elif f.get("deep"):
        w.append(f"({EFFV}) IS NOT NULL")
    m = f.get("mark")
    if m == "derived":
        w.append("(val IS NULL OR val='N' AND dval IN ('W','D')) AND dval IS NOT NULL")
    elif m in L.CODE_MARK:
        w.append("marks & ? <> 0")
        a.append(L.CODE_MARK[m])
    return " AND ".join(w) or "1", a


@functools.lru_cache(maxsize=8)
def _prefix_hits(dbver, fkey):
    """接頭辞の局面から合法な手順で来られる局面(石数・手順の順)。石の集合で比べるので、対称と手順前後も含む。"""
    f = json.loads(fkey)
    con = L.connect(ro=True)
    try:
        b, w = play(f["prefix"])
        syms = {(tmask(b, i), tmask(w, i)) for i in range(8)}
        wh, a = _where(f)
        out = []
        for kb, n, s in con.execute(f"SELECT key,n,seq FROM pos WHERE {wh} AND n>=? ORDER BY n,seq", (*a, len(f["prefix"]))):
            if s.startswith(f["prefix"]):
                out.append(kb)
                continue
            kb1, kw1 = split(unblob(kb))
            if any(not (sb & ~kb1 or sw & ~kw1) and path(sb, sw, kb1, kw1) is not None for sb, sw in syms):
                out.append(kb)
        return out
    finally:
        con.close()


def via_prefix(prefix, k):
    """prefix から鍵 k の局面へ進む手順を、prefix の向きで。"""
    b0, w0 = play(prefix)
    kb, kw = split(k)
    for i in range(8):
        p = path(b0, w0, tmask(kb, i), tmask(kw, i))
        if p is not None:
            return prefix + p
    return None


def listing(con, f, offset, limit):
    wh, a = _where(f)
    pre = f.get("prefix") or ""
    cols = "key,n,seq,val,marks,dval,dbase,conflict,minimal"
    if pre:
        play(pre)
        st = paths.DB.stat()
        hits = _prefix_hits((st.st_mtime_ns, st.st_size), json.dumps(f, sort_keys=True))
        total = len(hits)
        rows = [con.execute(f"SELECT {cols} FROM pos WHERE key=?", (h,)).fetchone() for h in hits[offset:offset + limit]]
    else:
        total = con.execute(f"SELECT count(*) FROM pos WHERE {wh}", a).fetchone()[0]
        rows = con.execute(f"SELECT {cols} FROM pos WHERE {wh} ORDER BY n,seq LIMIT ? OFFSET ?", (*a, limit, offset)).fetchall()
    out = []
    for kb, n, s, val, marks, dval, dbase, conf, mn in rows:
        if pre and not s.startswith(pre):
            s = via_prefix(pre, unblob(kb)) or s
        out.append({"seq": s, "n": n, "turn": "黒" if n % 2 == 0 else "白", "minimal": bool(mn), **describe((val, marks, dval, dbase, conf))})
    return {"total": total, "offset": offset, "rows": out}


def overview(con):
    by = {}
    for n, e, mn, m2, c in con.execute(f"SELECT n,{EFFV} e,minimal,minimal2,count(*) FROM pos WHERE marks<>0 OR dval IS NOT NULL GROUP BY 1,2,3,4"):
        r = by.setdefault(n, {"n": n, "B": 0, "N": 0, "W": 0, "D": 0, "C": 0, "open": 0, "minimal": 0, "minimal2": 0})
        r[e or "open"] += c
        if mn:
            r["minimal"] += c
        if m2:
            r["minimal2"] += c
    k = dict(con.execute("SELECT kind,count(*) FROM ev GROUP BY kind"))
    pr = dict(con.execute("SELECT ok,count(*) FROM proof GROUP BY ok").fetchall())
    return {"by_n": [by[n] for n in sorted(by)], "evidence": k, "proofs_ok": pr.get(1, 0), "proofs_ng": pr.get(0, 0),
            "files": con.execute("SELECT count(*) FROM file").fetchone()[0], "lines": con.execute("SELECT sum(nline) FROM file").fetchone()[0],
            "conflicts": con.execute("SELECT count(*) FROM pos WHERE conflict<>0").fetchone()[0], "built": L.get_meta(con, "built")}


def proofs(con):
    return [{"file": a, "root": r, "goal": g, "ok": bool(o), "checker": c, "output": t, "at": at} for a, r, g, o, c, t, at in
            con.execute("SELECT f.path,p.root,p.goal,p.ok,p.checker,p.output,p.at FROM proof p JOIN file f ON f.id=p.file ORDER BY length(p.root),p.root,f.path")]


def export_known(seq, dst):
    """seq の局面の石をすべて含む既知の局面(直接の結果だけ。導出・未検査の木は入れない)を、探索器に渡す .res に書く。"""
    b, w = play(seq)
    self_key = canon(b, w)[0]
    syms = {(tmask(b, i), tmask(w, i)) for i in range(8)}
    good = L.STRICT | L.CHECKED | L.SINGLE | L.LEAN
    cnt = 0
    con = L.connect(ro=True) if paths.DB.exists() else None
    with open(dst, "w", encoding="ascii", newline="\n") as f:
        if con is None:
            return 0
        for kb, s, v in con.execute("SELECT key,seq,val FROM pos WHERE n>? AND val IN ('B','N','W','D') AND marks & ? <> 0 AND conflict=0", (len(seq), good)):
            k = unblob(kb)
            if k == self_key:
                continue
            kb1, kw1 = split(k)
            if any(not (sb & ~kb1 or sw & ~kw1) for sb, sw in syms):
                f.write(f"R {s} {1 if v == 'B' else 0} 0 0 -7\n")
                cnt += 1
        con.close()
    return cnt
