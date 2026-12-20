"""計算の途中で勝敗が分かった局面。探索器が 1 局面ごとに足す results.res を、増えた分だけ読む(読むだけ)。"""
import os
import threading

from . import ledger as L
from . import paths
from .board import BadSeq, blob, canon, play
from .ingest import KNOWN_TAG

SHOW = 50
_lock = threading.Lock()
_cache = {}


class _Tail:
    def __init__(self):
        self.pos, self.n, self.timeouts = 0, {1: 0, 0: 0}, 0
        self.rows, self.by_n = [], {}        # 古い順の全部と、それを石数で分けたもの

    def line(self, t):
        """R 手順 値 節点 秒 制限。制限 -7 は台帳からの写しなので数えない。"""
        if len(t) != 6 or t[0] != b"R":
            return
        try:
            v, sec, lim, seq = int(t[2]), float(t[4]), float(t[5]), t[1].decode("ascii")
        except ValueError:
            return
        if lim == KNOWN_TAG:
            return
        if v == -1:
            self.timeouts += 1
        elif v in self.n:
            self.n[v] += 1
            r = ("" if seq == "-" else seq, v, sec)
            self.rows.append(r)
            self.by_n.setdefault(len(r[0]), []).append(r)


def _read(p, n, offset):
    """(件数, 時間切れ, 石数ごとの件数, 絞ったあとの件数, 出す先頭の位置, 新しい順に SHOW 件)。"""
    size = os.stat(p).st_size
    with _lock:
        c = _cache.get(str(p))
        if c is None or size < c.pos:
            c = _cache[str(p)] = _Tail()
        if size > c.pos:
            with open(p, "rb") as f:
                f.seek(c.pos)
                for s in f:
                    if not s.endswith(b"\n"):       # 書いている途中の行は次回
                        break
                    c.pos += len(s)
                    c.line(s.split())
        xs = c.rows if n is None else c.by_n.get(n, [])
        offset = max(0, min(offset, (len(xs) - 1) // SHOW * SHOW))      # 最後のページより先は、最後のページにする
        end = len(xs) - offset
        return dict(c.n), c.timeouts, [[k, len(c.by_n[k])] for k in sorted(c.by_n)], len(xs), offset, xs[max(0, end - SHOW):end][::-1]


def _known(con, key, own, rundir):
    """この計算より前に取り込んだファイルに、同じ局面(対称・手順前後を含む)の勝敗があるか。"""
    for fid, fp in con.execute("SELECT f.id,f.path FROM ev e JOIN file f ON f.id=e.file WHERE e.key=? AND e.kind IN ('R','W','T','P') AND e.val IN (0,1)", (blob(key),)):
        if not fp.startswith(rundir) and (own is None or fid < own):
            return True
    return False


def found(d, n=None, offset=0):
    """{black, notblack, timeouts, by_n: [[石数, 件数]], n, total, offset, rows}。まだ記録が無ければ None。

    rows は、石数 n の局面(None なら全部)を新しい順に並べた offset 番目からの 50 件。total は絞ったあとの件数。"""
    p = d / "results.res"
    if not p.exists():
        return None
    cnt, to, by_n, total, offset, last = _read(p, n, offset)
    rows = []
    con = L.connect(ro=True) if paths.DB.exists() else None
    try:
        own = con and con.execute("SELECT id FROM file WHERE path=?", (paths.rel(p),)).fetchone()
        for seq, v, sec in last:
            try:
                k = canon(*play(seq))[0]
            except BadSeq:
                continue
            rows.append({"seq": seq, "n": len(seq), "turn": "白" if len(seq) % 2 else "黒", "state": "B" if v else "N", "sec": sec,
                         "known": bool(con and _known(con, k, own and own[0], paths.rel(d) + "/"))})
    finally:
        if con:
            con.close()
    return {"black": cnt[1], "notblack": cnt[0], "timeouts": to, "by_n": by_n, "n": n, "total": total, "offset": offset, "rows": rows}
