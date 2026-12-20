"""見込み時間。台帳の「1 局面を直接解いた記録」から、同じ石数の局面が何秒までにどれだけ解けたかを出す。

計算全体(木)がいつ閉じるかは予測しない(できない)。時間切れの局面は「そこまでは解けなかった」という打ち切りとして扱う(カプラン・マイヤー法)。
探索せずに決まった行(節点 0。すぐ 4 連など)は、解けやすく見えすぎるので数えない。
"""
import datetime
import functools
import time

from . import ledger as L
from . import limits, paths
from .board import blob, canon, play

STEPS = (10, 60, 320, 1280)
MIN_LEFT = 30           # その秒数まで試した局面がこれより少なければ、割合を出さない


def km(recs, steps=STEPS):
    """recs = [(秒, 解けたか)](局面ごとに 1 つ) → {秒: (まだ解けていない割合, その秒まで残っていた数)}。"""
    recs = sorted(recs, key=lambda r: (r[0], not r[1]))      # 同じ秒なら解けたほうを先に数える
    out, s, left, i = {}, 1.0, len(recs), 0
    for t in sorted(steps):
        while i < len(recs) and (recs[i][0] < t or recs[i][0] == t and recs[i][1]):
            if recs[i][1]:
                s *= 1 - 1 / left
            left -= 1
            i += 1
        out[t] = (s, left)
    return out


def per_key(rows):
    """[(鍵, 値, 秒, 制限)] → [(秒, 解けたか)]。1 局面で何度も試したものは、解けた最短の秒か、試した最長の制限にまとめる。"""
    ok, ng = {}, {}
    for k, v, sec, lim in rows:
        if v == -1:
            ng[k] = max(ng.get(k, 0), lim or sec or 0)
        else:
            ok[k] = min(ok.get(k, 1e18), sec or 0)
    return [(t, True) for t in ok.values()] + [(t, False) for k, t in ng.items() if k not in ok]


@functools.lru_cache(maxsize=64)
def _recs(dbver, n):
    con = L.connect(ro=True)
    try:
        return per_key(con.execute("SELECT e.key,e.val,e.sec,e.lim FROM pos p JOIN ev e ON e.key=p.key WHERE p.n=? AND e.kind='R' AND e.solver='zs5' AND e.sec IS NOT NULL"
                                   " AND (e.nodes>0 OR e.val=-1)", (n,)))
    finally:
        con.close()


def _span(t):
    t = round(t)
    if t < 60:
        return f"{t} 秒"
    a, b, u, v = (t // 60, t % 60, "分", "秒") if t < 3600 else (t // 3600, t % 3600 // 60, "時間", "分")
    return f"{a} {u}" + (f" {b} {v}" if b else "")


def _pct(x):
    p = 5 * round(20 * x)
    return " 95 % 以上" if p > 95 else " 5 % 未満" if p < 5 else f"約 {p} %"


def finish(s, now=None):
    """(遅くとも終わる時刻 epoch, 0 本でない時間の合計 秒)。時間の制限は、休んでいる間も進む。"""
    now = time.time() if now is None else now
    line = limits.timeline(s["schedule"])
    d = datetime.datetime.fromtimestamp(now)
    t, m, work = now, d.hour * 60 + d.minute, 0.0
    step = 60 - d.second - d.microsecond / 1e6
    end = now + s["sec"]
    while t < end:
        step = min(step, end - t)
        if line[m % 1440]:
            work += step
        t, m, step = t + step, m + 1, 60
    return end, work


def lines(s, now=None):
    """起動の設定 s(jobs.settings の形)について、画面に出す文の一覧。"""
    end, work = finish(s, now)
    out = [f"遅くとも {datetime.datetime.fromtimestamp(end):%m/%d %H:%M} に終わります。"
           + (f"そのうち、0 本でない時間は {_span(round(work))}です。" if work < s["sec"] - 1 else "")
           + "結論が出れば、その時点で終わります。"]
    if paths.DB.exists():
        out += _direct(s)
    out.append("木に分けて調べる計算が全部でどれだけかかるかは、予測できません。")
    return out


def _direct(s):
    n = len(s["seq"])
    chooser = (n % 2 == 0) == (s["goal"] == "black")     # 手番が「候補の手だけを調べる側」なら、探索器はこの局面を直接解いてみる
    m = n if chooser else n + 1
    who = "黒" if m % 2 == 0 else "白"
    tried = 0
    if chooser:
        con = L.connect(ro=True)
        try:
            tried = con.execute("SELECT max(lim) FROM ev WHERE key=? AND kind='R' AND val=-1", (blob(canon(*play(s["seq"]))[0]),)).fetchone()[0] or 0
        finally:
            con.close()
    st = paths.DB.stat()
    k = km(_recs((st.st_mtime_ns, st.st_size), m), STEPS + ((tried,) if tried else ()))
    base = k[tried][0] if tried else 1.0
    got = [(t, 1 - k[t][0] / base) for t in STEPS if t > tried and k[t][1] >= MIN_LEFT and base > 0]
    head = f"この局面は、過去に {_span(tried)}かけても解けませんでした。" if tried else ""
    if not got:
        return [head + f"{m} 石({who}番)の局面を{'これより長く' if tried else ''}解いた記録が少ないので、解ける割合の目安は出せません。"]
    what = ("同じように解けなかった " if tried else "") + f"{m} 石({who}番)の局面"
    txt = head + f"{what}を木に分けずに直接解いた過去の記録では、解けた割合は " + "、".join(f"{_span(t)}までに{_pct(p)}" for t, p in got) + "です。"
    if not chooser:
        txt += f"この局面では、{who}番になる次の局面を、相手のすべての手について解く必要があります。"
    return [txt + ("この割合は、研究の回によって 30 ポイント以上ずれることがあります。" if m < 20 else "この割合は、研究の回によって 20 ポイントほどずれることがあります。")]
