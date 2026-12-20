"""スレッド数の時間帯の表と、始める前の確認。スレッド数に上限は無い。断るのは空きメモリが足りないときだけで、論理スレッド数を超えるときは注意を出す。"""
import datetime
import math
import os
import sys
import time

from . import paths
from .util import read_json

sys.dont_write_bytecode = True
if str(paths.DEVUI) not in sys.path:
    sys.path.append(str(paths.DEVUI))
from devui_lib import schedule, sysinfo  # noqa: E402  (読むだけ。devui には何も書かない)

ScheduleError = schedule.ScheduleError
GB = 1024 ** 3


def normalize(sch):
    """devui と同じ形 {"default": n, "slots": [[開始, 終了, n], …]}。既定が 0(時間帯の外では止める)も許す。"""
    if not isinstance(sch, dict):
        raise ScheduleError("スレッド数の指定がありません")
    try:
        d = int(sch.get("default"))
    except (TypeError, ValueError):
        raise ScheduleError("スレッド数を指定してください") from None
    if d < 0:
        raise ScheduleError("スレッド数は 0 以上で指定してください")
    out = schedule.normalize({"default": max(1, d), "slots": sch.get("slots") or []}, max_cores=10 ** 6)
    out["default"] = d
    if max_threads(out) < 1:
        raise ScheduleError("どの時間帯もスレッド数が 0 です")
    return out


def max_threads(sch):
    return max([sch["default"]] + [s[2] for s in sch["slots"]])


def timeline(sch):
    """1 分ごとのスレッド数(1440 個)。"""
    out = [sch["default"]] * 1440
    for a, b, n in sch["slots"]:
        a, b = (int(x[:2]) * 60 + int(x[3:]) for x in (a, b))
        k = a
        while k != b:
            out[k] = n
            k = (k + 1) % 1440
    return out


def alive(info, pid, ct):
    if not info or not info.get(pid):
        return False
    t = sysinfo.process_create_time(info[pid])
    return t is not None and (info.get(ct) is None or t == info[ct])


def devui_jobs():
    """devui で今走っている処理 [{id, kind, line(1440)}]。見張り役か本体が、PID と起動時刻で確かめて生きているもの。"""
    out = []
    runs = paths.DEVUI / "runs"
    if not runs.exists():
        return out
    for d in sorted(runs.iterdir()):
        if not (d / "job.json").exists():
            continue
        rj = read_json(d / "runner.json")
        if not (alive(rj, "runner_pid", "runner_ctime") or alive(rj, "child_pid", "child_ctime")):
            continue
        job = read_json(d / "job.json") or {}
        s = job.get("settings", {})
        cap = int(job.get("threads") or s.get("max_threads") or 0)
        sch = s.get("schedule")
        if job.get("kind") == "selfplay" and sch:
            line = [min(cap, n) if cap else n for n in timeline(sch)]
        else:
            line = [cap] * 1440
        out.append({"id": d.name, "kind": job.get("kind"), "line": line, "max": max(line)})
    return out


def _ranges(bad):
    """1440 個の真偽 → 「10:00〜16:00」の並び。"""
    if all(bad):
        return "全時間帯"
    out, i = [], 0
    while i < 1440:
        if bad[i]:
            j = i
            while j < 1440 and bad[j]:
                j += 1
            out.append([i, j])
            i = j
        else:
            i += 1
    if len(out) > 1 and out[0][0] == 0 and out[-1][1] == 1440:
        out[0][0] = out.pop()[0]
    return "、".join(f"{a // 60:02d}:{a % 60:02d}〜{b // 60 % 24:02d}:{b % 60:02d}" for a, b in out)


KILL_AFTER = 60         # 探索器が時間で止まらないとき、runner.py が強制終了するまでの秒
MARGIN = 120            # 終わる時刻の見込みに足す余裕の秒(KILL_AFTER より長くする)


def window(now, end):
    """今日の 0 時からの分で [始め, 終わり)。now・end は epoch 秒。end が None か 24 時間以上先なら、1 日全体(1440 分)。
    end は「探索器を始めた時刻+時間の制限」。制限は実時間で数え、0 本で休んでいる間も進むので、休みがあっても終わりは延びない。"""
    d = datetime.datetime.fromtimestamp(now)
    mid = now - (d.hour * 3600 + d.minute * 60 + d.second + d.microsecond / 1e6)
    a = int((now - mid) // 60)
    if end is None or end + MARGIN - now >= 86400:
        return a, a + 1440
    return a, min(a + 1440, max(a + 1, math.ceil(round((end + MARGIN - mid) / 60, 6))))


def check(mem, own):
    """新しい計算(メモリの見込み mem バイト)を始めてよいか。スレッド数の上限は無く、空きメモリだけを調べる。
    own は実行中のこの UI の計算 [{id, schedule, mem, idle, end}]。idle は、まだ使っていないが、これから使う見込みのメモリ。戻り値: 断る理由の一覧。"""
    free = sysinfo.memory()[1]
    margin = float(paths.config()["free_mem_margin_gb"]) * GB
    idle = sum(o.get("idle", 0) for o in own)
    if free is None or free >= mem + idle + margin:
        return []
    rest = f"+実行中の計算がこれから使う分 {idle / GB:.1f} GB" if idle else ""
    return [f"空きメモリが足りません(空き {free / GB:.1f} GB、必要 {mem / GB:.1f} GB{rest}+余裕 {margin / GB:g} GB)。スレッド数か、1 本のメモリを減らしてください。"]


def notice(sch, own, end=None, now=None):
    """今から終わる時刻までに、この PC の論理スレッド数を超える時間帯があれば、その注意(止めはしない)。無ければ ""。"""
    now = time.time() if now is None else now
    a, b = window(now, end)
    new, dv = timeline(sch), devui_jobs()
    mine = [(timeline(o["schedule"]), window(now, o.get("end"))[1] if o.get("end") else b) for o in own]
    lim, bad, top = os.cpu_count() or 1, [False] * 1440, 0
    for m in range(a, b):
        k = m % 1440
        n = new[k] + sum(x[k] for x, e in mine if m < e) + sum(d["line"][k] for d in dv)
        if new[k] and n > lim:
            bad[k], top = True, max(top, n)
    return f"注意: devui の処理と実行中の計算を足すと、この PC の論理スレッド {lim} 本を超えます({_ranges(bad)}、最大 {top} 本)。同時に動くと互いに遅くなります。" if top else ""
