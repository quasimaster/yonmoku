"""時間帯別スレッド数(自己対戦だけ)。control.txt の書き出しと、残り時間の計算に使う。

control.txt の形式(devui/cpp/thread_gate.hpp が読む。設計書 §5.1):
    default 12
    slot 22:00 07:00 4      # 開始 <= 時刻 < 終了。終了 < 開始なら日付をまたぐ
    stop 0
"""
import re
from datetime import datetime, timedelta

from . import paths

_HM = re.compile(r"^([01]?\d|2[0-3]):([0-5]\d)$")


class ScheduleError(ValueError):
    pass


def _min(hm):
    m = _HM.match(str(hm).strip())
    if not m:
        raise ScheduleError(f"時刻は HH:MM で指定してください: {hm}")
    return int(m.group(1)) * 60 + int(m.group(2))


def normalize(sch, max_cores=None):
    """{"default": n, "slots": [[start, end, n], ...]} を検査して正規化する。"""
    max_cores = max_cores or paths.LOGICAL_CORES
    if not isinstance(sch, dict):
        raise ScheduleError("スレッド数の指定がありません")
    try:
        d = int(sch.get("default"))
    except (TypeError, ValueError):
        raise ScheduleError("既定のスレッド数を指定してください")
    if not 1 <= d <= max_cores:
        raise ScheduleError(f"既定のスレッド数は 1〜{max_cores}")
    slots = []
    used = [None] * 1440
    for i, s in enumerate(sch.get("slots") or []):
        if len(s) != 3:
            raise ScheduleError("時間帯の形式が違います")
        a, b = _min(s[0]), _min(s[1])
        try:
            n = int(s[2])
        except (TypeError, ValueError):
            raise ScheduleError("時間帯のスレッド数は整数")
        if not 0 <= n <= max_cores:
            raise ScheduleError(f"時間帯のスレッド数は 0〜{max_cores}")
        if a == b:
            raise ScheduleError(f"開始と終了が同じ時間帯があります: {s[0]}")
        k = a
        while k != b:
            if used[k] is not None:
                raise ScheduleError(f"時間帯が重なっています: {s[0]}〜{s[1]} と {used[k]}")
            used[k] = f"{s[0]}〜{s[1]}"
            k = (k + 1) % 1440
        slots.append([f"{a // 60:02d}:{a % 60:02d}", f"{b // 60:02d}:{b % 60:02d}", n])
    return {"default": d, "slots": slots}


def max_threads(sch):
    return max([sch["default"]] + [s[2] for s in sch["slots"]])


def target_at(sch, t):
    m = t.hour * 60 + t.minute
    for a, b, n in sch["slots"]:
        a, b = _min(a), _min(b)
        if (a < b and a <= m < b) or (a > b and (m >= a or m < b)):
            return n
    return sch["default"]


def control_text(sch, stop=False):
    lines = ["# 時間帯別スレッド数(devui が書く。selfplay が 2 秒ごとに読み直す)", f"default {sch['default']}"]
    for a, b, n in sch["slots"]:
        lines.append(f"slot {a} {b} {n}")
    lines.append(f"stop {1 if stop else 0}")
    return "\n".join(lines) + "\n"


def eta_seconds(sch, work_thread_sec, start=None, cap_threads=None):
    """1 局あたりの所要時間の合計 work_thread_sec(スレッド秒)を、時間帯表のスレッド数で消化し終えるまでの秒数。
    1 分刻みで先の時刻のスレッド数を足していく。60 日で終わらなければ None。"""
    if work_thread_sec <= 0:
        return 0
    t = start or datetime.now()
    left = float(work_thread_sec)
    sec = 0
    first = 60 - t.second
    step = first
    while sec < 60 * 86400:
        n = target_at(sch, t)
        if cap_threads:
            n = min(n, cap_threads)
        cap = n * step
        if cap >= left:
            return sec + (left / n if n else 0)
        left -= cap
        sec += step
        t = t + timedelta(seconds=step)
        step = 60
    return None
