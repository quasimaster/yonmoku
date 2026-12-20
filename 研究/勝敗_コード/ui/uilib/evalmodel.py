"""モデルの評価。葉の探索器 c_t_leaf.exe の命令「E 手順 深さ」(16 手の評価値)を、浅い読みから順に、時間が来るまで深くして使う。

台帳には何も書かない。1 度に 1 つだけ動かし、新しい依頼が来たら前のものは止める。1 スレッドなので、計算の本数の上限には数えない。
"""
import ctypes
import math
import queue
import subprocess
import threading
import time
from ctypes import wintypes as W

from . import jobs, limits, paths
from .board import BadSeq, play, won

DEPTHS = tuple(range(5, 64, 2))     # 奇数だけ。偶奇が変わると評価値がゆれる
WIN = 1_000_000                     # これ以上は、読みの中で勝ちが見えた値
TT = 20
_lock, _guard = threading.Lock(), threading.Lock()
_now = {"proc": None, "id": 0}


class _Basic(ctypes.Structure):
    _fields_ = [("a", ctypes.c_longlong), ("b", ctypes.c_longlong), ("flags", W.DWORD), ("c", ctypes.c_size_t), ("d", ctypes.c_size_t),
                ("e", W.DWORD), ("f", ctypes.c_size_t), ("g", W.DWORD), ("h", W.DWORD)]


class _Ext(ctypes.Structure):
    _fields_ = [("basic", _Basic), ("io", ctypes.c_ulonglong * 6), ("mem", ctypes.c_size_t * 4)]


_job = None


def _tie(p):
    """サーバが落ちたら探索器も終わるように、job object に入れる。"""
    global _job
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.CreateJobObjectW.restype = W.HANDLE
    k.CreateJobObjectW.argtypes = [ctypes.c_void_p, W.LPCWSTR]
    k.SetInformationJobObject.argtypes = [W.HANDLE, ctypes.c_int, ctypes.c_void_p, W.DWORD]
    k.AssignProcessToJobObject.argtypes = [W.HANDLE, W.HANDLE]
    if _job is None:
        j, x = k.CreateJobObjectW(None, None), _Ext()
        x.basic.flags = 0x2000                                  # KILL_ON_JOB_CLOSE
        if not j or not k.SetInformationJobObject(j, 9, ctypes.byref(x), ctypes.sizeof(x)):
            raise OSError(ctypes.get_last_error(), "job object を作れません")
        _job = j
    if not k.AssignProcessToJobObject(_job, int(p._handle)):
        raise OSError(ctypes.get_last_error(), "job object に入れられません")


def rate(x):
    """評価値 → 勝率の目安(%)。web の研究盤と同じ式。"""
    return 100.0 if x >= WIN else 0.0 if x <= -WIN else 100 / (1 + math.exp(-x / 400))


def parse(line, black):
    """「E id 手:値,…」→ 手番側に良い順の手。値は「打ったあとの相手から見た値」なので、黒から見た値に直す。"""
    out = []
    for t in line.split()[2].split(","):
        m, v = t.split(":")
        x = -int(v) if black else int(v)
        out.append({"move": m, "score": x, "rate": round(rate(x), 1), "win": "黒" if x >= WIN else "白" if x <= -WIN else None})
    return out


def evaluate(b):
    seq = str(b.get("seq", "")).strip().lower().replace("-", "")
    try:
        bb, ww = play(seq)
    except BadSeq as e:
        raise jobs.JobError(str(e)) from None
    if won(bb) or won(ww) or len(seq) >= 64:
        raise jobs.JobError("終わっている局面です")
    m = next((x for x in jobs.models() if x["id"] == b.get("model")), None)
    if not m:
        raise jobs.JobError("モデルを選んでください")
    try:
        sec = float(b.get("sec", 5))
    except (TypeError, ValueError):
        sec = 0
    if not 1 <= sec <= 60:
        raise jobs.JobError("評価の時間は 1〜60 秒です")
    exe = paths.engine_dir() / "c_t_leaf.exe"
    if not exe.exists():
        raise jobs.JobError("探索器がありません。" + paths.BUILD)
    with _guard:                                    # 前の評価を止めて、順番を取る
        _now["id"] += 1
        me = _now["id"]
        if _now["proc"]:
            _now["proc"].kill()
    with _lock:
        if me != _now["id"]:
            raise jobs.JobError("新しい評価に切り替えました")
        free, need = limits.sysinfo.memory()[1], jobs.leaf_mem(TT) + float(paths.config()["free_mem_margin_gb"]) * limits.GB
        if free is not None and free < need:
            raise jobs.JobError(f"空きメモリが足りません(空き {free / limits.GB:.1f} GB、必要 {need / limits.GB:.1f} GB)")
        return _run(exe, m, seq, sec, me)


def _run(exe, m, seq, sec, me):
    n = len(seq)
    p = subprocess.Popen([str(exe), "--model", m["model"], "--weights", m["path"], "--tt", str(TT)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, text=True, creationflags=0x08000000 | 0x4000)    # 窓なし・低い優先度
    best, depth, done, err, t0 = None, 0, False, None, time.time()
    try:
        _tie(p)
        with _guard:
            _now["proc"] = p
            if me != _now["id"]:
                p.kill()
        q = queue.Queue()

        def read():
            for x in p.stdout:
                q.put(x)
            q.put("")
        threading.Thread(target=read, daemon=True).start()
        try:
            r = q.get(timeout=30)
            if not r.startswith("READY"):
                err = "探索器を起動できません: " + r.strip()
            t0 = time.time()
            for d in () if err else DEPTHS:
                p.stdin.write(f"E 1 {seq or '-'} {d}\n")
                p.stdin.flush()
                r = q.get(timeout=max(0.01, t0 + sec - time.time()))
                if not r.startswith("E 1 ") or ":" not in r:
                    err = "探索器が途中で終わりました"
                    break
                full = n + 2 >= 35 and d >= 11         # 探索器は 35 手目から、読み 11 以上の指定を 27 に深める
                best, depth = parse(r, n % 2 == 0), 27 if full else d
                if full or d >= 63 - n or all(x["win"] for x in best):
                    done = True
                    break
        except queue.Empty:
            pass
        except OSError:
            err = "探索器が途中で終わりました"
    finally:
        with _guard:
            _now["proc"] = None
        p.kill()
        p.wait()
    if me != _now["id"]:
        raise jobs.JobError("新しい評価に切り替えました")
    if not best:
        raise jobs.JobError(err or "時間の中で評価できませんでした")
    return {"seq": seq, "model": m["id"], "label": m["label"], "depth": depth, "sec": round(time.time() - t0, 1), "done": done,
            "score": best[0]["score"], "rate": best[0]["rate"], "win": best[0]["win"], "moves": best}
