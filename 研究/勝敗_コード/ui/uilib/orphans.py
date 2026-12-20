"""親の探索器(c_t_outer.exe)が先に落ちて残った葉(c_t_leaf.exe)の後始末。

名前だけでは止めない。次の 3 つが全部合うプロセスだけを、調べたときと同じハンドルで止める。
  1) 親の PID が、この計算の探索器の PID
  2) 起動時刻が、その探索器の起動から終わりまでの間(PID の使い回しを見分ける)
  3) 実行ファイルの場所が、その探索器と同じフォルダの c_t_leaf.exe
"""
import ctypes
import os
import sys
import time
from ctypes import wintypes as W

from .limits import alive, sysinfo
from .util import read_json

LEAF = "c_t_leaf.exe"


def ctime_of(p):
    """起動したばかりの Popen の起動時刻。すぐ終わっていても、手元のハンドルから読める。"""
    t = [ctypes.c_ulonglong() for _ in range(4)]
    return t[0].value if _api().GetProcessTimes(int(p._handle), *map(ctypes.byref, t)) else None


def filetime_now():
    return time.time_ns() // 100 + 116444736000000000


class _PE(ctypes.Structure):
    _fields_ = [("dwSize", W.DWORD), ("cntUsage", W.DWORD), ("pid", W.DWORD), ("heap", ctypes.c_size_t), ("module", W.DWORD), ("threads", W.DWORD),
                ("ppid", W.DWORD), ("pri", W.LONG), ("flags", W.DWORD), ("exe", W.WCHAR * 260)]


def _api():
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.CreateToolhelp32Snapshot.restype = W.HANDLE
    k.CreateToolhelp32Snapshot.argtypes = [W.DWORD, W.DWORD]
    k.Process32FirstW.argtypes = k.Process32NextW.argtypes = [W.HANDLE, ctypes.POINTER(_PE)]
    k.OpenProcess.restype = W.HANDLE
    k.OpenProcess.argtypes = [W.DWORD, W.BOOL, W.DWORD]
    k.CloseHandle.argtypes = [W.HANDLE]
    k.GetProcessTimes.argtypes = [W.HANDLE] + [ctypes.POINTER(ctypes.c_ulonglong)] * 4
    k.QueryFullProcessImageNameW.argtypes = [W.HANDLE, W.DWORD, W.LPWSTR, ctypes.POINTER(W.DWORD)]
    k.TerminateProcess.argtypes = [W.HANDLE, W.UINT]
    k.WaitForSingleObject.argtypes = [W.HANDLE, W.DWORD]
    return k


def _children(k, ppid):
    h = k.CreateToolhelp32Snapshot(2, 0)            # TH32CS_SNAPPROCESS
    if h in (None, ctypes.c_void_p(-1).value):
        raise OSError("プロセスの一覧を取れません")
    try:
        e = _PE()
        e.dwSize = ctypes.sizeof(e)
        out = []
        ok = k.Process32FirstW(h, ctypes.byref(e))
        while ok:
            if e.ppid == ppid and e.exe.lower() == LEAF:
                out.append(e.pid)
            ok = k.Process32NextW(h, ctypes.byref(e))
        return out
    finally:
        k.CloseHandle(h)


def sweep(d, kill=True):
    """実行フォルダ d の探索器がもう無いのに残っている葉を止める。戻り値 [{pid, ctime, exe, killed}]。探索器が動いていれば何もしない。"""
    rj = read_json(d / "runner.json") or {}
    pid, t0, leaf = rj.get("child_pid"), rj.get("child_ctime"), rj.get("leaf_exe")
    if sys.platform != "win32" or not pid or not t0 or not leaf or alive(rj, "child_pid", "child_ctime"):
        return []
    # 終わりの時刻: 見張り役の記録。無ければ、同じ PID を今使っているプロセスの起動時刻より前
    end = rj.get("child_end") or sysinfo.process_create_time(pid) or filetime_now()
    k = _api()
    out = []
    for p in _children(k, pid):
        h = k.OpenProcess(0x1000 | 0x0001 | 0x100000, False, p)     # 情報の読み取り・終了・待機
        if not h:
            continue
        try:
            t = [ctypes.c_ulonglong() for _ in range(4)]
            buf, n = ctypes.create_unicode_buffer(1024), W.DWORD(1024)
            if not k.GetProcessTimes(h, *map(ctypes.byref, t)) or not k.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(n)):
                continue
            if k.WaitForSingleObject(h, 0) == 0:                     # もう終わっている
                continue
            same = os.path.normcase(os.path.normpath(buf.value)) == os.path.normcase(os.path.normpath(leaf))
            if not same or not t0 <= t[0].value <= end:
                continue
            done = False
            if kill:
                done = bool(k.TerminateProcess(h, 1)) and k.WaitForSingleObject(h, 5000) == 0
            out.append({"pid": p, "ctime": t[0].value, "exe": buf.value, "killed": done})
        finally:
            k.CloseHandle(h)
    return out
