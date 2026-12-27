"""PC の情報(論理コア数・メモリ)とプロセスの生存確認。Windows は ctypes、それ以外は最低限の代替。"""
import ctypes
import os
import sys

from . import paths


def memory():
    """(搭載メモリ, 空きメモリ) バイト。取れなければ (None, None)。"""
    if sys.platform == "win32":
        class MS(ctypes.Structure):
            _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                        ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                        ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                        ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                        ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]
        m = MS()
        m.dwLength = ctypes.sizeof(MS)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):
            return m.ullTotalPhys, m.ullAvailPhys
    try:
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"), None
    except (ValueError, OSError, AttributeError):
        return None, None


def process_create_time(pid):
    """プロセスの起動時刻(OS 固有の整数)。存在しなければ None。PID の再利用を見分けるのに使う。"""
    if not pid:
        return None
    if sys.platform == "win32":
        k = ctypes.windll.kernel32
        PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
        h = k.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, False, int(pid))
        if not h:
            return None
        try:
            code = ctypes.c_ulong()
            if k.GetExitCodeProcess(h, ctypes.byref(code)) and code.value != 259:   # 259 = STILL_ACTIVE
                return None
            c, e, kt, ut = (ctypes.c_ulonglong() for _ in range(4))
            if not k.GetProcessTimes(h, ctypes.byref(c), ctypes.byref(e), ctypes.byref(kt), ctypes.byref(ut)):
                return None
            return int(c.value)
        finally:
            k.CloseHandle(h)
    try:
        os.kill(int(pid), 0)
    except OSError:
        return None
    try:
        with open(f"/proc/{int(pid)}/stat") as f:
            return int(f.read().split()[21])
    except OSError:
        return 0


def kill(pid):
    """強制終了(Windows は TerminateProcess)。"""
    if sys.platform == "win32":
        k = ctypes.windll.kernel32
        h = k.OpenProcess(0x0001, False, int(pid))   # PROCESS_TERMINATE
        if not h:
            return False
        try:
            return bool(k.TerminateProcess(h, 1))
        finally:
            k.CloseHandle(h)
    import signal
    try:
        os.kill(int(pid), signal.SIGKILL)
        return True
    except OSError:
        return False


def kill_tree(pid):
    """子プロセスごと強制終了する(rate.py が起動した rating_match.exe も止めるため)。"""
    if sys.platform == "win32":
        import subprocess
        r = subprocess.run(["taskkill", "/PID", str(int(pid)), "/T", "/F"], capture_output=True)
        return r.returncode == 0 or kill(pid)
    return kill(pid)


def cpu_name():
    """CPU の製品名(速さの計測の条件として記録する)。"""
    if sys.platform == "win32":
        import winreg
        try:
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DESCRIPTION\System\CentralProcessor\0") as k:
                return winreg.QueryValueEx(k, "ProcessorNameString")[0].strip()
        except OSError:
            pass
    import platform
    return platform.processor() or platform.machine()


def env():
    from . import jobs   # 循環 import を避ける
    total, avail = memory()
    running = jobs.running_usage()
    return {"logical_cores": paths.LOGICAL_CORES, "mem_total": total, "mem_avail": avail,
            "running_jobs": running["jobs"], "running_threads": running["threads"],
            "running_mem": running["mem"]}
