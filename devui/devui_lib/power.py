"""CPU の速度の上限(Windows の電源設定「最大のプロセッサの状態」)を読み書きする。

夜に静かに計算させるための設定。ウィンドウが裏にあるか、画面が消えているかに関係なく効く。PC 全体にかかり、
サーバーを止めても PC を再起動しても、戻すまで続く。変えるのは、今使っている電源プランの「電源に接続」の値だけ。
powercfg の出力は表示言語で変わるので、文字列を読まずに powrprof.dll を直接呼ぶ。
"""
import ctypes
import sys
import uuid

MIN_PERCENT = 20      # これより下は、画面の操作まで重くなるので受け付けない

_SUB_PROCESSOR = "54533251-82be-4824-96c1-47b60b740d00"
# 最大のプロセッサの状態。コアの種類(高効率・高性能など)ごとに別の設定になっている
_MAX_STATE = ("bc5038f7-23e0-4960-96da-33abaf5935ec",
              "bc5038f7-23e0-4960-96da-33abaf5935ed",
              "bc5038f7-23e0-4960-96da-33abaf5935ee")


class PowerError(Exception):
    pass


def _guid(s):
    return ctypes.create_string_buffer(uuid.UUID(s).bytes_le, 16)


def _api():
    p = ctypes.WinDLL("powrprof")
    v, dw = ctypes.c_void_p, ctypes.c_ulong
    p.PowerGetActiveScheme.argtypes = [v, ctypes.POINTER(v)]
    p.PowerSetActiveScheme.argtypes = [v, v]
    p.PowerReadACValueIndex.argtypes = [v, v, v, v, ctypes.POINTER(dw)]
    p.PowerWriteACValueIndex.argtypes = [v, v, v, v, dw]
    for f in (p.PowerGetActiveScheme, p.PowerSetActiveScheme, p.PowerReadACValueIndex, p.PowerWriteACValueIndex):
        f.restype = dw
    return p


def _active_scheme(p):
    ptr = ctypes.c_void_p()
    if p.PowerGetActiveScheme(None, ctypes.byref(ptr)):
        raise PowerError("今の電源プランを読めません")
    try:
        return ctypes.create_string_buffer(ctypes.string_at(ptr, 16), 16)
    finally:
        free = ctypes.windll.kernel32.LocalFree
        free.argtypes = [ctypes.c_void_p]
        free(ptr)


def _read(p, scheme):
    """[(設定の GUID, 今の値 %)]。この Windows に無い設定は入れない。"""
    out = []
    for s in _MAX_STATE:
        x = ctypes.c_ulong()
        if p.PowerReadACValueIndex(None, scheme, _guid(_SUB_PROCESSOR), _guid(s), ctypes.byref(x)) == 0:
            out.append((s, x.value))
    return out


def cpu_limit():
    """{"supported", "percent"}。percent は 100 = 制限なし、None = コアの種類によって違う。"""
    if sys.platform != "win32":
        return {"supported": False, "percent": None}
    try:
        p = _api()
        vals = [v for _, v in _read(p, _active_scheme(p))][:2]   # 3 種類目のコアがある CPU は少ないので、そこだけの違いは無視する
    except (PowerError, OSError, AttributeError):
        vals = []
    if not vals:
        return {"supported": False, "percent": None}
    return {"supported": True, "percent": vals[0] if len(set(vals)) == 1 else None}


def set_cpu_limit(percent):
    """上限を変え、すぐに反映する。途中で失敗したら元の値に戻す。"""
    if type(percent) is not int or not MIN_PERCENT <= percent <= 100:
        raise PowerError(f"CPU の速度上限は {MIN_PERCENT}〜100 の整数で指定してください")
    if sys.platform != "win32":
        raise PowerError("CPU の速度上限は Windows でだけ変えられます")
    p = _api()
    scheme = _active_scheme(p)
    before = _read(p, scheme)
    if not before:
        raise PowerError("この PC では CPU の速度上限を変えられません")

    def write(items):
        rc = 0
        for s, v in items:
            rc = p.PowerWriteACValueIndex(None, scheme, _guid(_SUB_PROCESSOR), _guid(s), v) or rc
        return p.PowerSetActiveScheme(None, scheme) or rc       # 書いただけでは反映されない

    rc = write([(s, percent) for s, _ in before])
    if rc:
        write(before)
        raise PowerError(f"CPU の速度上限を変えられませんでした(Windows のエラー {rc})")
    return cpu_limit()
