"""この PC だけの設定(devui/local_settings.json。git では管理しない)。

今あるのは教師データのフォルダの場所 teacher_dir だけ。設定が無ければ、リポジトリの 1 つ上の teacher/ を使う。
"""
import os
import subprocess
import sys
import threading
from pathlib import Path

from . import meta, paths

_pick_lock = threading.Lock()


class SettingsError(Exception):
    pass


def teacher_dir():
    """教師データのフォルダ。学習の入力と自己対戦の出力の両方に使う。存在するとは限らない。"""
    v = (meta.read_json(paths.LOCAL_SETTINGS, {}) or {}).get("teacher_dir")
    return Path(v) if v else paths.TEACHER_DEFAULT


def info():
    d = teacher_dir()
    saved = (meta.read_json(paths.LOCAL_SETTINGS, {}) or {}).get("teacher_dir")
    return {"teacher_dir": str(d), "exists": d.is_dir(), "saved": bool(saved)}


def set_teacher_dir(value):
    """フォルダを確かめてから保存する。フォルダは作らない(打ち間違いで空のフォルダができないように)。"""
    s = str(value or "").strip().strip('"').strip()     # エクスプローラーの「パスのコピー」は " で囲まれる
    if not s:
        raise SettingsError("フォルダの場所を入力してください")
    try:
        p = Path(s).expanduser()
        if not p.is_absolute():
            raise SettingsError("フォルダの場所は、ドライブ名などから始まる完全なパスで入力してください")
        p = Path(os.path.normpath(p))
        if not p.is_dir():
            raise SettingsError(f"フォルダが見つかりません: {p}")
        with os.scandir(p):
            pass
    except (OSError, ValueError, RuntimeError) as e:
        raise SettingsError(f"フォルダを開けません: {e}")
    cur = meta.read_json(paths.LOCAL_SETTINGS, {}) or {}
    cur["teacher_dir"] = str(p)
    meta.write_json(paths.LOCAL_SETTINGS, cur)
    return info()


def pick_folder():
    """OS のフォルダ選択画面を開く。選んだパスを返す(取り消したら None)。保存はしない。

    tkinter は主スレッドでしか安全に動かないので、別のプロセスで開く。
    """
    if not _pick_lock.acquire(blocking=False):
        raise SettingsError("フォルダの選択画面はすでに開いています(ほかのウィンドウの後ろにあるかもしれません)")
    try:
        kw = {"creationflags": 0x08000000} if os.name == "nt" else {}   # CREATE_NO_WINDOW
        d = teacher_dir()
        r = subprocess.run([sys.executable, str(Path(__file__).with_name("pick_folder.py")), str(d if d.is_dir() else Path.home())],
                           stdin=subprocess.DEVNULL, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           env=dict(os.environ, PYTHONUTF8="1"), timeout=600, **kw)
    except subprocess.TimeoutExpired:
        raise SettingsError("フォルダが選ばれないまま時間が過ぎたので、選択画面を閉じました")
    except OSError as e:
        raise SettingsError(f"フォルダの選択画面を開けません。場所を直接入力してください({e})")
    finally:
        _pick_lock.release()
    if r.returncode != 0:
        why = (r.stderr.strip().splitlines() or ["原因不明"])[-1]
        raise SettingsError(f"フォルダの選択画面を開けません。場所を直接入力してください({why})")
    return r.stdout.strip() or None
