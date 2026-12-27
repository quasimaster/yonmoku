"""UI が使う exe の自動ビルド(rate.py と同じく、exe がソースより古ければビルドし直す)。"""
import os
import re
import subprocess
import threading
from pathlib import Path

from . import meta, paths

_lock = threading.Lock()

DEFAULT_FLAGS = {
    # 最適化は -O3。-march=native はソースが推奨しているものだけ。
    "selfplay": "-std=c++17 -O3 -march=native -fopenmp -static",
    "gd_plane": "-std=c++17 -O3 -march=native -fopenmp -static",
    "gd_core": "-std=c++17 -O3 -fopenmp -static",
    "gd_both": "-std=c++17 -O3 -fopenmp -static",
    "make_fast": "-std=c++17 -O3 -march=native -fopenmp -static",
    "speed_bench": "-std=c++17 -O3 -march=native -fopenmp -static",   # 実際の自己対戦と同じ速さになるように、selfplay と同じにする
}

TARGETS = {
    "selfplay": paths.CPP / "selfplay.cpp",
    "gd_plane": paths.ROOT / "MachineLearning" / "main_gd_plane.cpp",
    "gd_core": paths.ROOT / "MachineLearning" / "main_gd_core.cpp",
    "gd_both": paths.ROOT / "MachineLearning" / "main_gd_both.cpp",
    "make_fast": paths.CPP / "make_fast.cpp",
    "speed_bench": paths.CPP / "speed_bench.cpp",
}


def flags(target):
    cfg = meta.read_json(paths.CONFIG, {}) or {}
    return (cfg.get("build") or {}).get(target, DEFAULT_FLAGS[target])


def exe_path(target):
    return paths.BIN / f"{target}.exe"


_INC = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.M)


def _deps(src, seen=None):
    """#include "..." を辿って依存するファイルを集める。"""
    seen = seen if seen is not None else set()
    src = Path(src).resolve()
    if src in seen or not src.exists():
        return seen
    seen.add(src)
    for inc in _INC.findall(src.read_text(encoding="utf-8", errors="replace")):
        _deps(src.parent / inc, seen)
    return seen


def _install(tmp, exe):
    """できた exe を置き換える。実行中の exe は上書きできない(Windows)が、名前は変えられるので、よけてから置く。

    よけた exe(*.old-<番号>.exe)で動いている処理はそのまま続く。使い終わったものは、次にビルドするときに消す。
    """
    for old in exe.parent.glob(f"{exe.stem}.old-*.exe"):
        try:
            old.unlink()
        except OSError:
            pass                      # まだ実行中
    try:
        os.replace(tmp, exe)
    except PermissionError:
        n = 1
        while (moved := exe.with_name(f"{exe.stem}.old-{n}.exe")).exists():
            n += 1
        os.rename(exe, moved)
        os.replace(tmp, exe)


def ensure_built(target, log=None):
    """必要ならビルドする。(exe のパス, ビルドしたか)。失敗したら RuntimeError。"""
    src = TARGETS[target]
    exe = exe_path(target)
    with _lock:
        deps = _deps(src)
        newest = max(p.stat().st_mtime for p in deps)
        fl = flags(target)
        stamp = exe.with_suffix(".flags")
        if exe.exists() and exe.stat().st_mtime >= newest and stamp.exists() and stamp.read_text() == fl:
            return exe, False
        paths.BIN.mkdir(parents=True, exist_ok=True)
        tmp = exe.with_name(f"{target}.new.exe")
        cmd = ["g++"] + fl.split() + [str(src), "-o", str(tmp)]
        r = subprocess.run(cmd, cwd=paths.ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
        out = " ".join(cmd) + "\n" + r.stdout + r.stderr
        if log:
            log(out)
        if r.returncode != 0:
            tmp.unlink(missing_ok=True)
            raise RuntimeError("ビルドに失敗しました:\n" + out[-4000:])
        _install(tmp, exe)
        stamp.write_text(fl)
        return exe, True
