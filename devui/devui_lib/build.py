"""UI が使う exe の自動ビルド(rate.py と同じく、exe がソースより古ければビルドし直す)。"""
import re
import subprocess
import threading
from pathlib import Path

from . import meta, paths

_lock = threading.Lock()

DEFAULT_FLAGS = {
    # 最適化は -O3(設計書 §7.4 / §11)。-march=native はソースが推奨しているものだけ。
    "selfplay": "-std=c++17 -O3 -march=native -fopenmp -static",
    "gd_plane": "-std=c++17 -O3 -march=native -fopenmp -static",
    "gd_core": "-std=c++17 -O3 -fopenmp -static",
    "gd_both": "-std=c++17 -O3 -fopenmp -static",
}

TARGETS = {
    "selfplay": paths.CPP / "selfplay.cpp",
    "gd_plane": paths.ROOT / "MachineLearning" / "main_gd_plane.cpp",
    "gd_core": paths.ROOT / "MachineLearning" / "main_gd_core.cpp",
    "gd_both": paths.ROOT / "MachineLearning" / "main_gd_both.cpp",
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
        cmd = ["g++"] + fl.split() + [str(src), "-o", str(exe)]
        r = subprocess.run(cmd, cwd=paths.ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
        out = " ".join(cmd) + "\n" + r.stdout + r.stderr
        if log:
            log(out)
        if r.returncode != 0:
            raise RuntimeError("ビルドに失敗しました:\n" + out[-4000:])
        stamp.write_text(fl)
        return exe, True
