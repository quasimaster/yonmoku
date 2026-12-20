"""場所。すべてこのファイルからの位置で決める。"""
import json
import os
from pathlib import Path

UI = Path(__file__).resolve().parent.parent          # 研究/勝敗_コード/ui
CODE = UI.parent                                      # 研究/勝敗_コード
REPO = CODE.parent.parent                             # GitHub/
DATA = Path(os.environ.get("UI_DATA") or UI / "data")      # 環境変数は試験用
RUNS = Path(os.environ.get("UI_RUNS") or UI / "runs")
STATIC = UI / "static"
DB = DATA / "ledger.sqlite"
DB_BUILD = DATA / "ledger.build.sqlite"
LOCK = DATA / "ledger.lock"
CHECKS = DATA / "checks"
CONFIG = UI / "config.json"
LOCAL = UI / "config.local.json"                       # この PC だけの設定(git で管理しない)。config.json より優先する
DEVUI = REPO / "devui"
WEBPUB = REPO / "web" / "public"
ENGINE = UI / "engine"
CHECK_C = ENGINE / "check_C.py"
BUILD = "python 研究\\勝敗_コード\\ui\\engine\\build.py で作ってください"

DEFAULTS = {
    "port": 8766,
    "free_mem_margin_gb": 1.0,
    "list_skip_four": False,
    "engine_dir": "engine",
    "lean_dir": "lean",        # Lean の検証の道具(build.py・c_l_cert.exe・検査器.json)のフォルダ。無ければ、Lean の画面は出ない
    "old_dir": None,           # 台帳を作り直すときに取り込む、この UI の外の結果(.res・.proof)のフォルダ
    "old_extra": [],           # ほかの形の結果 [[フォルダ, "p2" か "c2"], …]
    "old_exclude": {},         # 取り込まないファイル {old_dir からの相対パス: 理由}
}


def config():
    c = dict(DEFAULTS)
    for f in (CONFIG, LOCAL):
        try:
            c.update(json.loads(f.read_text(encoding="utf-8")))
        except FileNotFoundError:
            pass
    return c


def _dir(p):
    """設定のフォルダ。相対パスは、この UI のフォルダから数える。"""
    p = Path(p)
    return p if p.is_absolute() else (UI / p).resolve()


def engine_dir():
    return _dir(config()["engine_dir"])


def lean_dir():
    return _dir(config()["lean_dir"])


def old_dir():
    p = config()["old_dir"]
    return _dir(p) if p else None


def old_extra():
    return [(_dir(d), kind) for d, kind in config()["old_extra"]]


def rel(p):
    try:
        return Path(p).resolve().relative_to(REPO).as_posix()
    except ValueError:
        return Path(p).as_posix()
