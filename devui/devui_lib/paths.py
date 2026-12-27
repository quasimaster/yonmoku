"""パスの定義。すべてリポジトリ直下からの位置で決める。"""
import os
from pathlib import Path

DEVUI = Path(__file__).resolve().parent.parent          # <リポジトリ>/devui
ROOT = DEVUI.parent                                       # <リポジトリ>
TEACHER_DEFAULT = ROOT.parent / "teacher"                 # 設定が無いときの場所(リポジトリの 1 つ上)。実際の場所は settings.teacher_dir()
WEIGHTS = ROOT / "weights"
RATING = ROOT / "Rating"
OPENINGS_DIR = ROOT / "unique_opening"

META = DEVUI / "meta"
RUNS = DEVUI / "runs"
LOCAL_SETTINGS = DEVUI / "local_settings.json"           # この PC だけの設定(git 管理外)

# 検証専用: 環境変数 DEVUI_SANDBOX=<フォルダ> を付けて起動すると、教師データ・重み・メタ情報・実行フォルダを
# そのフォルダの下(teacher/ weights/ meta/ runs/)に置き換える。本物の teacher/ や weights/ を汚さずに試験するため。
SANDBOX = os.environ.get("DEVUI_SANDBOX")
if SANDBOX:
    _sb = Path(SANDBOX).resolve()
    TEACHER_DEFAULT, WEIGHTS, META, RUNS = _sb / "teacher", _sb / "weights", _sb / "meta", _sb / "runs"
    LOCAL_SETTINGS = _sb / "local_settings.json"

META_DATASETS = META / "datasets"
META_MODELS = META / "models"
BIN = DEVUI / "bin"
CPP = DEVUI / "cpp"
STATIC = DEVUI / "static"
CACHE = RUNS / "_cache.json"          # 行数の数え上げ結果(runs/ と一緒に git 管理外)
CONFIG = DEVUI / "config.json"

MODEL_TYPES = ("plane", "core", "alpha")
MODEL_EXT = {"plane": ".bin", "core": ".txt", "alpha": ".txt"}
# リリースしたモデル(weights/release/<種類>/)のうち、自己対戦と強さの計測で使える種類。高速版(fast)はどちらも読めないので入れない
RELEASE_EXT = {"plane": ".bin", "plane_US_stick": ".stick"}

# 定跡ファイル(unique_openings.txt は _4 と同一内容なので出さない)
OPENINGS = {
    "4": OPENINGS_DIR / "unique_openings_4.txt",
    "5": OPENINGS_DIR / "unique_openings_5.txt",
    "6": OPENINGS_DIR / "unique_openings_6.txt",
}

LOGICAL_CORES = os.cpu_count() or 1


def rel(p):
    """リポジトリ直下からの相対パス(/ 区切り)。外なら絶対パス。"""
    p = Path(p).resolve()
    try:
        return p.relative_to(ROOT).as_posix()
    except ValueError:
        return p.as_posix()
