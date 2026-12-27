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

RELEASE = WEIGHTS / "release"         # リリースしたモデル(リリース名のコピー)。weights/ の中で git に入れるのはここだけ(devui_lib/release.py)
META_DATASETS = META / "datasets"
META_MODELS = META / "models"
META_SPEED = META / "speed"           # 速さの計測の結果(1 回 = 1 ファイル)
BIN = DEVUI / "bin"
CPP = DEVUI / "cpp"
STATIC = DEVUI / "static"
SPEED_GAMES = DEVUI / "bench" / "speed_games.txt"   # 速さの計測で読み直す対局(初めて測るときに、自分の教師データから作る。git 管理外)
CACHE = RUNS / "_cache.json"          # 行数の数え上げ結果(runs/ と一緒に git 管理外)
CONFIG = DEVUI / "config.json"
if SANDBOX:                           # 強さの記録と設定は、フォルダに写しがあるときだけ、そちらを使う
    RATING = _sb / "Rating" if (_sb / "Rating").is_dir() else RATING
    CONFIG = _sb / "config.json" if (_sb / "config.json").is_file() else CONFIG

MODEL_TYPES = ("plane", "core", "alpha")   # 「モデル開発」で学習できる種類
MODEL_EXT = {"plane": ".bin", "core": ".txt", "alpha": ".txt", "fast": ".fast"}
LIST_TYPES = MODEL_TYPES + ("fast",)       # 一覧に出す種類。fast(高速版)は学習ではなく、ほかのモデルから作る
# リポジトリに入っている、リリース済みのモデル(weights/release/<種類>/)のうち、対局や計測の相手に使える種類
RELEASE_EXT = {"plane": ".bin", "plane_US_stick": ".stick", "core": ".txt", "alpha": ".txt", "fast": ".fast"}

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
