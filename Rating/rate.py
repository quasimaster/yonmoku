#!/usr/bin/env python3
"""
レーティング計測の自動化。使い方・記録形式は Rating/README.md。

    python Rating/rate.py --new weights/plane/<新しいモデル>.bin --prev weights/plane/<比べる相手>.bin weights/core/ver1_0_core.txt --threads 8
    python Rating/rate.py --pair <A> <B> --pair <C> <D> --threads 8      # 組を 1 つずつ指定する

1. 対局プログラム Rating/bin/rating_match.exe が無いか、ソースより古ければビルドする。
2. 新モデルと、--prev に並べた相手(1 つ以上。ふつうは 1 世代前と 2 世代前)のそれぞれとの組を、
   unique_openings_4.txt(最初の 4 手)の全初期局面 × 先後で打つ(記録済みの局は飛ばす = 途中から再開)。
   ランダム打ち(random8)とは、--prev に random8 と書いたときだけ打つ。
   残っている組の局は 1 つの列にまとめ、空いたスレッドから順に打つ(組の終わりを待たずに次の組へ進む)。
3. 全部の組が終わったら台帳 matches.csv に記録する。
4. 同じ条件の全対局から TrueSkill(と参考の Elo)を計算し直し、
   ratings_latest.md を書き換え、ratings_history.csv に追記する。

対局の条件(読む手数・全読みを始める手・定跡の手数)は --level / --solve-turn / --open-moves で変えられる。
強さは条件ごとに別に計算する(条件の違う値どうしは比べられない)。

標準ライブラリだけで動く(TrueSkill も自前で実装。pip install は不要)。
"""
import argparse
import csv
import datetime as dt
import hashlib
import math
import os
import random
import subprocess
import sys
import time
from pathlib import Path

RATING_DIR = Path(__file__).resolve().parent
ROOT = RATING_DIR.parent
EXE = RATING_DIR / "bin" / ("rating_match.exe" if os.name == "nt" else "rating_match")
SRC = ROOT / "code" / "rating_match.cpp"
# -ffp-contract=off: 高速版の枝刈りの幅の計算を、-march=native を付ける前の版と必ず同じ丸め方にする
EXE_NEW = EXE.with_name("rating_match.new.exe" if os.name == "nt" else "rating_match.new")   # 作っている途中の exe
BUILD_CMD = ["g++", "-std=c++17", "-O3", "-march=native", "-ffp-contract=off", "-DBENCH", "-static", str(SRC), "-o", str(EXE_NEW)]

# 標準の対局条件(--level / --solve-turn / --open-moves で変えると、別の条件として別フォルダに記録される)
LEVEL = 8            # 全読みを始める手より前の読み手数
SOLVE_TURN = 35      # この手数で全読みして勝敗を確定
OPEN_MOVES = 4       # 定跡 = 最初のこの手数までの初期局面(unique_opening/unique_openings_<手数>.txt)
SOLVERS = ("v3", "full")   # 全読みの手の勝敗の決め方。v3 = 読み切りの探索器(code/solver/)、full = 対局と同じ探索での全読み。勝敗は同じで、v3 のほうが速い
SOLVER = "v3"
OPEN_MOVES_CHOICES = (3, 4, 5)   # 選べる手数(3 手 = 321 通り、4 手 = 2,925 通り、5 手 = 19,421 通り。6 手は 129,018 通りで多すぎるので出さない)

RANDOM_PATH = "weights/plane/ver0_0_zero.bin"   # 重みが全部 0 の plane = LEVEL 手読みのランダム打ち

# TrueSkill の設定(標準値。ボットは強さが変わらないので tau = 0)
TS_MU = 25.0
TS_SIGMA = TS_MU / 3
TS_BETA = TS_SIGMA / 2
TS_TAU = 0.0
TS_ORDER_SEED = 0    # 対局を流し込む順番を決める乱数の種(結果を再現させるため固定)

MODELS_CSV = RATING_DIR / "models.csv"
MATCHES_CSV = RATING_DIR / "matches.csv"
HISTORY_CSV = RATING_DIR / "ratings_history.csv"
LATEST_MD = RATING_DIR / "ratings_latest.md"
LOCKS_DIR = RATING_DIR / "locks"


def die(msg):
    print(f"エラー: {msg}", file=sys.stderr)
    sys.exit(1)


def now():
    return dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


# ---------------------------------------------------------------------------
# 同時に動く rate.py どうしの排他。OS のファイルロックなので、強制終了しても残らない(locks/ のファイル自体は残ってよい)
#   組ごとのロック(pair_…): 対局を始める前から終わるまで持つ。同じ組を 2 つの計測が打たないようにする
#   record : models.csv・matches.csv・履歴・最新の表を読んで書く間だけ持つ
#   build  : 対局プログラムを作る間と、起動する瞬間だけ持つ
# ---------------------------------------------------------------------------
class FileLock:
    def __init__(self, name):
        self.path, self.f = LOCKS_DIR / f"{name}.lock", None

    def try_acquire(self):
        LOCKS_DIR.mkdir(parents=True, exist_ok=True)
        f = open(self.path, "a+b")
        try:
            if os.name == "nt":
                import msvcrt
                f.seek(0)
                msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            f.close()
            return False
        self.f = f
        return True

    def __enter__(self):
        said = False
        while not self.try_acquire():
            if not said:
                print("ほかの計測が記録かビルドをしているので、終わるのを待ちます", flush=True)
                said = True
            time.sleep(0.2)
        return self

    def __exit__(self, *exc):
        self.f.close()      # 閉じるとロックも外れる
        self.f = None


def lock_pairs(pairs, cond):
    """全部の組のロックを取って返す(持っている間は、ほかの rate.py が同じ組を打てない)。取れない組があれば止まる。"""
    held = []
    for a, b in pairs:
        x, y = sorted((a.id, b.id))
        lk = FileLock(f"pair_{'test_' if cond.limit else ''}{cond.name}__{x}__vs__{y}")
        if not lk.try_acquire():
            die(f"{a.id} 対 {b.id} は、ほかの計測が同じ条件で対局中です。その計測が終わってから、もう一度実行してください")
        held.append(lk)
    return held


def replace_file(tmp, path):
    """tmp を path に置き換える。Windows では、ほかのプログラムが path を読んでいる間は失敗するので、少し待ってやり直す。"""
    for k in range(50):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            if k == 49:
                raise
            time.sleep(0.1)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git_commit():
    try:
        r = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True)
        c = r.stdout.strip()
        d = subprocess.run(["git", "status", "--porcelain", "--", "code"], cwd=ROOT, capture_output=True, text=True)
        return c + ("+dirty" if d.stdout.strip() else "")
    except OSError:
        return "unknown"


# ---------------------------------------------------------------------------
# 対局の条件
# ---------------------------------------------------------------------------
class Cond:
    def __init__(self, level, solve_turn, open_moves, limit, solver=SOLVER):
        if level < 2 or level > 16 or level % 2:   # 標準も教師データ作成も偶数手読み。奇数だと評価関数を呼ぶ局面の手番が逆になる
            die("--level は 2〜16 の偶数")
        if not 31 <= solve_turn <= 60:
            die("--solve-turn は 31〜60")
        if open_moves not in OPEN_MOVES_CHOICES:
            die("--open-moves は " + " / ".join(map(str, OPEN_MOVES_CHOICES)))
        n = n_openings(open_moves)
        self.level, self.solve_turn, self.open_moves, self.limit, self.n_all = level, solve_turn, open_moves, limit, n
        self.n_use = min(limit, n) if limit else n
        self.games = 2 * self.n_use                           # 1 組の局数
        self.name = f"L{level}_S{solve_turn}_open{open_moves}-{self.n_use}"
        self.standard = (level, solve_turn, open_moves, self.n_use) == (LEVEL, SOLVE_TURN, OPEN_MOVES, n)
        self.random_id = f"random{level}"                     # ランダム打ちも同じ手数だけ読むので、名前に入れる
        self.solver = solver                                  # 全読みの手の勝敗の決め方(SOLVERS)。どちらでも勝敗は同じなので、条件の名前には入れない

    def args(self, solver):
        """rating_match に渡す引数。solver = この組の、勝敗の決め方"""
        a = ["--level", str(self.level), "--solve-turn", str(self.solve_turn)]
        if self.open_moves != OPEN_MOVES:
            a += ["--open-moves", str(self.open_moves)]
        if self.limit:
            a += ["--limit", str(self.limit)]
        if solver != "full":
            a += ["--solver", solver]
        return a

    def openings_text(self):
        if self.n_use < self.n_all:
            return f"最初の {self.open_moves} 手の初期局面 {self.n_all} 通りのうち先頭 {self.n_use} 通り × 先後"
        return f"最初の {self.open_moves} 手の全初期局面 {self.n_all} 通り × 先後"


# ---------------------------------------------------------------------------
# モデル
# ---------------------------------------------------------------------------
class Model:
    def __init__(self, mid, path):
        self.id = mid        # 例: plane-ver0_1 / core-ver1_0_core / random8
        self.path = path     # リポジトリ直下からの相対パス(/ 区切り)


def model_from_arg(arg, cond):
    if arg == cond.random_id:
        return random_model(cond)
    p = Path(arg)
    if not p.is_absolute():
        p = (Path.cwd() / p)
    p = p.resolve()
    if not p.exists():
        die(f"重みファイルがありません: {arg}")
    try:
        rel = p.relative_to(ROOT / "weights")
    except ValueError:
        die(f"重みファイルは weights/ の下に置いてください: {arg}")
    mid = "-".join(rel.with_suffix("").parts)
    return Model(mid, "weights/" + rel.as_posix())


def random_model(cond):
    p = ROOT / RANDOM_PATH
    data = p.read_bytes()
    if data[:8] != b"YONPLANE" or any(data[64:]):
        die(f"{RANDOM_PATH} が「重みが全部 0 の plane」ではありません")
    return Model(cond.random_id, RANDOM_PATH)


def check_registry(models):
    """models.csv に id とファイルのハッシュを登録する。同じ id でハッシュが変わっていたら止める。"""
    rows = []
    if MODELS_CSV.exists():
        with open(MODELS_CSV, newline="", encoding="utf-8") as f:
            rows = list(csv.DictReader(f))
    known = {r["id"]: r for r in rows}
    added = False
    for m in models:
        h = sha256(ROOT / m.path)
        if m.id in known:
            if known[m.id]["sha256"] != h:
                die(f"{m.path} の中身が、登録時({known[m.id]['registered']})と変わっています。"
                    "重みファイルは上書きせず、新しい名前で追加してください。")
            if known[m.id]["path"] != m.path:
                die(f"id {m.id} が別のパス {known[m.id]['path']} で登録済みです")
        else:
            rows.append({"id": m.id, "path": m.path, "sha256": h, "registered": now()})
            known[m.id] = rows[-1]
            added = True
    if added:
        tmp = MODELS_CSV.with_name("models.csv.tmp")      # 画面などが、書きかけのファイルを読まないようにする
        with open(tmp, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=["id", "path", "sha256", "registered"])
            w.writeheader()
            w.writerows(rows)
        replace_file(tmp, MODELS_CSV)
    return known


# ---------------------------------------------------------------------------
# ビルドと対局
# ---------------------------------------------------------------------------
def install_exe():
    """作った exe に置き換える。Windows では、対局中の exe は上書きできないが名前は変えられるので、よけてから置く。
    よけた exe で打っている計測はそのまま続く。使い終わったものは、次にビルドするときに消す。"""
    for old in EXE.parent.glob("rating_match.old-*"):
        try:
            old.unlink()
        except OSError:
            pass            # まだ対局中
    try:
        os.replace(EXE_NEW, EXE)
    except PermissionError:
        n = 1
        while (moved := EXE.with_name(f"rating_match.old-{n}{EXE.suffix}")).exists():
            n += 1
        os.rename(EXE, moved)
        os.replace(EXE_NEW, EXE)


def ensure_built():
    sources = [SRC] + list((ROOT / "code").glob("*.hpp")) + list((ROOT / "code" / "solver").glob("*.hpp"))
    newest = max(s.stat().st_mtime for s in sources)
    if EXE.exists() and EXE.stat().st_mtime >= newest:
        return
    print("rating_match をビルドします:", " ".join(BUILD_CMD), flush=True)
    EXE.parent.mkdir(parents=True, exist_ok=True)
    r = subprocess.run(BUILD_CMD, cwd=ROOT)
    if r.returncode != 0:
        die("ビルドに失敗しました")
    install_exe()


def openings_path(moves):
    return ROOT / "unique_opening" / f"unique_openings_{moves}.txt"


def n_openings(moves):
    p = openings_path(moves)
    if not p.exists():
        die(f"定跡のファイルがありません: {p}")
    with open(p, encoding="utf-8") as f:
        return sum(1 for line in f if line.lstrip().startswith("{{"))


def matchup_file(games_dir, a, b):
    """既存の記録があれば向きを問わずそれを使う。無ければ a__vs__b。"""
    f1 = games_dir / f"{a.id}__vs__{b.id}.csv"
    f2 = games_dir / f"{b.id}__vs__{a.id}.csv"
    if f2.exists() and not f1.exists():
        return f2, b, a
    return f1, a, b


def read_games(path):
    """rating_match の CSV を読む。(ヘッダ行のリスト, 対局の dict のリスト)"""
    header, rows = [], []
    with open(path, encoding="utf-8", newline="") as f:
        lines = f.read().split("\n")[:-1]   # 改行で終わっていない書きかけの行は数えない(再開時に rating_match が切り捨てる)
    body = []
    for line in lines:
        if line.startswith("#"):
            header.append(line)
        elif line.strip():
            body.append(line)
    if not body:
        return header, rows
    for r in csv.DictReader(body):
        rows.append(r)
    return header, rows


def record_solver(path):
    """記録の見出しから、全読みの手の勝敗をどの方法で決めているか(SOLVERS)を調べる。まだ無ければ None。"""
    for h in read_games(path)[0] if path.exists() else []:
        if "n_openings=" in h:
            return "v3" if "solve_endgame=solver[v3 " in h else "full"
    return None


def run_matchups(games_dir, pairs, threads, cond):
    """全部の組を打つ。[(記録ファイル, A, B)] を返す。

    残っている組は 1 回の rating_match にまとめて渡す。空いたスレッドは、前の組の長い局が終わるのを待たずに
    次の組の局を打つ。各局の乱数は (初期局面, 先後) だけで決まるので、打つ順番は結果に影響しない。
    打ちかけの記録は、勝敗を決める方法を始めたときのまま続ける(1 つの記録に 2 つの方法を混ぜない)。方法の違う組があれば、方法ごとに分けて打つ。
    """
    per = cond.games
    done, todo = [], {}
    for k, (a, b) in enumerate(pairs, 1):
        path, A, B = matchup_file(games_dir, a, b)
        done.append((path, A, B))
        n = len(read_games(path)[1]) if path.exists() else 0
        state = (f"記録済み({per} 局)。打ち直しません" if n == per else
                 f"{n}/{per} 局が記録済み。続きから打ちます" if path.exists() else f"{per} 局を打ちます")
        print(f"[組 {k}/{len(pairs)}] == {A.id} 対 {B.id}: {state}", flush=True)
        if n != per:
            solver = record_solver(path) or cond.solver
            if solver != cond.solver:
                print(f"    (この組は、始めたときの方法「{solver}」で続けます)", flush=True)
            todo.setdefault(solver, []).append((path, A, B))
    for solver, group in sorted(todo.items(), key=lambda t: t[0] == cond.solver):   # 打ちかけの方法が違う組を先に
        paths = [path for path, _, _ in group]
        cmd = [str(EXE)]
        for path, A, B in group:
            cmd += ["--pair", A.path, B.path, str(path.relative_to(ROOT)).replace("\\", "/")]
        cmd += ["--threads", str(threads)] + cond.args(solver)
        base = sum(len(read_games(path)[1]) for path, _, _ in done if path not in paths and path.exists())   # ほかの組の、記録済みの局数
        cmd += ["--progress-base", str(base), "--progress-total", str(len(done) * per)]
        with FileLock("build"):      # 起動する瞬間に、ほかの計測が exe を置き換えないようにする
            p = subprocess.Popen(cmd, cwd=ROOT)
        try:
            code = p.wait()
        except BaseException:        # Ctrl+C など。対局プログラムだけが残って、ロックの外れた記録に書き続けないようにする
            p.kill()
            p.wait()
            raise
        if code == 3:
            die(f"判定不能(E)の局がありました: {games_dir} の CSV で result が E の行を確認してください")
        if code != 0:
            die(f"rating_match が終了コード {code} で止まりました。同じコマンドを再実行すると続きから再開します")
        for path in paths:
            n = len(read_games(path)[1])
            if n != per:
                die(f"{path} の局数が {n}/{per} です")
    return done


# ---------------------------------------------------------------------------
# 集計
# ---------------------------------------------------------------------------
def summarize(rows):
    """A から見た勝敗。s[side] = [A勝, B勝, 分](side 0 = A 先手)"""
    s = {0: [0, 0, 0], 1: [0, 0, 0]}
    sec = 0.0
    for r in rows:
        side = int(r["side"])
        k = {"A": 0, "B": 1, "D": 2}.get(r["result"])
        if k is None:
            die(f"判定不能の局があります: {r}")
        s[side][k] += 1
        sec += float(r["sec"])
    return s, sec


def append_ledger(cond, path, A, B, registry, rows):
    """終わった組を matches.csv に 1 行追記する(同じファイルが記録済みなら何もしない)。"""
    rel = path.relative_to(RATING_DIR).as_posix()
    fields = ["completed", "condition", "A", "B", "games", "A_win", "B_win", "draw", "A_score_pct",
              "A_first(A-B-D)", "B_first(A-B-D)", "total_sec", "A_sha256", "B_sha256", "git", "file"]
    existing = []
    if MATCHES_CSV.exists():
        with open(MATCHES_CSV, newline="", encoding="utf-8") as f:
            existing = list(csv.DictReader(f))
    if any(e["file"] == rel for e in existing):
        return
    s, sec = summarize(rows)
    W, L, D = (s[0][i] + s[1][i] for i in range(3))
    N = W + L + D
    row = {
        "completed": now(), "condition": cond, "A": A.id, "B": B.id, "games": N,
        "A_win": W, "B_win": L, "draw": D, "A_score_pct": f"{100 * (W + 0.5 * D) / N:.2f}",
        "A_first(A-B-D)": "-".join(map(str, s[0])), "B_first(A-B-D)": "-".join(map(str, s[1])),
        "total_sec": f"{sec:.0f}", "A_sha256": registry[A.id]["sha256"][:16], "B_sha256": registry[B.id]["sha256"][:16],
        "git": git_commit(), "file": rel,
    }
    new = not MATCHES_CSV.exists()
    with open(MATCHES_CSV, "a", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        if new:
            w.writeheader()
        w.writerow(row)


# ---------------------------------------------------------------------------
# TrueSkill(2 人対戦。Herbrich et al. 2007 の更新式。tau = 0)
# ---------------------------------------------------------------------------
def _pdf(x):
    return math.exp(-x * x / 2) / math.sqrt(2 * math.pi)


def _cdf(x):
    return 0.5 * math.erfc(-x / math.sqrt(2))


def _ppf(p):
    # 標準正規分布の分位点(二分法。精度は十分)
    lo, hi = -10.0, 10.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if _cdf(mid) < p:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def _v_win(t, e):
    d = _cdf(t - e)
    return _pdf(t - e) / d if d > 1e-300 else -(t - e)


def _w_win(t, e):
    v = _v_win(t, e)
    return v * (v + t - e)


def _v_draw(t, e):
    a, b = -e - t, e - t
    d = _cdf(b) - _cdf(a)
    if d < 1e-300:
        return -t - e if t < 0 else -t + e
    return (_pdf(a) - _pdf(b)) / d


def _w_draw(t, e):
    a, b = -e - t, e - t
    d = _cdf(b) - _cdf(a)
    if d < 1e-300:
        return 1.0
    v = _v_draw(t, e)
    return v * v + (b * _pdf(b) - a * _pdf(a)) / d


def trueskill(games, draw_prob):
    """games: [(x, y, result)]。result = 1 x 勝ち / 0 y 勝ち / 0.5 引き分け。{id: (mu, sigma)}"""
    r = {}
    eps = _ppf((draw_prob + 1) / 2) * math.sqrt(2) * TS_BETA if draw_prob > 0 else 0.0
    for x, y, res in games:
        mx, sx = r.get(x, (TS_MU, TS_SIGMA))
        my, sy = r.get(y, (TS_MU, TS_SIGMA))
        sx2, sy2 = sx * sx + TS_TAU ** 2, sy * sy + TS_TAU ** 2
        c = math.sqrt(2 * TS_BETA ** 2 + sx2 + sy2)
        if res == 0.5:
            t = (mx - my) / c
            v, w = _v_draw(t, eps / c), _w_draw(t, eps / c)
            mx, my = mx + sx2 / c * v, my - sy2 / c * v
        else:
            if res == 0:   # y 勝ち: 入れ替えて「勝った側 = x」にする
                mx, my, sx2, sy2 = my, mx, sy2, sx2
            t = (mx - my) / c
            v, w = _v_win(t, eps / c), _w_win(t, eps / c)
            mx, my = mx + sx2 / c * v, my - sy2 / c * v
            if res == 0:
                mx, my, sx2, sy2 = my, mx, sy2, sx2
        nsx = math.sqrt(sx2 * max(1 - sx2 / (c * c) * w, 1e-12))
        nsy = math.sqrt(sy2 * max(1 - sy2 / (c * c) * w, 1e-12))
        r[x], r[y] = (mx, nsx), (my, nsy)
    return r


# ---------------------------------------------------------------------------
# Elo(参考。Bradley-Terry の最尤推定。順番に依存しない)
# 引き分けは 0.5 勝。全勝・全敗で発散しないよう、対戦した組ごとに 1 局分の仮想の引き分けを足す。
# ランダム打ち(標準の条件なら random8)を 0 に固定する。
# ---------------------------------------------------------------------------
def elo(games, random_id):
    ids = sorted({g[0] for g in games} | {g[1] for g in games})
    wins = {i: 0.0 for i in ids}
    n = {}
    for x, y, res in games:
        wins[x] += res
        wins[y] += 1 - res
        n[(x, y)] = n.get((x, y), 0) + 1
        n[(y, x)] = n.get((y, x), 0) + 1
    for (x, y) in list(n):
        if x < y:
            n[(x, y)] += 1
            n[(y, x)] += 1
            wins[x] += 0.5
            wins[y] += 0.5
    g = {i: 1.0 for i in ids}
    for _ in range(100000):
        newg = {}
        for i in ids:
            den = sum(n[(i, j)] / (g[i] + g[j]) for j in ids if (i, j) in n)
            newg[i] = wins[i] / den if den else g[i]
        mean = math.exp(sum(math.log(v) for v in newg.values()) / len(ids))
        newg = {i: v / mean for i, v in newg.items()}
        diff = max(abs(math.log(newg[i] / g[i])) for i in ids)
        g = newg
        if diff < 1e-12:
            break
    base = g.get(random_id, 1.0)
    return {i: 400 * math.log10(g[i] / base) for i in ids}


def connected(games, start):
    """start と、対局の組をたどってつながるモデルの集合(start の対局が無ければ空)。"""
    adj = {}
    for x, y in {(g[0], g[1]) for g in games}:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    seen, todo = set(), [start] if start in adj else []
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo += adj[i] - seen
    return seen


def compute_ratings(games_dir, co, trigger):
    cond = co.name
    all_games = []
    matchups = []
    for path in sorted(games_dir.glob("*__vs__*.csv")):
        a_id, b_id = path.stem.split("__vs__")
        header, rows = read_games(path)
        total_expected = None
        for h in header:
            if "n_openings=" in h:
                use = h.split("n_openings=")[1].split("/")[0]
                total_expected = 2 * int(use)
        if total_expected is None or len(rows) != total_expected:
            print(f"  (未完了のため集計から除外: {path.name} {len(rows)}/{total_expected})")
            continue
        s, _ = summarize(rows)
        matchups.append((a_id, b_id, s))
        for r in rows:
            res = {"A": 1.0, "B": 0.0, "D": 0.5}[r["result"]]
            all_games.append((a_id, b_id, res, path.name, int(r["opening"]), int(r["side"])))
    if not all_games:
        die("集計できる対局がありません")

    # 順番: ファイル名・局面・先後で並べてから、固定の種でシャッフル(組を混ぜて順番の偏りを減らす)
    all_games.sort(key=lambda g: (g[3], g[4], g[5]))
    random.Random(TS_ORDER_SEED).shuffle(all_games)
    games = [(g[0], g[1], g[2]) for g in all_games]
    n_draw = sum(1 for g in games if g[2] == 0.5)
    draw_prob = n_draw / len(games)
    ts = trueskill(games, draw_prob)
    # Elo はランダム打ちを 0 とするので、対局をたどってもランダム打ちにつながらないモデルには付けない(None)
    linked = connected(games, co.random_id)
    el = dict.fromkeys(ts)
    if linked:
        el.update(elo([g for g in games if g[0] in linked], co.random_id))
    count = {}
    for x, y, _ in games:
        count[x] = count.get(x, 0) + 1
        count[y] = count.get(y, 0) + 1

    order = sorted(ts, key=lambda i: ts[i][0] - 3 * ts[i][1], reverse=True)
    # 対局をたどってもつながらないモデルどうしの強さは比べられない。いちばん大きいまとまりから外れたモデルを知らせる
    groups, rest = [], set(ts)
    while rest:
        groups.append(connected(games, min(rest)))
        rest -= groups[-1]
    main_group = max(groups, key=len)
    apart = [i for i in order if i not in main_group]
    stamp = now()

    # 履歴に追記(この条件の直前の記録と結果が同じなら追記しない = 再実行で同じ行が増えない)
    out_rows = []
    for i in order:
        mu, sg = ts[i]
        out_rows.append([cond, i, f"{mu:.3f}", f"{sg:.3f}", f"{mu - 3 * sg:.3f}",
                         "" if el[i] is None else f"{el[i]:.1f}", str(count[i]), str(len(games)), f"{draw_prob:.4f}"])
    last = {}
    if HISTORY_CSV.exists():
        with open(HISTORY_CSV, newline="", encoding="utf-8") as f:
            for r in csv.reader(f):
                if r and r[0] != "computed" and r[1] == cond:
                    last.setdefault(r[0], []).append([r[1]] + r[3:])
    prev_block = last[max(last)] if last else None
    while last and stamp <= max(last):      # 計算日時は 1 回分の行の目印なので、ほかの計測が同じ秒に書いた記録と分ける
        time.sleep(0.2)
        stamp = now()
    if prev_block != out_rows:
        new = not HISTORY_CSV.exists()
        with open(HISTORY_CSV, "a", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            if new:
                w.writerow(["computed", "condition", "trigger", "model", "mu", "sigma", "conservative(mu-3sigma)",
                            "elo(random8=0)", "games", "total_games", "draw_prob"])
            for r in out_rows:
                w.writerow([stamp, r[0], trigger] + r[1:])
    else:
        print("  (レーティングは前回の記録と同じなので、履歴には追記しません)")

    # 最新の表
    L = []
    L.append("# レーティング(最新)\n")
    L.append(f"- 計算日時: {stamp}")
    L.append(f"- 条件: `{cond}`({co.solve_turn - 1} 手目まで {co.level} 手読み、{co.solve_turn} 手目の全読みで勝敗を確定、"
             f"{co.openings_text()})")
    if any(i.startswith("fast-") for i in order):
        L.append(f"- 高速版(fast-…)だけは、{co.solve_turn - 1} 手目まで読む手数が {co.level} 手と違うことがある(加える手数は weights/fast/*.fast の depth_plus。推奨の設定なら +2)")
    L.append(f"- きっかけ: {trigger}")
    L.append(f"- 対局数: {len(games)}(引き分け率 {100 * draw_prob:.2f} %)")
    L.append(f"- TrueSkill: mu0={TS_MU}, sigma0={TS_SIGMA:.3f}, beta={TS_BETA:.3f}, tau={TS_TAU}、"
             f"対局順はシード {TS_ORDER_SEED} で固定")
    L.append(f"- Elo は参考値(Bradley-Terry の最尤推定、{co.random_id} = 0。対局をたどって {co.random_id} につながらないモデルは —)")
    if apart:
        L.append(f"- **注意: 次のモデルは、ほかのモデルと対局でつながっていないので、表の値どうしを比べられない: {'、'.join(apart)}**")
    L.append("")
    L.append("| 順位 | モデル | μ | σ | μ-3σ | Elo | 対局数 |")
    L.append("|---:|---|---:|---:|---:|---:|---:|")
    for k, i in enumerate(order, 1):
        mu, sg = ts[i]
        L.append(f"| {k} | {i} | {mu:.2f} | {sg:.3f} | {mu - 3 * sg:.2f} | {'—' if el[i] is None else f'{el[i]:.0f}'} | {count[i]} |")
    L.append("\n## 組み合わせ別の結果(A から見た勝-負-分)\n")
    L.append("| A | B | 合計 | A 勝率(分 0.5) | A 先手 | B 先手 |")
    L.append("|---|---|---|---:|---|---|")
    for a_id, b_id, s in matchups:
        W, Lo, D = (s[0][j] + s[1][j] for j in range(3))
        N = W + Lo + D
        L.append(f"| {a_id} | {b_id} | {W}-{Lo}-{D} | {100 * (W + 0.5 * D) / N:.2f} % | "
                 f"{'-'.join(map(str, s[0]))} | {'-'.join(map(str, s[1]))} |")
    text = "\n".join(L) + "\n"
    return text, order, ts, el


def main():
    try:   # cp932 のコンソールで表示できない文字があっても止まらないようにする
        sys.stdout.reconfigure(errors="replace")
    except AttributeError:
        pass
    ap = argparse.ArgumentParser(description="新モデルのレーティングを測る(対局・記録・レーティング更新を自動で行う)")
    ap.add_argument("--new", help="新しいモデルの重みファイル(例: weights/plane/ver0_1.bin)。--prev と一緒に使う")
    ap.add_argument("--prev", nargs="+", metavar="PREV",
                    help="比べる相手の重みファイル。空白で区切っていくつでも書ける(例: weights/plane/ver0_2.bin weights/plane/ver0_1.bin)。"
                         "ランダム打ちと比べるときは random8(数字は --level と同じ)と書く")
    ap.add_argument("--pair", action="append", nargs=2, metavar=("A", "B"),
                    help="対局させる組。--new / --prev の代わりに使い、いくつでも書ける(例: --pair weights/plane/ver0_2.bin weights/plane/ver0_1.bin)")
    ap.add_argument("--threads", required=True, type=int, help="並列数")
    ap.add_argument("--level", type=int, default=LEVEL, help=f"全読みを始める手より前に読む手数(既定 {LEVEL}。2〜16 の偶数)")
    ap.add_argument("--solve-turn", type=int, default=SOLVE_TURN,
                    help=f"全読みして勝敗を確定する手(既定 {SOLVE_TURN}。31〜60。遅くするほど早く終わる)")
    ap.add_argument("--open-moves", type=int, default=OPEN_MOVES,
                    help=f"定跡の手数(既定 {OPEN_MOVES})。最初のこの手数までの全初期局面を使う。"
                         + " / ".join(map(str, OPEN_MOVES_CHOICES)) + " から選ぶ")
    ap.add_argument("--limit", type=int, default=0,
                    help="試運転用: 先頭 K 個の初期局面だけ使う。結果は Rating/test/ に保存し、本番の記録とは混ぜない")
    ap.add_argument("--solver", choices=SOLVERS, default=SOLVER,
                    help=f"全読みの手の勝敗の決め方(既定 {SOLVER})。v3 = 読み切りの探索器(code/solver/)、full = 対局と同じ探索での全読み。"
                         "勝敗は同じで、v3 のほうが速い。打ちかけの記録は、始めたときの方法で続ける")
    args = ap.parse_args()
    if args.pair and (args.new or args.prev):
        die("--pair は --new / --prev と一緒には使えません")
    if not args.pair and not (args.new and args.prev):
        die("--new と --prev、または --pair を指定してください")
    if args.threads <= 0:
        die("--threads は 1 以上")
    if args.limit < 0:
        die("--limit は 0 以上")

    co = Cond(args.level, args.solve_turn, args.open_moves, args.limit, args.solver)
    cond = co.name
    if args.pair:
        pairs = [(model_from_arg(a, co), model_from_arg(b, co)) for a, b in args.pair]
        trigger = "pairs=" + ",".join(f"{a.id}:{b.id}" for a, b in pairs)
    else:
        new = model_from_arg(args.new, co)
        pairs = [(new, model_from_arg(p, co)) for p in args.prev]
        trigger = f"new={new.id} prev={','.join(p.id for _, p in pairs)}"
    if any(a.id == b.id for a, b in pairs):
        die("同じモデルどうしの組は打てません")
    if len({frozenset((a.id, b.id)) for a, b in pairs}) != len(pairs):   # 向きが逆でも同じ組(記録のファイルも同じ)
        die("同じ組が 2 回指定されています: " + "、".join(f"{a.id} 対 {b.id}" for a, b in pairs))
    pair_locks = lock_pairs(pairs, co)      # 終わるまで持ち続ける  # noqa: F841
    with FileLock("record"):
        registry = check_registry(list({m.id: m for p in pairs for m in p}.values()))
    with FileLock("build"):
        ensure_built()

    base = (RATING_DIR / "test") if args.limit else RATING_DIR
    games_dir = base / "games" / cond
    games_dir.mkdir(parents=True, exist_ok=True)

    print(f"条件: {cond} / 並列数: {args.threads}", flush=True)
    done = run_matchups(games_dir, pairs, args.threads, co)

    global MATCHES_CSV, HISTORY_CSV, LATEST_MD
    if args.limit:   # 試運転の記録は test/ の下へ
        MATCHES_CSV, HISTORY_CSV, LATEST_MD = (base / "matches.csv", base / "ratings_history.csv",
                                               base / "ratings_latest.md")
    if not co.standard and not args.limit:   # ratings_latest.md は標準の条件の表なので、ほかの条件は別のファイルに書く
        LATEST_MD = RATING_DIR / f"ratings_latest_{cond}.md"
    with FileLock("record"):      # 集計は読むところから 1 件ずつ。あとから集計した計測の表に、先に終わった計測の対局も必ず入る
        for path, A, B in done:
            _, rows = read_games(path)
            append_ledger(cond, path, A, B, registry, rows)

        text, order, ts, el = compute_ratings(games_dir, co, trigger)
        LATEST_MD.write_text(text, encoding="utf-8")
    print()
    print(text)
    print(f"保存先: {LATEST_MD}")


if __name__ == "__main__":
    main()
