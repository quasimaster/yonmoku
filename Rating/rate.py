#!/usr/bin/env python3
"""
レーティング計測の自動化。使い方・記録形式は Rating/README.md。

    python Rating/rate.py --new weights/plane/ver0_1.bin --prev weights/core/ver1_0_core.txt --threads 8

1. 対局プログラム Rating/bin/rating_match.exe が無いか、ソースより古ければビルドする。
2. 次の 3 組を、unique_openings_4.txt の全初期局面 × 先後で打つ(記録済みの局は飛ばす = 途中から再開)。
     新モデル 対 前モデル / 新モデル 対 random8 / 前モデル 対 random8
   残っている組の局は 1 つの列にまとめ、空いたスレッドから順に打つ(組の終わりを待たずに次の組へ進む)。
3. 全部の組が終わったら台帳 matches.csv に記録する。
4. 同じ条件の全対局から TrueSkill(と参考の Elo)を計算し直し、
   ratings_latest.md を書き換え、ratings_history.csv に追記する。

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
from pathlib import Path

RATING_DIR = Path(__file__).resolve().parent
ROOT = RATING_DIR.parent
EXE = RATING_DIR / "bin" / ("rating_match.exe" if os.name == "nt" else "rating_match")
SRC = ROOT / "code" / "rating_match.cpp"
BUILD_CMD = ["g++", "-std=c++17", "-O2", "-march=native", "-DBENCH", "-static", str(SRC), "-o", str(EXE)]

# 対局条件(rating_match の既定値と一致させる。変えると別の条件として別フォルダに記録される)
LEVEL = 8            # 34 手目までの読み手数
SOLVE_TURN = 35      # この手数で全読みして勝敗を確定(rating_match.cpp の SOLVE_TURN)
OPENINGS = ROOT / "unique_opening" / "unique_openings_4.txt"

RANDOM_ID = "random8"
RANDOM_PATH = "weights/plane/ver0_0_zero.bin"   # 重みが全部 0 の plane = 8 手読みランダム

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


def die(msg):
    print(f"エラー: {msg}", file=sys.stderr)
    sys.exit(1)


def now():
    return dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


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
# モデル
# ---------------------------------------------------------------------------
class Model:
    def __init__(self, mid, path):
        self.id = mid        # 例: plane-ver0_1 / core-ver1_0_core / random8
        self.path = path     # リポジトリ直下からの相対パス(/ 区切り)


def model_from_arg(arg):
    if arg == RANDOM_ID:
        return random_model()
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


def random_model():
    p = ROOT / RANDOM_PATH
    data = p.read_bytes()
    if data[:8] != b"YONPLANE" or any(data[64:]):
        die(f"{RANDOM_PATH} が「重みが全部 0 の plane」ではありません")
    return Model(RANDOM_ID, RANDOM_PATH)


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
        with open(MODELS_CSV, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=["id", "path", "sha256", "registered"])
            w.writeheader()
            w.writerows(rows)
    return known


# ---------------------------------------------------------------------------
# ビルドと対局
# ---------------------------------------------------------------------------
def ensure_built():
    sources = [SRC] + list((ROOT / "code").glob("*.hpp"))
    newest = max(s.stat().st_mtime for s in sources)
    if EXE.exists() and EXE.stat().st_mtime >= newest:
        return
    print("rating_match をビルドします:", " ".join(BUILD_CMD), flush=True)
    EXE.parent.mkdir(parents=True, exist_ok=True)
    r = subprocess.run(BUILD_CMD, cwd=ROOT)
    if r.returncode != 0:
        die("ビルドに失敗しました")


def n_openings():
    with open(OPENINGS, encoding="utf-8") as f:
        return sum(1 for line in f if line.lstrip().startswith("{{"))


def cond_name(limit):
    n = n_openings()
    use = min(limit, n) if limit else n
    return f"L{LEVEL}_S{SOLVE_TURN}_open4-{use}"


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


def run_matchups(games_dir, pairs, threads, limit):
    """全部の組を打つ。[(記録ファイル, A, B)] を返す。

    残っている組は 1 回の rating_match にまとめて渡す。空いたスレッドは、前の組の長い局が終わるのを待たずに
    次の組の局を打つ。各局の乱数は (初期局面, 先後) だけで決まるので、打つ順番は結果に影響しない。
    """
    per = 2 * (min(limit, n_openings()) if limit else n_openings())
    done, todo = [], []
    for k, (a, b) in enumerate(pairs, 1):
        path, A, B = matchup_file(games_dir, a, b)
        if any(path == p for p, _, _ in done):   # --new か --prev が random8 のとき、同じ組が 2 回出る
            continue
        done.append((path, A, B))
        n = len(read_games(path)[1]) if path.exists() else 0
        state = (f"記録済み({per} 局)。打ち直しません" if n == per else
                 f"{n}/{per} 局が記録済み。続きから打ちます" if path.exists() else f"{per} 局を打ちます")
        print(f"[組 {k}/{len(pairs)}] == {A.id} 対 {B.id}: {state}", flush=True)
        if n != per:
            todo.append((path, A, B))
    if not todo:
        return done
    cmd = [str(EXE)]
    for path, A, B in todo:
        cmd += ["--pair", A.path, B.path, str(path.relative_to(ROOT)).replace("\\", "/")]
    cmd += ["--threads", str(threads), "--level", str(LEVEL)]
    if limit:
        cmd += ["--limit", str(limit)]
    cmd += ["--progress-base", str((len(done) - len(todo)) * per), "--progress-total", str(len(done) * per)]
    r = subprocess.run(cmd, cwd=ROOT)
    if r.returncode == 3:
        die(f"判定不能(E)の局がありました: {games_dir} の CSV で result が E の行を確認してください")
    if r.returncode != 0:
        die(f"rating_match が終了コード {r.returncode} で止まりました。同じコマンドを再実行すると続きから再開します")
    for path, _, _ in todo:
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
# random8 を 0 に固定する。
# ---------------------------------------------------------------------------
def elo(games):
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
    base = g.get(RANDOM_ID, 1.0)
    return {i: 400 * math.log10(g[i] / base) for i in ids}


def compute_ratings(games_dir, cond, trigger):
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
    el = elo(games)
    count = {}
    for x, y, _ in games:
        count[x] = count.get(x, 0) + 1
        count[y] = count.get(y, 0) + 1

    order = sorted(ts, key=lambda i: ts[i][0] - 3 * ts[i][1], reverse=True)
    stamp = now()

    # 履歴に追記(この条件の直前の記録と結果が同じなら追記しない = 再実行で同じ行が増えない)
    out_rows = []
    for i in order:
        mu, sg = ts[i]
        out_rows.append([cond, i, f"{mu:.3f}", f"{sg:.3f}", f"{mu - 3 * sg:.3f}",
                         f"{el[i]:.1f}", str(count[i]), str(len(games)), f"{draw_prob:.4f}"])
    last = {}
    if HISTORY_CSV.exists():
        with open(HISTORY_CSV, newline="", encoding="utf-8") as f:
            for r in csv.reader(f):
                if r and r[0] != "computed" and r[1] == cond:
                    last.setdefault(r[0], []).append([r[1]] + r[3:])
    prev_block = last[max(last)] if last else None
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
    L.append(f"- 条件: `{cond}`(34 手目まで {LEVEL} 手読み、{SOLVE_TURN} 手目の全読みで勝敗を確定、"
             "unique_openings_4 の全局面 × 先後)")
    L.append(f"- きっかけ: {trigger}")
    L.append(f"- 対局数: {len(games)}(引き分け率 {100 * draw_prob:.2f} %)")
    L.append(f"- TrueSkill: mu0={TS_MU}, sigma0={TS_SIGMA:.3f}, beta={TS_BETA:.3f}, tau={TS_TAU}、"
             f"対局順はシード {TS_ORDER_SEED} で固定")
    L.append("- Elo は参考値(Bradley-Terry の最尤推定、random8 = 0)\n")
    L.append("| 順位 | モデル | μ | σ | μ-3σ | Elo | 対局数 |")
    L.append("|---:|---|---:|---:|---:|---:|---:|")
    for k, i in enumerate(order, 1):
        mu, sg = ts[i]
        L.append(f"| {k} | {i} | {mu:.2f} | {sg:.3f} | {mu - 3 * sg:.2f} | {el[i]:.0f} | {count[i]} |")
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
    ap.add_argument("--new", required=True, help="新しいモデルの重みファイル(例: weights/plane/ver0_1.bin)")
    ap.add_argument("--prev", required=True, help="前のモデルの重みファイル(例: weights/core/ver1_0_core.txt)")
    ap.add_argument("--threads", required=True, type=int, help="並列数")
    ap.add_argument("--limit", type=int, default=0,
                    help="試運転用: 先頭 K 個の初期局面だけ使う。結果は Rating/test/ に保存し、本番の記録とは混ぜない")
    args = ap.parse_args()
    if args.threads <= 0:
        die("--threads は 1 以上")

    new, prev, rnd = model_from_arg(args.new), model_from_arg(args.prev), random_model()
    if new.id == prev.id:
        die("新モデルと前モデルが同じです")
    registry = check_registry([new, prev, rnd])
    ensure_built()

    cond = cond_name(args.limit)
    base = (RATING_DIR / "test") if args.limit else RATING_DIR
    games_dir = base / "games" / cond
    games_dir.mkdir(parents=True, exist_ok=True)

    print(f"条件: {cond} / 並列数: {args.threads}", flush=True)
    # 時間のかかる直接対決を先に打つ。長い局が最後に残っても、その間に random8 との対局を進められる
    done = run_matchups(games_dir, [(new, prev), (new, rnd), (prev, rnd)], args.threads, args.limit)

    global MATCHES_CSV, HISTORY_CSV, LATEST_MD
    if args.limit:   # 試運転の記録は test/ の下へ
        MATCHES_CSV, HISTORY_CSV, LATEST_MD = (base / "matches.csv", base / "ratings_history.csv",
                                               base / "ratings_latest.md")
    for path, A, B in done:
        _, rows = read_games(path)
        append_ledger(cond, path, A, B, registry, rows)

    text, order, ts, el = compute_ratings(games_dir, cond, f"new={new.id} prev={prev.id}")
    LATEST_MD.write_text(text, encoding="utf-8")
    print()
    print(text)
    print(f"保存先: {LATEST_MD}")


if __name__ == "__main__":
    main()
