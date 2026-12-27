"""速さの計測(devui/cpp/speed_bench.cpp)の条件・集計・記録。

測るのは「教師データ作成 1 局分の計算時間」。記録済みの同じ対局の全手番を、比べるモデルに読み直させる。
1 回の計測には必ず基準のモデル(REFERENCE)を入れ、結果は基準との比(何倍速いか)で比べる。時間そのものは
CPU の混み具合や PC で変わるが、同じ計測の中の比はほとんど変わらないため。
"""
import csv
import hashlib
import random
import statistics

from . import meta, paths, scan, sysinfo

REFERENCE = "core-ver1_0_core"                    # 基準のモデル(config.json の speed_reference で変えられる)
STANDARD_STAGES = "1:7,19:9,27:11,35:27"          # 高速版以外の読みの深さ(教師データ作成で使っているもの)
PHASES = ("open", "mid", "late", "end")           # 〜18 手目、19〜26、27〜34、35〜
BOOT = 2000
GAMES, MIN_MOVES = 96, 30                         # 読み直す対局の数と、選ぶ対局の最低の手数


class SpeedError(Exception):
    pass


def reference():
    cfg = meta.read_json(paths.CONFIG, {}) or {}
    return cfg.get("speed_reference") or REFERENCE


def stages_for(model):
    return model["fast"]["stages"] if model.get("fast") else STANDARD_STAGES


def ensure_games():
    """計測で読み直す対局(devui/bench/speed_games.txt)が無ければ、自分の教師データから無作為に選んで作る。

    速さの倍率は、このファイルが同じ計測どうしでだけ比べられる。作り直したいときは、ファイルを消してからもう一度測る。
    """
    if paths.SPEED_GAMES.is_file():
        return
    good = [d for d in scan.datasets() if d["status"] == "正常" and d["games"] >= GAMES]
    if not good:
        raise SpeedError(f"速さを測るには、読み直す対局が要ります。「教師データ作成」で {GAMES} 局以上のデータを作ってから、もう一度試してください")
    d = max(good, key=lambda x: str(x["created"]))         # いちばん新しいもの
    rng, picked, n = random.Random(0), [], 0
    with open(d["files"]["record"], encoding="utf-8") as f:
        for line in f:
            g = _game(line)
            if len(g) < MIN_MOVES:                          # 早く終わる対局は、計算時間をほとんど使わない
                continue
            n += 1
            if len(picked) < GAMES:
                picked.append(g)
            elif (k := rng.randrange(n)) < GAMES:
                picked[k] = g
    if len(picked) < GAMES:
        raise SpeedError(f"教師データ {d['name']} に、{MIN_MOVES} 手以上続いた対局が {GAMES} 局ありません")
    paths.SPEED_GAMES.parent.mkdir(parents=True, exist_ok=True)
    tmp = paths.SPEED_GAMES.with_suffix(".tmp")
    tmp.write_text(f"# 速さの計測で読み直す対局 {GAMES} 局(教師データ {d['name']} から選んだもの)。1 行 = 1 局、数字は石を置いた柱の番号 4(3 - y) + x\n"
                   + "".join(" ".join(map(str, g)) + "\n" for g in picked), encoding="utf-8", newline="\n")
    tmp.replace(paths.SPEED_GAMES)


def _game(line):
    """教師データの record の 1 行 → 打った柱の番号(終わったあとの埋め草は除く)"""
    out = []
    for x in line.split(","):
        x = x.strip()
        if not x.isdigit() or int(x) > 15:
            break
        out.append(int(x))
    return out


def games_info():
    """(局数, 照合値)。対局の記録が変わったら、前の結果とは比べられない。まだ作っていなければ (0, None)"""
    if not paths.SPEED_GAMES.is_file():
        return 0, None
    data = paths.SPEED_GAMES.read_bytes().replace(b"\r\n", b"\n")
    n = sum(1 for x in data.decode("utf-8").splitlines() if x.strip() and not x.startswith("#"))
    return n, hashlib.sha256(data).hexdigest()[:16]


def condition():
    """比べてよい計測の条件。対局の記録・基準のモデル・高速版以外の段階表・CPU が同じものどうしだけを比べる。"""
    return {"games_id": games_info()[1], "reference": reference(), "standard_stages": STANDARD_STAGES, "cpu": sysinfo.cpu_name()}


def aggregate(path, ref):
    """speed_bench の CSV → {モデル: 集計}。比の幅は、対局を選び直したときの 95 % の範囲(ブートストラップ)。"""
    per = {}                                      # モデル → 局 → [行]
    with open(path, encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            per.setdefault(r["model"], {}).setdefault(int(r["game"]), []).append(r)
    if ref not in per:
        raise RuntimeError(f"基準のモデル {ref} の結果がありません")
    games = sorted(per[ref])
    if any(sorted(g) != games for g in per.values()):
        raise RuntimeError("モデルによって局数が違います")
    mean = lambda rows, k: sum(float(r[k]) for r in rows) / len(rows)
    sec = {m: [mean(g[i], "sec") for i in games] for m, g in per.items()}
    n = len(games)
    rng = random.Random(0)
    picks = [[rng.randrange(n) for _ in range(n)] for _ in range(BOOT)]
    ref_sum = [sum(sec[ref][i] for i in p) for p in picks]
    out = {}
    for m, g in per.items():
        total = sum(sec[m])
        nodes = sum(int(g[i][0]["nodes"]) for i in games)
        e = {"sec_per_game": total / n, "nodes_per_game": nodes / n, "nodes_per_sec": nodes / total,
             "phase_sec": {k: sum(mean(g[i], k) for i in games) / n for k in PHASES},
             "ratio": sum(sec[ref]) / total}
        if m != ref:
            b = sorted(a / sum(sec[m][i] for i in p) for a, p in zip(ref_sum, picks))
            e["ratio_lo"], e["ratio_hi"] = b[int(BOOT * 0.025)], b[int(BOOT * 0.975)]
            # 合計の比は少数の長い局で決まる(上位 1 % の局が時間の 2〜3 割)ので、真ん中の局での比も残す
            e["ratio_median"] = statistics.median(a / c for a, c in zip(sec[ref], sec[m]))
        out[m] = e
    return out


def results(sha_by_id):
    """{"condition": 今の条件, "latest": {モデル: 最新の結果}, ...}。条件かモデルのファイルの中身(sha_by_id)が違う結果は入れない。

    時間は、基準のモデルがいちばん速く終わった回の混み具合に換算する(CPU が混んでいると、同じモデルでも 2 倍以上に延びることがあるため)。
    換算しても比は変わらない。どの回の時間を並べても、時間の比と ratio が一致する。
    """
    cond = condition()
    runs = []
    if paths.META_SPEED.exists():
        runs = [m for m in (meta.read_json(p) for p in sorted(paths.META_SPEED.glob("*.json"))) if m]
    ref = cond["reference"]
    runs = [r for r in runs if r.get("condition") == cond and r["models"][ref]["sha256"] == sha_by_id.get(ref)]
    base = min((r["models"][ref]["sec_per_game"] for r in runs), default=None)
    latest = {}
    for run in runs:
        k = base / run["models"][ref]["sec_per_game"]
        for mid, e in run["models"].items():
            if e["sha256"] == sha_by_id.get(mid):
                latest[mid] = {**e, "sec_per_game": e["sec_per_game"] * k, "nodes_per_sec": e["nodes_per_sec"] / k,
                               "phase_sec": {p: v * k for p, v in e["phase_sec"].items()},
                               "run": run["id"], "measured": run["measured"], "games": run["games"]}
    return {"condition": cond, "games": games_info()[0], "latest": latest}
