"""実行(自己対戦・学習・レーティング計測)の作成・起動・状態・停止・再開と、終了後のメタ情報の記録。

実行 1 件 = devui/runs/<実行ID>/
    job.json      設定・コマンド・試行(attempt)の記録
    runner.json   runner.py が書く(runner と子プロセスの PID と起動時刻)。試行ごとに上書き
    exit.json     runner.py が書く(終了コード・理由)。試行ごとに上書き
    stdout.log    子プロセスの出力(試行をまたいで追記)
    control.txt   (自己対戦)時間帯別スレッド数と停止の指示
    games.csv     (自己対戦)1 局ごとの記録
    threads.log   (自己対戦)目標スレッド数が変わった記録
    workers.txt   (自己対戦)スレッドごとの、打っている対局の経過時間と直前の対局の時間(2 秒ごとに上書き)
"""
import collections
import json
import math
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from datetime import datetime
from pathlib import Path

from . import build, fast, meta, paths, scan, schedule, settings as local_settings, speed, sysinfo

KIND_LABEL = {"selfplay": "自己対戦", "train": "学習", "rate": "レーティング計測", "speed": "速さの計測"}
TYPE_TARGET = {"plane": "gd_plane", "core": "gd_core", "alpha": "gd_both"}
MB = 1024 * 1024

_lock = threading.RLock()
_start_lock = threading.Lock()


def _serialized(fn):
    """開始・再開・破棄を 1 件ずつ処理する(二度押しで同じ名前の実行が 2 つ起動しないように)。"""
    def wrap(*a, **k):
        with _start_lock:
            return fn(*a, **k)
    wrap.__name__ = fn.__name__
    return wrap


class JobError(Exception):
    def __init__(self, msg, status=400):
        super().__init__(msg)
        self.status = status


# ---------------------------------------------------------------------------
# 共通
# ---------------------------------------------------------------------------
def run_dir(jid):
    if not re.match(r"^[0-9]{8}-[0-9]{6}_(selfplay|train|rate|speed)_[A-Za-z0-9_.-]+$", jid or ""):
        raise JobError("実行 ID が不正です", 404)
    d = paths.RUNS / jid
    if not d.is_dir():
        raise JobError("実行が見つかりません", 404)
    return d


def git_commit():
    try:
        r = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=paths.ROOT, capture_output=True, encoding="utf-8", errors="replace")
        c = r.stdout.strip()
        d = subprocess.run(["git", "status", "--porcelain"], cwd=paths.ROOT, capture_output=True, encoding="utf-8", errors="replace")   # 日本語のファイル名が出る
        return c + ("+dirty" if d.stdout.strip() else "")
    except OSError:
        return None


def _count_openings(p):
    with open(p, encoding="utf-8") as f:
        return sum(1 for line in f if line.lstrip().startswith("{{"))


_open_cache = {}


def openings_info():
    out = []
    for k, p in paths.OPENINGS.items():
        if p.exists():
            key = (str(p), p.stat().st_mtime_ns)
            if key not in _open_cache:
                _open_cache[key] = _count_openings(p)
            out.append({"key": k, "label": f"{k} 手", "path": paths.rel(p), "count": _open_cache[key]})
    return out


def _model_by_id(mid):
    for m in scan.models():
        if m["id"] == mid:
            return m
    raise JobError(f"モデルがありません: {mid}")


def _new_job_id(kind, name):
    base = datetime.now().strftime("%Y%m%d-%H%M%S") + f"_{kind}_{name}"
    jid, k = base, 1
    while (paths.RUNS / jid).exists():
        k += 1
        jid = f"{base}-{k}"
    return jid


# ---------------------------------------------------------------------------
# 状態
# ---------------------------------------------------------------------------
def _alive(info, pid_key, ct_key):
    if not info or not info.get(pid_key):
        return False
    ct = sysinfo.process_create_time(info[pid_key])
    return ct is not None and (info.get(ct_key) is None or ct == info.get(ct_key))


def job_state(d):
    """(状態, 理由)。状態: running / completed / stopped / error / pending"""
    job = meta.read_json(d / "job.json", {}) or {}
    att = job.get("attempts") or []
    if not att:
        return "pending", None
    cur = att[-1]
    rj = meta.read_json(d / "runner.json")
    ex = meta.read_json(d / "exit.json")
    if ex and ex.get("attempt") == cur["n"]:
        reason = ex.get("reason")
        if reason == "completed":
            return "completed", reason
        if reason in ("stopped_graceful", "killed"):
            return "stopped", reason
        return "error", reason
    if rj and rj.get("attempt") == cur["n"] and _alive(rj, "runner_pid", "runner_ctime"):
        return "running", None
    if time.time() - cur.get("started_ts", 0) < 15:   # runner の起動直後
        return "running", None
    return "error", "runner_lost"


REASON_LABEL = {
    "completed": "完了", "stopped_graceful": "区切りで停止", "killed": "即停止",
    "error": "エラー終了", "build_failed": "ビルド失敗", "runner_lost": "異常終了(終わり方の記録がありません)",
    "finalize_failed": "完了後の記録に失敗",
}


# ---------------------------------------------------------------------------
# 進捗(stdout.log を少しずつ読む)
# ---------------------------------------------------------------------------
class Tracker:
    def __init__(self):
        self.offset = 0
        self.last = {}
        self.sec_n = 0          # 自己対戦: 終わった全局の所要時間の個数・和・二乗和(残り時間の予測に使う)
        self.sec_sum = 0.0
        self.sec_sq = 0.0
        self.recent = collections.deque(maxlen=2000)   # 最近の 1 局の時間(長すぎる対局の境目を決めるのに使う)
        self.cv = {}            # plane: (side, fold) -> [[it, val, train]]
        self.cv_done = set()
        self.final_done = 0
        self.final_started = False
        self.buckets = []       # core: [{s, b, trials, done, best, conv:[loss...]}]
        self.rate = {}
        self.lines_tail = collections.deque(maxlen=5)


_trackers = {}
_P_RE = re.compile(r"(\w+)=(\S+)")
_RATE_RE = re.compile(r"\[全体 (\d+)/(\d+) \(")
_RATE_ETA_RE = re.compile(r"残り目安\(全体\) (\d+):(\d+):(\d+)")   # 組ごとに打っていたころのログには無い


def _kv(line):
    return dict(_P_RE.findall(line))


def _update_tracker(jid, d, kind):
    tr = _trackers.setdefault(jid, Tracker())
    log = d / "stdout.log"
    if not log.exists():
        return tr
    size = log.stat().st_size
    if size < tr.offset:
        tr.__init__()
    if size == tr.offset:
        return tr
    with open(log, "rb") as f:
        f.seek(tr.offset)
        data = f.read(size - tr.offset)
    cut = data.rfind(b"\n")
    if cut < 0:
        return tr
    tr.offset += cut + 1
    for raw in data[:cut].split(b"\n"):
        line = raw.decode("utf-8", "replace").rstrip("\r")
        if kind == "selfplay":
            if line.startswith("@@P "):
                kv = _kv(line)
                tr.last.update(kv)
                try:
                    x = float(kv["sec"])
                except (KeyError, ValueError):
                    continue
                tr.sec_n += 1
                tr.sec_sum += x
                tr.sec_sq += x * x
                tr.recent.append(x)
            elif line.startswith("@@S ") or line.startswith("@@T "):
                tr.last.update(_kv(line))
        elif kind == "train":
            if not line.startswith("@@P "):
                continue
            kv = _kv(line)
            tag = line.split()[1]
            if tag == "cv":
                key = f"{kv['side']}.{kv['fold']}"
                tr.cv.setdefault(key, []).append([int(kv["it"]), float(kv["val"]), float(kv["train"])])
            elif tag == "cv_done":
                tr.cv_done.add(f"{kv['side']}.{kv['fold']}")
            elif tag == "final_start":
                tr.final_started = True
            elif tag == "final_done":
                tr.final_done += 1
            elif tag == "bucket":
                tr.buckets.append({"s": int(kv["s"]), "b": int(kv["b"]), "trials": int(kv["trials"]),
                                   "done": 0, "best": None, "conv": [], "conv_trial": []})
            elif tag == "conv" and tr.buckets:
                L = float(kv["loss"])
                bk = tr.buckets[-1]
                bk["conv"].append(L)
                bk["conv_trial"].append(int(kv.get("trial", 0)))
                bk["best"] = L if bk["best"] is None else min(bk["best"], L)
            elif tag == "trial_done" and tr.buckets:
                tr.buckets[-1]["done"] += 1
            elif tag == "start":
                tr.last.update(kv)
        elif kind == "rate":
            m = _RATE_RE.search(line)
            if m:
                tr.rate["all_done"], tr.rate["all_total"] = int(m.group(1)), int(m.group(2))
                m = _RATE_ETA_RE.search(line)
                tr.rate["eta"] = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + int(m.group(3)) if m else None
        elif kind == "speed":
            if line.startswith("@@S ") or line.startswith("@@P "):
                tr.last.update(_kv(line))
        if line.strip():
            tr.lines_tail.append(line)
    return tr


ETA_MIN_GAMES = 200     # これより少ないうちは幅を出さない
ETA_ROUGH_REL = 0.10    # 幅がこれ(±10 %)より広いうちは「まだ不正確」と示す


def _selfplay_eta(n, sec_sum, sec_sq, left, sch):
    """終わった全局の所要時間の統計から、残り left 局の残り時間とその幅を出す。

    1 局の時間は極端に偏る(上位 1 % の局が全体の約 3 割)ため、直近だけの平均では大きくぶれる。
    幅は標準誤差の 2 倍(およそ 95 %)で、平均の推定誤差(1/n)と、これから打つ局のばらつき(1/left)を合わせたもの。
    """
    avg = sec_sum / n
    out = {"avg_game_sec": avg, "eta": schedule.eta_seconds(sch, avg * left), "eta_rough": True}
    if n < ETA_MIN_GAMES or avg <= 0:
        return out
    var = max(0.0, sec_sq / n - avg * avg) * n / (n - 1)
    rel = 2 * math.sqrt(var * (1 / n + 1 / left)) / avg
    # 残りが少ないと、これから打つ局のばらつきだけで rel は大きくなる。「まだ不正確」は平均の推定誤差だけで決める
    out["eta_rough"] = 2 * math.sqrt(var / n) / avg > ETA_ROUGH_REL
    lo = schedule.eta_seconds(sch, avg * left * max(0.0, 1 - rel))
    hi = schedule.eta_seconds(sch, avg * left * (1 + rel))
    if lo is not None and hi is not None:
        out["eta_lo"], out["eta_hi"] = lo, hi
    return out


WORKERS_STALE = 15      # workers.txt がこの秒数より古ければ、様子が分からないとみなす(ふつうは 2 秒ごと)


def _workers(d, job, recent):
    """スレッドごとの様子と、詰まっていないかの判定。workers.txt を書かない前のプログラムで動いていれば None。

    終わらない対局はログに出ないので、終わった対局の時間ではなく、打っている途中の対局の経過時間で判定する。
    「長い」「詰まり」の境目は、最近の 2,000 局の 99 % が収まる時間の 10 倍・50 倍(ただし 1 分・10 分より短くしない)。
    モデルや読みの深さで 1 局の時間が大きく違うため。上位 1 % は見ないので、詰まった局が混ざっても境目はほとんど動かない。
    """
    try:
        lines = (d / "workers.txt").read_text(encoding="utf-8").split("\n")
        t = int(lines[0].split()[1])
        rows = [x.split() for x in lines[1:] if x.startswith("w ")]
        rows = [(int(r[1]), int(r[2]), float(r[3]), int(r[4]), float(r[5])) for r in rows]
    except (OSError, ValueError, IndexError):
        return None
    if t < int(job["attempts"][-1]["started_ts"]):    # 再開する前のもの
        return None
    age = max(0.0, time.time() - t)
    s = sorted(recent)
    p99 = s[int(len(s) * 0.99)] if len(s) >= 100 else 30.0      # 少ないうちは、長めにみておく
    long_sec, stuck_sec = max(60.0, 10 * p99), max(600.0, 50 * p99)
    out = []
    for i, g, el, lg, ls in rows:
        el = el + age if g >= 0 else None
        level = "idle" if el is None else "stuck" if el >= stuck_sec else "long" if el >= long_sec else "ok"
        out.append({"n": i, "game": g if g >= 0 else None, "elapsed": el, "last_game": lg if lg >= 0 else None, "last_sec": ls if lg >= 0 else None, "level": level})
    levels = {w["level"] for w in out}
    level = "unknown" if age > WORKERS_STALE else next((x for x in ("stuck", "long", "ok") if x in levels), "idle")
    return {"level": level, "age": age, "long_sec": long_sec, "stuck_sec": stuck_sec, "threads": out}


def _attempt_elapsed(job, state):
    total = 0.0
    for a in job.get("attempts") or []:
        end = a.get("ended_ts") or (time.time() if state == "running" and a is job["attempts"][-1] else a.get("started_ts"))
        total += max(0.0, (end or 0) - a.get("started_ts", 0))
    return total


def _progress(jid, d, job, state):
    kind = job["kind"]
    tr = _update_tracker(jid, d, kind)
    p = {"kind": kind}
    elapsed = _attempt_elapsed(job, state)
    p["elapsed"] = elapsed
    cur_elapsed = 0
    if state == "running" and job.get("attempts"):
        cur_elapsed = time.time() - job["attempts"][-1]["started_ts"]
    if kind == "selfplay":
        L = tr.last
        total = int(L.get("total", job["settings"]["total_games"]))
        done = int(L.get("done", 0))
        p.update(total=total, done=done, white=int(L.get("white", 0)), black=int(L.get("black", 0)),
                 draw=int(L.get("draw", 0)), active=L.get("active"), target=L.get("target"))
        p["fraction"] = done / total if total else 0
        if state == "running" and tr.sec_n and done < total:
            p.update(_selfplay_eta(tr.sec_n, tr.sec_sum, tr.sec_sq, total - done, job["settings"]["schedule"]))
        if state == "running" and job.get("attempts"):
            p["workers"] = _workers(d, job, tr.recent)
    elif kind == "train":
        t = job["settings"]["type"]
        if t == "plane":
            k = job["settings"]["params"]["k_fold"]
            units_total = 2 * k + 2
            units_done = len(tr.cv_done) + tr.final_done
            p["cv"] = tr.cv
            p["cv_done"] = len(tr.cv_done)
            p["cv_total"] = 2 * k
            p["final_done"] = tr.final_done
        else:
            T = job["settings"]["trials"]
            units_total = 8 * T
            units_done = sum(b["done"] for b in tr.buckets)
            p["buckets"] = tr.buckets
            p["trials"] = T
        p["units_done"], p["units_total"] = units_done, units_total
        p["fraction"] = units_done / units_total if units_total else 0
        if state == "running" and units_done > 0 and cur_elapsed > 0:
            # 今回の試行の速さで見積もる(再開した学習はない。学習は最初から)
            p["eta"] = cur_elapsed / units_done * (units_total - units_done)
    elif kind == "rate":
        p.update({k: v for k, v in tr.rate.items() if k != "eta"})
        if state == "running" and tr.rate.get("eta") is not None:
            p["eta"] = tr.rate["eta"]
        if tr.rate.get("all_total"):
            p["fraction"] = tr.rate["all_done"] / tr.rate["all_total"]
    elif kind == "speed":
        done, total = int(tr.last.get("done", 0)), int(tr.last.get("total", 0))
        p["done"], p["total"], p["fraction"] = done, total, done / total if total else 0
        if state == "running" and done > 0 and cur_elapsed > 0:
            p["eta"] = cur_elapsed / done * (total - done)
    p["tail"] = list(tr.lines_tail)
    return p


def _summary(d):
    job = meta.read_json(d / "job.json")
    if not job:
        return None
    state, reason = job_state(d)
    out = {k: job.get(k) for k in ("id", "kind", "name", "created", "settings", "outputs", "mem_estimate", "threads")}
    out["kind_label"] = KIND_LABEL.get(job["kind"], job["kind"])
    out["state"], out["reason"] = state, reason
    out["reason_label"] = REASON_LABEL.get(reason, reason)
    ex = meta.read_json(d / "exit.json")
    if ex:
        out["exit"] = ex
    out["attempts"] = job.get("attempts")
    out["progress"] = _progress(job["id"], d, job, state)
    out["discarded"] = job.get("discarded")
    out["resumable"] = job["kind"] in ("selfplay", "rate") and state in ("stopped", "error") and not job.get("discarded")
    out["finalized"] = job.get("finalized")
    return out


def list_jobs():
    out = []
    if paths.RUNS.exists():
        for d in sorted(paths.RUNS.iterdir(), reverse=True):
            if d.is_dir() and (d / "job.json").exists():
                s = _summary(d)
                if s:
                    s["progress"].pop("cv", None)
                    s["progress"].pop("buckets", None)
                    out.append(s)
    return out


def job_detail(jid):
    return _summary(run_dir(jid))


def job_log(jid, tail):
    d = run_dir(jid)
    log = d / "stdout.log"
    if not log.exists():
        return {"text": ""}
    with open(log, "rb") as f:
        f.seek(0, 2)
        size = f.tell()
        n = min(size, max(4096, tail * 300))
        f.seek(size - n)
        lines = f.read().decode("utf-8", "replace").splitlines()
    if tail > 0:
        lines = lines[-tail:]
    return {"text": "\n".join(lines), "size": size, "path": str(log)}


def running_usage():
    jobs_, threads, mem = 0, 0, 0
    if paths.RUNS.exists():
        for d in paths.RUNS.iterdir():
            if d.is_dir() and (d / "job.json").exists():
                st, _ = job_state(d)
                if st == "running":
                    job = meta.read_json(d / "job.json")
                    jobs_ += 1
                    threads += int(job.get("threads") or 0)
                    mem += int(job.get("mem_estimate") or 0)
    return {"jobs": jobs_, "threads": threads, "mem": mem}


# ---------------------------------------------------------------------------
# 起動
# ---------------------------------------------------------------------------
def _launch(d, job):
    """runner.py を切り離したプロセスとして起動し、試行を 1 つ記録する。"""
    att = job.setdefault("attempts", [])
    n = len(att) + 1
    att.append({"n": n, "started": meta.now_iso(), "started_ts": time.time()})
    meta.write_json(d / "job.json", job)
    py = sys.executable
    if os.name == "nt" and py.lower().endswith("python.exe"):
        pyw = py[:-10] + "pythonw.exe"
        if os.path.exists(pyw):
            py = pyw   # コンソール窓を出さない
    cmd = [py, str(paths.DEVUI / "runner.py"), str(d), str(n)]
    kw = {"cwd": str(paths.ROOT), "stdin": subprocess.DEVNULL, "stdout": subprocess.DEVNULL,
          "stderr": subprocess.DEVNULL, "close_fds": True}
    if os.name == "nt":
        kw["creationflags"] = 0x00000008 | 0x00000200 | 0x08000000   # DETACHED_PROCESS | NEW_PROCESS_GROUP | NO_WINDOW
    else:
        kw["start_new_session"] = True
    subprocess.Popen(cmd, **kw)


def _reserved_names(kind):
    """終わっていない(完了以外の)同じ種類の実行が使っている名前。学習はモデル ID(評価関数の種類が違えば、同じモデル名でも別のファイルになる)。"""
    names = set()
    if paths.RUNS.exists():
        for d in paths.RUNS.iterdir():
            j = meta.read_json(d / "job.json") if d.is_dir() else None
            if j and j.get("kind") == kind and not j.get("discarded"):
                st, _ = job_state(d)
                if st != "completed" or not j.get("finalized"):
                    names.add(scan.model_id(j["settings"]["type"], j["name"]) if kind == "train" else j.get("name"))
    return names


def _check_threads(n, lo=1):
    try:
        n = int(n)
    except (TypeError, ValueError):
        raise JobError("スレッド数は整数で指定してください")
    if not lo <= n <= paths.LOGICAL_CORES:
        raise JobError(f"スレッド数は {lo}〜{paths.LOGICAL_CORES}(この PC の論理コア数)")
    return n


def precheck(body):
    """開始前の警告(ほかの CPU 処理、スレッドの合計、メモリの合計)。"""
    u = running_usage()
    threads = int(body.get("threads") or 0)
    mem = int(body.get("mem") or 0)
    total, avail = sysinfo.memory()
    warn = []
    if u["jobs"]:
        warn.append(f"CPU を使う処理がすでに {u['jobs']} 件実行中です(合計 {u['threads']} スレッド)。")
    if u["threads"] + threads > paths.LOGICAL_CORES:
        warn.append(f"スレッドの合計 {u['threads'] + threads} が論理コア数 {paths.LOGICAL_CORES} を超えます。")
    if total and u["mem"] + mem > total * 0.9:
        warn.append(f"必要メモリの目安の合計 {(u['mem'] + mem) / 1024**3:.1f} GB が搭載メモリ {total / 1024**3:.1f} GB に近いか超えています。")
    return {"warnings": warn, "running": u, "mem_total": total, "mem_avail": avail}


# ---- 読みの深さ ----
def normalize_depth_stages(stages):
    """[[開始手数, 深さ], ...] を検査して "1:7,27:15,29:33" にする(selfplay / depth_stages.hpp と同じ規則)。"""
    if not isinstance(stages, list) or not 1 <= len(stages) <= 8:
        raise JobError("読みの深さの段階は 1〜8 個")
    out, prev = [], 0
    for i, s in enumerate(stages):
        try:
            a, dep = int(s[0]), int(s[1])
        except (TypeError, ValueError, IndexError):
            raise JobError("読みの深さは整数で指定してください")
        if i == 0 and a != 1:
            raise JobError("最初の段階は 1 手目から始めてください")
        if i > 0 and a <= prev:
            raise JobError("段階の開始手数は増える順に並べてください")
        if not 1 <= a <= 64:
            raise JobError("開始手数は 1〜64")
        if not 0 <= dep <= 33:
            raise JobError("深さは 0〜33")
        out.append(f"{a}:{dep}")
        prev = a
    return ",".join(out)


def _play_mem(threads, solver):
    """対局のプログラムが使うメモリの目安。solver = 読み切りの探索器を使うか(1 スレッドごとの表と、全スレッドで共有する判定表の分が増える)。"""
    return threads * (130 + 35 * solver) * MB + 55 * solver * MB


def _past_selfplay_rate(model, depth, random_pct):
    """同じ条件の過去の実測(UI で作ったデータ)から 1 局あたりの所要時間(スレッド秒)。高速版は、元の種類と省き方も同じものだけ。"""
    key = fast.method_key(model["fast"]) if model["fast"] else None
    rates = []
    for m in meta.all_dataset_metas().values():
        g = m.get("generator") or {}
        if m.get("origin") != "devui" or not g.get("game_sec_sum") or not m.get("games"):
            continue
        if g.get("model_type") == model["type"] and g.get("model_fast") == key and g.get("depth_stages") == depth and g.get("random_pct") == random_pct:
            rates.append(g["game_sec_sum"] / m["games"])
    return (sum(rates) / len(rates), len(rates)) if rates else (None, 0)


def selfplay_estimate(q):
    try:
        model = _model_by_id(q.get("model", ""))
        depth = normalize_depth_stages(json.loads(q.get("depth", "[]")))
        rnd = int(q.get("random", "15"))
        sch = schedule.normalize(json.loads(q.get("schedule", "{}")))
        games = int(q.get("games", "0"))
    except (JobError, schedule.ScheduleError, ValueError, json.JSONDecodeError) as e:
        return {"error": str(e)}
    rate, n = _past_selfplay_rate(model, depth, rnd)
    out = {"samples": n, "mem": _play_mem(schedule.max_threads(sch), fast.solver_on(model["fast"]))}
    if rate:
        out["game_sec"] = rate
        out["eta"] = schedule.eta_seconds(sch, rate * games)
    return out


def _check_teacher_dir(b):
    """教師データのフォルダがあり、画面に出ていたものと同じか確かめる(別の画面で切り替えた後の取り違えを防ぐ)。"""
    d = local_settings.teacher_dir()
    if not d.is_dir():
        raise JobError(f"教師データのフォルダが見つかりません: {d}\n「データ一覧」でフォルダを選んでください")
    if b.get("teacher_dir") and b["teacher_dir"] != str(d):
        raise JobError("教師データのフォルダが、この画面を開いた後に変更されています。画面を再読み込みしてください", 409)


@_serialized
def set_teacher_dir(value):
    """教師データのフォルダを変える(処理の開始の途中では変わらないように、開始と同じ順番待ちに入れる)。"""
    return local_settings.set_teacher_dir(value)


@_serialized
def start_selfplay(b):
    _check_teacher_dir(b)
    name = str(b.get("name", "")).strip()
    if not meta.NAME_RE.match(name):
        raise JobError("データ名は半角の英数字と _ で、1〜60 文字にしてください")
    files = scan.dataset_files(name)
    for p in files.values():
        if p.exists():
            raise JobError(f"同じ名前の教師データがあります: {p.name}")
    if meta.dataset_meta_path(name).exists():
        raise JobError(f"同じ名前の教師データの記録が残っています: devui/meta/datasets/{meta.dataset_meta_path(name).name}")
    if name in _reserved_names("selfplay"):
        raise JobError("同じデータ名の、終わっていない処理があります。「実行中の処理」で再開するか破棄してください")
    model = _model_by_id(b.get("model", ""))
    op = {o["key"]: o for o in openings_info()}.get(str(b.get("openings", "4")))
    if not op:
        raise JobError("定跡を選んでください")
    try:
        passes = int(b.get("passes"))
        rnd = int(b.get("random"))
    except (TypeError, ValueError):
        raise JobError("巡回数とランダム性は整数")
    if passes < 1:
        raise JobError("巡回数は 1 以上")
    if not 0 <= rnd <= 100:
        raise JobError("ランダム性は 0〜100 %")
    depth = normalize_depth_stages(b.get("depth_stages"))
    try:
        sch = schedule.normalize(b.get("schedule"))
    except schedule.ScheduleError as e:
        raise JobError(str(e))
    total = op["count"] * passes
    if total > 2_000_000_000:
        raise JobError("総試合数が大きすぎます")
    exe, _ = build.ensure_built("selfplay")
    mt = schedule.max_threads(sch)
    jid = _new_job_id("selfplay", name)
    d = paths.RUNS / jid
    d.mkdir(parents=True)
    (d / "control.txt").write_text(schedule.control_text(sch), encoding="utf-8")
    settings = {
        "model": model["id"], "model_path": model["path"], "model_type": model["type"],
        "model_sha256": scan.sha256(model["abs_path"]),
        "openings": op["path"], "openings_count": op["count"], "passes": passes, "total_games": total,
        "depth_stages": depth, "random_pct": rnd, "schedule": sch, "max_threads": mt,
    }
    if model["fast"]:
        settings["model_base"] = model["fast"]["base_id"]
        settings["model_fast"] = fast.method_key(model["fast"])
    cmd = [str(exe), "--model", model["abs_path"], "--openings", str(paths.ROOT / op["path"]),
           "--passes", str(passes), "--depth-stages", depth, "--random", str(rnd),
           "--run-dir", str(d), "--max-threads", str(mt),
           "--out-record", str(files["record"]), "--out-first", str(files["first_evaluate"]),
           "--out-second", str(files["second_evaluate"])]
    job = {"id": jid, "kind": "selfplay", "name": name, "created": meta.now_iso(), "settings": settings,
           "cmd": cmd, "threads": mt, "mem_estimate": _play_mem(mt, fast.solver_on(model["fast"])),
           "outputs": {k: str(v) for k, v in files.items()},
           "schedule_history": [{"time": meta.now_iso(), **sch}],
           "build": {"target": "selfplay", "flags": build.flags("selfplay"), "exe_sha256": scan.sha256(exe)},
           "git": git_commit()}
    meta.write_json(d / "job.json", job)
    _launch(d, job)
    return {"id": jid}


PLANE_DEFAULTS = {"k_fold": 10, "fold_seed": 12345, "init_range": 0, "init_seed": 1, "lr": 2.0,
                  "beta1": 0.9, "beta2": 0.999, "eps": 1e-8, "max_iter": 3000, "patience": 30}
PLANE_ARG = {"k_fold": "--k-fold", "fold_seed": "--fold-seed", "init_range": "--init-range",
             "init_seed": "--init-seed", "lr": "--lr", "beta1": "--beta1", "beta2": "--beta2",
             "eps": "--eps", "max_iter": "--max-iter", "patience": "--patience"}
CORE_DEFAULTS = {"restart_fir": 40, "restart_sec": 40}


def train_defaults():
    return {"plane": PLANE_DEFAULTS, "core": CORE_DEFAULTS, "alpha": CORE_DEFAULTS,
            "trials_default": paths.LOGICAL_CORES}


# core / alpha の試合数の上限(main_gd_core.cpp / main_gd_both.cpp の MAX_GAMES と同じ値)
MAX_GAMES_CORE = 1_000_000
MERGED_DIR = "teacher_merged"   # 2 つ以上の教師データをつなげた一時ファイルの置き場(実行フォルダの中。学習が終わったら消す)


def _merge_datasets(dsets, dst):
    """選んだ順に 3 種類の CSV をそれぞれつなげる。元のファイルは読むだけ。戻り値はつなげたファイルのパス。"""
    dst.mkdir(parents=True)
    out = {}
    for k in scan.KINDS:
        out[k] = dst / f"{k}.csv"
        with open(out[k], "wb") as w:
            for ds in dsets:
                last = b"\n"
                with open(ds["files"][k], "rb") as f:
                    for buf in iter(lambda: f.read(1 << 22), b""):
                        w.write(buf)
                        last = buf[-1:]
                if last != b"\n":   # 末尾に改行が無いファイルでも、次のデータの 1 行目とつながらないように
                    w.write(b"\n")
    return {k: str(p) for k, p in out.items()}


def remove_merged(d):
    """つなげた一時ファイルを消す(学習は再開できないので、終わった後は使わない)。"""
    m = d / MERGED_DIR
    if m.is_dir():
        shutil.rmtree(m, ignore_errors=True)


def _train_mem(t, games):
    # core / alpha は 1 試合あたりの配列の大きさ(main_gd_core.cpp / main_gd_both.cpp の alloc_games)から
    if t == "core":
        return 60 * MB + games * 5332
    if t == "alpha":
        return 60 * MB + games * 8276
    return 100 * MB + int(games * 2.5 * 1024)


@_serialized
def start_train(b):
    _check_teacher_dir(b)
    t = b.get("type")
    if t not in paths.MODEL_TYPES:
        raise JobError("評価関数の種類を選んでください")
    stem = str(b.get("name", "")).strip()
    if not meta.NAME_RE.match(stem):
        raise JobError("モデル名は半角の英数字と _ で、1〜60 文字にしてください")
    internal = str(b.get("internal_name", "")).strip()
    if not internal or not all(32 < ord(c) < 127 for c in internal):
        raise JobError("表示名は、空白を除く半角の英数字・記号にしてください")
    if t == "plane" and len(internal) > 31:
        raise JobError(f"{t} の表示名は 31 文字までです")
    out = paths.WEIGHTS / t / (stem + paths.MODEL_EXT[t])
    mid = scan.model_id(t, stem)
    if out.exists():
        raise JobError(f"同じ名前の重みファイルがあります: weights/{t}/{out.name}")
    if meta.model_meta_path(mid).exists():
        raise JobError(f"同じ名前のモデルの記録が残っています: devui/meta/models/{mid}.json")
    if mid in _reserved_names("train"):
        raise JobError("同じ種類・同じモデル名の、終わっていない学習があります。「実行中の処理」で破棄してから始めてください(実行中なら、先に止めます)")
    names = b.get("datasets")
    if names is None and "dataset" in b:   # 1 つだけ選ぶ形だったころの画面からの要求
        names = [b["dataset"]]
    if not isinstance(names, list) or not names or not all(isinstance(x, str) for x in names):
        raise JobError("学習に使う教師データを 1 つ以上選んでください")
    if len(set(names)) != len(names):
        raise JobError("同じ教師データが 2 回選ばれています")
    dsets = [x for x in scan.datasets() if x["name"] in names]   # 一覧の順にそろえる(選ぶ順番で結果が変わらないように)
    if len(dsets) != len(names) or any(x["status"] != "正常" for x in dsets):
        raise JobError("正常な教師データを選んでください")
    games = sum(x["games"] for x in dsets)
    if t in ("core", "alpha") and games > MAX_GAMES_CORE:
        raise JobError(f"core / alpha の学習は合計 {MAX_GAMES_CORE:,} 試合までです(選んだデータは合計 {games:,} 試合)")
    threads = _check_threads(b.get("threads"))
    params = {}
    files = dsets[0]["files"]
    jid = _new_job_id("train", stem)
    d = paths.RUNS / jid
    if len(dsets) > 1:
        files = {k: str(d / MERGED_DIR / f"{k}.csv") for k in scan.KINDS}
    target = TYPE_TARGET[t]
    exe, _ = build.ensure_built(target)
    cmd = [str(exe), "--first", files["first_evaluate"], "--second", files["second_evaluate"],
           "--record", files["record"], "--name", internal, "--out", str(out), "--threads", str(threads)]
    trials = None
    if t == "plane":
        src = b.get("params") or {}
        for k, dv in PLANE_DEFAULTS.items():
            v = src.get(k, dv)
            try:
                v = type(dv)(v) if not isinstance(dv, float) else float(v)
            except (TypeError, ValueError):
                raise JobError(f"学習の設定 {k} の値が正しくありません")
            params[k] = v
            cmd += [PLANE_ARG[k], repr(v) if isinstance(v, float) else str(v)]
        if games < params["k_fold"]:
            raise JobError("教師データの試合数が、交差検証の分割数より少なすぎます")
    else:
        src = b.get("params") or {}
        for k, dv in CORE_DEFAULTS.items():
            try:
                v = int(src.get(k, dv))
            except (TypeError, ValueError):
                raise JobError(f"学習の設定 {k} の値が正しくありません")
            if v < 1:
                raise JobError("再試行回数は 1 以上")
            params[k] = v
        try:
            trials = int(b.get("trials") or paths.LOGICAL_CORES)
        except (TypeError, ValueError):
            raise JobError("初期値を試す回数は整数")
        if not 1 <= trials <= 1024:
            raise JobError("初期値を試す回数は 1〜1024")
        cmd += ["--restart-fir", str(params["restart_fir"]), "--restart-sec", str(params["restart_sec"]),
                "--trials", str(trials)]
    cmd += ["--progress"]
    out.parent.mkdir(parents=True, exist_ok=True)   # その種類の 1 つ目のモデルのとき
    d.mkdir(parents=True)
    if len(dsets) > 1:
        try:
            _merge_datasets(dsets, d / MERGED_DIR)
        except OSError as e:
            shutil.rmtree(d, ignore_errors=True)
            raise JobError(f"教師データをつなげられませんでした: {e}")
    settings = {"type": t, "model_id": mid, "stem": stem, "internal_name": internal, "out": str(out),
                "datasets": [{"name": x["name"], "games": x["games"],
                              "files_sha256": {k: scan.sha256(v) for k, v in x["files"].items()}} for x in dsets],
                "games": games, "params": params, "trials": trials, "threads": threads}
    job = {"id": jid, "kind": "train", "name": stem, "created": meta.now_iso(), "settings": settings, "cmd": cmd,
           "threads": threads, "mem_estimate": _train_mem(t, games), "outputs": {"weights": str(out)},
           "build": {"target": target, "flags": build.flags(target), "exe_sha256": scan.sha256(exe)},
           "git": git_commit()}
    meta.write_json(d / "job.json", job)
    _launch(d, job)
    return {"id": jid}


RATE_TABLE_MEM = 90 * MB   # 強さの計測で読む判定表(weights/endgame/。全スレッドで共有)。勝敗の判定に、いつも読み切りの探索器を使う


RATE_MAX_PREV = 2          # 強さの計測で 1 回に選べる、比べる相手の数
RATE_MAX_PAIRS = 80        # 組を 1 つずつ選ぶとき(対戦結果の表)の、1 回の組の数(Windows のコマンドの長さの上限に収める)


def _rate_cond(b):
    """強さの計測の対局条件。{level, solve_turn, open_moves(定跡の手数), limit} と条件名。範囲は Rating/rate.py と同じ"""
    try:
        level, solve = int(b.get("level") or 8), int(b.get("solve_turn") or 35)
        moves, limit = int(b.get("open_moves") or 4), int(b.get("limit") or 0)
    except (TypeError, ValueError):
        raise JobError("対局の条件は整数で指定してください")
    n = {o["moves"]: o["count"] for o in scan.rate_openings()}.get(moves)
    if not 2 <= level <= 16 or level % 2:
        raise JobError("読む手数は 2〜16 の偶数で指定してください")
    if not 31 <= solve <= 60:
        raise JobError("全読みを始める手は 31〜60 で指定してください")
    if n is None:
        raise JobError("定跡の手数は " + "・".join(map(str, scan.RATE_OPEN_MOVES)) + " 手から選んでください")
    if limit < 0:
        raise JobError("limit は 0 以上で指定してください")
    use = min(limit, n) if limit else n
    return {"level": level, "solve_turn": solve, "open_moves": moves, "limit": limit}, f"L{level}_S{solve}_open{moves}-{use}"


def _rate_pairs(s):
    """計測の設定から、(対局の条件, 組) の集合。組は向きを問わない。"""
    prev = s.get("prev") or []
    ps = s.get("pairs") or [(s.get("new"), p) for p in ([prev] if isinstance(prev, str) else prev)]
    return {(s.get("rate_condition"), bool(s.get("limit")), frozenset(p)) for p in ps}


def _check_rate_overlap(settings):
    """実行中のレーティング計測に、同じ条件の同じ組があれば止める(1 つの対局の記録に、2 つの計測が書かないように)。
    違う組なら同時に測れる。登録簿・台帳・履歴の書き込みは、rate.py がロックで順番に行う。"""
    want = _rate_pairs(settings)
    for d0 in paths.RUNS.iterdir() if paths.RUNS.exists() else []:
        j = meta.read_json(d0 / "job.json") if d0.is_dir() else None
        if j and j.get("kind") == "rate":
            same = want & _rate_pairs(j["settings"])
            if same and job_state(d0)[0] == "running":
                names = "、".join(sorted(" 対 ".join(sorted(p)) for _, _, p in same))
                raise JobError(f"次の組は、実行中の計測({j['name']})が同じ条件で対局中です: {names}。その計測が終わってから測るか、この組を外してください")


@_serialized
def start_rate(b):
    c, cond = _rate_cond(b)
    rnd = f"random{c['level']}"   # 基準のランダム打ち。モデル一覧には無いので、rate.py に名前のまま渡す
    model = lambda x: {"id": rnd, "path": rnd} if x == rnd else _model_by_id(x)
    if "pairs" in b:              # 組を 1 つずつ指定する(対戦結果の表から)
        ps = b["pairs"]
        if not isinstance(ps, list) or not all(isinstance(p, list) and len(p) == 2 and all(isinstance(x, str) for x in p) for p in ps):
            raise JobError("対局する組の指定が正しくありません")
        if not 1 <= len(ps) <= RATE_MAX_PAIRS:
            raise JobError(f"対局する組は 1〜{RATE_MAX_PAIRS} 個選んでください")
        if any(x == y for x, y in ps):
            raise JobError("同じモデルどうしは比べられません")
        if len({frozenset(p) for p in ps}) != len(ps):
            raise JobError("同じ組が 2 回選ばれています")
        by_id = {x: model(x) for p in ps for x in p}
        name = "-".join(ps[0])[:80] if len(ps) == 1 else f"{len(ps)}pairs"
        what = [a for x, y in ps for a in ("--pair", by_id[x]["path"], by_id[y]["path"])]
        chosen = {"pairs": ps}
    else:
        new, prev = _model_by_id(b.get("new", "")), b.get("prev")
        if not isinstance(prev, list) or not 1 <= len(prev) <= RATE_MAX_PREV:
            raise JobError(f"比べる相手は 1〜{RATE_MAX_PREV} 個選んでください")
        prev = [model(x) for x in prev]
        if len({new["id"], *(p["id"] for p in prev)}) != 1 + len(prev):
            raise JobError("同じモデルどうしは比べられません")
        name = new["stem"]
        what = ["--new", new["path"], "--prev", *(p["path"] for p in prev)]
        chosen = {"new": new["id"], "prev": [p["id"] for p in prev]}
    threads = _check_threads(b.get("threads"))
    settings = {**chosen, "rate_condition": cond, "threads": threads, "limit": c["limit"]}
    _check_rate_overlap(settings)
    jid = _new_job_id("rate", name)
    d = paths.RUNS / jid
    d.mkdir(parents=True)
    cmd = [sys.executable, "-u", str(paths.RATING / "rate.py"), *what,
           "--threads", str(threads), "--level", str(c["level"]), "--solve-turn", str(c["solve_turn"])]
    if c["open_moves"] != 4:
        cmd += ["--open-moves", str(c["open_moves"])]
    if c["limit"]:
        cmd += ["--limit", str(c["limit"])]
    job = {"id": jid, "kind": "rate", "name": name, "created": meta.now_iso(),
           "settings": settings,
           "cmd": cmd, "threads": threads, "mem_estimate": _play_mem(threads, True) + RATE_TABLE_MEM, "outputs": {},
           "git": git_commit()}
    meta.write_json(d / "job.json", job)
    _launch(d, job)
    return {"id": jid}


def fast_presets():
    """高速版を作る画面に出す、設定の組と既定。"""
    return {"presets": fast.PRESETS, "default": fast.DEFAULT, "level": 8}


@_serialized
def make_fast(b):
    """高速版でないモデルから高速版(weights/fast/<名前>.fast)を作る。長くても数十秒なので、処理の一覧には入れずにその場で作る。

    b: model(元のモデル)、name(ファイル名。省略時は元と同じ)、settings(読み方の設定。省略時は推奨)。
    """
    model = _model_by_id(b.get("model", ""))
    if model["fast"]:
        raise JobError("高速版からは作れません。元のモデルを選んでください")
    if model["is_release"]:
        raise JobError("リリース済みのファイルからは作れません。weights/<種類>/ にあるモデルを選んでください")
    stem = b.get("name", model["stem"])
    if not isinstance(stem, str) or not meta.NAME_RE.match(stem):
        raise JobError("高速版の名前は半角の英数字と _ で、1〜60 文字にしてください")
    s = b.get("settings")
    if s is None:
        s = next(p["settings"] for p in fast.PRESETS if p["key"] == fast.DEFAULT)
    try:
        conf = fast.normalize(s, normalize_depth_stages)
    except fast.FastError as e:
        raise JobError(str(e))
    out = paths.WEIGHTS / "fast" / (stem + paths.MODEL_EXT["fast"])
    mid = scan.model_id("fast", stem)
    if out.exists() or meta.model_meta_path(mid).exists():
        raise JobError(f"高速版 {mid} はすでにあります。別の名前にしてください")
    exe, _ = build.ensure_built("make_fast")
    out.parent.mkdir(parents=True, exist_ok=True)
    name = ((model["internal_name"] or model["stem"]) if stem == model["stem"] else stem).replace("#", "_")[:35] + "-fast"
    kw = {"creationflags": 0x08000000} if os.name == "nt" else {}   # CREATE_NO_WINDOW
    r = subprocess.run([str(exe), "--base", model["abs_path"], "--base-rel", f"{model['type']}/{Path(model['abs_path']).name}",
                        "--name", name, "--out", str(out), "--threads", str(min(4, paths.LOGICAL_CORES)), *fast.args(conf)],
                       cwd=paths.ROOT, stdin=subprocess.DEVNULL, capture_output=True, text=True, encoding="utf-8", errors="replace", **kw)
    if r.returncode != 0 or not out.exists():
        raise JobError("高速版を作れませんでした: " + (r.stderr or r.stdout).strip()[-1000:], 500)
    info = scan.fast_info(out)
    meta.write_json(meta.model_meta_path(mid), {
        "id": mid, "type": "fast", "path": f"weights/fast/{out.name}", "sha256": scan.sha256(out), "internal_name": name,
        "origin": "devui", "created": meta.now_iso(),
        "fast": {"base": model["id"], "base_sha256": info["base_sha256"], "settings": conf, "program": "devui/cpp/make_fast.cpp",
                 "git": git_commit(), "build_flags": build.flags("make_fast")}, "manual": {}})
    return {"id": mid}


@_serialized
def start_speed(b):
    ids = b.get("models")
    if not isinstance(ids, list) or not ids or not all(isinstance(x, str) for x in ids) or len(set(ids)) != len(ids):
        raise JobError("速さを測るモデルを 1 つ以上選んでください")
    ref = speed.reference()
    models = [_model_by_id(x) for x in [ref] + [x for x in ids if x != ref]]   # 基準はいつも一緒に測る
    threads = _check_threads(b.get("threads"))
    for d0 in paths.RUNS.iterdir() if paths.RUNS.exists() else []:
        j = meta.read_json(d0 / "job.json") if d0.is_dir() else None
        if j and j.get("kind") == "speed" and job_state(d0)[0] == "running":
            raise JobError("速さの計測はすでに実行中です(互いの時間に影響するため、1 件ずつ)")
    try:
        speed.ensure_games()
    except speed.SpeedError as e:
        raise JobError(str(e))
    exe, _ = build.ensure_built("speed_bench")
    names = [m["id"] for m in models if m["id"] != ref] or [ref]
    jid = _new_job_id("speed", names[0] if len(names) == 1 else f"{len(names)}models")
    d = paths.RUNS / jid
    d.mkdir(parents=True)
    n, _ = speed.games_info()
    cmd = [str(exe), "--games", str(paths.SPEED_GAMES), "--out", str(d / "speed.csv"), "--threads", str(threads), "--reps", "1"]
    for m in models:
        cmd += ["--model", m["id"], m["abs_path"], speed.stages_for(m)]
    job = {"id": jid, "kind": "speed", "name": "、".join(names), "created": meta.now_iso(),
           "settings": {"models": [{"id": m["id"], "path": m["path"], "sha256": scan.sha256(m["abs_path"]),
                                    "depth_stages": speed.stages_for(m)} for m in models],
                        "reference": ref, "bench_games": n, "threads": threads, "condition": speed.condition()},
           "cmd": cmd, "threads": threads, "mem_estimate": _play_mem(threads, any(fast.solver_on(m["fast"]) for m in models)), "outputs": {},
           "build": {"target": "speed_bench", "flags": build.flags("speed_bench"), "exe_sha256": scan.sha256(exe)},
           "git": git_commit()}
    meta.write_json(d / "job.json", job)
    _launch(d, job)
    return {"id": jid}


def _finalize_speed(d, job):
    s = job["settings"]
    agg = speed.aggregate(d / "speed.csv", s["reference"])
    meta.write_json(paths.META_SPEED / f"{job['id']}.json", {
        "id": job["id"], "measured": meta.now_iso(), "condition": s["condition"], "games": s["bench_games"],
        "threads": s["threads"], "git": job.get("git"), "build_flags": job["build"]["flags"],
        "models": {m["id"]: {**agg[m["id"]], "sha256": m["sha256"], "depth_stages": m["depth_stages"]} for m in s["models"]}})


# ---------------------------------------------------------------------------
# 停止・再開・時間帯の変更・破棄
# ---------------------------------------------------------------------------
def stop_job(jid, mode):
    d = run_dir(jid)
    job = meta.read_json(d / "job.json")
    st, _ = job_state(d)
    if st != "running":
        raise JobError("実行中ではありません")
    if mode == "graceful":
        if job["kind"] != "selfplay":
            raise JobError("区切りで停止できるのは自己対戦だけです")
        sch = job["settings"]["schedule"]
        _write_control(d, schedule.control_text(sch, stop=True))
        return {"ok": True}
    if mode == "kill":
        rj = meta.read_json(d / "runner.json") or {}
        (d / "kill.flag").write_text(meta.now_iso(), encoding="utf-8")
        pid = rj.get("child_pid")
        if pid and _alive(rj, "child_pid", "child_ctime"):
            sysinfo.kill_tree(pid)
        return {"ok": True}
    raise JobError("停止の方法が不正です")


def _write_control(d, text):
    tmp = d / "control.txt.tmp"
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, d / "control.txt")


@_serialized
def resume_job(jid):
    d = run_dir(jid)
    job = meta.read_json(d / "job.json")
    st, _ = job_state(d)
    if st not in ("stopped", "error"):
        raise JobError("停止中またはエラー終了の実行だけ再開できます")
    if job.get("discarded"):
        raise JobError("破棄した実行は再開できません")
    if job["kind"] in ("train", "speed"):
        raise JobError(f"{KIND_LABEL[job['kind']]}は再開できません(最初からやり直してください)")
    if job["kind"] == "rate":
        _check_rate_overlap(job["settings"])
    if job["kind"] == "selfplay":
        for p in job["outputs"].values():
            if Path(p).exists():
                raise JobError(f"出力先にすでにファイルがあります: {p}")
        exe, rebuilt = build.ensure_built("selfplay")
        job["build"]["exe_sha256_resume"] = scan.sha256(exe)
        _write_control(d, schedule.control_text(job["settings"]["schedule"]))
    for f in ("kill.flag",):
        if (d / f).exists():
            (d / f).unlink()
    _launch(d, job)
    return {"ok": True}


def update_schedule(jid, body):
    d = run_dir(jid)
    job = meta.read_json(d / "job.json")
    if job["kind"] != "selfplay":
        raise JobError("時間帯別のスレッド数は自己対戦だけです")
    try:
        sch = schedule.normalize(body)
    except schedule.ScheduleError as e:
        raise JobError(str(e))
    if schedule.max_threads(sch) > job["settings"]["max_threads"]:
        raise JobError(f"実行中はスレッド数を開始時の最大値 {job['settings']['max_threads']} より大きくできません")
    with _lock:
        job["settings"]["schedule"] = sch
        job.setdefault("schedule_history", []).append({"time": meta.now_iso(), **sch})
        meta.write_json(d / "job.json", job)
        stopping = "stop 1" in (d / "control.txt").read_text(encoding="utf-8") if (d / "control.txt").exists() else False
        _write_control(d, schedule.control_text(sch, stop=stopping))
    return {"ok": True}


@_serialized
def discard_job(jid):
    d = run_dir(jid)
    st, _ = job_state(d)
    if st == "running":
        raise JobError("実行中は破棄できません")
    job = meta.read_json(d / "job.json")
    if job.get("discarded"):
        raise JobError("すでに破棄しています")
    remove_merged(d)
    job["discarded"] = meta.now_iso()
    meta.write_json(d / "job.json", job)
    return {"ok": True}


# ---------------------------------------------------------------------------
# 終了後の記録(runner.py から呼ぶ。サーバーが止まっていても記録される)
# ---------------------------------------------------------------------------
def finalize(d):
    job = meta.read_json(d / "job.json")
    ex = meta.read_json(d / "exit.json") or {}
    if ex.get("reason") != "completed" or job.get("finalized"):
        return
    if job["kind"] == "selfplay":
        _finalize_selfplay(d, job)
    elif job["kind"] == "train":
        _finalize_train(d, job)
    elif job["kind"] == "speed":
        _finalize_speed(d, job)
    job["finalized"] = meta.now_iso()
    meta.write_json(d / "job.json", job)


def _threads_log(d):
    out = []
    p = d / "threads.log"
    if p.exists():
        for line in p.read_text(encoding="utf-8").splitlines():
            parts = line.split(",")
            if len(parts) >= 3 and parts[0] != "time":
                e = {"time": parts[0], "target": int(parts[1]), "active": int(parts[2])}
                if len(parts) >= 4 and parts[3].strip() == "1":
                    e["stop"] = True
                out.append(e)
    return out


def _finalize_selfplay(d, job):
    s = job["settings"]
    gen_model = {"id": s["model"], "path": s["model_path"], "sha256": s["model_sha256"]}
    if s.get("model_base"):
        gen_model["base"] = s["model_base"]      # 高速版の元のモデル
    game_sec, results = 0.0, {"white": 0, "black": 0, "draw": 0}
    limits, n_rows = [], 0      # 読み切りの探索器の上限(limit_full)と、それが何局目の記録から後ろのものか(途中で変えて再開することがある)
    with open(d / "games.csv", encoding="utf-8") as f:
        for line in f:
            if line[:1] == "#" and (lm := re.search(r" limit_full=(\d+)", line)):
                if not limits or limits[-1]["limit"] != int(lm[1]):
                    limits.append({"after_games": n_rows, "limit": int(lm[1])})
            if line[:1].isdigit():
                n_rows += 1
                head = line.split("|", 1)[0].split(",")
                game_sec += float(head[2])
                results[{"1": "white", "2": "black", "0": "draw"}[head[1]]] += 1
    m = {"id": job["id"], "name": job["name"], "origin": "devui",
         "files": {k: Path(v).name for k, v in job["outputs"].items()},
         "games": s["total_games"], "created": job["created"],
         "completed": meta.now_iso(),
         "generator": {
             "program": "devui/cpp/selfplay.cpp",
             "first_model": gen_model,
             "second_model": dict(gen_model),
             "model_type": s["model_type"], **({"model_fast": s["model_fast"]} if s.get("model_fast") else {}),
             **({"solver_limit_full": limits} if limits else {}),
             "openings": {"file": s["openings"], "count": s["openings_count"]},
             "passes": s["passes"], "depth_stages": s["depth_stages"], "random_pct": s["random_pct"],
             "threads": {"max": s["max_threads"], "schedule_history": job.get("schedule_history", []),
                         "target_history": _threads_log(d)},
             "results": results, "elapsed_sec": round(_attempt_elapsed(job, "completed"), 1),
             "game_sec_sum": round(game_sec, 3), "attempts": len(job.get("attempts", [])),
             "git": job.get("git"), "exe_sha256": job["build"]["exe_sha256"],
             "build_flags": job["build"]["flags"], "run_id": job["id"],
         },
         "manual": {}, "note": ""}
    m.pop("id")
    meta.write_json(meta.dataset_meta_path(job["name"]), m)


_PLANE_LOSS = re.compile(r"\[(fir|sec)\] 反復 (\d+) 回、学習用の損失 ([-\d.eE+]+)")
_PLANE_CV = re.compile(r"\[(fir|sec)\] 確認用の損失の平均 ([-\d.eE+]+) -> ([-\d.eE+]+)")


def _finalize_train(d, job):
    s = job["settings"]
    out = Path(s["out"])
    if not out.exists():
        raise RuntimeError("重みファイルが作られていません")
    loss = {}
    if s["type"] == "plane":
        text = (d / "stdout.log").read_text(encoding="utf-8", errors="replace")
        for side, it, L in _PLANE_LOSS.findall(text):
            loss.setdefault(side, {})["train"] = float(L)
            loss[side]["iters"] = int(it)
        for side, a, b2 in _PLANE_CV.findall(text):
            loss.setdefault(side, {})["cv_val"] = float(b2)
            loss[side]["cv_init"] = float(a)
    else:
        _, loss = scan._weights_info(s["type"], out)
    att = job.get("attempts", [{}])[-1]
    m = {"id": s["model_id"], "type": s["type"], "path": f"weights/{s['type']}/{out.name}",
         "sha256": scan.sha256(out), "internal_name": s["internal_name"], "origin": "devui",
         "created": meta.now_iso(),
         "training": {"program": {"plane": "MachineLearning/main_gd_plane.cpp",
                                  "core": "MachineLearning/main_gd_core.cpp",
                                  "alpha": "MachineLearning/main_gd_both.cpp"}[s["type"]],
                      "datasets": s.get("datasets") or [{"name": s["dataset"], "games": s["games"],
                                                         "files_sha256": s["dataset_sha256"]}],
                      "games": s["games"],
                      "settings": s["params"], "trials": s["trials"], "threads": s["threads"], "loss": loss,
                      "elapsed_sec": round((att.get("ended_ts") or time.time()) - att.get("started_ts", time.time()), 1),
                      "git": job.get("git"), "exe_sha256": job["build"]["exe_sha256"],
                      "build_flags": job["build"]["flags"], "run_id": job["id"]},
         "manual": {}, "note": ""}
    meta.write_json(meta.model_meta_path(s["model_id"]), m)


def startup():
    """サーバー起動時: 完了したのに記録されていない実行があれば記録する。"""
    if not paths.RUNS.exists():
        return
    gi = paths.RUNS / ".gitignore"
    if not gi.exists():
        gi.write_text("*\n!.gitignore\n", encoding="utf-8")
    for d in paths.RUNS.iterdir():
        if d.is_dir() and (d / "job.json").exists():
            try:
                st, _ = job_state(d)
                if st != "running":
                    remove_merged(d)
                if st == "completed":
                    finalize(d)
            except Exception as e:   # 記録に失敗しても起動は続ける
                print(f"記録に失敗: {d.name}: {e}", file=sys.stderr)

