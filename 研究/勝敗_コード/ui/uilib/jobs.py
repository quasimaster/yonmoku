"""計算の起動・停止・再開。計算は runner.py が切り離して動かすので、サーバを止めても続く。"""
import os
import re
import subprocess
import threading
import time
from datetime import datetime

from . import lean, ledger, limits, orphans, paths, proofs
from .board import BadSeq, blob, canon, play, won
from .limits import schedule, sysinfo
from .util import now, read_json, write_json

_lock = threading.RLock()


class JobError(Exception):
    pass


GOALS = {"black": "先手必勝を仮定", "notblack": "後手が負けないを仮定"}
LEAVES = {"y48": "y48(速い版)", "zs5": "zs5(元の版)"}
VERDICT = {
    "BLACKWIN": "黒勝ち(木が閉じた)", "NOTBLACK": "黒勝ちでない(木が閉じた)", "EXACT_OTHER": "仮定の逆が厳密に出た",
    "LEAN_OK": "Lean 検証済み", "LEAN_NG": "検証で食い違い(探索器か台帳に誤りがある)", "LEAN_STUCK": "検証できなかった", "SAMPLE_OK": "抜き取り検査に不合格なし",
    "RESTRICTED_FAIL": "候補の範囲で消えた(厳密ではない)", "TIMEOUT": "未決(時間切れ)", "STOPPED": "途中で停止",
}


def models():
    out = []
    for f in sorted((paths.REPO / "weights" / "plane").glob("*.bin"), reverse=True):
        if "zero" not in f.name:
            out.append({"id": f"plane/{f.name}", "label": f"plane {f.stem}", "model": "plane", "path": str(f)})
    f = paths.REPO / "weights" / "core" / "ver1_0_core.txt"
    if f.exists():
        out.append({"id": f"core3/{f.name}", "label": "core3 ver1_0", "model": "core3", "path": str(f)})
    return out


def leaf_mem(tt):
    """葉の探索 1 本のメモリの見込み(バイト)。値は config.json の leaf_mem_mb(実測)から。"""
    t = paths.config().get("leaf_mem_mb", {})
    mb = t.get(str(tt)) or (48 * 2 ** tt / 2 ** 20 + 400)
    return int(mb * 2 ** 20)


def tt_choices():
    t = paths.config().get("leaf_mem_mb", {})
    return [{"tt": tt, "mb": round(leaf_mem(tt) / 2 ** 20)} for tt in (sorted(int(k) for k in t) or (20, 21, 22))]


def job_mem(s):
    """葉の本数ぶん+親の分。"""
    if s.get("kind") == "lean":
        return lean.job_mem(limits.max_threads(s["schedule"]))
    return limits.max_threads(s["schedule"]) * leaf_mem(s["tt"]) + int(paths.config().get("outer_mem_mb", 100)) * 2 ** 20


# ---- 状態 ----
def run_dir(jid):
    d = paths.RUNS / jid
    if not re.fullmatch(r"[0-9A-Za-z_\-]+", jid) or not (d / "job.json").exists():
        raise JobError("その計算はありません")
    return d


def state(d, job=None):
    """running / importing / done / stopped / error"""
    job = job or read_json(d / "job.json") or {}
    att = job.get("attempts") or []
    if not att:
        return "error"
    cur = att[-1]["n"]
    ex = read_json(d / "exit.json")
    if ex and ex.get("attempt") == cur:
        return ex["state"]
    rj = read_json(d / "runner.json")
    if rj and rj.get("attempt") == cur:
        if limits.alive(rj, "runner_pid", "runner_ctime"):
            return "importing" if rj.get("phase") == "import" else "running"
        if limits.alive(rj, "child_pid", "child_ctime"):
            return "running"
        return "error"
    return "running" if time.time() - att[-1]["ts"] < 20 else "error"


def running(exclude=None):
    out = []
    if not paths.RUNS.exists():
        return out
    for d in sorted(paths.RUNS.iterdir()):
        if d.name == exclude or not (d / "job.json").exists():
            continue
        job = read_json(d / "job.json")
        if job and state(d, job) == "running":
            st = read_json(d / "status.json") or {}
            act = (st.get("workers_active") or 0) if st.get("state") == "running" else 0
            out.append({"id": d.name, "schedule": job["settings"]["schedule"], "mem": job["mem"], "idle": int(job["mem"] * max(0, 1 - act / max(1, job["max_workers"]))), "end": job["attempts"][-1]["ts"] + job["attempts"][-1]["sec"]})
    return out


def _goal_label(s):
    if s.get("mode") == "sample":
        return f"Lean の抜き取り検査({s['count']} 個)"
    if s.get("kind") == "lean":
        return f"Lean で検証({'黒勝ち' if s['goal'] == 'black' else '黒勝ちでない'})"
    return GOALS.get(s.get("goal"))


def summary(d, full=False):
    job = read_json(d / "job.json") or {}
    s = job.get("settings", {})
    st = state(d, job)
    stat = read_json(d / "status.json") or {}
    ex = read_json(d / "exit.json")
    cur = (job.get("attempts") or [{}])[-1].get("n")
    if ex and ex.get("attempt") != cur:
        ex = None
    if st == "running" and stat.get("updated", 0) < job["attempts"][-1]["ts"] - 3:
        stat = {}                                   # 前の試行の控えは出さない
    v = stat.get("verdict") or ""
    out = {"id": d.name, "created": job.get("created"), "state": st, "settings": s, "goal_label": _goal_label(s), "status": stat,
           "verdict": v, "verdict_label": VERDICT.get(v, ""), "filed": bool(job.get("filed")), "mem": job.get("mem"), "attempts": job.get("attempts", []),
           "exit": ex, "max_workers": job.get("max_workers"), "ends": sum((job.get("attempts") or [{}])[-1].get(x, 0) for x in ("ts", "sec")), "target_now": schedule.target_at(s["schedule"], datetime.now()) if s else None,
           "stopping": st == "running" and _stop_flag(d)}
    if full:
        out["log"] = _tail(d / "stdout.log")
        out["outer_log"] = _tail(d / "outer.log")
        out["files"] = [f.name for f in sorted(d.iterdir()) if f.is_file()]
        out["dir"] = paths.rel(d)
    return out


def _stop_flag(d):
    try:
        return bool(re.search(r"^stop 1", (d / "control.txt").read_text(encoding="utf-8"), re.M))
    except OSError:
        return False


def _tail(p, n=6000):
    try:
        with open(p, "rb") as f:
            f.seek(0, 2)
            f.seek(max(0, f.tell() - n))
            return f.read().decode("utf-8", "replace")
    except OSError:
        return ""


def add_settled(out):
    """止まっている計算の局面が、その後(ほかの計算などで)台帳で確定していれば、settled に確定した値 {value, label, basis} を入れる。
    「木が閉じた」という記録だけのもの(未検査)と食い違いは、確定とみなさない。Lean の検証は、その局面が Lean 検証済みになったときだけ。"""
    xs = [j for j in out if j["state"] in ("stopped", "error") and j["settings"] and j["settings"].get("mode") != "sample"]
    if not xs or not paths.DB.exists():
        return out
    con = ledger.connect(ro=True)
    try:
        for j in xs:
            s = j["settings"]
            r = con.execute("SELECT val,marks,dval,dbase,conflict FROM pos WHERE key=?", (blob(canon(*play(s["seq"]))[0]),)).fetchone()
            if not r or r[4]:
                continue
            v, rank = ledger.effective(*r[:4])
            if v in ("B", "N", "W", "D") and rank > ledger.RANK[ledger.CLAIM] and (s.get("kind") != "lean" or r[1] & ledger.LEAN):
                j["settled"] = {"value": v, "label": {"B": "黒勝ち", "N": "黒勝ちでない", "W": "白勝ち", "D": "引き分け"}[v],
                                "basis": "Lean 検証済み" if r[1] & ledger.LEAN else ledger.RANK_LABEL[rank]}
    finally:
        con.close()
    return out


def listing():
    if not paths.RUNS.exists():
        return []
    out = [summary(d) for d in paths.RUNS.iterdir() if (d / "job.json").exists()]
    return sorted(add_settled(out), key=lambda j: (max((a["ts"] for a in j["attempts"] if a.get("mode", "run") == "run"), default=0), j["id"]), reverse=True)     # 始めた(再開した)のが新しい順


# ---- 起動 ----
def settings(b):
    """画面からの指定を調べて、設定にする。"""
    seq = str(b.get("seq", "")).strip().lower().replace("-", "")
    try:
        bb, ww = play(seq)
    except BadSeq as e:
        raise JobError(str(e)) from None
    if won(bb) or won(ww) or len(seq) >= 64:
        raise JobError("終わっている局面です")
    if b.get("goal") not in GOALS:
        raise JobError("仮定(先手必勝/後手が負けない)を選んでください")
    if b.get("leaf") not in LEAVES:
        raise JobError("葉の探索器を選んでください")
    m = next((x for x in models() if x["id"] == b.get("model")), None)
    if not m:
        raise JobError("候補を出すモデルを選んでください")
    try:
        sch = limits.normalize(b.get("schedule"))
        sec, cand, tt = float(b["sec"]), int(b["cand"]), int(b["tt"])
    except limits.ScheduleError as e:
        raise JobError(str(e)) from None
    except (KeyError, TypeError, ValueError):
        raise JobError("時間・候補の手数・置換表の大きさを数で指定してください") from None
    if not 10 <= sec <= 30 * 86400:
        raise JobError("時間は 10 秒から 30 日までです")
    if not 1 <= cand <= 16:
        raise JobError("候補の手数は 1〜16 です")
    if not 16 <= tt <= 26:
        raise JobError("置換表の大きさが範囲外です")
    return {"seq": seq, "goal": b["goal"], "sec": sec, "schedule": sch, "cand": cand, "leaf": b["leaf"], "model": m["model"],
            "model_id": m["id"], "weights": m["path"], "tt": tt, "use_known": bool(b.get("use_known", True))}


def lean_settings(b):
    """Lean の検証(mode: root = 1 局面を根元まで、sample = 抜き取り)の指定を調べて、設定にする。"""
    try:
        sch, sec = limits.normalize(b.get("schedule")), float(b["sec"])
    except limits.ScheduleError as e:
        raise JobError(str(e)) from None
    except (KeyError, TypeError, ValueError):
        raise JobError("時間を数で指定してください") from None
    if not 10 <= sec <= 30 * 86400:
        raise JobError("時間は 10 秒から 30 日までです")
    base = {"kind": "lean", "sec": sec, "schedule": sch, "use_known": False}
    try:
        lean.ready()
    except lean.LeanError as e:
        raise JobError(str(e)) from None
    if b.get("mode") == "sample":
        try:
            count, limit = int(b["count"]), float(b["limit"])
        except (KeyError, TypeError, ValueError):
            raise JobError("個数と秒数を数で指定してください") from None
        if not (1 <= count <= 1000 and 0 < limit <= 86400):
            raise JobError("個数は 1〜1000、秒数は 86400 までです")
        run = b.get("run") or None
        if run:
            run_dir(str(run))
        return {**base, "mode": "sample", "seq": "", "goal": None, "count": count, "limit": limit, "run": run}
    if b.get("mode") != "root":
        raise JobError("検証の種類が不正です")
    seq = str(b.get("seq", "")).strip().lower().replace("-", "")
    try:
        bb, ww = play(seq)
    except BadSeq as e:
        raise JobError(str(e)) from None
    if won(bb) or won(ww) or len(seq) >= 64:
        raise JobError("終わっている局面です")
    if b.get("goal") not in GOALS:
        raise JobError("目標が不正です")
    return {**base, "mode": "root", "seq": seq, "goal": b["goal"]}


def precheck(b, exclude=None):
    s = lean_settings(b) if b.get("kind") == "lean" else settings(b)
    if s.get("kind") != "lean" and limits.max_threads(s["schedule"]) > 64:
        raise JobError("探索器 c_t_outer.exe が 1 つの計算で動かせるのは 64 本までです")
    mem = job_mem(s)
    now = time.time()
    end = now + s["sec"]
    a, b = limits.window(now, end)
    if not any(limits.timeline(s["schedule"])[m % 1440] for m in range(a, b)):
        return s, mem, ["終わる時刻まで、どの時間帯も 0 本です。時間を延ばすか、本数を変えてください。"]
    return s, mem, limits.check(mem, running(exclude))


def control(d, sch, stop=False):
    tmp = d / "control.txt.tmp"
    tmp.write_text(schedule.control_text(sch, stop=stop), encoding="utf-8", newline="\n")
    for i in range(50):
        try:
            return os.replace(tmp, d / "control.txt")
        except PermissionError:
            time.sleep(0.05)
    raise JobError("control.txt を書けません")


def command(d, s):
    if s.get("kind") == "lean":
        return [proofs.python_exe(), str(paths.UI / "leanrun.py"), str(d)]
    cmd = [str(paths.engine_dir() / "c_t_outer.exe"), "--root", s["seq"] or "-", "--goal", s["goal"], "--run-dir", str(d), "--sec", f"{s['sec']:g}",
           "--max-workers", str(limits.max_threads(s["schedule"])), "--cand", str(s["cand"]), "--model", s["model"], "--weights", s["weights"],
           "--leaf", s["leaf"], "--tt", str(s["tt"])]
    return cmd + ["--known", str(d / "known.res")] if s["use_known"] else cmd


def start(b):
    with _lock, ledger.lock_file(paths.DATA / "launch.lock", 30):
        s, mem, why = precheck(b)
        if why:
            raise JobError("始められません。" + " ".join(why))
        if s.get("kind") != "lean" and not (paths.engine_dir() / "c_t_outer.exe").exists():
            raise JobError("探索器がありません。" + paths.BUILD)
        tag = "LS" if s.get("mode") == "sample" else ("L" if s.get("kind") == "lean" else "") + ("B" if s["goal"] == "black" else "N")
        base = time.strftime("%Y%m%d-%H%M%S") + f"_{tag}_{s['seq'] or 'root'}"
        jid, k = base, 1
        while (paths.RUNS / jid).exists():
            k += 1
            jid = f"{base}-{k}"
        d = paths.RUNS / jid
        d.mkdir(parents=True)
        job = {"id": jid, "created": now(), "settings": s, "mem": mem, "max_workers": limits.max_threads(s["schedule"]), "attempts": []}
        control(d, s["schedule"])
        _launch(d, job)
        return {"ok": True, "id": jid}


def _launch(d, job, mode="run"):
    n = len(job["attempts"]) + 1
    job["attempts"].append({"n": n, "started": now(), "ts": time.time(), "mode": mode, "sec": job["settings"]["sec"]})
    write_json(d / "job.json", job)
    py = proofs.python_exe()
    pyw = py[:-10] + "pythonw.exe"
    cmd = [pyw if os.path.exists(pyw) else py, str(paths.UI / "runner.py"), str(d), str(n), mode]
    subprocess.Popen(cmd, cwd=str(paths.UI), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, close_fds=True,
                     creationflags=0x00000008 | 0x00000200 | 0x08000000)       # 端末から切り離す・別グループ・窓なし


def sweep(d):
    """探索器が先に落ちて残った葉を止め、記録する(orphans.py)。"""
    got = orphans.sweep(d)
    if got:
        with open(d / "stdout.log", "ab") as f:
            f.write("".join(f"残っていた葉を止めた {now()}: {x}\n" for x in got).encode("utf-8"))
    return got


def sweep_all():
    """サーバの起動時: 動いていない計算の葉が残っていれば止める。"""
    out = []
    if paths.RUNS.exists():
        for d in paths.RUNS.iterdir():
            if (d / "runner.json").exists():
                out += sweep(d)
    return out


def stop(jid, mode):
    d = run_dir(jid)
    job = read_json(d / "job.json")
    if state(d, job) != "running":
        raise JobError("実行中ではありません")
    if mode == "graceful":
        control(d, job["settings"]["schedule"], stop=True)
    elif mode == "kill":
        (d / "kill.flag").write_text(now(), encoding="utf-8")
        rj = read_json(d / "runner.json")
        if limits.alive(rj, "child_pid", "child_ctime"):
            sysinfo.kill(rj["child_pid"])          # 葉は job object で一緒に終わる。残れば下の sweep で止める
            for _ in range(40):
                if not limits.alive(rj, "child_pid", "child_ctime"):
                    break
                time.sleep(0.05)
        sweep(d)
    else:
        raise JobError("停止の方法が不正です")
    return {"ok": True}


def resume(jid, b):
    with _lock, ledger.lock_file(paths.DATA / "launch.lock", 30):
        d = run_dir(jid)
        job = read_json(d / "job.json")
        if state(d, job) not in ("stopped", "error", "done"):
            raise JobError("実行中の計算は再開できません")
        s = job["settings"]
        if (read_json(d / "status.json") or {}).get("verdict") in ("BLACKWIN", "NOTBLACK", "EXACT_OTHER", "LEAN_OK", "LEAN_NG", "SAMPLE_OK"):
            raise JobError("結論が出ている計算です")
        nb = {**s, "schedule": b.get("schedule") or s["schedule"], "sec": b.get("sec") or s["sec"]} if s.get("kind") == "lean" else {"seq": s["seq"], "goal": s["goal"], "leaf": s["leaf"], "model": s["model_id"], "schedule": b.get("schedule") or s["schedule"],
              "sec": b.get("sec") or s["sec"], "cand": b.get("cand") or s["cand"], "tt": b.get("tt") or s["tt"], "use_known": s["use_known"]}
        ns, mem, why = precheck(nb, exclude=jid)
        if why:
            raise JobError("再開できません。" + " ".join(why))
        job["settings"], job["mem"], job["max_workers"] = ns, mem, limits.max_threads(ns["schedule"])
        job.pop("filed", None)
        sweep(d)
        (d / "kill.flag").unlink(missing_ok=True)
        control(d, ns["schedule"])
        _launch(d, job)
        return {"ok": True}


def file_done(jid, b):
    """止まっている計算のうち、局面の勝敗が台帳で確定したものを、人の操作で「終了」に移す(on=False で戻す)。計算の記録は変えない。"""
    with _lock, ledger.lock_file(paths.DATA / "launch.lock", 30):
        d = run_dir(jid)
        j = add_settled([summary(d)])[0]
        if j["state"] not in ("stopped", "error"):
            raise JobError("止まっている計算だけを移せます")
        on = b.get("on", True) is True
        if on and not j.get("settled"):
            raise JobError("この局面の勝敗は、まだ台帳で確定していません")
        job = read_json(d / "job.json")
        job["filed"] = on
        write_json(d / "job.json", job)
        return {"ok": True}


def reimport(jid):
    d = run_dir(jid)
    job = read_json(d / "job.json")
    if state(d, job) in ("running", "importing"):
        raise JobError("実行中です。終わると自動で取り込みます")
    _launch(d, job, "import")
    return {"ok": True}


def reschedule(jid, b):
    with _lock:
        d = run_dir(jid)
        job = read_json(d / "job.json")
        if state(d, job) != "running":
            raise JobError("実行中ではありません")
        try:
            sch = limits.normalize(b)
        except limits.ScheduleError as e:
            raise JobError(str(e)) from None
        if limits.max_threads(sch) > job["max_workers"]:
            raise JobError(f"実行中は、始めたときの最大 {job['max_workers']} 本より増やせません。増やすには、停止してから「再開」で本数を指定してください")
        job["settings"]["schedule"] = sch
        write_json(d / "job.json", job)
        control(d, sch, stop=_stop_flag(d))
        return {"ok": True}
