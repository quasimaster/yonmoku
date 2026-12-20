"""実行 1 件の見張り役。server.py が切り離したプロセスとして起動する(直接起動はしない)。

    python devui/runner.py <実行フォルダ> <試行番号>

job.json の cmd を子プロセスとして起動し、出力を stdout.log に追記させ、終わったら exit.json に
終了コードと理由を書く。完了なら教師データ・モデルのメタ情報を記録する(サーバーが止まっていても記録される)。
"""
import os
import subprocess
import sys
import time
import traceback
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from devui_lib import jobs, meta, paths, sysinfo  # noqa: E402


def main():
    d = Path(sys.argv[1])
    n = int(sys.argv[2])
    job = meta.read_json(d / "job.json")
    rj = {"attempt": n, "runner_pid": os.getpid(), "runner_ctime": sysinfo.process_create_time(os.getpid()),
          "started": meta.now_iso()}
    meta.write_json(d / "runner.json", rj)
    env = dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
    kw = {}
    if os.name == "nt":
        kw["creationflags"] = 0x08000000   # CREATE_NO_WINDOW
    log = open(d / "stdout.log", "ab")
    log.write(f"==== 試行 {n} 開始 {meta.now_iso()} ====\n".encode("utf-8"))
    log.write(("$ " + " ".join(job["cmd"]) + "\n").encode("utf-8"))
    log.flush()
    try:
        p = subprocess.Popen(job["cmd"], cwd=str(paths.ROOT), stdin=subprocess.DEVNULL, stdout=log,
                             stderr=subprocess.STDOUT, env=env, **kw)
    except OSError as e:
        log.write(f"起動に失敗しました: {e}\n".encode("utf-8"))
        log.close()
        _finish(d, n, None, "error", str(e))
        return
    rj.update(child_pid=p.pid, child_ctime=sysinfo.process_create_time(p.pid))
    meta.write_json(d / "runner.json", rj)
    code = p.wait()
    log.write(f"==== 試行 {n} 終了 {meta.now_iso()} 終了コード {code} ====\n".encode("utf-8"))
    log.close()

    if (d / "kill.flag").exists():
        reason = "killed"
    elif code != 0:
        reason = "error"
    elif job["kind"] == "selfplay":
        tail = _tail(d / "stdout.log")
        if "@@END completed" in tail:
            reason = "completed"
        elif "@@END stopped" in tail:
            reason = "stopped_graceful"
        else:
            reason = "error"
    else:
        reason = "completed"
    _finish(d, n, code, reason, None)


def _tail(p, n=8192):
    with open(p, "rb") as f:
        f.seek(0, 2)
        size = f.tell()
        f.seek(max(0, size - n))
        return f.read().decode("utf-8", "replace")


def _finish(d, n, code, reason, msg):
    job = meta.read_json(d / "job.json")
    for a in job.get("attempts", []):
        if a["n"] == n:
            a.update(ended=meta.now_iso(), ended_ts=time.time(), code=code, reason=reason)
    meta.write_json(d / "job.json", job)
    ex = {"attempt": n, "code": code, "reason": reason, "ended": meta.now_iso()}
    if msg:
        ex["message"] = msg
    meta.write_json(d / "exit.json", ex)
    jobs.remove_merged(d)
    if reason == "completed":
        try:
            jobs.finalize(d)
        except Exception:
            ex.update(reason="finalize_failed", message=traceback.format_exc())
            meta.write_json(d / "exit.json", ex)
            with open(d / "stdout.log", "ab") as f:
                f.write(("完了後の記録に失敗しました:\n" + ex["message"]).encode("utf-8"))


if __name__ == "__main__":
    main()
