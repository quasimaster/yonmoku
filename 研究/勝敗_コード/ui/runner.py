"""計算 1 件の見張り役。サーバが切り離して起動する(直接は使わない)。

    python runner.py <実行フォルダ> <試行番号> [run|import]

探索器を動かし、終わったら結果を台帳に入れ、閉じた木を検査器にかける。サーバが止まっていても最後まで行う。
"""
import os
import subprocess
import sys
import time
import traceback
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uilib import jobs, limits, orphans, query, update  # noqa: E402
from uilib.limits import sysinfo  # noqa: E402
from uilib.util import now, read_json, write_json  # noqa: E402


def main():
    d, n, mode = Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else "run"
    job = read_json(d / "job.json")
    s, att = job["settings"], job["attempts"][n - 1]
    me = os.getpid()
    rj = {"attempt": n, "runner_pid": me, "runner_ctime": sysinfo.process_create_time(me), "started": now(), "phase": "run"}
    write_json(d / "runner.json", rj)
    log = open(d / "stdout.log", "ab", buffering=0)

    def say(t):
        log.write((t + "\n").encode("utf-8"))
    code, err, late = None, None, False
    if mode == "run":
        say(f"==== 試行 {n} 開始 {now()} ====")
        try:
            if s["use_known"]:
                say(f"台帳の既知の結果 {query.export_known(s['seq'], d / 'known.res')} 局面を渡す")
            cmd = jobs.command(d, s)
            say("$ " + " ".join(cmd))
            p = subprocess.Popen(cmd, cwd=str(d), stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT, creationflags=0x08000000)
            rj.update(child_pid=p.pid, child_ctime=orphans.ctime_of(p), leaf_exe=str(Path(cmd[0]).with_name(orphans.LEAF)))
            write_json(d / "runner.json", rj)
            if (d / "kill.flag").exists():          # 起動の途中で強制終了を頼まれていた
                p.kill()
            end = att["ts"] + att["sec"] + limits.KILL_AFTER
            while code is None:                     # 探索器は自分で時間どおりに止まる。止まらなければここで止める
                try:
                    code = p.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    if time.time() > end:
                        say("時間を過ぎても止まらないので強制終了する")
                        p.kill()
                        late = True
            rj["child_end"] = orphans.filetime_now()
            write_json(d / "runner.json", rj)
            for x in orphans.sweep(d):
                say(f"残っていた葉を止めた: {x}")
        except Exception as e:      # 起動できなかった理由を残す
            err = f"{type(e).__name__}: {e}"
            say(traceback.format_exc())
        say(f"==== 試行 {n} 探索の終わり {now()} 終了コード {code} ====")
    rj["phase"] = "import"
    write_json(d / "runner.json", rj)
    killed = (d / "kill.flag").exists()
    res = None
    for i in range(3):
        try:
            res = update.apply_run(d, say)
            break
        except Exception as e:
            err = f"台帳への取り込みに失敗: {type(e).__name__}: {e}"
            say(traceback.format_exc())
            time.sleep(5)
    if res is not None and (mode == "import" or code == 0 or killed or late):
        err = None
        st = (read_json(d / "status.json") or {}).get("state")
        state = "done" if st == "done" and not (killed or late) else "stopped"
    else:
        state = "error"
        err = err or f"探索器が終了コード {code} で終わりました"
    write_json(d / "exit.json", {"attempt": n, "code": code, "state": state, "ended": now(), "error": err, "ledger": res})
    say(f"台帳: {res}")


if __name__ == "__main__":
    main()
