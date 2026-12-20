"""Lean の検証 1 件の本体。runner.py が起動する(直接は使わない)。

    python leanrun.py <実行フォルダ>

合格は 1 件ごとに lean.res に足すので、途中で止めても失わない。再開すると、済んだ局面は飛ばす。
"""
import datetime
import sys
import threading
import time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uilib import jobs, lean, ledger, limits  # noqa: E402
from uilib.board import canon, play  # noqa: E402
from uilib.util import read_json, write_json  # noqa: E402


class Stop(Exception):
    """止める合図か時間切れ。"""


class Run:
    def __init__(self, d):
        self.d, self.job = d, read_json(d / "job.json")
        self.s = self.job["settings"]
        self.t0, self.end = time.time(), self.job["attempts"][-1]["ts"] + self.s["sec"]
        self.ck = lean.ready()
        self.lock, self.cv = threading.RLock(), threading.Condition()
        self.servers, self.why, self.current = {}, None, {}
        self.todo, self.active = [], 0
        self.st = {"state": "running", "verdict": "", "leaves_total": 0, "leaves_done": 0, "leaves_split": 0, "skipped": 0, "spent": 0.0}

    def say(self, t):
        print(f"{time.strftime('%m-%d %H:%M:%S')} [{time.time() - self.t0:.0f}s] {t}", flush=True)

    def status(self, **kw):
        with self.lock:
            self.st.update(kw)
            write_json(self.d / "status.json", {**self.st, "elapsed": round(time.time() - self.t0, 1), "workers_active": self.active, "current": sorted(self.current.values()),
                                                "updated": time.time()})

    def target(self):
        """今動かしてよい本数。"""
        job = read_json(self.d / "job.json") or self.job
        return min(limits.schedule.target_at(job["settings"]["schedule"], datetime.datetime.now()), job.get("max_workers") or 1)

    def over(self):
        if self.why is None:
            if time.time() > self.end:
                self.why = "TIMEOUT"
            elif jobs._stop_flag(self.d):
                self.why = "STOPPED"
        return self.why

    def call(self, name, make, data, sec, body=lambda s: 0):
        """スレッドごとに 1 つずつ起動してある外のプログラムに頼む。時間切れや停止のときは、そのプログラムを止める(次に頼むとき起動し直す)。"""
        k = threading.get_ident(), name
        with self.lock:
            sv = self.servers.get(k)
            if sv is None:
                sv = self.servers[k] = make()
        out = []
        th = threading.Thread(target=lambda: out.append(sv.ask(data, body)), daemon=True)
        t = time.time()
        th.start()
        while th.is_alive():
            if self.over() or time.time() - t > sec:
                sv.kill()
            th.join(0.05)
        if not out or not out[0][0]:
            sv.kill()
            with self.lock:
                self.servers.pop(k, None)
        if self.why:
            raise Stop
        return out[0] if out else ("", b"")

    def close(self):
        with self.lock:
            for sv in self.servers.values():
                sv.kill()
            self.servers.clear()

    def check(self, goal, seq, cert, asm=b""):
        """Lean の検査器に通す。合格なら None、不合格なら理由。"""
        ans, _ = self.call("check", lean.check_server, f"{goal} {seq or '-'} {len(cert)} {len(asm)}\n".encode("ascii") + cert + asm, 3600)
        return None if ans == lean.checked_line(goal, seq) else ans or "検査器が途中で終わった"

    def record(self, goal, seq, kind, rows, sec, cert):
        line = f"L {goal} {seq or '-'} {kind} {rows} {sec:.2f} {lean.sha(cert)} {self.ck} {int(time.time())}\n"
        with self.lock, open(self.d / lean.RES, "ab") as f:
            f.write(line.encode("ascii"))

    def verify(self, goal, seq, hint, eng, k=1):
        """1 局面。戻り値 ("OK"|"NG"|"WRONG"|そのほか, 根の手 or None)。"""
        t = time.time()
        solve, take = max(30, hint * 4) * k, max(120, hint * 4) * k
        ans, cert = self.call("cert", lean.cert_server, f"{seq or '-'} {goal} {solve:.0f} {take:.0f} {eng}\n".encode("ascii"), solve + take + 120, lean.cert_size)
        x = ans.split()
        if len(x) != 6 or x[0] != "OK":
            self.say(f"{seq} 証明書を作れない: {ans or '探索器が途中で終わった'}")
            return (x[0] if len(x) == 6 else "CRASH"), (x[5] if len(x) == 6 and x[5] != "-" else None)
        t1 = time.time()
        ng = self.check(goal, seq, cert)
        if ng:
            self.say(f"{seq} Lean の検査に不合格: {ng}")
            (self.d / "不合格").mkdir(exist_ok=True)
            (self.d / "不合格" / f"{goal}_{seq or 'root'}.bin").write_bytes(cert)
            return "NG", None
        self.record(goal, seq, "leaf", x[3], time.time() - t, cert)
        self.say(f"{seq} 合格(全体 {time.time() - t:.1f} 秒。解く {x[1]}、書き出す {x[2]}、検査 {time.time() - t1:.1f}。{int(x[3]):,} 行、{len(cert) / 2 ** 20:.1f} MB)")
        return "OK", None

    # ---- 仕事の配り方 ----
    def pool(self, work):
        """todo が空になり、動いている仕事も無くなるまで、決められた本数で進める。"""
        n = self.job.get("max_workers") or 1
        err = []

        def loop():
            while True:
                with self.cv:
                    while True:
                        if err or self.over() or not self.todo and not self.active:
                            self.cv.notify_all()
                            return
                        if self.todo and self.active < self.target():
                            break
                        self.cv.wait(1)
                    x = self.todo.pop()
                    self.active += 1
                    self.current[threading.get_ident()] = x[1] or "-"
                try:
                    work(x)
                except Stop:
                    pass
                except Exception as e:
                    err.append(e)
                finally:
                    with self.cv:
                        self.active -= 1
                        self.current.pop(threading.get_ident(), None)
                        self.cv.notify_all()

        def safe():
            try:
                loop()
            except Exception as e:
                err.append(e)
        ths = [threading.Thread(target=safe) for _ in range(n)]
        for t in ths:
            t.start()
        while any(t.is_alive() for t in ths):
            self.status()
            time.sleep(1)
        if err:
            raise err[0]
        if self.why:
            raise Stop

    # ---- 根元の検証 ----
    def replay(self, plan):
        """前の試行で分けた末端を、同じように分ける(もう一度解いて確かめる時間を省く)。行: 手順 分け方(r=台帳から *=全部の手 手の番号)。"""
        try:
            rows = [x.split() for x in (self.d / "split.txt").read_text(encoding="ascii").splitlines()]
        except FileNotFoundError:
            return
        for s, how in rows:
            k = canon(*play(s))[0]
            if (plan.node.get(k) or "-")[0] != "leaf":
                continue
            if how == "r":
                plan.replan(k, s)
            else:
                plan.split(k, s, None if how == "*" else how)

    def root(self):
        goal, seq = (1 if self.s["goal"] == "black" else 0), self.s["seq"]
        b, w = play(seq)
        con = ledger.connect(ro=True)
        try:
            plan, _ = lean.make_plan(con, seq, goal)
        finally:
            con.close()
        key = canon(b, w)[0]
        if (goal, key) in plan.done:
            self.say("この局面は検証済みです")
            return "LEAN_OK"
        self.replay(plan)
        lv = plan.leaves(b, w)
        self.say(f"証明に使う末端 {len(lv)} 個を検証する(ほかに検証済み {sum(x[3][0] == 'pass' for x in plan.walk(b, w))} 個)")
        self.status(leaves_total=len(lv))
        self.todo = sorted(((*x, 0) for x in lv), key=lambda x: x[1], reverse=True)      # 手順の順(近い局面を続けて解くと、探索器の表が使い回せて速い)
        bad = []

        def work(x):
            k, s, t, eng, tries = x
            r, mv = self.verify(goal, s, t, eng ^ tries & 1, 4 ** (tries // 2))      # 元と同じ設定、もう一方の設定、の順に試す
            with self.cv:
                self.st["spent"] = round(self.st["spent"] + t, 1)
                if r == "OK":
                    plan.done[goal, k] = s
                    self.st["leaves_done"] += 1
                elif r in ("NG", "WRONG"):
                    bad.append((s, r))
                    self.todo.clear()
                elif tries == 0 and r == "UNSOLVED":                # もう一方の設定で、ほかを解いて表が温まったあとに
                    self.todo.insert(0, (k, s, t, eng, 1))
                else:
                    black = len(s) % 2 == 0
                    new = None if tries > 1 else plan.replan(k, s)
                    if new is None and black == (goal == 1) and mv is None:     # 示す側の手番で、手が分からない: 時間を延ばす
                        if tries >= 5:
                            raise lean.LeanError(f"末端 {s} を解き直せませんでした({r})")
                        self.todo.insert(0, (k, s, t, eng, tries + 1))
                        return
                    how = "r"
                    if new is None:
                        how = mv if black == (goal == 1) else "*"
                        new = plan.split(k, s, None if how == "*" else how)
                    with open(self.d / "split.txt", "a", encoding="ascii", newline="\n") as f:
                        f.write(f"{s} {how}\n")
                    queued = {q[0] for q in self.todo} | busy
                    add = [kk for kk in dict.fromkeys(new) if plan.node[kk][0] == "leaf" and (goal, kk) not in plan.done and kk not in queued]
                    self.st["leaves_split"] += 1
                    self.st["leaves_total"] += len(add) - 1
                    self.todo += [(kk, plan.node[kk][1], plan.node[kk][2], plan.node[kk][3], 0) for kk in add]
                    self.say(f"{s} を先の局面 {len(add)} 個に分ける")

        busy = set()

        def tracked(x):
            with self.cv:
                busy.add(x[0])
            try:
                work(x)
            finally:
                with self.cv:
                    busy.discard(x[0])
        self.pool(tracked)
        if bad:
            self.say(f"食い違い: {bad}")
            self.status(bad=[{"seq": s, "why": r} for s, r in bad])
            return "LEAN_NG"
        if (goal, key) in plan.done:
            return "LEAN_OK"
        t = time.time()
        cert, asm = lean.join_cert(plan, seq)
        lst = "".join(f"{goal} {s or '-'}\n" for s in asm).encode("ascii")
        (self.d / "join.cert").write_bytes(cert)            # つなぎの証明書は小さいので残す
        (self.d / "join.txt").write_bytes(lst)
        ng = self.check(goal, seq, cert, lst)
        if ng:
            self.say(f"つながりの検査に不合格: {ng}")
            return "LEAN_NG"
        self.record(goal, seq, "join", len(cert), time.time() - t, cert)
        self.say(f"根元 {seq or '-'} 合格(検証済みの局面 {len(asm)} 個をつないだ。証明書 {len(cert):,} バイト、{time.time() - t:.1f} 秒)")
        return "LEAN_OK"

    # ---- 抜き取り検査 ----
    def sample(self):
        f = self.d / "sample.json"
        xs = read_json(f)
        if xs is None:
            con = ledger.connect(ro=True)
            try:
                xs, pool = lean.sample(con, self.s["count"], self.s["limit"], self.s.get("run"))
            finally:
                con.close()
            write_json(f, xs)
            self.say(f"{pool:,} 局面から無作為に {len(xs)} 個を選んだ")
        if not xs:
            raise lean.LeanError("検査できる局面がありません(解けた局面が無いか、すべて検証済みです)")
        mine = {(g, s) for g, s, _, _ in lean.read_res(self.d / lean.RES)}
        left = [x for x in xs if (x[0], x[1]) not in mine]
        self.status(leaves_total=len(xs), leaves_done=len(xs) - len(left))
        self.todo = [tuple(x) for x in left]
        bad = []

        def work(x):
            r, _ = self.verify(*x)
            if r == "UNSOLVED":
                r, _ = self.verify(*x[:3], x[3] ^ 1)
            with self.cv:
                if r == "OK":
                    self.st["leaves_done"] += 1
                elif r in ("NG", "WRONG"):
                    bad.append((x[1], r))
                else:
                    self.st["skipped"] += 1
        self.pool(work)
        if bad:
            self.status(bad=[{"seq": s, "why": r} for s, r in bad])
        return "LEAN_NG" if bad else "SAMPLE_OK"


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    d = Path(sys.argv[1])
    tied = lean.tie_self()      # noqa: F841  (持っている間だけ有効)
    r = None
    try:
        r = Run(d)
        r.status()
        v = r.root() if r.s["mode"] == "root" else r.sample()
        r.say(f"終わり: {jobs.VERDICT[v]}")
        r.status(state="done", verdict=v)
    except Stop:
        r.say("途中で止めた")
        r.status(state="stopped", verdict=r.why)
    except lean.LeanError as e:
        if r:
            r.close()
        print(f"できません: {e}", flush=True)
        if r:
            r.status(state="done", verdict="LEAN_STUCK", message=str(e))
        else:
            write_json(d / "status.json", {"state": "done", "verdict": "LEAN_STUCK", "message": str(e), "elapsed": 0, "updated": time.time()})


if __name__ == "__main__":
    main()
