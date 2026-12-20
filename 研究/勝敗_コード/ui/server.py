"""勝敗研究 UI のサーバ(この PC の中だけ。Python 標準ライブラリだけで動く)。

    python server.py                # 起動すると、ブラウザで http://127.0.0.1:8766/ が開く
    python server.py --no-browser   # ブラウザを開かない

計算は runner.py が切り離して動かすので、このサーバやブラウザを閉じても続く。
"""
import argparse
import datetime
import json
import os
import subprocess
import sys
import time
import threading
import traceback
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlparse

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uilib import estimate, evalmodel, found, ingest, jobs, lean, ledger, limits, paths, query  # noqa: E402
from uilib.board import BadSeq  # noqa: E402

HOST = "127.0.0.1"
CT = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8"}


class ApiError(Exception):
    def __init__(self, msg, status=400):
        super().__init__(msg)
        self.status = status


def clean(s):
    s = "".join(ch for ch in (s or "").lower() if not ch.isspace())
    return "" if s == "-" else s


def with_db(fn):
    if not paths.DB.exists():
        raise ApiError("台帳がまだありません。python rebuild.py で作ってください", 503)
    con = ledger.connect(ro=True)
    try:
        return fn(con)
    finally:
        con.close()


def intq(q, k, d=None):
    v = q.get(k, "")
    if v == "":
        return d
    try:
        return int(v)
    except ValueError:
        raise ApiError(f"{k} は整数で指定してください") from None


def env():
    tot, free = limits.sysinfo.memory()
    own = jobs.running()
    dv = limits.devui_jobs()
    now = datetime.datetime.now()
    m = now.hour * 60 + now.minute
    return {"config": paths.config(), "mem_total": tot, "mem_free": free,
            "own": [{"id": o["id"], "mem": o["mem"], "now": limits.timeline(o["schedule"])[m]} for o in own],
            "devui": [{"id": d["id"], "kind": d["kind"], "now": d["line"][m], "max": d["max"]} for d in dv],
            "cpus": os.cpu_count(), "devui_hours": [max(sum(d["line"][h * 60 + i] for d in dv) for i in range(60)) for h in range(24)],
            "models": jobs.models(), "leaves": jobs.LEAVES, "goals": jobs.GOALS, "tt": jobs.tt_choices(),
            "engine": (paths.engine_dir() / "c_t_outer.exe").exists(), "lean": lean.available()}


def route(method, path, q, body):
    p = [unquote(x) for x in path.strip("/").split("/")][1:]
    if method == "GET":
        if p == ["env"]:
            return env()
        if p == ["overview"]:
            return with_db(query.overview)
        if p == ["pos"]:
            return with_db(lambda c: query.position(c, clean(q.get("seq"))))
        if p == ["list"]:
            f = {"deep": q.get("deep") == "1", "skip4": q.get("skip4") == "1", "nmin": intq(q, "nmin"), "nmax": intq(q, "nmax"), "state": q.get("state", ""), "mark": q.get("mark", ""),
                 "prefix": clean(q.get("prefix"))}
            return with_db(lambda c: query.listing(c, f, max(0, intq(q, "offset", 0)), min(200, max(1, intq(q, "limit", 50)))))
        if p == ["lean"]:
            seq = clean(q.get("seq"))
            return with_db(lambda c: lean.preview(c, seq, query.position(c, seq)["status"]["value"]))
        if p == ["proofs"]:
            return with_db(query.proofs)
        if p == ["jobs"]:
            return jobs.listing()
        if len(p) == 2 and p[0] == "jobs":
            d = jobs.run_dir(p[1])
            return {**jobs.add_settled([jobs.summary(d, full=True)])[0], "found": found.found(d, intq(q, "n"), intq(q, "offset", 0))}
    if method == "POST":
        if p == ["jobs"]:
            return jobs.start(body)
        if p == ["check"]:
            s, mem, why = jobs.precheck(body)
            note = limits.notice(s["schedule"], jobs.running(), time.time() + s["sec"])
            return {"ok": not why, "why": why, "note": note, "mem": mem, "est": [] if s.get("kind") == "lean" else estimate.lines(s)}
        if p == ["eval"]:
            return evalmodel.evaluate(body)
        if len(p) == 3 and p[0] == "jobs":
            if p[2] == "stop":
                return jobs.stop(p[1], body.get("mode", "graceful"))
            if p[2] == "file":
                return jobs.file_done(p[1], body)
            if p[2] == "resume":
                return jobs.resume(p[1], body)
            if p[2] == "import":
                return jobs.reimport(p[1])
            if p[2] == "schedule":
                return jobs.reschedule(p[1], body)
    raise ApiError("not found", 404)


def static_file(path):
    """画面のファイル。盤面の表示は web/public のものをそのまま読む(変更しない)。"""
    path = unquote(path)
    if path in ("", "/"):
        path = "/index.html"
    for pre, base in (("/web/vendor/", paths.WEBPUB / "vendor"), ("/web/research/", paths.WEBPUB / "research"), ("/", paths.STATIC)):
        if path.startswith(pre):
            f = (base / path[len(pre):]).resolve()
            return f if base.resolve() in f.parents and f.is_file() and f.suffix in CT else None


class Handler(BaseHTTPRequestHandler):
    server_version = "shohai-ui/1"

    def log_message(self, fmt, *args):
        pass

    def _send(self, status, data, ctype="application/json; charset=utf-8"):
        if not isinstance(data, bytes):
            data = json.dumps(data, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def _handle(self, method):
        port = self.server.server_address[1]
        ok = {f"127.0.0.1:{port}", f"localhost:{port}"}
        origin = self.headers.get("Origin")
        if self.client_address[0] != HOST or (self.headers.get("Host") or "").lower() not in ok or (origin and origin.split("//")[-1] not in ok):
            return self._send(403, {"error": "この PC の中からの要求だけを受け付けます"})
        u = urlparse(self.path)
        if not u.path.startswith("/api/"):
            f = static_file(u.path) if method == "GET" else None
            return self._send(200, f.read_bytes(), CT[f.suffix]) if f else self._send(404, {"error": "not found"})
        body = {}
        if method == "POST":
            if not (self.headers.get("Content-Type") or "").startswith("application/json"):
                return self._send(415, {"error": "application/json だけ受け付けます"})
            try:
                body = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)) or b"{}")
            except ValueError:
                return self._send(400, {"error": "JSON を読めません"})
            if not isinstance(body, dict):
                return self._send(400, {"error": "JSON の形が違います"})
        try:
            self._send(200, route(method, u.path, {k: v[-1] for k, v in parse_qs(u.query, keep_blank_values=True).items()}, body))
        except ApiError as e:
            self._send(e.status, {"error": str(e)})
        except (BadSeq, jobs.JobError, lean.LeanError, TimeoutError) as e:
            self._send(400, {"error": str(e)})
        except ConnectionError:
            pass
        except Exception as e:
            traceback.print_exc()
            self._send(500, {"error": f"{type(e).__name__}: {e}"})

    def do_GET(self):
        self._handle("GET")

    def do_POST(self):
        self._handle("POST")


class Server(ThreadingHTTPServer):
    allow_reuse_address = False        # 二重に起動したら、はっきり失敗させる
    daemon_threads = True


def main():
    for s in (sys.stdout, sys.stderr):
        if s:
            s.reconfigure(errors="replace")
    ap = argparse.ArgumentParser(description="勝敗研究 UI")
    ap.add_argument("--port", type=int, default=int(paths.config()["port"]))
    ap.add_argument("--no-browser", action="store_true", help="ブラウザを自動で開かない")
    a = ap.parse_args()
    srv = Server((HOST, a.port), Handler)
    if not paths.DB.exists() and not ingest.ui_runs() and not ingest.sources():      # 初めての起動: 空の台帳を作る
        subprocess.run([sys.executable, str(paths.UI / "rebuild.py"), "--fresh"], check=True, stdout=subprocess.DEVNULL)
    if not (paths.engine_dir() / "c_t_outer.exe").exists():
        print("探索器がありません。" + paths.BUILD, flush=True)
    for x in jobs.sweep_all():
        print(f"残っていた葉のプロセスを止めました: {x}", flush=True)
    print(f"勝敗研究 UI: ブラウザで http://{HOST}:{a.port}/ を開いてください  (止めるには Ctrl+C。実行中の計算は止まらない)", flush=True)
    if not a.no_browser and sys.stdout and sys.stdout.isatty():
        threading.Timer(0.5, webbrowser.open, [f"http://{HOST}:{a.port}/"]).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
