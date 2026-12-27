"""立体四目 モデル開発 UI のサーバー(ローカル専用。Python 標準ライブラリだけで動く)。

起動(リポジトリ直下で):
    python devui/server.py            # http://127.0.0.1:8765/ をブラウザで開く
    python devui/server.py --no-browser

計算はしない。設定・起動・表示だけを行う。重い処理は devui/runner.py 経由で切り離したプロセスとして動かすので、
このサーバーやブラウザを閉じても処理は続く。サーバーを起動し直すと devui/runs/ から状況を読み直す。
"""
import argparse
import hashlib
import json
import re
import sys
import threading
import traceback
import webbrowser
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlparse

sys.path.insert(0, str(Path(__file__).resolve().parent))
from devui_lib import jobs, meta, paths, power, release, rename, scan, settings, speed, sysinfo  # noqa: E402

HOST = "127.0.0.1"
DEFAULT_PORT = 8765


def _code_hash():
    """サーバーのプログラム(devui/*.py と devui_lib/*.py)の内容の照合値。"""
    here = Path(__file__).resolve().parent
    h = hashlib.sha256()
    for f in sorted([*here.glob("*.py"), *(here / "devui_lib").glob("*.py")]):
        h.update(f.name.encode() + b"\0" + f.read_bytes() + b"\0")
    return h.hexdigest()


# 画面(static/)は毎回ファイルから読むが、サーバーのプログラムは起動時のまま動く。更新後に再起動しないと
# 新しい画面の指定を古いサーバーが黙って無視し、選んだものと違う条件で動いてしまうので、違いを調べて止める
CODE_HASH = _code_hash()
STALE_MSG = "サーバーのプログラムが更新されています。devui/server.py を再起動し、この画面を再読み込みしてから始めてください"


def code_stale():
    return _code_hash() != CODE_HASH


class ApiError(Exception):
    def __init__(self, msg, status=400):
        super().__init__(msg)
        self.status = status


def models_with_rating_id():
    ms = scan.models()
    reg = scan.ratings()["registry"]
    # random8・random10 …(基準のランダム打ち)は plane-ver0_0_zero と同じファイルを使うので、対応付けから除く
    by_path = {r["path"]: rid for rid, r in reg.items() if not re.fullmatch(r"random\d+", rid)}
    rel = release.status()
    public = release.public_in_place()
    for m in ms:
        m["rating_id"] = by_path.get(m["path"], m["id"])
        m["release"] = rel.get(m["id"])                # リリース済みなら、その記録(リリース名など)
        m["public_in_place"] = m["path"] in public     # リリース制より前から、内部の名前のまま git に入っている
    return ms


def route(method, path, query, body):
    q = {k: v[-1] for k, v in query.items()}
    parts = [unquote(x) for x in path.strip("/").split("/")]
    if parts[0] != "api":
        raise ApiError("not found", 404)
    p = parts[1:]
    if method == "GET":
        if p == ["env"]:
            return {**sysinfo.env(), "code_stale": code_stale(), "cpu_limit": power.cpu_limit()}
        if p == ["settings"]:
            return settings.info()
        if p == ["datasets"]:
            return scan.datasets()
        if p == ["models"]:
            return models_with_rating_id()
        if p == ["ratings"]:
            return scan.ratings()
        if p == ["speed"]:
            return speed.results({m["id"]: scan.sha256(m["abs_path"]) for m in scan.models()})
        if p == ["fast", "presets"]:
            return jobs.fast_presets()
        if p == ["train", "defaults"]:
            return jobs.train_defaults()
        if p == ["openings"]:
            return jobs.openings_info()
        if p == ["jobs"]:
            return jobs.list_jobs()
        if len(p) == 2 and p[0] == "jobs":
            return jobs.job_detail(p[1])
        if len(p) == 3 and p[0] == "jobs" and p[2] == "log":
            return jobs.job_log(p[1], int(q.get("tail", "200")))
        if p == ["estimate", "selfplay"]:
            return jobs.selfplay_estimate(q)
    if method == "POST":
        if p in (["selfplay"], ["train"], ["rate"], ["speed"], ["fast"], ["release"], ["release", "rename"], ["release", "cancel"], ["models", "rename"]) and code_stale():
            raise ApiError(STALE_MSG, 409)
        if p == ["release"]:
            return release.make(body)
        if p == ["release", "rename"]:
            return release.rename(body)
        if p == ["release", "cancel"]:
            return release.cancel(body)
        if p == ["models", "rename"]:
            return rename.rename(body)
        if p == ["selfplay"]:
            return jobs.start_selfplay(body)
        if p == ["train"]:
            return jobs.start_train(body)
        if p == ["rate"]:
            return jobs.start_rate(body)
        if p == ["speed"]:
            return jobs.start_speed(body)
        if p == ["fast"]:
            return jobs.make_fast(body)
        if p == ["check"]:
            return jobs.precheck(body)
        if p == ["settings", "pick-folder"]:
            return {"path": settings.pick_folder()}
        if len(p) == 3 and p[0] == "jobs":
            if p[2] == "stop":
                return jobs.stop_job(p[1], body.get("mode", "graceful"))
            if p[2] == "resume":
                return jobs.resume_job(p[1])
            if p[2] == "schedule":
                return jobs.update_schedule(p[1], body)
            if p[2] == "discard":
                return jobs.discard_job(p[1])
    if method == "PUT" and p == ["settings"]:
        return jobs.set_teacher_dir(body.get("teacher_dir"))
    if method == "PUT" and p == ["cpu-limit"]:
        return power.set_cpu_limit(body.get("percent"))
    if method == "PUT" and len(p) == 3 and p[0] == "meta":
        if p[1] == "datasets":
            name = "" if p[2] == "_noname" else p[2]
            return meta.save_manual("dataset", name, body)
        if p[1] == "models":
            return meta.save_manual("model", p[2], body)
    raise ApiError("not found", 404)


class Handler(BaseHTTPRequestHandler):
    server_version = "devui/1"

    def log_message(self, fmt, *args):   # アクセスログは出さない(2 秒ごとの問い合わせで埋まるため)
        pass

    def handle(self):
        try:
            super().handle()
        except ConnectionError:   # 要求を読み終わる前に、ブラウザが接続を切った
            pass

    def _host_ok(self):
        # 別のサイトから名前解決を使って届く要求を拒否する(localhost / 127.0.0.1 だけ受け付ける)
        host = (self.headers.get("Host") or "").lower()
        port = self.server.server_address[1]
        return host in (f"127.0.0.1:{port}", f"localhost:{port}")

    def _send(self, status, data, ctype="application/json; charset=utf-8"):
        if not isinstance(data, (bytes, bytearray)):
            data = json.dumps(data, ensure_ascii=False).encode("utf-8")
        try:
            self.send_response(status)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)
        except ConnectionError:   # 再読み込みなどで、ブラウザが応答を待たずに接続を切った。送る相手がいないだけなので何もしない
            self.close_connection = True

    def _handle(self, method):
        if not self._host_ok():
            return self._send(HTTPStatus.FORBIDDEN, {"error": "localhost 以外からの要求は受け付けません"})
        u = urlparse(self.path)
        if not u.path.startswith("/api/"):
            if method != "GET":
                return self._send(HTTPStatus.METHOD_NOT_ALLOWED, {"error": "method"})
            return self._static(u.path)
        body = {}
        if method in ("POST", "PUT"):
            if not (self.headers.get("Content-Type") or "").startswith("application/json"):
                return self._send(HTTPStatus.UNSUPPORTED_MEDIA_TYPE, {"error": "application/json だけ受け付けます"})
            n = int(self.headers.get("Content-Length") or 0)
            try:
                body = json.loads(self.rfile.read(n) or b"{}")
            except json.JSONDecodeError:
                return self._send(HTTPStatus.BAD_REQUEST, {"error": "JSON を読めません"})
        try:
            res = route(method, u.path, parse_qs(u.query), body)
            self._send(HTTPStatus.OK, res)
        except (ApiError, jobs.JobError, settings.SettingsError, release.ReleaseError, rename.RenameError, power.PowerError) as e:
            self._send(getattr(e, "status", 400), {"error": str(e)})
        except Exception as e:   # 予期しない失敗は理由を画面に出す
            traceback.print_exc()
            self._send(HTTPStatus.INTERNAL_SERVER_ERROR, {"error": f"{type(e).__name__}: {e}"})

    def _static(self, path):
        if path in ("", "/"):
            path = "/index.html"
        f = (paths.STATIC / path.lstrip("/")).resolve()
        if paths.STATIC.resolve() not in f.parents or not f.is_file():
            return self._send(HTTPStatus.NOT_FOUND, {"error": "not found"})
        ctype = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8",
                 ".css": "text/css; charset=utf-8"}.get(f.suffix, "application/octet-stream")
        self._send(HTTPStatus.OK, f.read_bytes(), ctype)

    def do_GET(self):
        self._handle("GET")

    def do_POST(self):
        self._handle("POST")

    def do_PUT(self):
        self._handle("PUT")


def main():
    try:
        sys.stdout.reconfigure(errors="replace")
    except AttributeError:
        pass
    ap = argparse.ArgumentParser(description="立体四目 モデル開発 UI")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    ap.add_argument("--no-browser", action="store_true", help="ブラウザを自動で開かない")
    args = ap.parse_args()
    for d in (paths.RUNS, paths.META_DATASETS, paths.META_MODELS, paths.META_SPEED, paths.BIN):
        d.mkdir(parents=True, exist_ok=True)
    jobs.startup()
    srv = ThreadingHTTPServer((HOST, args.port), Handler)
    url = f"http://{HOST}:{args.port}/"
    print(f"モデル開発 UI: {url}  (止めるには Ctrl+C。実行中の処理は止まらない)", flush=True)
    if not args.no_browser:
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
