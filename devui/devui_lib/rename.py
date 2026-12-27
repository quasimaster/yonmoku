"""モデル名(weights/<種類>/<名前> のファイル名)を後から変える。

モデル ID(<種類>-<名前>)とファイルのパスは、対局の記録などのあちこちに書いてある。名前を変えるときは、それを全部まとめて直す:

    weights/<種類>/<名前>.*        ファイル名(中身は変えないので、照合値も中の表示名もそのまま)
    weights/fast/*.fast            元の重みを変えたとき: それを使う高速版の base の行。高速版のファイルの照合値が変わるので、記録の照合値も直す
    weights/release/releases.json  リリースの元のモデル(リリースしたファイルは変わらない)
    devui/meta/                    モデル・教師データ・速さの記録(前の名前はモデルの previous_names に残す)
    devui/config.json              速さの基準のモデル
    devui/runs/*/job.json          処理の設定(ログと、終わった処理のコマンドは当時のまま残す)
    Rating/                        登録簿・台帳・履歴・最新の表・対局の記録(ファイル名と見出し)

このモデルかその高速版を使う処理が動いている間は変えられない。全部のファイルを用意してから置き換え、途中で失敗したら元に戻す。
"""
import importlib.util
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

from . import jobs, meta, paths, release, scan

KEEP = {"internal_name", "display_name", "name", "previous_names", "note", "about", "run_id"}   # ID と偶然同じでも書き換えない項目
WEB_SOURCES = ("code/web", "web/tools", "web/public")      # 対局画面のプログラム。ここにパスが書いてある重みは変えられない


class RenameError(Exception):
    pass


def _rate_module():
    """Rating/rate.py(ファイルの場所と、書き込みの排他に使うロックを共有する)。"""
    spec = importlib.util.spec_from_file_location("yonmoku_rate", paths.RATING / "rate.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


# ---------------------------------------------------------------------------
# 書き換え
# ---------------------------------------------------------------------------
def _swap(v, m):
    """JSON の値の中の、ちょうど一致する文字列(と辞書の鍵)を m で置き換える。"""
    if isinstance(v, dict):
        return {m.get(k, k): (x if k in KEEP else _swap(x, m)) for k, x in v.items()}
    if isinstance(v, list):
        return [_swap(x, m) for x in v]
    return m.get(v, v) if isinstance(v, str) else v


def _swap_text(text, m):
    """文章や CSV の中の、名前・パス・照合値を置き換える。別の名前の一部(plane-ver1 と plane-ver1_s27 など)には当てない。"""
    if not m:
        return text
    pat = "|".join(re.escape(k) for k in sorted(m, key=len, reverse=True))
    return re.sub(rf"(?<![A-Za-z0-9_\-])(?:{pat})(?![A-Za-z0-9_\-])", lambda x: m[x[0]], text)


def _dump(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode("utf-8")      # meta.write_json と同じ書式


def _retry(fn, *a):
    """Windows では、ほかのプログラムが読んでいる間は置き換えられないので、少し待ってやり直す。"""
    for k in range(50):
        try:
            return fn(*a)
        except PermissionError:
            if k == 49:
                raise
            time.sleep(0.1)


def _commit(ops):
    """ops = [(元の場所 / None(新しいファイル), 新しい場所, 中身 / None(名前だけ変える))] を全部行う。失敗したら全部を元に戻す。"""
    tmps, undo, baks = [], [], []
    try:
        for i, (old, new, data) in enumerate(ops):
            tmp = None
            if data is not None:
                new.parent.mkdir(parents=True, exist_ok=True)
                tmp = new.with_name(f".ren-{i}.tmp")
                tmps.append(tmp)
                tmp.write_bytes(data)
        for i, (old, new, data) in enumerate(ops):
            if data is None:
                _retry(os.rename, old, new)
                undo.append((os.rename, new, old))
                continue
            tmp = new.with_name(f".ren-{i}.tmp")
            if old is None:
                _retry(os.replace, tmp, new)
                undo.append((os.unlink, new))
                continue
            bak = old.with_name(f".ren-{i}.bak")
            baks.append(bak)
            if old == new:                       # 読んでいる側から、ファイルが無い瞬間が見えないようにする
                shutil.copy2(old, bak)
                _retry(os.replace, tmp, new)
                undo.append((os.replace, bak, old))
            else:
                _retry(os.replace, old, bak)
                undo.append((os.replace, bak, old))
                _retry(os.replace, tmp, new)
                undo.append((os.unlink, new))
    except BaseException:
        for fn, *a in reversed(undo):
            _retry(fn, *a)      # ここでも失敗したら、残りの控え(.ren-*.bak)は消さずに残す
        _discard(tmps + baks)
        raise
    _discard(baks)


def _discard(files):
    for p in files:
        try:
            p.unlink(missing_ok=True)
        except OSError:
            pass


# ---------------------------------------------------------------------------
# 変えてよいかの検査
# ---------------------------------------------------------------------------
def _web_uses(path):
    """対局画面のプログラムが、このファイルを名前で使っているか。"""
    try:
        r = subprocess.run(["git", "grep", "-lIF", path, "--", *WEB_SOURCES], cwd=paths.ROOT, capture_output=True,
                           encoding="utf-8", errors="replace", **({"creationflags": 0x08000000} if os.name == "nt" else {}))
    except OSError:
        return []
    return r.stdout.split()


def _strings(v):
    if isinstance(v, dict):
        for k, x in v.items():
            yield k
            yield from _strings(x)
    elif isinstance(v, list):
        for x in v:
            yield from _strings(x)
    elif isinstance(v, str):
        yield v


def _job_files(touched):
    """名前の変わるモデルが出てくる処理の [(job.json の場所, 中身, 状態)]。使っている途中のものがあれば止める。"""
    out = []
    for d in sorted(paths.RUNS.iterdir()) if paths.RUNS.exists() else []:
        j = meta.read_json(d / "job.json") if d.is_dir() else None
        if not j or not touched & set(_strings(j.get("settings"))):
            continue
        st, _ = jobs.job_state(d)
        what = f"{jobs.KIND_LABEL.get(j['kind'], j['kind'])}「{j['name'] if len(j['name']) <= 60 else j['name'][:60] + '…'}」"
        if st == "running":      # pending は、起動に失敗したまま残った記録(開始の途中のものは、開始と同じ順番待ちに入っているので見えない)
            raise RenameError(f"実行中の処理({what})が、このモデルかその高速版を使っています。終わってから名前を変えてください")
        if st == "completed" and not j.get("finalized"):
            raise RenameError(f"終わった処理({what})の記録がまだ済んでいません。サーバーを起動し直してから、もう一度試してください")
        if j["kind"] == "selfplay" and st != "completed" and not j.get("discarded"):
            raise RenameError(f"止めている教師データ作成({what})が、このモデルかその高速版を使っています。名前を変えると続きから再開できなくなるので、"
                              "「実行中の処理」で最後まで進めるか、破棄してから変えてください")
        out.append((d / "job.json", j, st))
    return out


def _used_ids(rate):
    """記録に出てくるモデル ID(もうファイルが無いモデルも含む)。小文字にそろえて {小文字: 元の綴り}。"""
    ids = {m["id"] for m in scan.models()} | set(meta.all_model_metas()) | {e["source"]["id"] for e in release.load()}
    ids |= {r["id"] for r in scan._read_csv(rate.MODELS_CSV)} | {r["model"] for r in scan._read_csv(rate.HISTORY_CSV)}
    for f in (paths.RATING / "games").glob("*/*__vs__*.csv"):
        ids |= set(f.stem.split("__vs__"))
    for p in paths.META_SPEED.glob("*.json"):
        ids |= set((meta.read_json(p) or {}).get("models") or {})
    return {i.lower(): i for i in ids}


def _lock(rate, touched):
    """rate.py とのロックを取って返す。対局中の組か、記録中の計測があれば止める(コマンドから動かした計測も分かる)。"""
    held = []
    try:
        for f in sorted(rate.LOCKS_DIR.glob("pair_*.lock")):
            if any(f.stem.endswith(f"__vs__{i}") or f"__{i}__vs__" in f.stem for i in touched):
                lk = rate.FileLock(f.stem)
                if not lk.try_acquire():
                    raise RenameError("このモデルかその高速版が、強さの計測で対局中です。終わってから名前を変えてください")
                held.append(lk)
        rec = rate.FileLock("record")
        for k in range(50):
            if rec.try_acquire():
                held.append(rec)
                return held
            time.sleep(0.2)
        raise RenameError("強さの計測が、結果を記録しているところです。少し待ってから、もう一度試してください")
    except BaseException:
        _unlock(held)
        raise


def _unlock(held):
    for lk in held:
        lk.f.close()


# ---------------------------------------------------------------------------
# 名前の変更
# ---------------------------------------------------------------------------
@jobs._serialized
def rename(b):
    """b: model(モデル ID)、new_name(新しいモデル名。種類は変えられない)。返り値: {id, old_id, fast: 直した高速版の ID}"""
    if paths.SANDBOX and Path(paths.SANDBOX).resolve() not in paths.RATING.parents:
        raise RenameError("検証用のフォルダに Rating の写しが無いので、名前を変えられません(本物の記録を書き換えないため)")
    with release._lock:
        models = scan.models()
        m = next((x for x in models if x["id"] == str(b.get("model", ""))), None)
        if not m:
            raise RenameError(f"モデル {b.get('model')} が見つかりません")
        if m["is_release"]:
            raise RenameError(f"{m['id']} はリリース済みのファイルなので、この操作では名前を変えられません")
        t, old, stem = m["type"], m["id"], str(b.get("new_name", "")).strip()
        if not meta.NAME_RE.match(stem):
            raise RenameError("モデル名は半角の英数字と _ で、1〜60 文字にしてください")
        if stem == m["stem"]:
            raise RenameError("モデル名が変わっていません")
        new, src = scan.model_id(t, stem), Path(m["abs_path"])
        dst = src.with_name(stem + src.suffix)
        path = f"weights/{t}/{dst.name}"
        rate = _rate_module()
        if m["path"] in release.public_in_place() or m["path"] == rate.RANDOM_PATH:
            raise RenameError(f"{old} は今の名前のまま git で公開していて、ほかのプログラムもこの名前で使っているため、変えられません")
        web = _web_uses(m["path"])
        if web:
            raise RenameError(f"{m['path']} は対局画面のプログラム({'、'.join(web)})がこの名前で使っているため、変えられません")
        used = _used_ids(rate).get(new.lower())
        if (used and used != old) or (dst.exists() and stem.lower() != m["stem"].lower()):
            raise RenameError(f"{used or new} は、すでにあるモデルか、記録に残っている前のモデルの名前です。別の名前にしてください")
        if new.lower() in {x.lower() for x in jobs._reserved_names("train")}:
            raise RenameError(f"{new} は、終わっていない学習が使っています。別の名前にしてください")
        children = [x for x in models if x["fast"] and x["fast"]["base_id"] == old]      # このモデルから作った高速版
        touched = {old, *(x["id"] for x in children)}
        job_files = _job_files(touched)
        held = _lock(rate, touched)
        try:
            ops, sha = [(src, dst, None)], {}
            for x in children:
                p = Path(x["abs_path"])
                data = p.read_bytes()
                if x["fast"].get("base") != f"{t}/{src.name}":
                    raise RenameError(f"高速版 {x['id']} の、元の重みの指定(base)を読めません")
                text = release._replace_keys(data.decode("utf-8"), {"base": f"{t}/{dst.name}"}, " ").encode("utf-8")
                sha[release._sha(data)] = release._sha(text)
                ops.append((p, p, text))
            mtimes = {p: p.stat().st_mtime_ns for _, p, d in ops if d is not None}
            names = {old: new, m["path"]: path}
            js = {**names, str(src): str(dst), src.as_posix(): dst.as_posix(), **sha}
            ops += _json_ops(js, old, new, m)
            for p, j, st in job_files:
                j["settings"] = _swap(j["settings"], js)
                if j["kind"] == "train" and j["settings"].get("model_id") == new:
                    j["name"] = j["settings"]["stem"] = stem
                    j["outputs"] = _swap(j.get("outputs"), js)
                if j["kind"] == "speed":
                    j["name"] = "、".join(names.get(x, x) for x in j["name"].split("、"))
                if j["kind"] == "rate" and st != "completed":       # 止めた計測は、新しい名前で再開する
                    j["cmd"] = _swap(j["cmd"], js)
                ops.append((p, p, _dump(j)))
            ops += _rating_ops(rate, names, sha, old, new)
            _commit(ops)
            for p, ns in mtimes.items():      # 作成日時の記録が無い高速版では更新日時を作成日時として出すので、変えない
                os.utime(p, ns=(ns, ns))
        finally:
            _unlock(held)
        return {"id": new, "old_id": old, "fast": [x["id"] for x in children]}


def _json_ops(js, old, new, m):
    """メタ情報・リリースの一覧・速さの基準"""
    ops = []
    for d in (paths.META_MODELS, paths.META_DATASETS, paths.META_SPEED):
        for p in sorted(d.glob("*.json")):
            v = meta.read_json(p)
            if v is None or p == meta.model_meta_path(old):
                continue
            w = _swap(v, js)
            if w != v:
                ops.append((p, p, _dump(w)))
    p = meta.model_meta_path(old)
    v = _swap(meta.read_json(p) or {"id": old, "origin": "existing"}, js)
    stem = new.split("-", 1)[1]
    v["previous_names"] = [x for x in v.get("previous_names", []) if x not in (stem, m["stem"])] + [m["stem"]]      # 前の名前に戻したときは、今の名前を除く
    v["renamed"] = meta.now_iso()
    ops.append((p if p.exists() else None, meta.model_meta_path(new), _dump(v)))
    for p in (release.manifest_path(), paths.CONFIG):
        v = meta.read_json(p)
        w = _swap(v, js)
        if w != v:
            ops.append((p, p, _dump(w)))
    return ops


def _rating_ops(rate, names, sha, old, new):
    """Rating/ の記録。計算はし直さない(値はそのまま)。"""
    ops = []
    text = {**names, **sha, **{a[:16]: b[:16] for a, b in sha.items()}}
    for p in [rate.MODELS_CSV, rate.MATCHES_CSV, rate.HISTORY_CSV, *sorted(paths.RATING.glob("ratings_latest*.md"))]:
        if not p.exists():
            continue
        a = p.read_bytes().decode("utf-8")
        b = _swap_text(a, text)
        if p == rate.MATCHES_CSV:      # 対局の記録のファイル名
            b = b.replace(f"/{old}__vs__", f"/{new}__vs__").replace(f"__vs__{old}.csv", f"__vs__{new}.csv")
        if a != b:
            ops.append((p, p, b.encode("utf-8")))
    for p in sorted((paths.RATING / "games").glob("*/*__vs__*.csv")):
        ab = p.stem.split("__vs__")
        if old not in ab:
            continue
        head, sep, body = p.read_bytes().partition(b"\nopening,")      # 見出しのパスは、打ちかけの記録を再開するときに照合される
        head = _swap_text(head.decode("utf-8"), names).encode("utf-8")
        ops.append((p, p.with_name("__vs__".join(new if x == old else x for x in ab) + ".csv"), head + sep + body))
    return ops
