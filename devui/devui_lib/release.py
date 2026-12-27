"""リリース(公開するモデル)の管理。

内部では weights/<種類>/<名前> のファイルで管理し、これは git に入れない(weights/.gitignore)。
公開するモデルは「リリース」して、リリース名のコピー weights/release/<種類>/<リリース名><拡張子> を作る。git に入るのはこのコピーだけ。

- コピーは、ファイルの中の表示名(対局画面に出る名前)だけをリリースのときに決めた名前に書き換える。重みそのものは同じ
- 高速版(.fast)は、それだけでリリースできる。元の重みのコピーを weights/release/fast/<リリース名>.bin(元の重みと同じ拡張子)に
  同梱し、.fast の元を指す行(base / base_sha256)をそのコピーに書き換える。元のモデルをリリースしているかどうかには関係しない
- リリース名と表示名は後から変えられる(rename)。前の名前は previous_names に残す
- 一覧は weights/release/releases.json(git で管理する)。内部のモデルとの対応(source)も書く

リリース制より前から git に入っているファイル(weights/alpha/ の 4 つなど)は、今の場所のまま公開を続ける(public_in_place)。
"""
import hashlib
import os
import re
import subprocess
import tempfile
import threading

from . import meta, paths, scan

_lock = threading.Lock()

# 表示名に使える文字。重みファイルの書式で意味を持つ文字(# = コメント、= と : = 区切り)や空白を避ける
DISPLAY_RE = re.compile(r"^[A-Za-z0-9._+\-]+$")
DISPLAY_MAX = {"plane": 31, "fast": 40, "core": 60, "alpha": 60}   # plane は見出しの 32 バイト(終端の 0 を含む)、fast は code/fast_model.hpp の上限


class ReleaseError(Exception):
    pass


def manifest_path():
    return paths.RELEASE / "releases.json"


def load():
    """リリースの一覧(リリースした順)。"""
    m = meta.read_json(manifest_path(), {}) or {}
    return list(m.get("releases") or [])


def _save(entries):
    meta.write_json(manifest_path(), {
        "about": "devui でリリースしたモデルの一覧。path がリリースしたファイル(高速版は weights に同梱した元の重み)、"
                 "source が元にした内部のモデル(git には入れない)。説明は weights/README.md",
        "releases": entries,
    })


def release_path(t, name):
    return paths.RELEASE / t / (name + paths.MODEL_EXT[t])


def _abs(rel):
    """一覧に書いた weights/... のパスを、実際の場所にする(検証用の DEVUI_SANDBOX では weights が別の場所にある)。"""
    return paths.WEIGHTS / rel.split("/", 1)[1] if rel.startswith("weights/") else paths.ROOT / rel


def _rel(p):
    return "weights/" + p.relative_to(paths.WEIGHTS).as_posix()


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def default_display(name):
    """表示名を指定しないときは、リリース名の _ を . に変えたもの(学習のときのモデル名と同じ決め方)。"""
    return name.replace("_", ".")


def display_max(t, weights_ext=None):
    """表示名の長さの上限。高速版は同梱する重みにも同じ名前を入れるので、バイナリの重み(plane など)なら 31 文字まで。"""
    n = DISPLAY_MAX[t]
    return min(n, DISPLAY_MAX["plane"]) if t == "fast" and weights_ext in scan.BIN_MAGIC else n


def public_in_place():
    """リリース制より前から git に入っている、内部のフォルダの重み(リポジトリ直下からのパスの集合)。

    検証用の DEVUI_SANDBOX では重みが別の場所にあるので、調べない。git が無いときも空。
    """
    if paths.SANDBOX:
        return set()
    try:
        r = subprocess.run(["git", "ls-files", "-z", "--", *(f"weights/{t}" for t in paths.LIST_TYPES)], cwd=paths.ROOT,
                           capture_output=True, **({"creationflags": 0x08000000} if os.name == "nt" else {}))   # CREATE_NO_WINDOW
    except OSError:
        return set()
    if r.returncode != 0:
        return set()
    return {p for p in r.stdout.decode("utf-8", "replace").split("\0") if p}


def _files(e):
    """リリース 1 つ分のファイル [(場所, 照合値)]。高速版は同梱した重みを先に"""
    out = [(_abs(e["weights"]["path"]), e["weights"]["sha256"])] if e.get("weights") else []
    return out + [(_abs(e["path"]), e["sha256"])]


def status():
    """内部のモデル ID → リリースの記録(確かめた結果 problem を付ける)。"""
    out = {}
    for e in load():
        e = dict(e)
        problems = []
        for p, h in _files(e):
            if not p.is_file():
                problems.append(f"リリースしたファイル {p.name} がありません")
            elif scan.sha256(p) != h:
                problems.append(f"リリースしたファイル {p.name} の中身が、リリースしたときと違います")
        for s in (e["source"], e["source"].get("base")):
            src = _abs(s["path"]) if s else None
            if src and src.is_file() and scan.sha256(src) != s.get("sha256"):
                problems.append(f"元のモデルのファイル {src.name} が、リリースしたときと違います")
        e["problem"] = "。".join(problems) or None
        out[e["source"]["id"]] = e
    return out


# ---------------------------------------------------------------------------
# ファイルの中身を作る(表示名の書き換え)
# ---------------------------------------------------------------------------
def _set_name(ext, data, dn):
    """重みファイル(.bin = plane / .txt = core・alpha)の中の表示名を書き換える。"""
    if ext in scan.BIN_MAGIC:
        if data[:8] != scan.BIN_MAGIC[ext] or len(data) < 64:
            raise ReleaseError("重みファイルの形式が違います")
        return data[:32] + dn.encode("ascii").ljust(32, b"\0") + data[64:]
    return _replace_keys(data.decode("utf-8"), {"name": dn}, ":").encode("utf-8")


def _replace_keys(text, values, sep):
    """key<sep>value の行を書き換える。どの key もちょうど 1 行ずつあること。改行コードはそのまま残す。"""
    lines = text.splitlines(keepends=True)
    seen = dict.fromkeys(values, 0)
    for i, line in enumerate(lines):
        body = line.rstrip("\r\n")
        code = body.split("#", 1)[0].strip()      # # から後はコメント
        k = code.split(sep, 1)[0].strip()
        if k in values and sep in code:
            seen[k] += 1
            lines[i] = f"{k}{sep}{' ' if sep == ':' else ''}{values[k]}" + line[len(body):]
    bad = [k for k, n in seen.items() if n != 1]
    if bad:
        raise ReleaseError(f"重みファイルの {', '.join(bad)} の行が 1 つではありません")
    return "".join(lines)


def _render(t, name, dn, main, weights=None):
    """リリースするファイルを作る。main = 元のファイルの中身、weights = 高速版のとき (拡張子, 元の重みの中身)。

    返り値: [(場所, 中身)]。高速版は同梱する重みを先にする。
    """
    if t != "fast":
        return [(release_path(t, name), _set_name(paths.MODEL_EXT[t], main, dn))]
    ext, wdata = weights
    wdata = _set_name(ext, wdata, dn)
    wpath = paths.RELEASE / "fast" / (name + ext)
    text = _replace_keys(main.decode("utf-8"), {"name": dn, "base": f"fast/{wpath.name}", "base_sha256": _sha(wdata)}, " ")
    return [(wpath, wdata), (release_path("fast", name), text.encode("utf-8"))]


def _check_name(name, entries, own=None):
    if not meta.NAME_RE.match(name):
        raise ReleaseError("リリース名は半角の英数字と _ で、1〜60 文字にしてください")
    same = next((e for e in entries if e["name"].lower() == name.lower() and e is not own), None)
    if same:
        raise ReleaseError(f"リリース名 {same['name']} は {same['source']['id']} で使っています。別の名前にしてください")


def _check_display(t, dn, weights_ext):
    if not dn or not DISPLAY_RE.match(dn):
        raise ReleaseError("表示名は、半角の英数字と . _ + - で入れてください")
    n = display_max(t, weights_ext)
    if len(dn) > n:
        raise ReleaseError(f"{t} の表示名は {n} 文字までです" + ("(同梱する元の重みにも同じ名前を入れるため)" if t == "fast" else ""))


def _write(outs, old=()):
    """outs を書き出し、old(前のファイル)を消す。全部を一時ファイルに書いて確かめてから置き換える。"""
    mine = {str(o).lower() for o in old}      # Windows では大文字・小文字だけ違う名前は同じファイル
    for p, _ in outs:
        if p.exists() and str(p).lower() not in mine:
            raise ReleaseError(f"同じ名前のファイルがあります: {paths.rel(p)}")
    tmps = []
    try:
        for p, data in outs:
            p.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp = tempfile.mkstemp(dir=p.parent, prefix=".tmp_", suffix=p.suffix)
            with os.fdopen(fd, "wb") as f:
                f.write(data)
            tmps.append(tmp)
        for o in old:   # 名前を変えたとき。前のファイルは消してから置く(大文字・小文字だけ変えたときも、新しい綴りで残るように)
            o.unlink(missing_ok=True)
        for (p, _), tmp in zip(outs, tmps):
            os.replace(tmp, p)
        tmps = []
    finally:
        for tmp in tmps:
            if os.path.exists(tmp):
                os.unlink(tmp)


def _verify(t, outs, dn):
    """書いたファイルを読み直して、表示名と、高速版が同梱の重みを指せていることを確かめる。"""
    main = outs[-1][0]
    got = scan.fast_info(main).get("name") if t == "fast" else scan.weights_name(t, main)
    if got != dn:
        raise ReleaseError(f"リリースしたファイルの表示名を確かめられませんでした({got!r})")
    if t == "fast":
        w, info = outs[0][0], scan.fast_info(main)
        if info.get("base") != f"fast/{w.name}" or info.get("base_sha256") != scan.sha256(w) or scan.weights_name(None, w) != dn:
            raise ReleaseError("高速版に同梱した重みを確かめられませんでした")


def _model(mid):
    for m in scan.models():
        if m["id"] == mid:
            if m["is_release"]:
                raise ReleaseError(f"{mid} は、リリース済みのファイルです")
            return m
    raise ReleaseError(f"モデル {mid} が見つかりません")


# ---------------------------------------------------------------------------
# リリース・名前の変更・取り消し
# ---------------------------------------------------------------------------
def make(b):
    """モデルをリリースする。b: model(内部のモデル ID)、name(リリース名)、display_name(表示名。省略時はリリース名から作る)。"""
    with _lock:
        m = _model(str(b.get("model", "")))
        t = m["type"]
        entries = load()
        mine = next((e for e in entries if e["source"]["id"] == m["id"]), None)
        if mine:
            raise ReleaseError(f"{m['id']} はリリース名 {mine['name']} でリリース済みです(名前は「名前を変える…」で変えられます)")
        name = str(b.get("name", "")).strip()
        _check_name(name, entries)
        src = paths.WEIGHTS / t / os.path.basename(m["abs_path"])
        main = src.read_bytes()
        source = {"id": m["id"], "path": m["path"], "sha256": _sha(main)}
        weights = None
        if t == "fast":
            f = m["fast"] or {}
            bp = paths.WEIGHTS / f.get("base", "")
            if not f.get("base") or not bp.is_file():
                raise ReleaseError(f"高速版の元の重み weights/{f.get('base')} がありません")
            wdata = bp.read_bytes()
            if _sha(wdata) != f.get("base_sha256"):
                raise ReleaseError(f"高速版の元の重み weights/{f['base']} の中身が、高速版を作ったときと違います")
            weights = (bp.suffix, wdata)
            source["base"] = {"id": f.get("base_id"), "path": _rel(bp), "sha256": _sha(wdata)}
        dn = str(b.get("display_name") or "").strip() or default_display(name)
        _check_display(t, dn, weights and weights[0])
        outs = _render(t, name, dn, main, weights)
        _write(outs)
        try:
            _verify(t, outs, dn)
        except ReleaseError:
            for p, _ in outs:
                p.unlink(missing_ok=True)
            raise
        entry = {"name": name, "type": t, "path": _rel(outs[-1][0]), "sha256": _sha(outs[-1][1]), "display_name": dn}
        if t == "fast":
            entry["weights"] = {"path": _rel(outs[0][0]), "sha256": _sha(outs[0][1])}
        entry.update({"source": source, "released": meta.now_iso()})
        entries.append(entry)
        _save(entries)
        return entry


def rename(b):
    """リリース名と表示名を変える。b: name(今のリリース名)、new_name、display_name(省略時は新しいリリース名から作る)。

    リリースしたファイルから作り直すので、内部のモデルのファイルは要らない。前の名前は previous_names に残す。
    """
    with _lock:
        entries = load()
        e = next((x for x in entries if x["name"] == str(b.get("name", ""))), None)
        if not e:
            raise ReleaseError(f"リリース {b.get('name')} が見つかりません")
        t = e["type"]
        new = str(b.get("new_name", "")).strip()
        _check_name(new, entries, own=e)
        old = _files(e)
        for p, h in old:
            if not p.is_file() or scan.sha256(p) != h:
                raise ReleaseError(f"リリースしたファイル {p.name} が無いか、中身がリリースしたときと違うため、名前を変えられません")
        weights = (old[0][0].suffix, old[0][0].read_bytes()) if t == "fast" else None
        dn = str(b.get("display_name") or "").strip() or default_display(new)
        _check_display(t, dn, weights and weights[0])
        if new == e["name"] and dn == e["display_name"]:
            raise ReleaseError("リリース名も表示名も変わっていません")
        outs = _render(t, new, dn, old[-1][0].read_bytes(), weights)
        _write(outs, old=[p for p, _ in old])
        _verify(t, outs, dn)
        if new != e["name"]:
            e["previous_names"] = [*e.get("previous_names", []), e["name"]]
        e.update({"name": new, "path": _rel(outs[-1][0]), "sha256": _sha(outs[-1][1]), "display_name": dn, "renamed": meta.now_iso()})
        if t == "fast":
            e["weights"] = {"path": _rel(outs[0][0]), "sha256": _sha(outs[0][1])}
        _save(entries)
        return e


def cancel(b):
    """リリースを取り消す(リリースしたファイルと一覧の記録を消す)。内部のモデルは変わらない。"""
    with _lock:
        name = str(b.get("name", ""))
        entries = load()
        e = next((x for x in entries if x["name"] == name), None)
        if not e:
            raise ReleaseError(f"リリース {name} が見つかりません")
        for p, _ in _files(e):
            p.unlink(missing_ok=True)
        _save([x for x in entries if x is not e])
        return {"name": name}
