"""教師データ・モデル・レーティングの読み取り(読むだけ。何も書き換えない。行数のキャッシュだけ runs/ に置く)。"""
import csv
import hashlib
import re
import threading
from datetime import datetime
from pathlib import Path

from . import fast, meta, paths, settings

_lock = threading.Lock()

# ---------------------------------------------------------------------------
# 行数(キャッシュ付き)
# ---------------------------------------------------------------------------
_cache = None


def _load_cache():
    global _cache
    if _cache is None:
        _cache = meta.read_json(paths.CACHE, {}) or {}
    return _cache


def _file_info(p):
    """(行数, 1 行目の列数)。サイズと更新時刻が同じならキャッシュを使う。"""
    st = p.stat()
    key = str(p)
    with _lock:
        c = _load_cache()
        e = c.get(key)
        if e and e["size"] == st.st_size and e["mtime"] == st.st_mtime_ns:
            return e["lines"], e["cols"]
    lines, last, cols = 0, b"\n", None
    with open(p, "rb") as f:
        first = f.readline()
        if first:
            cols = len([x for x in first.strip().split(b",") if x != b""])
            f.seek(0)
        for b in iter(lambda: f.read(1 << 22), b""):
            lines += b.count(b"\n")
            last = b[-1:]
    if st.st_size and last != b"\n":
        lines += 1
    with _lock:
        c = _load_cache()
        c[key] = {"size": st.st_size, "mtime": st.st_mtime_ns, "lines": lines, "cols": cols}
        meta.write_json(paths.CACHE, c)
    return lines, cols


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def _mtime_iso(p):
    return datetime.fromtimestamp(p.stat().st_mtime).astimezone().isoformat(timespec="seconds")


# ---------------------------------------------------------------------------
# 教師データ
# ---------------------------------------------------------------------------
KINDS = ("record", "first_evaluate", "second_evaluate")
_DS_RE = re.compile(r"^(record|first_evaluate|second_evaluate)(?:_(.+))?\.csv$")


def dataset_files(name, folder=None):
    folder = folder or settings.teacher_dir()
    suf = f"_{name}" if name else ""
    return {k: folder / f"{k}{suf}.csv" for k in KINDS}


def training_datasets(m):
    """モデルのメタ情報から (学習に使った教師データの名前のリスト, 記録 / 手入力 / None)。名前なしの組は ""。"""
    tr = m.get("training") or {}
    if tr.get("datasets"):
        return [d["name"] for d in tr["datasets"]], "記録"
    if tr.get("dataset") is not None:          # 教師データが 1 つだけだったころの記録
        return [tr["dataset"]], "記録"
    man = (m.get("manual") or {}).get("dataset")
    if man:
        return ["" if x == "(名前なし)" else x for x in (s.strip() for s in re.split(r"[,、+]", man)) if x], "手入力"
    return [], None


def datasets():
    names = set()
    folder = settings.teacher_dir()      # 途中で設定が変わっても混ざらないように、最初に 1 回だけ読む
    if folder.is_dir():
        for p in folder.iterdir():
            m = _DS_RE.match(p.name)
            if m and p.is_file():
                names.add(m.group(2) or "")
    metas = meta.all_dataset_metas()
    names |= {n for n, m in metas.items() if m.get("origin") == "devui"}
    models_by_ds = {}
    for mid, m in meta.all_model_metas().items():
        for ds in set(training_datasets(m)[0]):
            models_by_ds.setdefault(ds, []).append(mid)
    out = []
    for name in sorted(names):
        files = dataset_files(name, folder)
        info = {}
        size = 0
        newest = None
        for k, p in files.items():
            if p.exists():
                lines, cols = _file_info(p)
                info[k] = {"lines": lines, "cols": cols, "size": p.stat().st_size}
                size += p.stat().st_size
                newest = max(newest or 0, p.stat().st_mtime)
            else:
                info[k] = None
        missing = [k for k in KINDS if info[k] is None]
        counts = {info[k]["lines"] for k in KINDS if info[k]}
        notes = []
        if missing:
            status = "欠け"
        elif len(counts) != 1:
            status = "行数不一致"
        elif counts == {0}:
            status = "空"
        else:
            status = "正常"
        rec = info.get("record")
        if rec and rec["cols"] and rec["cols"] != 64:
            notes.append(f"record の列数 {rec['cols']}")
        m = metas.get(name) or {}
        created = m.get("completed") or m.get("created")
        created_kind = "記録"
        if not created and (m.get("manual") or {}).get("created"):
            created, created_kind = m["manual"]["created"], "手入力"
        if not created and newest:
            created = datetime.fromtimestamp(newest).astimezone().isoformat(timespec="seconds")
            created_kind = "ファイル更新日時"
        out.append({
            "name": name,
            "status": status,
            "games": rec["lines"] if rec else None,
            "lines": {k: (info[k]["lines"] if info[k] else None) for k in KINDS},
            "files": {k: str(p) for k, p in files.items()},
            "size": size,
            "created": created,
            "created_kind": created_kind,
            "notes": notes,
            "meta": m or None,
            "trained_models": sorted(models_by_ds.get(name, [])),
        })
    return out


def dataset_by_name(name):
    for d in datasets():
        if d["name"] == name:
            return d
    return None


# ---------------------------------------------------------------------------
# モデル
# ---------------------------------------------------------------------------
_LOSS_RE = re.compile(r"^#\s*loss\s+(\w+\.bucket\d)\s*\(turn\s*([\d~ ]+)\)\s*=\s*([-\d.eE+]+)")


def fast_info(p):
    """高速版(.fast)の中身を辞書で返す(形式は code/fast_model.hpp)。読めない行は無視する(厳しい検査は C++ 側)。"""
    out = {}
    with open(p, encoding="utf-8", errors="replace") as f:
        for line in f:
            k, _, v = line.split("#", 1)[0].strip().partition(" ")
            if k and k != "sigma":
                out[k] = v
    b = out.get("base", "").split("/")
    out["base_id"] = model_id(b[0], Path(b[1]).stem) if len(b) == 2 else None
    out["preset"] = fast.preset_key(out, lambda st: ",".join(f"{a}:{d}" for a, d in st))
    return out


BIN_MAGIC = {".bin": b"YONPLANE", ".stick": b"YONSTICK"}   # バイナリの重みの先頭 8 バイト。どちらも 32〜63 バイト目が表示名


def _weights_info(t, p):
    name, loss = None, {}
    if t == "fast":
        return fast_info(p).get("name"), loss
    magic = BIN_MAGIC.get(Path(p).suffix)
    if magic:
        with open(p, "rb") as f:
            h = f.read(64)
        if h[:8] == magic:
            name = h[32:64].split(b"\0", 1)[0].decode("ascii", "replace")
    else:
        with open(p, encoding="utf-8", errors="replace") as f:
            for line in f:
                if line.startswith("name:"):
                    name = line[5:].strip()
                m = _LOSS_RE.match(line)
                if m:
                    loss[m.group(1)] = float(m.group(3))
    return name, loss


def weights_name(t, p):
    """重みファイルの中の表示名(対局画面に出る名前)。"""
    return _weights_info(t, p)[0]


def model_id(t, stem):
    return f"{t}-{stem}"


def _own_releases():
    """この PC に元のモデルがあるリリースのファイル。元のモデルのほうを一覧に出すので、二重に出さない。"""
    entries = (meta.read_json(paths.RELEASE / "releases.json", {}) or {}).get("releases") or []
    return {paths.WEIGHTS / e["path"].split("/", 1)[1] for e in entries if (paths.WEIGHTS / e["source"]["path"].split("/", 1)[1]).is_file()}


def models():
    metas = meta.all_model_metas()
    out = []
    # (種類, フォルダ, 拡張子, 名前の頭, リリース済みのファイルか)。名前は rate.py の id(weights/ からのパスをつないだもの)と同じにする
    places = [(t, paths.WEIGHTS / t, paths.MODEL_EXT[t], t, False) for t in paths.LIST_TYPES]
    places += [(t, paths.RELEASE / t, ext, f"release-{t}", True) for t, ext in paths.RELEASE_EXT.items()]
    own = _own_releases()
    for t, d, ext, prefix, is_release in places:
        if not d.exists():
            continue
        for p in sorted(d.glob("*" + ext)):
            if is_release and p in own:
                continue
            mid = model_id(prefix, p.stem)
            name, loss = _weights_info(t, p)
            m = metas.get(mid) or {}
            created, ck = m.get("created"), "記録"
            if not created and (m.get("manual") or {}).get("created"):
                created, ck = m["manual"]["created"], "手入力"
            if not created:
                created, ck = _mtime_iso(p), "ファイル更新日時"
            tr = m.get("training") or {}
            ds_names, ds_kind = training_datasets(m)
            loss_src = None
            if tr.get("loss"):
                loss_src = "記録"
            elif loss:
                loss_src = "重みファイルのコメント"
            elif (m.get("manual") or {}).get("loss"):
                loss_src = "手入力"
            out.append({
                "id": mid, "type": t, "path": "weights/" + p.relative_to(paths.WEIGHTS).as_posix(), "abs_path": str(p),
                "is_release": is_release,
                "stem": p.stem, "internal_name": name,
                "created": created, "created_kind": ck,
                "datasets": ds_names, "dataset_kind": ds_kind,
                "loss": tr.get("loss") or loss or (m.get("manual") or {}).get("loss"),
                "loss_kind": loss_src,
                "size": p.stat().st_size,
                "meta": m or None,
                "fast": fast_info(p) if t == "fast" else None,
            })
    return out


# ---------------------------------------------------------------------------
# レーティング(Rating/ の記録をそのまま読む。計算はしない)
# ---------------------------------------------------------------------------
def _read_csv(p):
    if not p.exists():
        return []
    with open(p, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def _abd(s):
    try:
        a, b, d = (int(x) for x in s.split("-"))
        return a, b, d
    except Exception:
        return None


STANDARD_COND = "L8_S35_open4-2925"   # 標準の対局条件(Rating/rate.py を引数なしで動かしたときの条件名)
RATE_OPEN_MOVES = (3, 4, 5)            # 強さの計測で選べる定跡の手数(Rating/rate.py の OPEN_MOVES_CHOICES と同じ)
_rate_open_cache = {}


def rate_openings():
    """強さの計測で選べる定跡。[{moves: 手数, count: 初期局面の数}](ファイルが無い手数は出さない)"""
    out = []
    for n in RATE_OPEN_MOVES:
        p = paths.OPENINGS_DIR / f"unique_openings_{n}.txt"
        if not p.exists():
            continue
        key = (str(p), p.stat().st_mtime_ns)
        if key not in _rate_open_cache:
            with open(p, encoding="utf-8") as f:
                _rate_open_cache[key] = sum(1 for line in f if line.lstrip().startswith("{{"))
        out.append({"moves": n, "count": _rate_open_cache[key]})
    return out


def cond_key(c):
    """条件の並び順。標準を先頭に、あとは読む手数・全読みを始める手・定跡の数の順"""
    m = re.match(r"^L(\d+)_S(\d+)_open(\d+)-(\d+)$", c)
    return (c != STANDARD_COND, 0, *(int(x) for x in m.groups())) if m else (True, 1, c)


def _elo(r):
    """Elo。対局をたどってもランダム打ち(= 0)につながらないモデルは空欄で、None にする。"""
    v = r["elo(random8=0)"]
    return float(v) if v else None


def ratings():
    hist = _read_csv(paths.RATING / "ratings_history.csv")
    matches = _read_csv(paths.RATING / "matches.csv")
    registry = _read_csv(paths.RATING / "models.csv")
    conds = {r["condition"] for r in hist} | {r["condition"] for r in matches}
    gdir = paths.RATING / "games"
    if gdir.exists():
        conds |= {p.name for p in gdir.iterdir() if p.is_dir()}
    conds = sorted(conds, key=cond_key)
    by_cond = {}
    for c in conds:
        rows = [r for r in hist if r["condition"] == c]
        latest_time = max((r["computed"] for r in rows), default=None)
        table = []
        for r in rows:
            if r["computed"] == latest_time:
                table.append({
                    "model": r["model"], "mu": float(r["mu"]), "sigma": float(r["sigma"]),
                    "conservative": float(r["conservative(mu-3sigma)"]), "elo": _elo(r),
                    "games": int(r["games"]), "draw_prob": r.get("draw_prob"),
                })
        table.sort(key=lambda x: -x["conservative"])
        history = {}
        for r in rows:
            history.setdefault(r["model"], []).append({
                "computed": r["computed"], "mu": float(r["mu"]), "sigma": float(r["sigma"]),
                "conservative": float(r["conservative(mu-3sigma)"]), "elo": _elo(r),
                "games": int(r["games"]), "trigger": r.get("trigger"),
            })
        # 組み合わせごとの最新の行(同じ組が複数あれば後のもの)
        pair = {}
        for r in matches:
            if r["condition"] == c:
                pair[(r["A"], r["B"])] = r
        vs = {}
        for (a, b), r in pair.items():
            af, bf = _abd(r["A_first(A-B-D)"]), _abd(r["B_first(A-B-D)"])
            if not af or not bf:
                continue
            # A から見た (勝, 負, 分)
            vs.setdefault(a, []).append({"opponent": b, "first": list(af), "second": list(bf),
                                          "completed": r["completed"], "file": r["file"]})
            vs.setdefault(b, []).append({"opponent": a, "first": [bf[1], bf[0], bf[2]],
                                          "second": [af[1], af[0], af[2]],
                                          "completed": r["completed"], "file": r["file"]})
        by_cond[c] = {"latest_computed": latest_time, "table": table, "history": history, "vs": vs}
    return {"conditions": conds, "standard": STANDARD_COND, "by_condition": by_cond, "open_choices": rate_openings(),
            "registry": {r["id"]: r for r in registry}}
