"""メタ情報(devui/meta/)の読み書き。書き込みは一時ファイル経由で置き換える。"""
import json
import os
import re
import tempfile
from datetime import datetime

from . import paths

NAME_RE = re.compile(r"^[A-Za-z0-9_]{1,60}$")


def now_iso():
    return datetime.now().astimezone().isoformat(timespec="seconds")


def read_json(path, default=None):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return default


def write_json(path, obj):
    path = str(path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".tmp_", suffix=".json")
    with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, ensure_ascii=False, indent=2)
        f.write("\n")
    os.replace(tmp, path)


def dataset_meta_path(name):
    # 名前なしの組(record.csv など)は _noname.json
    return paths.META_DATASETS / f"{name or '_noname'}.json"


def model_meta_path(mid):
    return paths.META_MODELS / f"{mid}.json"


def load_dataset(name):
    return read_json(dataset_meta_path(name))


def load_model(mid):
    return read_json(model_meta_path(mid))


def all_dataset_metas():
    out = {}
    if paths.META_DATASETS.exists():
        for p in paths.META_DATASETS.glob("*.json"):
            m = read_json(p)
            if m is not None:
                out[m.get("name", "")] = m
    return out


def all_model_metas():
    out = {}
    if paths.META_MODELS.exists():
        for p in paths.META_MODELS.glob("*.json"):
            m = read_json(p)
            if m is not None and "id" in m:
                out[m["id"]] = m
    return out


# 画面から入力できる項目(既存データ・既存モデルの「不明」を埋める)。値は文字列のまま保存する。
DATASET_MANUAL_KEYS = ("created", "first_model", "second_model", "openings", "depth", "random", "note")
MODEL_MANUAL_KEYS = ("created", "dataset", "loss", "note")


def save_manual(kind, key, values):
    if kind == "dataset":
        p, keys = dataset_meta_path(key), DATASET_MANUAL_KEYS
        m = read_json(p) or {"name": key, "origin": "existing"}
    else:
        p, keys = model_meta_path(key), MODEL_MANUAL_KEYS
        m = read_json(p) or {"id": key, "origin": "existing"}
    manual = m.get("manual") or {}
    for k in keys:
        if k in values:
            v = str(values[k]).strip()
            if v:
                manual[k] = v
            else:
                manual.pop(k, None)
    m["manual"] = manual
    m["manual_updated"] = now_iso()
    write_json(p, m)
    return m
