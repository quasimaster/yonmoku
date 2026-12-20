import json
import os
import time


def read_json(p, d=None):
    for i in range(5):
        try:
            with open(p, encoding="utf-8") as f:
                return json.load(f)
        except FileNotFoundError:
            return d
        except (json.JSONDecodeError, PermissionError):     # 置き換えの瞬間
            time.sleep(0.02)
    return d


def write_json(p, o):
    tmp = f"{p}.{os.getpid()}.tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(o, f, ensure_ascii=False, indent=1)
    for i in range(50):
        try:
            return os.replace(tmp, p)
        except PermissionError:
            time.sleep(0.05)
    os.replace(tmp, p)


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")
