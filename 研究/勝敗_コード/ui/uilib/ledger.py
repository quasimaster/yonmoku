"""台帳(SQLite)の形と、状態のまとめ方。

ev   … 根拠 1 件(元のファイルの違う行 1 つ。同じ行が何度も出たときは cnt に回数)。
pos  … 局面 1 つ(鍵は 8 対称で正規化)。val・marks は ev から決めた直接の結果、dval・dbase は子から導いた値。混ぜない。
"""
import contextlib
import os
import sqlite3
import time

from . import paths
from .board import blob

# 印(ビット)
STRICT, CHECKED, SINGLE, CLAIM, CAND, TIMEOUT, CANDW, RULE, LEAN = 1, 2, 4, 8, 16, 32, 64, 128, 256
MARK_LABEL = {
    LEAN: "Lean 検証済み(証明書が、正しさを証明した検査器に合格)",
    STRICT: "厳密(別々の探索器 2 系統が一致)", CHECKED: "検査済(証明木が検査器に合格)",
    SINGLE: "葉の探索器 1 系統の結果", CLAIM: "木が閉じたという記録だけ(未検査)",
    CAND: "候補の範囲で消えた(黒の候補)", CANDW: "候補の範囲で消えた(白の候補)", TIMEOUT: "未決(時間切れ)", RULE: "規則(4 連・満杯)",
}
MARK_CODE = {LEAN: "lean", STRICT: "strict", CHECKED: "checked", SINGLE: "single", CLAIM: "claim", CAND: "cand", CANDW: "candw", TIMEOUT: "timeout", RULE: "rule"}
CODE_MARK = {v: k for k, v in MARK_CODE.items()}
# 導出の「いちばん弱い根拠」の強さ。大きいほど強い
RANK = {RULE: 5, LEAN: 5, STRICT: 4, CHECKED: 3, SINGLE: 2, CLAIM: 1}
RANK_LABEL = {5: "規則(4 連・満杯)か Lean 検証済み", 4: "厳密(2 系統一致)", 3: "検査済", 2: "葉の探索器 1 系統", 1: "未検査の木の記録"}
VAL_LABEL = {"B": "黒勝ち", "N": "黒勝ちでない", "W": "白勝ち", "D": "引き分け", "C": "食い違い", None: "不明"}

SCHEMA = """
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS file(id INTEGER PRIMARY KEY, path TEXT UNIQUE, kind TEXT, size INTEGER, mtime REAL, solver TEXT,
  nline INTEGER, nimp INTEGER, nskip INTEGER, counts TEXT, note TEXT);
CREATE TABLE IF NOT EXISTS ev(id INTEGER PRIMARY KEY, key BLOB NOT NULL, kind TEXT NOT NULL, val INTEGER, solver TEXT, file INTEGER, line INTEGER,
  cnt INTEGER NOT NULL DEFAULT 1, seq TEXT, mv TEXT, nodes INTEGER, sec REAL, lim REAL, h INTEGER);
CREATE TABLE IF NOT EXISTS pos(key BLOB PRIMARY KEY, n INTEGER NOT NULL, seq TEXT NOT NULL, val TEXT, marks INTEGER NOT NULL DEFAULT 0,
  dval TEXT, dbase INTEGER, dmv TEXT, conflict INTEGER NOT NULL DEFAULT 0, minimal INTEGER NOT NULL DEFAULT 0, minimal2 INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS proof(id INTEGER PRIMARY KEY, file INTEGER, sha TEXT, root TEXT, goal TEXT, ok INTEGER, checker TEXT, output TEXT, at TEXT);
"""
INDEX = """
CREATE INDEX IF NOT EXISTS ev_key ON ev(key);
CREATE INDEX IF NOT EXISTS ev_h ON ev(h);
CREATE INDEX IF NOT EXISTS pos_min ON pos(minimal, n, seq);
CREATE INDEX IF NOT EXISTS pos_min2 ON pos(minimal2, n, seq);
CREATE INDEX IF NOT EXISTS pos_n ON pos(n, seq);
CREATE INDEX IF NOT EXISTS pos_conf ON pos(conflict) WHERE conflict<>0;
"""


def connect(path=None, ro=False):
    path = path or paths.DB
    if ro:
        c = sqlite3.connect(f"file:{path.as_posix()}?mode=ro", uri=True, timeout=30)
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        c = sqlite3.connect(path, timeout=60)
        c.execute("PRAGMA synchronous=NORMAL")
    c.execute("PRAGMA cache_size=-65536")
    return c


@contextlib.contextmanager
def lock_file(path, wait=600):
    """同時に 1 つだけにする錠(プロセスが落ちれば OS が外す)。"""
    import msvcrt
    paths.DATA.mkdir(parents=True, exist_ok=True)
    f = open(path, "a+b")
    t = time.time()
    while True:
        try:
            f.seek(0)
            msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
            break
        except OSError:
            if time.time() - t > wait:
                f.close()
                raise TimeoutError("ほかの処理が終わるのを待ちきれませんでした")
            time.sleep(0.5)
    try:
        yield
    finally:
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)
        f.close()


# 探索器の系統。同じソースから分かれたものは 1 系統と数える
FAMILY = {"zs5": "zs5", "y48": "zs5", "p2": "p2", "c2": "c2"}


def summarize(rows):
    """ev の行 [(kind, val, solver)] → (直接の値, 印)。"""
    fam = {1: set(), 0: set(), -1: set()}
    white = False
    marks = 0
    vals = set()
    for kind, val, solver in rows:
        if kind == "R":                      # 黒勝ちか: 1 / 0 / 未決 -1
            if val == -1:
                marks |= TIMEOUT
            else:
                vals.add("B" if val else "N")
                fam[val].add(FAMILY.get(solver, solver))
        elif kind == "W":                    # 白勝ちか: 1 / 0 / 未決 -1(未決は黒の問いとは別なので印にしない)
            if val == 1:
                vals.add("W")
                fam[0].add(FAMILY.get(solver, solver))
                white = True
            elif val == 0:
                vals.add("NW")
        elif kind == "T":                    # 検査に合格した木の節点
            vals.add("B" if val else "N")
            marks |= CHECKED
        elif kind == "L":                    # 証明書が Lean の検査器に合格
            vals.add("B" if val else "N")
            marks |= LEAN
        elif kind == "P":
            vals.add("B" if val else "N")
            marks |= CLAIM
        elif kind == "X":
            marks |= CAND
        elif kind == "Y":
            marks |= CANDW
    if fam[1] or fam[0]:
        marks |= SINGLE
    if len(fam[1]) >= 2 or len(fam[0]) >= 2:
        marks |= STRICT
    b, n = "B" in vals, bool(vals & {"N", "W"})
    if (b and (n or "W" in vals)) or ("W" in vals and "NW" in vals):
        return "C", marks
    if b:
        return "B", marks
    if "W" in vals:
        return "W", marks
    if n:
        return ("D" if "NW" in vals else "N"), marks
    return None, marks


def rank_of(marks):
    return max((r for m, r in RANK.items() if marks & m), default=0)


def compatible(a, b):
    return a == b or {a, b} <= {"N", "W"} or {a, b} <= {"N", "D"}


def effective(val, marks, dval, dbase):
    """直接の値と導いた値から、実際に使う値と根拠の強さ。食い違えば ('C', 0)。"""
    if val == "C":
        return "C", 0
    if val is None:
        return dval, dbase or 0
    if dval is None:
        return val, rank_of(marks)
    if not compatible(val, dval):
        return "C", 0
    if val == dval:
        return val, max(rank_of(marks), dbase or 0)
    return (dval, dbase or 0) if val == "N" else (val, rank_of(marks))     # N より W・D のほうが詳しい


def get_meta(c, k, d=None):
    r = c.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
    return r[0] if r else d


def set_meta(c, k, v):
    c.execute("INSERT OR REPLACE INTO meta VALUES(?,?)", (k, str(v)))


def lock(wait=600):
    """台帳に書くのは同時に 1 つだけ(計算の後始末が重なったときの順番待ち)。"""
    return lock_file(paths.LOCK, wait)
