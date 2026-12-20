"""Lean による検証(探索は今までどおり Lean なし。確定した局面だけを、あとから検証する)。

1 局面の検証: 探索器(c_l_cert.exe)で解き直して証明書を書き、Lean の検査器(cert_check.exe)に通す。合格を記録して証明書は消す。
根元の検証:   台帳から「証明に使う末端」だけを選んで 1 つずつ検証し、最後に上の木のつながりも同じ検査器に通す。
抜き取り:     探索器が解いた局面から無作為に選んで検証する(探索器の不具合に早く気づくため)。

検査器の正しさは lean/Yonmoku/Cert/Sound.lean の check_sound。信頼しているのは、Lean のコンパイラ、合格の記録(runs/*/lean.res)、この PC。
台帳・探索器・証明書の誤りは、不合格になるだけで、誤った合格にはならない。

記録 lean.res の行: L 目標(1=黒勝ち 0=黒勝ちでない) 手順 種類(leaf|join) 行数 秒 証明書のSHA-256 検査器のSHA-256 時刻
"""
import ctypes
import hashlib
import json
import random
import subprocess
from ctypes import wintypes as W

from . import ledger as L
from . import paths
from .board import HEX, PERMS, blob, canon, children, play, tmask

DIR = paths.lean_dir()
CERT = DIR / "c_l_cert.exe"
INFO = DIR / "検査器.json"
CHECKER = paths.REPO / "lean" / ".lake" / "build" / "bin" / "cert_check.exe"
RES = "lean.res"
CAP = 12_000_000        # 証明書の行数の上限(1 本あたりのメモリを決める)
TT = 22
QUICK = 90              # 直接の結果が、この秒までに解けていれば、展開を調べずに末端とする
UNKNOWN_SEC = 300       # かかった時間の記録が無い末端の見込み
GOOD = {1: ("B",), 0: ("N", "W", "D")}


class LeanError(Exception):
    pass


def sha(p):
    """ファイルか bytes の SHA-256。"""
    if isinstance(p, bytes):
        return hashlib.sha256(p).hexdigest()
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def info():
    try:
        return json.loads(INFO.read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        return {"accepted": []}


def available():
    """Lean の検証の道具がそろっているか(無ければ、画面に出さない)。"""
    return CERT.exists() and CHECKER.exists()


def ready():
    """使えるかを調べる。戻り値: 検査器の SHA-256。証明を確かめたときと違う実行ファイルは使わない。"""
    if not DIR.exists():
        raise LeanError("Lean の検証の道具は、このリポジトリには入っていません")
    for p in (CERT, CHECKER):
        if not p.exists():
            raise LeanError(f"{paths.rel(p)} がありません。python {paths.rel(DIR / 'build.py')} で作ってください")
    s = sha(CHECKER)
    if s not in [x["sha256"] for x in info()["accepted"]]:
        raise LeanError(f"検査器が、健全性の証明を確かめたときのものと違います。python {paths.rel(DIR / 'build.py')} で作り直してください")
    return s


def job_mem(n):
    return n * int(paths.config().get("lean_mem_mb", 1000)) * 2 ** 20


def read_res(p):
    """合格の行 (目標, 手順, 種類, 検査器)。書きかけの行は読まない。"""
    try:
        data = p.read_bytes()
    except FileNotFoundError:
        return
    for s in data[:data.rfind(b"\n") + 1].decode("ascii", "replace").splitlines():
        t = s.split()
        if len(t) == 9 and t[0] == "L" and t[1] in ("0", "1"):
            yield int(t[1]), "" if t[2] == "-" else t[2], t[3], t[7]


def passed():
    """検証済みの局面 {(目標, 鍵): 手順}。認めた検査器の合格だけ。"""
    ok = {x["sha256"] for x in info()["accepted"]}
    out = {}
    if paths.RUNS.exists():
        for d in paths.RUNS.iterdir():
            for g, seq, _, ck in read_res(d / RES):
                if ck in ok:
                    out.setdefault((g, canon(*play(seq))[0]), seq)
    return out


# ---- 根元の証明に使う末端を選ぶ ----
class Plan:
    """鍵ごとの選び方 node[鍵] = ("pass"|"leaf", 手順, 秒, 設定(0=y48 1=zs5)) か ("move", 子の鍵 or None(その手で 4 連)) か ("all",)。"""

    def __init__(self, con, goal, done):
        self.con, self.g, self.done = con, goal, done
        self.node, self.cost = {}, {}
        self.banned = set()         # 解き直せなかった末端

    def sel(self, n):
        return (n % 2 == 0) == (self.g == 1)

    def solve(self, b, w, seq, root=False):
        k = canon(b, w)[0]
        if k in self.cost:
            return self.cost[k]
        self.cost[k] = float("inf")
        self.cost[k], self.node[k] = self._solve(k, b, w, seq, root)
        return self.cost[k]

    def _solve(self, k, b, w, seq, root):
        inf = float("inf")
        if (self.g, k) in self.done:
            return 0, ("pass", self.done[self.g, k], 0)
        r = self.con.execute("SELECT val,marks,dval,dbase,conflict FROM pos WHERE key=?", (blob(k),)).fetchone()
        if r is None and not root or r and (r[4] or L.effective(*r[:4])[0] not in GOOD[self.g] and not root):
            return inf, None
        best = inf, None
        if r and r[0] in GOOD[self.g] and k not in self.banned:
            secs = [(s, int(v == "zs5")) for s, v in self.con.execute("SELECT sec,solver FROM ev WHERE key=? AND kind='R' AND val=? AND sec IS NOT NULL", (blob(k), self.g))]
            s, eng = min(secs) if secs else (UNKNOWN_SEC, 1)
            s = max(s, 0.01)
            best = (s if secs else 1e6), ("leaf", seq, s, eng)      # 時間の記録が無ければ、展開できないときだけ末端にする
            if secs and s <= QUICK:
                return best
        n = (b | w).bit_count()
        kids = children(b, w)
        if self.sel(n):
            if any(end == ("B" if self.g else "W") for *_, end in kids):
                return 0, ("move", None)
            for c, nb, nw, end in kids:
                if end:
                    continue
                v = self.solve(nb, nw, seq + HEX[c])
                if v < best[0]:
                    best = v, ("move", canon(nb, nw)[0])
            return best
        tot, seen = 0, set()
        for c, nb, nw, end in kids:
            if end == ("W" if self.g else "B") or end == "D" and self.g:
                return best
            if end:
                continue
            kk = canon(nb, nw)[0]
            if kk not in seen:
                seen.add(kk)
                tot += self.solve(nb, nw, seq + HEX[c])
            if tot >= best[0]:
                return best
        return tot, ("all",)

    def walk(self, b, w):
        """選んだ木をたどり、(鍵, 黒, 白, 選び方) を 1 局面 1 回ずつ返す。"""
        st, seen = [(b, w)], set()
        while st:
            b, w = st.pop()
            k = canon(b, w)[0]
            if k in seen:
                continue
            seen.add(k)
            x = self.node[k]
            yield k, b, w, x
            if x[0] == "all" or x[0] == "move" and x[1] is not None:
                for _, nb, nw, end in children(b, w):
                    if end is None and (x[0] == "all" or canon(nb, nw)[0] == x[1]):
                        st.append((nb, nw))
                        if x[0] == "move":
                            break

    def leaves(self, b, w):
        return [(k, *x[1:]) for k, _, _, x in self.walk(b, w) if x[0] == "leaf"]

    def replan(self, k, seq):
        """解き直せなかった末端 k を、台帳にある先の局面から組み立て直す。戻り値: 新しい末端(鍵)の一覧。できなければ None。"""
        old = self.node[k], self.cost.pop(k, None)
        self.banned.add(k)
        b, w = play(seq)
        self.con = L.connect(ro=True)               # 呼ぶスレッドが決まっていないので、そのつど開く
        try:
            c = self.solve(b, w, seq)
        finally:
            self.con.close()
        if c == float("inf"):
            self.node[k], self.cost[k] = old
            return None
        return [x[0] for x in self.leaves(b, w)]

    def split(self, k, seq, move):
        """末端 k を 1 手ぶん展開する。move は示す側の手(相手の手番なら None)。戻り値: 新しい末端の一覧。"""
        b, w = play(seq)
        ks = []
        win = "B" if self.g else "W"
        for c, nb, nw, end in children(b, w):
            if move is not None and HEX[c] != move:
                continue
            if end:
                if move is not None and end == win:
                    self.node[k] = ("move", None)
                    return []
                if end == win or end == "D" and not self.g:
                    continue
                raise LeanError(f"{seq} の次の手 {HEX[c]} で目標が崩れます")
            kk = canon(nb, nw)[0]
            if kk not in self.node or self.node[kk] is None:
                self.node[kk] = ("pass", self.done[self.g, kk], 0) if (self.g, kk) in self.done else ("leaf", seq + HEX[c], UNKNOWN_SEC, 1)
            ks.append(kk)
        self.node[k] = ("all",) if move is None else ("move", ks[0])
        return ks


def make_plan(con, seq, goal, done=None):
    b, w = play(seq)
    p = Plan(con, goal, passed() if done is None else done)
    c = p.solve(b, w, seq, True)
    if c == float("inf"):
        raise LeanError("台帳の中に、この局面の結論を組み立てられる根拠がありません")
    return p, c


def goal_of(status):
    """台帳の状態 → 検証する目標。"""
    return 1 if status == "B" else 0 if status in GOOD[0] else None


def preview(con, seq, value):
    g = goal_of(value)
    if g is None:
        raise LeanError("勝敗が確定していない局面は検証できません")
    b, w = play(seq)
    p, c = make_plan(con, seq, g)
    nodes = list(p.walk(b, w))
    lv = [x for *_, x in nodes if x[0] == "leaf"]
    return {"goal": g, "done": (g, canon(b, w)[0]) in p.done, "leaves": len(lv), "passed": sum(x[0] == "pass" for *_, x in nodes), "upper": sum(x[0] in ("all", "move") for *_, x in nodes),
            "sec": round(sum(x[2] for x in lv), 1), "longest": round(max([x[2] for x in lv], default=0), 1), "unknown": sum(x[2] == UNKNOWN_SEC for x in lv)}


# ---- 上の木のつながりの証明書(形は lean/Yonmoku/Cert/Check.lean)----
def _d4(g, c):
    """Lean の d4 g と同じ、柱の置き換え。"""
    x, y = c % 4, c // 4
    x = 3 - x if g & 1 else x
    y = 3 - y if g & 2 else y
    return y + 4 * x if g & 4 else x + 4 * y


# Lean の対称の番号 → この UI の対称の番号
SYM = [PERMS.index(tuple(_d4(g, c) for c in range(16))) for g in range(8)]


def join_cert(plan, seq):
    """(証明書, 使う検証済みの局面の手順の一覧)。末端はすべて検証済みであること。"""
    out, asm, num, memo = bytearray(), [], {}, {}
    win = "B" if plan.g else "W"

    def emit(b, w):
        if (b, w) in memo:
            out.append(0x40)
            out.extend(memo[b, w].to_bytes(4, "little"))
            return
        k = canon(b, w)[0]
        x = plan.node[k]
        if x[0] in ("leaf", "pass"):
            s = plan.done[plan.g, k]
            if s not in num:
                num[s] = len(asm)
                asm.append(s)
            ab, aw = play(s)
            j = next(j for j in range(8) if (tmask(b, SYM[j]), tmask(w, SYM[j])) == (ab, aw))
            out.append(0x52)
            out.extend(num[s].to_bytes(4, "little"))
            out.append(j)
            return
        out.append(0x41)
        kids = children(b, w)
        if x[0] == "move":
            if x[1] is None:
                out.append(0x10 + next(c for c, _, _, e in kids if e == win))
            else:
                c, nb, nw = next((c, nb, nw) for c, nb, nw, e in kids if e is None and canon(nb, nw)[0] == x[1])
                out.append(c)
                emit(nb, nw)
        else:
            out.append(0x20)
            for c, nb, nw, e in sorted(kids, reverse=True):
                if e == win:            # 相手の手で示す側が勝つことは無い
                    raise LeanError("木の形が不正です")
                if e == "D":            # 満杯(黒勝ちでない、のときだけ来る)
                    out.append(0x20)
                elif e:
                    raise LeanError("木の形が不正です")
                else:
                    emit(nb, nw)
        memo[b, w] = len(memo)
    emit(*play(seq))
    return bytes(out), asm


# ---- 抜き取り ----
def sample(con, n, limit, run=None, rng=random):
    """探索器 y48・zs5 が limit 秒までに解いた、まだ検証していない局面から n 個。run は計算の番号(その計算の結果だけ)。"""
    done = passed()
    q, a = "SELECT key,seq,val,sec,solver FROM ev WHERE kind='R' AND val IN (0,1) AND solver IN ('y48','zs5') AND sec>0 AND sec<=?", [limit]
    if run:
        f = con.execute("SELECT id FROM file WHERE path=?", (paths.rel(paths.RUNS / run / "results.res"),)).fetchone()
        if not f:
            raise LeanError("その計算の結果は台帳にありません")
        q += " AND file=?"
        a.append(f[0])
    rows = {(v, k): (s, t, int(e == "zs5")) for k, s, v, t, e in con.execute(q, a)}
    pool = sorted((v, k, *x) for (v, k), x in rows.items() if (v, int.from_bytes(k, "big")) not in done)
    return [(v, *x) for v, _, *x in rng.sample(pool, min(n, len(pool)))], len(pool)


# ---- 外のプログラム ----
class _Basic(ctypes.Structure):
    _fields_ = [("a", ctypes.c_longlong), ("b", ctypes.c_longlong), ("flags", W.DWORD), ("c", ctypes.c_size_t), ("d", ctypes.c_size_t),
                ("e", W.DWORD), ("f", ctypes.c_size_t), ("g", W.DWORD), ("h", W.DWORD)]


class _Ext(ctypes.Structure):
    _fields_ = [("basic", _Basic), ("io", ctypes.c_ulonglong * 6), ("mem", ctypes.c_size_t * 4)]


def tie_self():
    """このプロセスを job object に入れる。落ちたり強制終了されたりすると、子の探索器・検査器も一緒に終わる。戻り値は持ち続けること。"""
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.CreateJobObjectW.restype = k.GetCurrentProcess.restype = W.HANDLE
    k.CreateJobObjectW.argtypes = [ctypes.c_void_p, W.LPCWSTR]
    k.SetInformationJobObject.argtypes = [W.HANDLE, ctypes.c_int, ctypes.c_void_p, W.DWORD]
    k.AssignProcessToJobObject.argtypes = [W.HANDLE, W.HANDLE]
    j, x = k.CreateJobObjectW(None, None), _Ext()
    x.basic.flags = 0x2000
    if not j or not k.SetInformationJobObject(j, 9, ctypes.byref(x), ctypes.sizeof(x)) or not k.AssignProcessToJobObject(j, k.GetCurrentProcess()):
        raise OSError(ctypes.get_last_error(), "job object を作れません")
    return j


class Server:
    """起動したままにして、局面を順に渡す外のプログラム(起動のたびに、この PC の保護機能の検査で待たされることがあるため)。"""

    def __init__(self, cmd, ready=False):
        self.p = subprocess.Popen([str(x) for x in cmd], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, creationflags=0x08000000)
        self.ready = not ready

    def ask(self, data, body):
        """data を渡し、答えの 1 行と、body(行) バイトの続きを受け取る。プログラムが終わっていれば ("", b"")。"""
        try:
            if not self.ready:
                if self.p.stdout.readline().strip() != b"READY":
                    return "", b""
                self.ready = True
            self.p.stdin.write(data)
            self.p.stdin.flush()
            s = self.p.stdout.readline().decode("utf-8", "replace").strip()
            n = body(s)
            b = self.p.stdout.read(n) if n else b""
            return (s, b) if len(b) == n else ("", b"")
        except OSError:
            return "", b""

    def kill(self):
        self.p.kill()
        self.p.wait()


def cert_server():
    return Server([CERT, TT, CAP], True)


def check_server():
    return Server([CHECKER, "--serve"])


def cert_size(s):
    """c_l_cert の答えの行から、続く証明書のバイト数。"""
    x = s.split()
    return int(x[4]) if len(x) == 6 and x[4].isdigit() else 0


def checked_line(goal, seq):
    """検査器が合格のときに書くはずの行(黒石と白石も、この UI の盤で数えた値と突き合わせる)。"""
    b, w = play(seq)
    return f"OK {goal} {seq or '-'} {b} {w}"

