"""証明木の検査と取り込み。検査に合格した木だけ、その節点を「検査済」にする。

検査器は、探索器とは別に書かれたものを別プロセスで走らせる(目標 black: check_C.py、notblack: c_t_check.py)。
検査器には、木の葉のうち台帳に結果(黒勝ち/黒勝ちでない)がある局面だけを結果ファイルとして渡す。葉そのものは解き直さない。
"""
import hashlib
import os
import shutil
import subprocess
import sys
import time

from . import ledger, paths
from .board import HEX, BadSeq, blob, canon, children, play


def read(path):
    root, goal, leaves, moves, other = None, "black", [], [], 0
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            t = line.split()
            if not t:
                continue
            s = "" if len(t) > 1 and t[1] == "-" else t[1] if len(t) > 1 else ""
            if t[0] == "ROOT":
                root = s
            elif t[0] == "GOAL":
                goal = t[1]
            elif t[0] == "L":
                leaves.append(s)
            elif t[0] == "M" and len(t) > 2:
                moves.append((s, t[2][0]))
            else:
                other += 1
    return root, goal, leaves, moves, other


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def check(con, path, root, goal, leaves):
    """(合否, 検査器, 出力)。"""
    if goal == "black":
        prog, want, vals = paths.CHECK_C, "1", ("B",)
    elif goal == "notblack":
        prog, want, vals = paths.engine_dir() / "c_t_check.py", "0", ("N", "W", "D")
    else:
        return False, "", f"目標 {goal} は知らない形です"
    if not prog.exists():
        return False, "", f"検査器がありません: {paths.rel(prog)}"
    tmp = paths.DATA / f"tmpcheck_{os.getpid()}"
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    miss = 0
    try:
        with open(tmp / "leaves.res", "w", encoding="ascii", newline="\n") as f:
            for s in leaves:
                try:
                    b, w = play(s)
                except BadSeq:
                    continue
                r = con.execute("SELECT val,marks FROM pos WHERE key=?", (blob(canon(b, w)[0]),)).fetchone()
                if r and r[0] in vals and r[1] & (ledger.STRICT | ledger.CHECKED | ledger.SINGLE | ledger.LEAN):      # 未検査の木の記録だけの葉は使わない
                    f.write(f"R {s or '-'} {want} 0 0 0\n")
                else:
                    miss += 1
        env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
        kw = {"creationflags": 0x08000000} if os.name == "nt" else {}
        p = subprocess.run([python_exe(), str(prog), str(path), str(tmp / "leaves.res")], cwd=tmp, env=env, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL, timeout=1800, **kw)
        txt = (p.stdout + p.stderr)[-1500:]
        if miss:
            txt += f"\n(台帳に結果の無い葉 {miss} 行)"
        return p.returncode == 0, prog.name, txt
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def python_exe():
    py = sys.executable
    if py.lower().endswith("pythonw.exe"):
        py = py[:-11] + "python.exe"
    return py


def walk(root, goal, leaves, moves):
    """合格した木の節点 [(鍵, 手順, 手 or None)] をたどって集める(葉は含めない)。検査器とは別の、たどり直しの確認を兼ねる。"""
    L = {canon(*play(s))[0] for s in leaves}
    M = {canon(*play(s))[0]: (s, m) for s, m in moves}
    chooser = 0 if goal == "black" else 1
    bad_end = "W" if goal == "black" else "B"
    out, seen, st = [], set(), [root]
    while st:
        s = st.pop()
        b, w = play(s)
        k = canon(b, w)[0]
        if k in seen:
            continue
        seen.add(k)
        if k in L:
            continue
        if len(s) & 1 == chooser:
            if k not in M:
                raise ValueError(f"手の無い節点 {s}")
            s0, m = M[k]
            out.append((k, s0, m))
            bb, ww = play(s0)
            kid = [x for x in children(bb, ww) if HEX[x[0]] == m]
            if not kid:
                raise ValueError(f"打てない手 {s0} {m}")
            if kid[0][3] is None:
                st.append(s0 + m)
        else:
            out.append((k, s, None))
            for c, _, _, end in children(b, w):
                if end == bad_end or (end == "D" and goal == "black"):
                    raise ValueError(f"相手の手で目標が崩れる {s} {HEX[c]}")
                if end is None:
                    st.append(s + HEX[c])
    return out


def import_one(con, imp, path):
    """1 本を検査して取り込む。同じ内容の木は検査を使い回す。戻り値 (合否, 出力) / None(済み)。"""
    rp = paths.rel(path)
    h = sha(path)
    old = con.execute("SELECT id,(SELECT sha FROM proof p WHERE p.file=f.id ORDER BY id DESC LIMIT 1) FROM file f WHERE path=?", (rp,)).fetchone()
    if old and old[1] == h:
        return None
    st = os.stat(path)
    root, goal, leaves, moves, other = read(path)
    if old:
        fid = old[0]
        con.execute("UPDATE file SET size=?,mtime=? WHERE id=?", (st.st_size, st.st_mtime, fid))
    else:
        fid = con.execute("INSERT INTO file(path,kind,size,mtime,solver,nline,nimp,nskip,counts) VALUES(?,'proof',?,?,?,?,?,0,?)",
                          (rp, st.st_size, st.st_mtime, "tree", 1 + len(leaves) + len(moves) + other, len(moves) + len(leaves),
                           f'{{"M": {len(moves)}, "L": {len(leaves)}, "そのほか": {other}}}')).lastrowid
    same = con.execute("SELECT ok,checker,output FROM proof WHERE sha=? AND ok=1 LIMIT 1", (h,)).fetchone()
    if same:
        ok, checker, txt = same
    elif root is None:
        ok, checker, txt = False, "", "ROOT 行がありません"
    else:
        ok, checker, txt = check(con, path, root, goal, leaves)
        if ok:
            try:
                for k, s, m in walk(root, goal, leaves, moves):
                    imp.add(k, "T", 1 if goal == "black" else 0, "tree", fid, None, 1, s, m)
            except (ValueError, BadSeq) as e:
                ok, txt = False, txt + f"\nたどり直しで不一致: {e}"
                imp.bad.append((rp, 0, root, str(e)))
    con.execute("INSERT INTO proof(file,sha,root,goal,ok,checker,output,at) VALUES(?,?,?,?,?,?,?,?)",
                (fid, h, root, goal, int(bool(ok)), checker, txt, time.strftime("%Y-%m-%d %H:%M:%S")))
    return bool(ok), txt
