"""元のファイル → ev。1 行ずつ流して読む。元のファイルは変えない。

行の形式(書き手のソースで確かめた。一覧は README.md):
  .res   R 手順 1|0|-1 節点 秒 制限  … zs5 の df-pn への「黒番のこの局面は黒勝ちか」。1=黒勝ち 0=黒勝ちでない -1=時間切れ
         X 手順 … 黒の候補が全部消えた(厳密ではない)   P 手順 … その根の木が閉じたという書き手の記録
         C 手順 候補 … 黒の候補の手   T・B・D・Q … 作業の控え(時刻、広げた節点、写しの手、pn/dn)。数だけ数えて取り込まない
  p2 の res_*.txt   P 手順 石数 B=1|0|-1|-9 W=1|0|-1|. value=… 節点B 節点W 秒 [RESTRICTED]
         RESTRICTED(白の手を絞った探索)は、B=0 だけが厳密。B=1 は意味が無いので取り込まない
  c2 の res_*.txt   番号 手順 WIN|NOTWIN|UNKNOWN nodes= sec= …(黒番で黒勝ちか)
"""
import hashlib
import json
import os
from pathlib import Path

from . import paths
from .board import BadSeq, blob, canon, play

KNOWN_TAG = -7.0     # known.res の行の制限秒。探索器が results.res に写した行を見分ける目印


def _walk():
    d = paths.old_dir()
    return os.walk(d) if d else ()


def sources():
    """(絶対パス, 種類, 探索器) を決まった順に返す。取り込むフォルダは config.local.json で決める(無ければ空)。"""
    out = []
    for dp, dn, fn in _walk():
        dn.sort()
        for f in sorted(fn):
            p = os.path.join(dp, f)
            if f.endswith(".res"):
                out.append((p, "res", "zs5"))
    for d, kind in paths.old_extra():
        for f in sorted(os.listdir(d)):
            if f.startswith("res_") and f.endswith(".txt") or (kind == "p2" and f in ("up_cache.txt", "up_cacheR.txt")):
                out.append((str(d / f), kind, kind))
    return out


def proofs():
    out = []
    for dp, dn, fn in _walk():
        dn.sort()
        out += [os.path.join(dp, f) for f in sorted(fn) if f.endswith(".proof")]
    return out


def ui_runs():
    if not paths.RUNS.exists():
        return []
    return [d for d in sorted(paths.RUNS.iterdir()) if (d / "job.json").exists()]


def _h(kind, line):
    return int.from_bytes(hashlib.blake2b(kind.encode() + b"|" + line, digest_size=8).digest(), "big", signed=True)


def parse(kind, t, goal="black"):
    """1 行(空白で分けた bytes の列)→ [(ev の種類, 値, 手順, mv, 節点, 秒, 制限)] / 'skip' / None(壊れた行)。"""
    if kind == "res":
        k = t[0]
        if k == b"R":
            if len(t) != 6 or t[2] not in (b"1", b"0", b"-1"):
                return None
            if float(t[5]) == KNOWN_TAG:
                return "skip"                        # 台帳からの写し(known.res)。根拠を二重に数えない
            return [("R", int(t[2]), t[1], None, int(t[3]), float(t[4]), float(t[5]))]
        if k == b"X" and len(t) == 2:
            return [("X" if goal == "black" else "Y", None, t[1], None, None, None, None)]
        if k == b"P" and len(t) == 2:
            return [("P", 1 if goal == "black" else 0, t[1], None, None, None, None)]
        if k == b"C" and len(t) in (2, 3):
            return [("C" if goal == "black" else "E", None, t[1], "" if len(t) == 2 or t[2] == b"-" else t[2].decode("ascii"), None, None, None)]
        if k in (b"T", b"B", b"D", b"Q"):
            return "skip"
        return None
    if kind == "lean":                               # 合格の記録(uilib/lean.py の先頭を参照)
        if len(t) != 9 or t[0] != b"L" or t[1] not in (b"1", b"0"):
            return None
        return [("L", int(t[1]), t[2], None, None, float(t[5]), None)]
    if kind == "p2":
        if t[0] != b"P" or len(t) < 9 or not t[3].startswith(b"B="):
            return "skip" if b"ERROR" in t or t[0] in (b"S", b"A", b"N") else None
        rb, rw = int(t[3][2:]), t[4][2:]
        rs = t[-1] == b"RESTRICTED"
        out = []
        if rb in (1, 0, -1):
            if not (rs and rb == 1):
                out.append(("R", rb, t[1], None, int(t[6]), float(t[8]), None))
        if rw in (b"1", b"0", b"-1"):
            out.append(("W", int(rw), t[1], None, int(t[7]), float(t[8]), None))
        return out or "skip"
    if kind == "c2":
        if len(t) < 3 or t[2] not in (b"WIN", b"NOTWIN", b"UNKNOWN"):
            return None
        kv = dict(x.split(b"=", 1) for x in t[3:] if b"=" in x)
        return [("R", {b"WIN": 1, b"NOTWIN": 0, b"UNKNOWN": -1}[t[2]], t[1], None, int(kv.get(b"nodes", b"0")), float(kv.get(b"sec", b"0")), None)]
    raise ValueError(kind)


class Importer:
    """dedup(行の照合値 → 根拠の番号)と、手順 → 鍵 の控えを持ち、ファイルを順に取り込む。"""

    def __init__(self, con):
        self.c = con
        self.seen = {h: i for i, h in con.execute("SELECT id,h FROM ev WHERE h IS NOT NULL")}
        self.nid = (con.execute("SELECT max(id) FROM ev").fetchone()[0] or 0) + 1
        self.keys = {}
        self.newkeys = {}          # 今回新しく根拠が付いた鍵 → 手順
        self.bad = []
        self.old, self.exclude = paths.old_dir(), paths.config()["old_exclude"]
        self.delta = {}            # 前からある根拠に足す回数(flush でまとめて書く)

    def key_of(self, seq):
        k = self.keys.get(seq)
        if k is None:
            b, w = play(seq)
            k = canon(b, w)[0]
            self.keys[seq] = k
        return k

    def add(self, key, kind, val, solver, fid, line, cnt, seq, mv=None, nodes=None, sec=None, lim=None, h=None):
        i = self.nid
        self.nid += 1
        self.c.execute("INSERT INTO ev VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)", (i, blob(key), kind, val, solver, fid, line, cnt, seq, mv, nodes, sec, lim, h))
        self.newkeys.setdefault(key, seq)
        return i

    def file(self, path, kind, solver, goal="black", note=None):
        """1 ファイルを取り込む。途中で止まっても、そのファイルは次回はじめから(トランザクション単位)。済みなら False。"""
        rp = paths.rel(path)
        st = os.stat(path)
        old = self.c.execute("SELECT id,size,mtime FROM file WHERE path=?", (rp,)).fetchone()
        start = 0
        if old:
            if old[1] == st.st_size:
                return False
            # UI の計算の結果ファイルは、再開すると後ろに足される。増えた分だけ読む
            start = old[1]
            fid = old[0]
        else:
            fid = self.c.execute("INSERT INTO file(path,kind,size,mtime,solver,nline,nimp,nskip,counts,note) VALUES(?,?,0,?,?,0,0,0,'{}',?)",
                                 (rp, kind, st.st_mtime, solver, note)).lastrowid
        ex = self.exclude.get(Path(path).resolve().relative_to(self.old).as_posix()) if self.old and self.old in Path(path).resolve().parents else None
        nline, nimp, nskip, cj = self.c.execute("SELECT nline,nimp,nskip,counts FROM file WHERE id=?", (fid,)).fetchone()
        counts = json.loads(cj)
        dup, new, names = {}, {}, {}
        seen, tag = self.seen, f"{kind}:{solver}:{goal}"
        size = start
        with open(path, "rb") as f:
            f.seek(start)
            for line in f:
                if not line.endswith(b"\n") and "/ui/runs/" in rp:
                    break          # 書いている途中の行は次回
                size += len(line)
                nline += 1
                s = line.strip()
                if not s:
                    counts["空行"] = counts.get("空行", 0) + 1
                    nskip += 1
                    continue
                i = names.get(s)
                if i is None:
                    h = _h(tag, s)
                    t = s.split()
                    i = (h, self._label(kind, t))
                    names[s] = i
                    if ex is None and h not in seen and h not in new:
                        p = parse(kind, t, goal)
                        rows = []
                        if p is None or p == "skip":
                            if p is None:
                                self.bad.append((rp, nline, s[:200].decode("utf-8", "replace"), "読めない行"))
                        else:
                            try:
                                for ek, v, sq, mv, nd, sec, lim in p:
                                    sq = "" if sq == b"-" else sq.decode("ascii")
                                    rows.append((self.key_of(sq), ek, v, sq, mv, nd, sec, lim))
                            except (BadSeq, UnicodeDecodeError) as e:
                                rows = []
                                self.bad.append((rp, nline, s[:200].decode("utf-8", "replace"), str(e)))
                        new[h] = (nline, rows)
                h, lab = i
                counts[lab] = counts.get(lab, 0) + 1
                dup[h] = dup.get(h, 0) + 1
        for h, n in dup.items():
            if ex is not None:
                nskip += n
                continue
            if h in new:
                ln, rows = new[h]
                if not rows:
                    seen[h] = 0
                    nskip += n
                    continue
                # 1 行から 2 件(黒勝ちか・白勝ちか)できることがある。h は先頭の 1 件にだけ付ける
                for j, (k, ek, v, sq, mv, nd, sec, lim) in enumerate(rows):
                    e = self.add(k, ek, v, solver, fid, ln, n, sq, mv, nd, sec, lim, h if j == 0 else None)
                    if j == 0:
                        seen[h] = e
                nimp += n
            elif seen.get(h):
                e = seen[h]
                self.delta[e] = self.delta.get(e, 0) + n
                nimp += n
            else:
                nskip += n
        self.c.execute("UPDATE file SET size=?,mtime=?,nline=?,nimp=?,nskip=?,counts=?,note=coalesce(?,note) WHERE id=?",
                       (size, st.st_mtime, nline, nimp, nskip, json.dumps(counts, ensure_ascii=False), ex, fid))
        return True

    def flush(self):
        self.c.executemany("UPDATE ev SET cnt=cnt+? WHERE id=?", [(n, e) for e, n in self.delta.items()])
        self.delta.clear()

    @staticmethod
    def _label(kind, t):
        k = t[0].decode("utf-8", "replace")[:12]
        if kind == "res":
            return f"R {t[2].decode('ascii', 'replace')}" if k == "R" and len(t) > 2 else k
        if kind == "p2":
            return " ".join(x.decode("ascii", "replace") for x in t[3:5]) + (" RESTRICTED" if t[-1] == b"RESTRICTED" else "") if k == "P" and len(t) >= 9 else "そのほか"
        return t[2].decode("ascii", "replace") if len(t) > 2 else k
