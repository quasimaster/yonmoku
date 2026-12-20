"""探索器(c_t_outer.exe・c_t_leaf.exe)を作り、57 手目の判定表を用意する。最初に 1 回実行する。

    python build.py

g++(MSYS2 など)が要る。判定表は、リポジトリにある web/public/endgame の圧縮ファイルを weights/endgame に展開する(約 54 MB)。
"""
import gzip
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ATLAS = REPO / "weights" / "endgame" / "atlas_canonical_compact_e8.bin"
SRC = REPO / "web" / "public" / "endgame" / "e8-29078062.bin.gz"
SHA = "29078062f258e9b550b21675eff539061d8d4c5a7c22b165cf14a8c24a379fbd"


def main():
    sys.stdout.reconfigure(errors="replace")
    if not shutil.which("g++"):
        sys.exit("g++ が見つかりません。MSYS2 などで入れて、PATH に加えてください")
    for name, opt in (("c_t_outer", ["-lshell32"]), ("c_t_leaf", ["-march=native"])):
        print(f"{name}.exe を作っています…", flush=True)
        r = subprocess.run(["g++", "-std=c++17", "-O2", "-static", f"{name}.cpp", "c_t_win.cpp", *opt, "-o", f"{name}.exe"], cwd=HERE)
        if r.returncode:
            sys.exit("失敗しました")
    if not ATLAS.exists():
        print("判定表を展開しています…", flush=True)
        data = gzip.decompress(SRC.read_bytes())
        if hashlib.sha256(data).hexdigest() != SHA:
            sys.exit("判定表の中身が想定と違います")
        ATLAS.write_bytes(data)
    print("できました")


if __name__ == "__main__":
    main()
