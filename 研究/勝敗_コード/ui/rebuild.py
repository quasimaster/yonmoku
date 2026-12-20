"""台帳を元のファイルから作り直す。

    python rebuild.py            # 続きから(途中で止めても、済んだファイルは飛ばす)
    python rebuild.py --fresh    # はじめから
    python rebuild.py --sec 500  # 500 秒で区切って止める(続きはもう一度起動)

元の .res・.proof は読むだけ。新しい台帳は別のファイルに作り、できあがってから置き換える。
"""
import argparse
import os
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from uilib import derive, ingest, ledger, paths, proofs, update  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--sec", type=float, default=0)
    a = ap.parse_args()
    t0 = time.time()

    def log(s):
        print(f"{time.time() - t0:7.1f}s {s}", flush=True)

    def late():
        return (a.sec and time.time() - t0 > a.sec) or (paths.DATA / "STOP").exists()      # data/STOP を置くと区切りで止まる

    if a.fresh:
        for x in ("", "-journal", "-wal", "-shm"):
            p = paths.DB_BUILD.with_name(paths.DB_BUILD.name + x)
            if p.exists():
                p.unlink()
    con = ledger.connect(paths.DB_BUILD)
    con.executescript(ledger.SCHEMA)
    con.execute("CREATE INDEX IF NOT EXISTS ev_h ON ev(h)")
    step = ledger.get_meta(con, "step", "res")
    imp = ingest.Importer(con)
    if step == "res":
        src = ingest.sources()
        tc = time.time()
        log(f"結果ファイル {len(src)} 個")
        for i, (p, kind, solver) in enumerate(src):
            if imp.file(p, kind, solver) and time.time() - tc > 90:
                imp.flush()
                con.commit()
                tc = time.time()
            if late():
                imp.flush()
                con.commit()
                return log(f"区切り({i + 1}/{len(src)} まで)")
        imp.flush()
        con.commit()
        for r in imp.bad[:20]:
            log(f"読めない行: {r}")
        log(f"根拠 {con.execute('SELECT count(*) FROM ev').fetchone()[0]} 件、局面 {len(imp.keys)} 手順")
        con.executescript(ledger.INDEX)
        derive.settle(con)
        ledger.set_meta(con, "bad_res", len(imp.bad))
        ledger.set_meta(con, "step", "proof")
        con.commit()
        step = "proof"
    if step == "proof":
        pf = ingest.proofs()
        log(f"証明木 {len(pf)} 本を検査する")
        for i, p in enumerate(pf):
            r = proofs.import_one(con, imp, p)
            con.commit()
            if r and not r[0]:
                log(f"不合格: {paths.rel(p)}")
            if late():
                imp.flush()
                con.commit()
                return log(f"区切り({i + 1}/{len(pf)} まで)")
        derive.settle(con)
        ledger.set_meta(con, "step", "derive")
        con.commit()
        step = "derive"
    with ledger.lock():
        if step == "derive":
            n = update.import_runs(con, imp, log)
            log(f"この UI の計算 {n} 件を取り込んだ")
            derive.settle(con)
            derive.add_prefixes(con, log)
            log(f"局面 {con.execute('SELECT count(*) FROM pos').fetchone()[0]}(途中の局面を含む)")
            derive.derive_all(con, log)
            m = derive.mark_minimal(con, log)
            log(f"最も浅い局面 {m}")
            con.execute("ANALYZE")
            ledger.set_meta(con, "step", "done")
            ledger.set_meta(con, "built", time.strftime("%Y-%m-%d %H:%M:%S"))
            con.commit()
        con.close()
        for i in range(60):
            try:
                os.replace(paths.DB_BUILD, paths.DB)
                break
            except PermissionError:      # サーバが読んでいる最中
                time.sleep(0.5)
        else:
            return log("台帳が使用中で置き換えられません。サーバを止めてもう一度起動してください")
    log("できました")


if __name__ == "__main__":
    main()
