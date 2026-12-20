"""UI の計算 1 件ぶんの結果を台帳に足す(runner.py と rebuild.py から使う)。"""
from . import derive, ingest, lean, ledger, paths, proofs
from .board import unblob
from .util import read_json


def import_run(con, imp, d, log=lambda s: None):
    """実行フォルダ d の results.res と証明木。戻り値: 検査の結果 [(ファイル名, 合否, 出力)]。"""
    job = read_json(d / "job.json") or {}
    s = job.get("settings", {})
    out = []
    res = d / "results.res"
    if res.exists():
        imp.file(str(res), "res", s.get("leaf", "y48"), s.get("goal", "black"))
        imp.flush()
        derive.settle(con, list(imp.newkeys))
    p = d / lean.RES
    if p.exists() and all(x[3] in {a["sha256"] for a in lean.info()["accepted"]} for x in lean.read_res(p)):
        imp.file(str(p), "lean", "lean")
        imp.flush()
        derive.settle(con, list(imp.newkeys))
    for name in ("proof.proof", "refutation.proof"):
        p = d / name
        if p.exists():
            r = proofs.import_one(con, imp, p)
            if r is None:
                r = con.execute("SELECT ok,output FROM proof p JOIN file f ON f.id=p.file WHERE f.path=? ORDER BY p.id DESC LIMIT 1", (paths.rel(p),)).fetchone()
            out.append((name, bool(r[0]), r[1]))
            log(f"{paths.rel(p)}: {'検査に合格' if r[0] else '検査に不合格'}")
    return out


def import_runs(con, imp, log):
    ds = ingest.ui_runs()
    for d in ds:
        import_run(con, imp, d, log)
    return len(ds)


def apply_run(d, log=lambda s: None):
    """今の台帳に足して、手前の局面まで導き直す。"""
    with ledger.lock():
        con = ledger.connect()
        try:
            before = {unblob(k) for (k,) in con.execute("SELECT key FROM pos WHERE conflict<>0")}
            imp = ingest.Importer(con)
            checks = import_run(con, imp, d, log)
            keys = list(imp.newkeys)
            if keys:
                derive.settle(con, keys)
                pre = derive.add_prefixes(con, log, [s for s in imp.newkeys.values()])
                changed = derive.derive_some(con, set(keys) | set(pre))
                derive.mark_minimal_some(con, changed)
            conf = [s for k, s in con.execute("SELECT key,seq FROM pos WHERE conflict<>0") if unblob(k) not in before]
            con.commit()
            return {"new_positions": len(keys), "checks": [{"file": a, "ok": b, "output": c} for a, b, c in checks], "new_conflicts": conf,
                    "bad_lines": imp.bad[:20]}
        finally:
            con.close()
