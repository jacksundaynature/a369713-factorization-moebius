#!/usr/bin/env python3
"""Compare type sets: recompute my enriched type from every Codex witness (w, y) by brute force.

Usage: python3 compare.py CODEX_DIR OUT.json   (reads CODEX_DIR/enum-N-0-None.json and out/mine-N.json)
"""
import sys, json, os
import enum4

def my_type(ctxs, w, y):
    vals = sorted(set(w))
    m = tuple(w.count(v) for v in vals)
    if m not in ctxs:
        ctxs[m] = enum4.Ctx(m)
    ctx = ctxs[m]
    ys = sorted(y)
    Es = [H for H in ctx.parts if sorted(enum4.ssum(C, vals) for C in H) == ys]
    if not Es:
        return "NOT_REDUCED_OR_NO_REALIZATION", None
    r = enum4.type_at(ctx, vals, Es[0])
    if r is None:
        return "NOT_SUMFREE", None
    # also check that no partition with a singleton class realizes y (reducedness, directly)
    return r[0], r[1]["vi"]

def main():
    cdir, outfn = sys.argv[1], sys.argv[2]
    report = {}
    allc, allm = set(), set()
    for n in (5, 6, 7, 8):
        ctxs = {}
        cod = json.load(open(os.path.join(cdir, "enum-%d-0-None.json" % n)))
        ctypes, bad, cvi = [], [], 0
        for rec in cod["records"]:
            t, vi = my_type(ctxs, sorted(rec["w"]), rec["y"])
            if isinstance(t, str):
                bad.append((rec["w"], rec["y"], t))
                continue
            ctypes.append(t)
            cvi += (not vi)
        mine = json.load(open("out/mine-%d.json" % n))
        mtypes = []
        for o in mine["types"]:
            x = o["x"]
            w = sorted(x[c] for c, mc in enumerate(o["m"]) for _ in range(mc))
            t, vi = my_type(ctxs, w, o["y"])
            assert not isinstance(t, str)
            mtypes.append(t)
        cs, ms = set(ctypes), set(mtypes)
        report[n] = {"codex_records": len(cod["records"]), "codex_bad": bad[:5], "codex_bad_count": len(bad),
                     "codex_distinct_types": len(cs), "codex_nonVI": cvi,
                     "mine": len(mtypes), "mine_distinct": len(ms),
                     "only_codex": len(cs - ms), "only_mine": len(ms - cs),
                     "examples_only_codex": [repr(t) for t in list(cs - ms)[:3]],
                     "examples_only_mine": [repr(t) for t in list(ms - cs)[:3]]}
        print(n, {k: v for k, v in report[n].items() if not k.startswith("examples")}, flush=True)
        allc |= cs; allm |= ms
    report["total"] = {"codex": len(allc), "mine": len(allm), "common": len(allc & allm)}
    print("TOTAL", report["total"])
    json.dump(report, open(outfn, "w"), indent=1)

if __name__ == "__main__":
    main()
