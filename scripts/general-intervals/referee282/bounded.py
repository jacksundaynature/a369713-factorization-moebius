#!/usr/bin/env python3
"""Bounded brute-force census (independent of the DFS): all multisets W of size 5..8 with
values in 1..V, all y obtained from a partition into |W|-4 classes of size >= 2; keep the
sum-free ones; compute the enriched type with enum4.type_at; check membership in out/mine-N.json.

Usage: python3 bounded.py V OUT.json
"""
import sys, json, itertools, time
import enum4

def main():
    V = int(sys.argv[1]); outfn = sys.argv[2]
    t0 = time.time()
    mine = {}
    ctxs = {}
    for n in (5, 6, 7, 8):
        s = set()
        for o in json.load(open("out/mine-%d.json" % n))["types"]:
            x = o["x"]
            w = sorted(x[c] for c, mc in enumerate(o["m"]) for _ in range(mc))
            vals = sorted(set(w)); m = tuple(w.count(v) for v in vals)
            if m not in ctxs:
                ctxs[m] = enum4.Ctx(m)
            ys = sorted(o["y"])
            E = [H for H in ctxs[m].parts if sorted(enum4.ssum(C, vals) for C in H) == ys][0]
            s.add(enum4.type_at(ctxs[m], vals, E)[0])
        mine[n] = s
    res = {}
    for n in (5, 6, 7, 8):
        found = set(); pairs = 0; missing = []
        for W in itertools.combinations_with_replacement(range(1, V + 1), n):
            vals = sorted(set(W)); m = tuple(W.count(v) for v in vals)
            if m not in ctxs:
                ctxs[m] = enum4.Ctx(m)
            ctx = ctxs[m]
            byy = {}
            for H in ctx.parts:
                byy.setdefault(tuple(sorted(enum4.ssum(C, vals) for C in H)), H)
            for y, E in byy.items():
                r = enum4.type_at(ctx, vals, E)
                if r is None:
                    continue
                pairs += 1
                t = r[0]
                found.add(t)
                if t not in mine[n] and len(missing) < 5:
                    missing.append((W, y))
        nmiss = len(found - mine[n])
        res[n] = {"pairs": pairs, "types_found": len(found), "not_in_mine": nmiss, "examples": missing}
        print(n, res[n], "t=%.0f" % (time.time() - t0), flush=True)
    json.dump(res, open(outfn, "w"), indent=1)

if __name__ == "__main__":
    main()
