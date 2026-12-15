"""For every NMP (=LYM) failure in a sweep file, look for a one-element witness:
x of rank k with |up(x)| * W_k < W_{k+1}   (then A={x} violates NMP), or
y of rank k+1 with |down(y)| * W_{k+1} < W_k."""
import json, sys
from core import levels, invert
tot = expl = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        d = json.loads(line)
        if d.get("nmp") is not False: continue
        L, up = levels(d["shape"])
        W = d["W"]
        for k, f, tg in d["nmp_fail"]:
            tot += 1
            down = invert(up[k], W[k+1])
            wit = [("up", len(nb), L[k][i]) for i, nb in enumerate(up[k]) if len(nb) * W[k] < W[k+1]]
            wit += [("down", len(nb), L[k+1][j]) for j, nb in enumerate(down) if len(nb) * W[k+1] < W[k]]
            if wit: expl += 1
            print(d["shape"], "rank", k, "W", W[k], W[k+1], "deficit", tg - f, "nwit", len(wit), "e.g.", wit[:2])
print("failures", tot, "with singleton witness", expl)
