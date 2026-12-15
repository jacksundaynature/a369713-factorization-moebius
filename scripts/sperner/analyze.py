"""For each shape: rank numbers W, adjacent matchings, Sperner certificate via
chains through a maximum rank, and the normalized matching property (NMP=LYM)
for every adjacent pair.

usage: python3 analyze.py OUT.jsonl CAP NMPCAP shape1 shape2 ...   (shape as 3,2,1)
"""
import json
import sys
import time

from core import levels, invert, hopcroft_karp, dinic_nmp


def analyze(shape, cap, nmpcap):
    t0 = time.time()
    r = levels(shape, cap)
    if r is None:
        return {"shape": shape, "skipped": "size>cap"}
    L, up = r
    W = [len(x) for x in L]
    size = sum(W)
    R = len(W) - 1
    m = max(range(R + 1), key=lambda k: W[k])  # first mode
    unimodal = all(W[k] <= W[k + 1] for k in range(m)) and all(W[k] >= W[k + 1] for k in range(m, R))
    adj_ok = []  # smaller-side saturating matching between k and k+1
    toward = []  # matching saturating the level farther from the mode
    for k in range(R):
        a, b = W[k], W[k + 1]
        if a <= b:
            s, _ = hopcroft_karp(up[k], a, b)
            sm = s == a
        else:
            down = invert(up[k], b)
            s, _ = hopcroft_karp(down, b, a)
            sm = s == b
        adj_ok.append(sm)
        # toward the mode m
        if k < m:
            if a <= b:
                tw = sm
            else:
                tw = False  # cannot saturate a larger level into a smaller one
        else:
            tw = sm if b <= a else False
        toward.append(tw)
    sperner_cert = all(toward)
    nmp = None
    nmp_fail = []
    if size <= nmpcap:
        nmp = True
        for k in range(R):
            ok, f, tg = dinic_nmp(up[k], W[k], W[k + 1])
            if not ok:
                nmp = False
                nmp_fail.append([k, f, tg])
    return {
        "shape": shape, "size": size, "W": W, "mode": m, "unimodal": unimodal,
        "adj_smaller_side_all": all(adj_ok),
        "adj_fail": [k for k in range(R) if not adj_ok[k]],
        "sperner_by_chains": sperner_cert,
        "nmp": nmp, "nmp_fail": nmp_fail,
        "sec": round(time.time() - t0, 2),
    }


if __name__ == "__main__":
    out = sys.argv[1]
    cap = int(sys.argv[2])
    nmpcap = int(sys.argv[3])
    with open(out, "a") as f:
        for s in sys.argv[4:]:
            shape = [int(x) for x in s.split(",")]
            res = analyze(shape, cap, nmpcap)
            f.write(json.dumps(res) + "\n")
            f.flush()
            print(json.dumps({k: res[k] for k in res if k not in ("W",)}), flush=True)
