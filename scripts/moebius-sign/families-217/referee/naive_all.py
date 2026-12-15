"""Naive all-interval audit (no symmetry), to compare with the orbit engine's JSON fields."""
import json
import sys
from eng import *

lam = eval(sys.argv[1])
P = all_partitions(lam)
bot = canon([tuple(1 if j == i else 0 for j in range(len(lam))) for i, k in enumerate(lam) for _ in range(k)])
pairs = badA = zeroA = badB = zeroB = 0
maxabs = 0
wit = None
for v in P:
    elems, covers = down_set(v)
    mu = mobius_to_top(elems, covers, v)
    for u in elems:
        if u == v:
            continue
        pairs += 1
        m = mu[u]
        r = len(u) - len(v)
        maxabs = max(maxabs, abs(m))
        if (-m if r % 2 else m) < 0:
            badA += 1
            if wit is None:
                wit = (u, v, r, m)
        if m == 0:
            zeroA += 1
    if v != bot:
        m = mu[bot]
        r = len(bot) - len(v)
        if (-m if r % 2 else m) < 0:
            badB += 1
        if m == 0:
            zeroB += 1
print(json.dumps({'shape': lam, 'N': len(P), 'pairs': pairs, 'badA': badA, 'zeroA': zeroA,
                  'badB': badB, 'zeroB': zeroB, 'max_abs': maxabs}))
print('first witness', wit)
