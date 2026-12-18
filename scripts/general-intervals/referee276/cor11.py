"""Exhaustive check of Corollary 1.1 (ANS-276): for reduced sum-free (W,y), values 1..VMAX,
3..BMAX blocks, and every class G=u^k v^eps (k=3,4) with (C1),(C2):
(C3) <=> rho equal <=> |interval| equal <=> actual poset isomorphism (direct definition).
Usage: python3 cor11.py VMAX BMAX [ISOCAP]"""
import sys
from itertools import combinations_with_replacement
from collections import Counter
from ref276 import Pair, candidates, c1, c2, c3, replace, poset_of, iso, multiset_partitions, key

VMAX, BMAX = int(sys.argv[1]), int(sys.argv[2])
ISOCAP = int(sys.argv[3]) if len(sys.argv) > 3 else 400
cnt = Counter()
bad = []
for n in range(3, BMAX + 1):
    for W in combinations_with_replacement(range(1, VMAX + 1), n):
        ys = {key(sum(p) for p in part) for part in multiset_partitions(W)}
        for y in ys:
            P = Pair(W, y)
            if not (P.reduced and P.sumfree):
                continue
            cnt['pairs'] += 1
            for (u, k, v) in candidates(P):
                if not (c1(P, u, k, v) and c2(P, u, k, v)):
                    continue
                cnt['C1C2'] += 1
                W2, y2 = replace(W, y, [(u, k, v)])
                P2 = Pair(W2, y2)
                a = c3(P2, u, k, v)
                b = P2.rho == P.rho
                cc = P2.size() == P.size()
                row = [a, b, cc]
                if P.size() <= ISOCAP:
                    d = iso(poset_of(W, y), poset_of(W2, y2)) is not None
                    row.append(d)
                    cnt['iso_tested'] += 1
                cnt['C3' if a else 'notC3'] += 1
                if len(set(row)) != 1:
                    bad.append((W, y, (u, k, v), row))
    print('done blocks', n, dict(cnt), flush=True)
print('FINAL', dict(cnt))
print('disagreements', len(bad))
for x in bad[:20]:
    print(x)
