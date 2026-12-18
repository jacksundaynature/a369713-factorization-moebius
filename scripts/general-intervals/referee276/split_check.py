"""Theorem 2 (iii) of ANS-276: for every splitting with (P1),(P2) of a reduced sum-free pair
(values 1..VMAX, 3..BMAX blocks): M1 and M2 disjoint, D(P) = {z1+z2} bijectively, packing
componentwise (checked when |D|<=DCAP), rho = rho1*rho2.  Usage: python3 split_check.py VMAX BMAX [DCAP]"""
import sys
from itertools import combinations_with_replacement
from collections import Counter
from ref276 import Pair, multiset_partitions, key, msub, all_subms
from check_local import pack

VMAX, BMAX = int(sys.argv[1]), int(sys.argv[2])
DCAP = int(sys.argv[3]) if len(sys.argv) > 3 else 60
cnt = Counter()
bad = []


def splittings(P):
    out = []
    for y1 in set(all_subms(P.y)):
        if not y1 or len(y1) == len(P.y):
            continue
        cands = None
        for R in P.reals:
            poss = set()
            for mask in range(1 << len(R)):
                ch = [R[i] for i in range(len(R)) if mask >> i & 1]
                if key(sum(c) for c in ch) == y1:
                    poss.add(key(x for c in ch for x in c))
            cands = poss if cands is None else cands & poss
        for W1 in cands:
            out.append((W1, y1))
    return out


for n in range(4, BMAX + 1):
    for W in combinations_with_replacement(range(1, VMAX + 1), n):
        ys = {key(sum(p) for p in part) for part in multiset_partitions(W)}
        for y in ys:
            P = Pair(W, y)
            if not (P.reduced and P.sumfree):
                continue
            cnt['pairs'] += 1
            for (W1, y1) in splittings(P):
                W2, y2 = msub(W, W1), msub(y, y1)
                P1, P2 = Pair(W1, y1), Pair(W2, y2)
                cnt['P1'] += 1
                if P.size() != P1.size() * P2.size():
                    continue
                cnt['P1P2'] += 1
                ok = not (P1.M & P2.M)
                ok &= P.rho == P1.rho * P2.rho
                prod = {key(a + b) for a in P1.D() for b in P2.D()}
                ok &= prod == P.D() and len(P.D()) == len(P1.D()) * len(P2.D())
                if len(P.D()) <= DCAP:
                    cnt['order_checked'] += 1
                    D1, D2 = sorted(P1.D()), sorted(P2.D())
                    for a in D1:
                        for b in D2:
                            for a2 in D1:
                                for b2 in D2:
                                    if pack(key(a + b), key(a2 + b2)) != (pack(a, a2) and pack(b, b2)):
                                        ok = False
                if not ok:
                    bad.append((W, y, W1, y1))
    print('done blocks', n, dict(cnt), flush=True)
print('FINAL', dict(cnt), 'failures', len(bad))
for x in bad[:10]:
    print(x)
