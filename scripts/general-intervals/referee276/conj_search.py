"""Search for isomorphic reduced sum-free intervals with different rho (realization counts) or
different |D| (both invariants of the moves of Conjecture 9.22 by ANS-276 Theorem 2).
Values 1..VMAX, BMIN..BMAX blocks.  Usage: python3 conj_search.py VMAX BMIN BMAX [SIZECAP]"""
import sys
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from ref276 import Pair, poset_of, iso, multiset_partitions, key

VMAX, BMIN, BMAX = map(int, sys.argv[1:4])
CAP = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
buckets = defaultdict(list)
cnt = Counter()
for n in range(BMIN, BMAX + 1):
    for W in combinations_with_replacement(range(1, VMAX + 1), n):
        ys = {key(sum(p) for p in part) for part in multiset_partitions(W)}
        for y in ys:
            P = Pair(W, y)
            if not (P.reduced and P.sumfree):
                continue
            cnt['pairs'] += 1
            if P.size() > CAP:
                cnt['skipped_large'] += 1
                continue
            Q = poset_of(W, y)
            assert Q.size() == P.size()
            h = (Q.size(), Q.rank_sizes(), tuple(sorted(Counter(Q.wl()).values())))
            buckets[h].append((W, y, P.rho, len(P.D())))
    print('done blocks', n, dict(cnt), 'buckets', len(buckets), flush=True)
mixed = 0
tested = 0
found = []
members = 0
for h, L in buckets.items():
    inv = {(r, d) for (_, _, r, d) in L}
    if len(inv) < 2:
        continue
    mixed += 1
    members += len(L)
    classes = []  # [poset, set of (rho,|D|), example]
    for (W, y, r, d) in L:
        Q = poset_of(W, y)
        for cl in classes:
            tested += 1
            if iso(cl[0], Q) is not None:
                if (r, d) not in cl[1]:
                    found.append((cl[2], (W, y, r, d)))
                cl[1].add((r, d))
                break
        else:
            classes.append([Q, {(r, d)}, (W, y, r, d)])
print('FINAL', dict(cnt), 'invariant buckets', len(buckets), 'buckets with two (rho,|D|) values', mixed,
      'members of those buckets', members, 'exact iso tests', tested, 'isomorphic with different (rho,|D|)', len(found))
for x in found[:20]:
    print(x)
