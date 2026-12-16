# Lemma LC check: in V_lambda (|lambda| <= N) two distinct elements with >= 2 nonunit blocks never have the same
# set of lower covers; also lists the (simple, non-simple) twin types that do occur.
import sys, time
sys.path.insert(0, '../REQ-257')
from vposet import partitions, build_up, bottom_of, down_covers
from collections import defaultdict, Counter
N = int(sys.argv[1]); t0 = time.time()
def nonunit(x): return tuple(b for b in x if sum(b) >= 2)
bad = 0; mixed = Counter(); total = 0
for n in range(2, N + 1):
    for lam in partitions(n):
        up = build_up(bottom_of(lam)); dn = down_covers(up); total += len(up)
        groups = defaultdict(list)
        for x in up:
            if len(nonunit(x)) >= 1 and sum(sum(b) - 1 for b in nonunit(x)) >= 2:
                groups[frozenset(dn[x])].append(x)
        for S, xs in groups.items():
            ns = [x for x in xs if len(nonunit(x)) >= 2]
            if len(ns) >= 2: bad += 1; print('COUNTEREXAMPLE', lam, [nonunit(x) for x in ns])
            if len(xs) >= 2:
                key = tuple(sorted(len(nonunit(x)) for x in xs)); mixed[key] += 1
print('elements', total, 'non-simple pairs with equal lower covers:', bad, ' twin types (numbers of nonunit blocks):', dict(mixed), '%.1fs' % (time.time() - t0))
