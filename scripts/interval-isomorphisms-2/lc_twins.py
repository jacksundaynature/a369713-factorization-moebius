# pairs of distinct elements of V_lambda (|lambda|<=N) with the same set of lower covers, by type
import sys
sys.path.insert(0, '../REQ-257')
from vposet import partitions, build_up, bottom_of, down_covers
from collections import defaultdict, Counter
N = int(sys.argv[1])
stat = Counter(); ex = {}
def nonunit(x): return tuple(b for b in x if sum(b) >= 2)
for n in range(2, N + 1):
    for lam in partitions(n):
        up = build_up(bottom_of(lam)); dn = down_covers(up)
        groups = defaultdict(list)
        for x in up:
            if x == bottom_of(lam): continue
            groups[frozenset(dn[x])].append(x)
        for S, xs in groups.items():
            if len(xs) > 1:
                kinds = tuple(sorted(len(nonunit(x)) for x in xs))
                k = (len(S), kinds); stat[k] += 1
                ex.setdefault(k, (lam, [nonunit(x) for x in xs]))
for k, v in sorted(stat.items()): print('|LC|=%d nonunit-counts %s : %d  e.g. %s' % (k[0], k[1], v, ex[k]))
