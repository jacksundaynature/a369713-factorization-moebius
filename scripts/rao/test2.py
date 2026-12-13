# cross-check explicit S order against brute-force V order restricted to S
from poset import multiset_partitions, leq_V, in_S
import smodel
import sys
for a in range(1, int(sys.argv[1])+1):
    E = [x for x in multiset_partitions(a, 3) if in_S(x)]
    def conv(x):
        B = tuple(sorted(b for b in x if b[1] >= 1)); f = int((2, 0) in x)
        return (B, f)
    C = [conv(x) for x in E]
    assert len(set(C)) == len(C)
    SE = set(smodel.elements(a))
    # top (a,3) is U(a); bottom is all singletons -> blue blocks (0,1)x3 = D(0,0,0)
    assert set(C) == SE, (a, set(C) ^ SE)
    bad = 0
    for x, cx in zip(E, C):
        for y, cy in zip(E, C):
            if leq_V(x, y) != smodel.leq(cx, cy): bad += 1
    print(a, len(E), 'mismatches', bad)
