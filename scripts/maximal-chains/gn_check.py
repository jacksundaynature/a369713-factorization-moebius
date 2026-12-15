"""G_n = #maximal chains of Pi_n in which P={0,1} and Q={2,3} are both blocks at some time and the
first later merge touching P or Q is not P+Q.  Direct memoised count in Pi_n; compare with
4 n!(n-3)!/(15 2^(n-1))."""
import sys
from functools import lru_cache
from math import factorial
P, Q = frozenset({0, 1}), frozenset({2, 3})
def count(n):
    @lru_cache(None)
    def f(state, phase):
        # phase 0: not yet both present (or never will); 1: both present, waiting; 2: defect done
        blocks = list(state)
        if len(blocks) == 1:
            return 1 if phase == 2 else 0
        tot = 0
        for i in range(len(blocks)):
            for j in range(i+1, len(blocks)):
                a, b = blocks[i], blocks[j]
                new = frozenset([x for t, x in enumerate(blocks) if t not in (i, j)] + [a | b])
                ph = phase
                if phase == 1 and (a in (P, Q) or b in (P, Q)):
                    ph = 0 if {a, b} == {P, Q} else 2
                    if ph == 0: ph = -1   # merged together: no defect possible any more
                if ph == 0 and P in new and Q in new:
                    ph = 1
                if ph == -1:
                    continue
                tot += f(new, ph)
        return tot
    return f(frozenset(frozenset([i]) for i in range(n)), 0)
for n in range(4, int(sys.argv[1])+1):
    g = count(n); pred = 4*factorial(n)*factorial(n-3)//(15*2**(n-1)) if n >= 5 else 0
    print(n, g, pred, g == pred, flush=True)
