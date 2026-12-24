import sys, math
from functools import lru_cache
sys.setrecursionlimit(100000)
@lru_cache(maxsize=None)
def C(p):
    if p[0] == 1: return 1
    s = 0; prev = None
    for i, x in enumerate(p):
        if x >= 2 and x != prev:
            for t in range(1, x // 2 + 1):
                q = list(p[:i]) + list(p[i + 1:]) + [t, x - t]
                s += C(tuple(sorted(q, reverse=True)))
        prev = x
    return s
prev = 1
for n in range(2, int(sys.argv[1]) + 1):
    c = C((n,))
    print(n, c, "ratio %.3f" % (c / prev), "log/n %.3f" % (math.log(c) / n), flush=True); prev = c
