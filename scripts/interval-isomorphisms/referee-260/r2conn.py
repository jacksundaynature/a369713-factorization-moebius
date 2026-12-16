# R2 sharpness restricted: T in a connected component with >=2 blocks vs T isolated
import itertools
from collections import Counter
exec(open("checks2.py").read().split("r3_ok = r3_bad")[0])
tab = Counter()
for x in allx:
    nc = len(x[0])
    for ti in range(len(x)):
        T = x[ti]; R = list(x[:ti] + x[ti + 1:])
        for u in range(nc):
            k = T[u]
            if k < 2: continue
            others = [c for c in range(nc) if c != u and T[c] > 0]
            if len(others) > 1 or (others and T[others[0]] != 1): continue
            eps = len(others)
            if k == 2 and eps == 0: continue
            isolated = all(sum(min(a, b) for a, b in zip(T, C)) <= 1 for C in R)
            ctx = "single" if not R else ("isolated" if isolated else ("conn" if connected(list(x)) else "in-comp"))
            cond = all(C[u] <= 1 for C in R)
            u2 = tuple(2 if c == u else 0 for c in range(nc))
            Tm = tuple(T[c] - (1 if c == u else 0) for c in range(nc))
            y = canon(R + [u2, Tm])
            iso = isomorphic(g_of(x), g_of(y))
            tab[(k if k <= 4 else ">=5", eps, ctx, cond, iso)] += 1
for key in sorted(tab, key=str): print(key, tab[key])
