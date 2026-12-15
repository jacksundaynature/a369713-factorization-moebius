"""Number of vector partitions of lam: coefficient of x^lam in prod_{0<b<=lam} 1/(1-x^b)."""
import itertools, sys
import numpy as np
lam = eval(sys.argv[1])
shape = tuple(k + 1 for k in lam)
f = np.zeros(shape, dtype=object); f[(0,) * len(lam)] = 1
for b in itertools.product(*[range(k + 1) for k in lam]):
    if not any(b): continue
    # unbounded knapsack along direction b: f[t] += f[t-b], increasing t
    sl_dst = tuple(slice(bi, None) for bi in b)
    # iterate over multiples: process layers t = s + j*b in increasing j
    jmax = min(k // bi for k, bi in zip(lam, b) if bi)
    for j in range(1, jmax + 1):
        dst = tuple(slice(j * bi, None) if True else None for bi in b)
        src = tuple(slice((j - 1) * bi, k + 1 - bi) for bi, k in zip(b, lam))
        # only add contributions from the previous layer: done by sequential sweep below
    # simple correct sequential implementation using slicing by successive shifts:
    g = f.copy()
    for j in range(1, jmax + 1):
        src = tuple(slice(0, k + 1 - j * bi) for bi, k in zip(b, lam))
        dst = tuple(slice(j * bi, None) for bi in b)
        g[dst] = g[dst] + f[src]
    f = g
print(lam, f[tuple(lam)])
