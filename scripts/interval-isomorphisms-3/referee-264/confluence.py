"""Combinatorial check of the R2 normal-form claims of ANS-263 section 3 (no posets).
All multisets of <= 4 blocks over 3 colours, exponents <= 4, degrees 2..5 (masses up to 20)."""
import time
from itertools import product, combinations_with_replacement
from lib264 import *
t0 = time.time()
monos = [m for m in product(range(5), repeat=3) if 2 <= deg(m) <= 5]
cnt = 0; multi = 0; e = [0] * 5
for k in range(1, 5):
    for bl in combinations_with_replacement(monos, k):
        bl = list(bl); cnt += 1
        sp = splittable(bl)
        ts = [t for t, u in sp]
        if len(ts) != len(set(ts)): e[0] += 1                        # a block splittable in two colours
        us = [u for t, u in sp]
        if len(us) != len(set(us)): e[1] += 1                        # two blocks splittable in one colour
        if len(sp) >= 2: multi += 1
        nf = canon(N(bl, with21=False))
        for t, u in sp:
            z = split(bl, t, u)
            # splittable blocks after the split = the old ones minus (t,u), and nothing new
            old = sorted((bl[s], w) for s, w in sp if s != t)
            new = sorted((z[s], w) for s, w in splittable(z))
            if old != new: e[2] += 1
            if canon(N(z, with21=False)) != nf: e[3] += 1          # one R2 step does not change N
        if splittable(N(bl, with21=False)): e[4] += 1               # N is stable (idempotent)
print('multisets', cnt, 'with >= 2 splittable blocks', multi)
print('two colours in one block:', e[0], ' one colour in two blocks:', e[1], ' split changes others:', e[2],
      ' N(one R2 step) != N(x):', e[3], ' N not stable:', e[4], '%.1fs' % (time.time() - t0))
