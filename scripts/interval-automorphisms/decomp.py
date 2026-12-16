"""(2) Direct indecomposability of down K for the connected components K of the normal
forms N(t), t of mass <= BOUND.  A nontrivial decomposition P = A x B (P has 0 and a top)
gives a, b with rk a + rk b = rk top, down a /\\ down b = {0}, |down a||down b| = |P|,
and (y, z) -> y v z an order isomorphism down a x down b -> P.  All such pairs are tested."""
import sys, json, time
from autlib import *
from common import tops_mass

BOUND = int(sys.argv[1])
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 3000

def decomposable(p):
    n = len(p.el)
    down = [0] * n
    for i in range(n):          # el sorted by rank
        m = 1 << i
        for j in p.lo[i]:
            m |= down[j]
        down[i] = m
    up = [0] * n
    for i in reversed(range(n)):
        m = 1 << i
        for j in p.up[i]:
            m |= up[j]
        up[i] = m
    top = max(range(n), key=lambda i: p.r[i])
    zero = min(range(n), key=lambda i: p.r[i])
    R = p.r[top]
    size = [bin(d).count("1") for d in down]
    bits = lambda m: [i for i in range(n) if m >> i & 1]
    for a in range(n):
        if a in (zero, top) or n % size[a]:
            continue
        for b in range(a + 1, n):
            if p.r[a] + p.r[b] != R or size[a] * size[b] != n or down[a] & down[b] != 1 << zero:
                continue
            A, B = bits(down[a]), bits(down[b])
            img = {}
            ok = True
            for y in A:
                for z in B:
                    ub = up[y] & up[z]
                    mins = [w for w in bits(ub) if not any((down[w] & ~(1 << w)) >> v & 1 for v in bits(ub))]
                    if len(mins) != 1 or mins[0] in img:
                        ok = False
                        break
                    img[mins[0]] = (y, z)
                if not ok:
                    break
            if not ok or len(img) != n:
                continue
            # order isomorphism: w <= w' iff componentwise
            ok = all(((down[w2] >> w1 & 1) == 1) == ((down[img[w2][0]] >> img[w1][0] & 1) == 1 and
                                                      (down[img[w2][1]] >> img[w1][1] & 1) == 1)
                     for w1 in img for w2 in img)
            if ok:
                return (fmt(p.el[a]), fmt(p.el[b]))
    return None

seen = {}
t0 = time.time()
for t in tops_mass(BOUND):
    if not t:
        continue
    for K in components(nf(t)):
        K = canon(K)
        if K in seen:
            continue
        p = Poset(K)
        seen[K] = "skipped(size %d)" % len(p.el) if len(p.el) > LIMIT else decomposable(p)
dec = {fmt(K): v for K, v in seen.items() if v is not None}
print(json.dumps({"bound": BOUND, "components": len(seen), "decomposable_or_skipped": dec,
                  "seconds": round(time.time() - t0, 1)}))
