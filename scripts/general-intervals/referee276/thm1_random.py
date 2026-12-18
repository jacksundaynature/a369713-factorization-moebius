"""Theorem 1 of ANS-276 on random batches where groups share letters (u_i = v_j) and on
hand-made cases.  For every selected subset S of groups with (C1),(C2):
 - standard-family quotient has |[W,y]| elements,
 - all standard  =>  |[W_S,y_S]| = |[W,y]| (and actual isomorphism when small),
 - some nonstandard  =>  |[W_S,y_S]| > |[W,y]|.
Usage: python3 thm1_random.py TRIALS SEED"""
import sys, random
from itertools import product, combinations
from collections import Counter
from ref276 import Pair, candidates, c1, c2, replace, key, families_in, Gof, poset_of, iso


def standardize(R, groups):
    R = list(R)
    for (u, k, v) in groups:
        R.remove(Gof(u, k, v))
        R += [key((u, u)), Gof(u, k - 1, v)]
    return key(R)


def test(W, y, cnt, verbose=False):
    P = Pair(W, y)
    if not (P.reals and P.reduced and P.sumfree):
        return
    gs = [g for g in candidates(P) if c1(P, *g) and c2(P, *g)]
    if len(gs) < 2:
        return
    share = any(g[2] is not None and g[2] == h[0] for g in gs for h in gs)
    cnt['inputs'] += 1
    cnt['inputs_sharing'] += share
    n0 = P.size()
    for r in range(1, len(gs) + 1):
        for sel in combinations(gs, r):
            W2, y2 = replace(W, y, list(sel))
            P2 = Pair(W2, y2)
            std = {standardize(R, sel) for R in P.reals}
            allstd = set(P2.reals) == std
            Dstd = set()
            for R in std:
                for combo in product(*[sorted(families_in(c)) for c in R if len(c) >= 2]):
                    Dstd.add(key(x for f in combo for x in f))
            q = len({P2.bracket(z) for z in Dstd})
            n2 = P2.size()
            ok = q == n0 and (n2 == n0 if allstd else n2 > n0)
            if allstd and n0 <= 300:
                ok &= iso(poset_of(W, y), poset_of(W2, y2)) is not None
                cnt['iso_tested'] += 1
            cnt['batches'] += 1
            cnt['batches_allstd' if allstd else 'batches_nonstd'] += 1
            if not ok:
                cnt['FAIL'] += 1
                print('FAIL', W, y, sel)
            if verbose:
                print(' ', sel, 'rho', P.rho, P2.rho, 'sizes', n0, n2, 'std quotient', q)


cnt = Counter()
# hand-made: G1=a^3 b, G2=b^3 a (shared bridge ab)
print('hand 1');  test((10,) * 4 + (13,) * 4, (43, 49), cnt, True)
print('hand 2');  test((10,) * 5 + (13,) * 4 + (7, 8), (53, 49, 15), cnt, True)   # a^4 b, b^3 a, pair
print('hand 3');  test((10,) * 4 + (13,) * 3 + (29,) + (5, 6), (43, 68, 11), cnt, True)  # a^3 b, b^3 c(=29)
T, seed = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
for t in range(T):
    a, b, c = rng.sample(range(4, 30), 3)
    k1, k2 = rng.choice((3, 4)), rng.choice((3, 4))
    mode = rng.randrange(3)
    if mode == 0:
        g1, g2 = (a,) * k1 + (b,), (b,) * k2 + (a,)
    elif mode == 1:
        g1, g2 = (a,) * k1 + (b,), (b,) * k2 + (c,)
    else:
        g1, g2 = (a,) * k1 + (b,), (b,) * k2
    rest = []
    ys = [sum(g1), sum(g2)]
    for _ in range(rng.randrange(1, 4)):
        cl = [rng.randrange(2, 30) for _ in range(rng.choice((2, 2, 3)))]
        rest += cl
        ys.append(sum(cl))
    test(key(g1 + g2 + tuple(rest)), key(ys), cnt)
    if t % 200 == 0:
        print(t, dict(cnt), flush=True)
print('FINAL', dict(cnt))
