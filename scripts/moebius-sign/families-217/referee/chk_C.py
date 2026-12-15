"""Exhaustive / random test of Proposition C (identity (C)) of ANS-217, independent code.

usage: python3 chk_C.py exh "(4,2,2)"          all intervals [W,v] with W containing {x},{x}
       python3 chk_C.py rnd "(7,2,2)" N seed   random intervals
For every doubled coordinate x (multiplicity exactly 2).
"""
import random
import sys
from eng import *


def E_terms(W, x):
    W = list(W)
    W.remove(x)
    W.remove(x)
    W0 = W
    att = set()
    for b in set(W0):
        r = list(W0)
        r.remove(b)
        att.add(canon(r + [add(b, x), x]))
    cro = set()
    for i in range(len(W0)):
        for j in range(i + 1, len(W0)):
            r = [W0[k] for k in range(len(W0)) if k not in (i, j)]
            cro.add(canon(r + [add(W0[i], x), add(W0[j], x)]))
    return att, cro


def check(W, v, mu, x, stats):
    r = len(W) - len(v)
    excluded = (r < 3) or (x in v) or (tuple(2 * t for t in x) in v)
    att, cro = E_terms(W, x)
    rhs = -sum(mu.get(a, 0) for a in att) - sum(mu.get(c, 0) for c in cro)
    ok = (rhs == mu[W])
    key = 'excl' if excluded else 'main'
    stats[key + '_n'] = stats.get(key + '_n', 0) + 1
    if not ok:
        stats[key + '_fail'] = stats.get(key + '_fail', 0) + 1
        if not excluded and stats.get('shown', 0) < 5:
            stats['shown'] = stats.get('shown', 0) + 1
            print('FAIL', W, v, mu[W], rhs)
    if not excluded:
        # sign data: attaching / crossing terms
        pass


def units(lam):
    out = []
    for i, k in enumerate(lam):
        e = tuple(1 if j == i else 0 for j in range(len(lam)))
        out += [e] * k
    return out


def rand_partition(lam, rng):
    us = units(lam)
    rng.shuffle(us)
    nb = rng.randint(1, len(us))
    bl = [None] * nb
    for i, u in enumerate(us):
        j = rng.randrange(nb) if i >= nb else i
        bl[j] = u if bl[j] is None else add(bl[j], u)
    return canon(bl)


def rand_refine_with_pair(v, x, rng):
    """random refinement of v in which both units of x are singletons."""
    out = []
    for b in v:
        b = list(b)
        k = len(b)
        xi = x.index(1)
        nx = b[xi]
        b[xi] = 0
        out += [x] * nx
        us = []
        for i, c in enumerate(b):
            e = tuple(1 if j == i else 0 for j in range(k))
            us += [e] * c
        if not us:
            continue
        rng.shuffle(us)
        nb = rng.randint(1, len(us))
        bl = [None] * nb
        for i, u in enumerate(us):
            j = rng.randrange(nb) if i >= nb else i
            bl[j] = u if bl[j] is None else add(bl[j], u)
        out += bl
    return canon(out)


def doubled(lam):
    xs = []
    for i, k in enumerate(lam):
        if k == 2:
            xs.append(tuple(1 if j == i else 0 for j in range(len(lam))))
    return xs


if __name__ == '__main__':
    mode = sys.argv[1]
    lam = eval(sys.argv[2])
    xs = doubled(lam)
    stats = {}
    if mode == 'exh':
        for v in all_partitions(lam):
            elems, covers = down_set(v)
            mu = mobius_to_top(elems, covers, v)
            for W in elems:
                for x in xs:
                    if W.count(x) == 2:
                        check(W, v, mu, x, stats)
    else:
        N = int(sys.argv[3])
        rng = random.Random(int(sys.argv[4]))
        done = 0
        while done < N:
            v = rand_partition(lam, rng)
            x = rng.choice(xs)
            if x in v or tuple(2 * t for t in x) in v:
                continue
            W = rand_refine_with_pair(v, x, rng)
            if len(W) - len(v) < 3 or len(W) - len(v) > 11:
                continue
            m, elems, covers, mu = mu_interval(W, v)
            check(W, v, mu, x, stats)
            done += 1
    print(lam, mode, stats)
