"""Definition-level computation of first-kind Whitney numbers w_k(lambda).

V_lambda = multiset partitions of the multiset with colour multiplicities lambda,
ordered by refinement: y <= x iff the blocks of y can be grouped into groups whose
sums are exactly the blocks of x.  mu(0,x) by the plain recursion over ALL y < x
(pairwise comparability test, no structural shortcut).  rank x = mass - #blocks.
w_k = sum_{rank x = k} mu(0,x).
Usage: python3 brute.py MAXMASS  -> prints  shape : w_0..w_r
"""
import sys
from functools import lru_cache


def partitions_int(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions_int(n - p, p):
            yield (p,) + rest


def subvecs(v):
    if not v:
        yield ()
        return
    for a in range(v[0] + 1):
        for r in subvecs(v[1:]):
            yield (a,) + r


def mset_partitions(lam):
    """all multiset partitions of vector lam, blocks in nonincreasing lex order"""
    lam = tuple(lam)
    out = []

    def rec(rem, maxb, acc):
        if not any(rem):
            out.append(tuple(acc))
            return
        for b in subvecs(rem):
            if any(b) and b <= maxb:
                acc.append(b)
                rec(tuple(r - c for r, c in zip(rem, b)), b, acc)
                acc.pop()
    rec(lam, lam, [])
    return out


def leq(y, x):
    """can blocks of y be grouped into the blocks of x (multiset)?"""
    y = list(y)
    x = sorted(x, reverse=True)

    def fill(yi_left, xs):
        # assign y blocks one at a time to remaining capacities xs
        if not yi_left:
            return all(not any(c) for c in xs)
        b = yi_left[0]
        seen = set()
        for i, c in enumerate(xs):
            if c in seen:
                continue
            seen.add(c)
            if all(bb <= cc for bb, cc in zip(b, c)):
                nc = tuple(cc - bb for bb, cc in zip(b, c))
                ys = xs[:i] + [nc] + xs[i + 1:]
                if fill(yi_left[1:], ys):
                    return True
        return False
    return fill(sorted(y, reverse=True), x)


def whitney(lam):
    n = sum(lam)
    E = mset_partitions(lam)
    E.sort(key=lambda x: -len(x))  # by rank increasing
    mu = {}
    for x in E:
        if len(x) == n:
            mu[x] = 1
            continue
        s = 0
        for y in E:
            if len(y) <= len(x):
                break
            if leq(y, x):
                s += mu[y]
        mu[x] = -s
    w = [0] * n
    for x in E:
        w[n - len(x)] += mu[x]
    return w, len(E)


if __name__ == "__main__":
    M = int(sys.argv[1])
    for n in range(1, M + 1):
        for lam in partitions_int(n):
            w, N = whitney(lam)
            print(",".join(map(str, lam)), ":", " ".join(map(str, w)), "| N=%d" % N, flush=True)
