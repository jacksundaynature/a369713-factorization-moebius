"""Invariant D: for a coatom c of a graded poset with top, D(c) = number of
corank-2 elements w < c having exactly 2 upper covers.
Computed combinatorially for I = [0, {alpha,beta}] in V_lambda and for V_nu.
Standard library only."""
import sys
from itertools import product, combinations
from coatom_rv import mparts, shapes, coatoms


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


from functools import lru_cache


@lru_cache(maxsize=None)
def _kp(v, k, maxb):
    if k == 0:
        return [()] if not any(v) else []
    if not any(v):
        return []
    out = []
    for b in product(*[range(x + 1) for x in v]):
        if not any(b) or (maxb is not None and b > maxb):
            continue
        r = sub(v, b)
        for rest in _kp(r, k - 1, b):
            out.append((b,) + rest)
    return out


def kparts(v, k):
    """multiset partitions of v into exactly k blocks (k small)"""
    return [tuple(sorted(p)) for p in _kp(tuple(v), k, None)]


def in_I(pi, alpha):
    """multiset partition pi (tuple of blocks) is <= {alpha, beta} iff a sub-multiset sums to alpha"""
    d = len(alpha)
    sums = {tuple([0] * d)}
    for b in pi:
        sums |= {add(s, b) for s in sums if all(x <= y for x, y in zip(add(s, b), alpha))}
    return alpha in sums


def merges(pi):
    out = set()
    k = len(pi)
    for i, j in combinations(range(k), 2):
        rest = [pi[t] for t in range(k) if t != i and t != j]
        rest.append(add(pi[i], pi[j]))
        out.add(tuple(sorted(rest)))
    return out


def D_I(alpha, beta):
    """returns dict coatom-of-I -> D, for I=[0,{alpha,beta}] (top has 2 blocks)."""
    co = set()
    for k1 in (1, 2):
        for s in kparts(alpha, k1):
            for t in kparts(beta, 3 - k1):
                co.add(tuple(sorted(s + t)))
    c2 = set()
    for k1 in (1, 2, 3):
        for s in kparts(alpha, k1):
            for t in kparts(beta, 4 - k1):
                c2.add(tuple(sorted(s + t)))
    D = {c: 0 for c in co}
    for w in c2:
        ups = [m for m in merges(w) if in_I(m, alpha)]
        assert all(m in co for m in ups)
        if len(ups) == 2:
            for m in ups:
                D[m] += 1
    return D


def D_V(nu):
    nu = tuple(nu)
    co = set(kparts(nu, 2))
    D = {c: 0 for c in co}
    for w in kparts(nu, 3):
        ups = merges(w)
        if len(ups) == 2:
            for m in ups:
                D[m] += 1
    return D


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for N in range(lo, hi + 1):
        mv = max(max(D_V(nu).values(), default=0) for nu in shapes(N - 1))
        res = []
        tot = 0
        for lam in shapes(N):
            if len(lam) < 2:
                continue
            for a, b in coatoms(lam):
                if min(sum(a), sum(b)) < 2:
                    continue
                tot += 1
                m = max(D_I(a, b).values())
                if m <= 3:
                    res.append((lam, a, b, m))
        print(N, "max D over V_nu:", mv, " coatoms:", tot, " residual (maxD_I<=3):", len(res), flush=True)
        for r in res:
            print("   ", r)
