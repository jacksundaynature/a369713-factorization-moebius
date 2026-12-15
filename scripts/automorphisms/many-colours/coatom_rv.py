"""Rank vectors of lower intervals of coatoms {alpha, beta} in V_lambda,
compared with rank vectors of V_nu, |nu| = N-1.  Standard library only.
Element of [0, {alpha,beta}] = multiset partition sigma(+)tau, sigma of alpha, tau of beta."""
import sys
from itertools import product
from functools import lru_cache


def vecs_le(v):
    return [w for w in product(*[range(x + 1) for x in v]) if any(w)]


@lru_cache(maxsize=None)
def mparts(v, maxb=None):
    """multiset partitions of vector v into blocks (non-increasing order), as tuples."""
    if not any(v):
        return [()]
    out = []
    for b in vecs_le(v):
        if maxb is not None and b > maxb:
            continue
        r = tuple(x - y for x, y in zip(v, b))
        for rest in mparts(r, b):
            out.append((b,) + rest)
    return out


def interval_rv(alpha, beta):
    N = sum(alpha) + sum(beta)
    S = set()
    for s in mparts(alpha):
        for t in mparts(beta):
            S.add(tuple(sorted(s + t)))
    cnt = [0] * N  # index = rank = N - #blocks
    for e in S:
        cnt[N - len(e)] += 1
    assert cnt[N - 1] == 0
    return tuple(cnt[:N - 1])  # ranks 0..N-2, same length as V_nu, |nu|=N-1


def V_rv(nu):
    N = sum(nu)
    cnt = [0] * N
    for e in mparts(tuple(nu)):
        cnt[N - len(e)] += 1
    return tuple(cnt)


def shapes(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in shapes(n - k, k):
            yield (k,) + r


def coatoms(lam):
    seen = set()
    for a in vecs_le(lam):
        b = tuple(x - y for x, y in zip(lam, a))
        if not any(b):
            continue
        key = tuple(sorted((a, b)))
        if key in seen:
            continue
        seen.add(key)
        yield key


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for N in range(lo, hi + 1):
        Vt = {}
        for nu in shapes(N - 1):
            Vt.setdefault(V_rv(nu), []).append(nu)
        bad = 0
        for lam in shapes(N):
            if len(lam) < 2:
                continue
            for a, b in coatoms(lam):
                if min(sum(a), sum(b)) < 2:
                    continue
                rv = interval_rv(a, b)
                if rv in Vt:
                    bad += 1
                    print("MATCH", lam, a, b, Vt[rv], flush=True)
        print("N", N, "matches", bad, flush=True)
