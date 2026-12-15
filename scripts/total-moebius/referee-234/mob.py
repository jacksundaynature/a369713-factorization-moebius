#!/usr/bin/env python3
"""REQ-234 independent re-implementation (written without reading REQ-233 code).

V_lambda = set of multiset partitions of the multiset {1^l1, 2^l2, ...},
i.e. multisets of nonzero vectors in N^d summing to lambda, ordered by
refinement (sigma >= pi iff sigma is obtained by grouping blocks of pi).
M(lambda) = mu(0hat, 1hat).

Method: for each element sigma, its down-set is the set of all unions of
multiset partitions of each block of sigma. mu(0,s) = -sum_{p<s} mu(0,p).
Standard library only.
"""
import sys, itertools
from functools import lru_cache


def vec_partitions(v):
    """All multisets of nonzero vectors (tuples) summing to v, as sorted tuples."""
    v = tuple(v)
    out = []
    # generate parts in non-increasing lexicographic order
    def subvecs(v):
        ranges = [range(x + 1) for x in v]
        for t in itertools.product(*ranges):
            if any(t):
                yield t
    def rec(rem, maxpart, acc):
        if not any(rem):
            out.append(tuple(acc))
            return
        for p in subvecs(rem):
            if p <= maxpart:
                acc.append(p)
                rec(tuple(a - b for a, b in zip(rem, p)), p, acc)
                acc.pop()
    rec(v, v, [])
    return out


@lru_cache(maxsize=None)
def vp(v):
    return vec_partitions(v)


def downset(sigma):
    """All pi <= sigma (including sigma) as sorted tuples of blocks."""
    choices = [vp(b) for b in sigma]
    res = set()
    for combo in itertools.product(*choices):
        res.add(tuple(sorted(itertools.chain.from_iterable(combo), reverse=True)))
    return res


def M(lam):
    lam = tuple(lam)
    elems = vp(lam)
    # sort by number of blocks descending (finer first)
    elems = sorted(elems, key=lambda e: -len(e))
    mu = {}
    for s in elems:
        if len(s) == sum(lam):
            mu[s] = 1
            continue
        tot = 0
        for p in downset(s):
            if p != s:
                tot += mu[p]
        mu[s] = -tot
    return mu[tuple(sorted([lam], reverse=True))]


if __name__ == "__main__":
    lam = tuple(int(x) for x in sys.argv[1].split(","))
    print(lam, M(lam))
