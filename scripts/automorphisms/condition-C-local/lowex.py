# enumerate elements of small excess directly, test membership below a 2-block coatom
import itertools, sys
from functools import lru_cache
from collections import Counter

def subvecs(u):
    return itertools.product(*[range(x+1) for x in u])

def blocks_of_excess(lam, J):
    """yield multisets (sorted tuples) of non-singleton blocks (vectors with |B|>=2) with total excess exactly J fitting in lam"""
    lam = tuple(lam)
    cands = sorted([b for b in subvecs(lam) if sum(b) >= 2], reverse=True)
    def rec(rem, J, maxi):
        if J == 0:
            yield (); return
        for i in range(maxi, len(cands)):
            b = cands[i]
            if sum(b) - 1 > J: continue
            if any(x > y for x, y in zip(b, rem)): continue
            nr = tuple(y - x for x, y in zip(b, rem))
            for rest in rec(nr, J - (sum(b) - 1), i):
                yield (b,) + rest
    yield from rec(lam, J, 0)

def below_coatom(blocks, lam, a):
    """element = blocks + singleton primes; is it below {a, lam-a}?  need sub-multiset of all blocks summing to a"""
    rem = list(lam)
    for b in blocks:
        rem = [x - y for x, y in zip(rem, b)]
    # singletons: rem[i] copies of prime i -- they can fill any deficit
    # need subset S of blocks with sum <= a componentwise and complement sum <= lam-a, singletons fill
    bl = list(blocks)
    b_ = tuple(x - y for x, y in zip(lam, a))
    def rec(i, sa, sb):
        if i == len(bl):
            return True  # singletons fill a - sa and b - sb exactly since totals match
        x = bl[i]
        na = tuple(p + q for p, q in zip(sa, x))
        if all(p <= q for p, q in zip(na, a)) and rec(i + 1, na, sb): return True
        nb = tuple(p + q for p, q in zip(sb, x))
        if all(p <= q for p, q in zip(nb, b_)) and rec(i + 1, sa, nb): return True
        return False
    z = tuple(0 for _ in lam)
    return rec(0, z, z)

def outs(lam, a, J):
    return [sum(1 for bl in blocks_of_excess(lam, j) if not below_coatom(bl, lam, a)) for j in range(1, J + 1)]

def depthcount(lam, a, Jmax=12):
    for j in range(1, Jmax + 1):
        c = sum(1 for bl in blocks_of_excess(lam, j) if not below_coatom(bl, lam, a))
        if c: return (j, c)
    return None
