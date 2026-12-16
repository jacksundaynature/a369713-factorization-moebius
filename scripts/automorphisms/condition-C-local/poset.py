# Factorization poset of a shape lam (exponent vector); elements = sorted tuples of exponent-vector blocks.
import itertools, functools, sys
from collections import Counter

def vecs_le(u):
    return list(itertools.product(*[range(x+1) for x in u]))

@functools.lru_cache(maxsize=None)
def facts(u, maxblock=None):
    """multiset partitions of vector u into nonzero blocks, blocks non-increasing (lex), each <= maxblock"""
    u = tuple(u)
    if all(x == 0 for x in u):
        return [()]
    res = []
    for b in vecs_le(u):
        if all(x == 0 for x in b): continue
        if maxblock is not None and b > maxblock: continue
        rest = tuple(x-y for x, y in zip(u, b))
        for f in facts(rest, b):
            res.append((b,) + f)
    return res

def F(u):
    return facts(tuple(u), None)

@functools.lru_cache(maxsize=None)
def down(x):
    """set of elements below (finer or equal) x"""
    parts = [F(b) for b in x]
    out = set()
    for combo in itertools.product(*parts):
        out.add(tuple(sorted(sum(combo, ()), reverse=True)))
    return frozenset(out)

def norm(x):
    return tuple(sorted(x, reverse=True))

def sub(a, b): return tuple(x-y for x, y in zip(a, b))

def upcovers(x):
    s = set()
    for i, j in itertools.combinations(range(len(x)), 2):
        y = list(x); b = tuple(p+q for p, q in zip(x[i], x[j]))
        y = [x[k] for k in range(len(x)) if k not in (i, j)] + [b]
        s.add(norm(y))
    return s

def lowercovers(x):
    s = set()
    for i, b in enumerate(x):
        rest = x[:i] + x[i+1:]
        for c in vecs_le(b):
            d = sub(b, c)
            if any(c) and any(d):
                s.add(norm(rest + (c, d)))
    return s

def coatoms(lam):
    lam = tuple(lam); s = set()
    for a in vecs_le(lam):
        b = sub(lam, a)
        if any(a) and any(b): s.add(norm((a, b)))
    return sorted(s)

def omega(v): return sum(v)

def is_singleton(c, lam):
    return any(omega(b) == 1 for b in c)
