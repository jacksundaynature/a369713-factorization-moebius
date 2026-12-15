# Independent recomputation of first-kind Whitney numbers of V_lambda (referee REQ-241).
# Definition only: elements = multisets of nonzero block vectors summing to lambda;
# y <= x iff y is obtained by refining each block of x (equivalently x by merging y's blocks).
# mu(0,x) = -sum_{y<x} mu(0,y), with y ranging over the DISTINCT refinements (deduplicated).
import sys, json, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)

def subvecs(v):
    return itertools.product(*[range(c + 1) for c in v])

@lru_cache(maxsize=None)
def mparts(v, maxb=None):
    """multiset partitions of vector v into blocks <= maxb (lex order), returns frozenset of sorted tuples"""
    v = tuple(v)
    if sum(v) == 0:
        return ((),)
    out = []
    for b in subvecs(v):
        if sum(b) == 0:
            continue
        if maxb is not None and b > maxb:
            continue
        rest = tuple(x - y for x, y in zip(v, b))
        for p in mparts(rest, b):
            out.append((b,) + p)
    return tuple(out)

def elements(lam):
    return [tuple(sorted(p)) for p in mparts(tuple(lam))]

@lru_cache(maxsize=None)
def refinements(x):
    """all distinct y <= x (including x)"""
    choices = [mparts(b) for b in x]
    res = set()
    for combo in itertools.product(*choices):
        res.add(tuple(sorted(itertools.chain.from_iterable(combo))))
    return frozenset(res)

@lru_cache(maxsize=None)
def mu(x):
    if all(sum(b) == 1 for b in x):
        return 1
    s = 0
    for y in refinements(x):
        if y != x:
            s += mu(y)
    return -s

def whitney(lam):
    lam = tuple(c for c in lam if c > 0)
    if not lam:
        return [1]
    n = sum(lam)
    w = [0] * n
    for x in elements(lam):
        w[n - len(x)] += mu(x)
    return w

def partitions(n, m=None):
    if m is None: m = n
    if n == 0:
        yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p

if __name__ == "__main__":
    N = int(sys.argv[1])
    out = open(sys.argv[2], "w")
    for n in range(1, N + 1):
        for lam in partitions(n):
            w = whitney(lam)
            out.write(json.dumps({"shape": list(lam), "w": w}) + "\n")
            out.flush()
        mu.cache_clear(); refinements.cache_clear()
