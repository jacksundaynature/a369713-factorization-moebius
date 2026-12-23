"""Independent multiset and packing definitions for the REQ-368 checks."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

def fam(xs):
    return tuple(sorted(xs))

def inside(a, b):
    return not Counter(a) - Counter(b)

def minus(a, b):
    assert inside(b, a)
    return tuple(sorted((Counter(a) - Counter(b)).elements()))

def content(f):
    return tuple(sorted(x for g in f for x in g))

@lru_cache(None)
def subs(g):
    c = Counter(g)
    keys = sorted(c)
    return tuple(tuple(x for x, k in zip(keys, ns) for _ in range(k))
                 for ns in product(*(range(c[x] + 1) for x in keys)))

def overlap(a, b):
    return sum((Counter(a) & Counter(b)).values()) >= 2

@lru_cache(None)
def one_down(g):
    groups = sorted(h for h in subs(g) if len(h) >= 2)
    out = {()}
    def rec(start, left, f):
        for i in range(start, len(groups)):
            h = groups[i]
            if inside(h, left):
                ff = fam(f + (h,))
                out.add(ff)
                rec(i, minus(left, h), ff)
    rec(0, g, ())
    return frozenset(out)

@lru_cache(None)
def down(r):
    out = {()}
    for c in r:
        out = {fam(f + h) for f in out for h in one_down(c)}
    return frozenset(out)

@lru_cache(None)
def partitions(w):
    """All partitions into groups of size at least two, without labelled copies."""
    if not w:
        return ((),)
    out = set()
    for c in subs(w):
        if len(c) < 2 or w[0] not in c:
            continue
        for r in partitions(minus(w, c)):
            out.add(fam((c,) + r))
    return tuple(sorted(out))

def restrict(f, v):
    return fam(g for g in f if any(inside(g, c) for c in v))

class Pair:
    def __init__(self, w, y, realizations=None):
        self.w, self.y = tuple(sorted(w)), tuple(sorted(y))
        self.r = tuple(realizations) if realizations is not None else tuple(
            r for r in partitions(self.w) if tuple(sorted(map(sum, r))) == self.y)
        assert self.r
        self.m = {g for r in self.r for c in r for g in subs(c) if len(g) >= 2}
        assert all(sum(g) not in self.w for g in self.m)
        self.d = set().union(*(down(r) for r in self.r))
        self.real = set(self.r)
        fibers = defaultdict(list)
        for f in self.d - self.real:
            fibers[self.value(f)].append(f)
        self.fibers = [fs for fs in fibers.values() if len(fs) >= 2]

    def value(self, f):
        return tuple(sorted(minus(self.w, content(f)) + tuple(map(sum, f))))

    def u1(self, v):
        if not v or not any(inside(v, r) for r in self.r):
            return False
        for r in self.r:
            if inside(v, r):
                if any(overlap(c, e) for c in minus(r, v) for e in v):
                    return False
            elif any(overlap(c, e) for c in r for e in v):
                return False
        return True

    def u2(self, v):
        for fs in self.fibers:
            rs = {restrict(f, v) for f in fs}
            if len(rs) > 1 and not rs <= {(), v}:
                return False
        return True

    def unit(self, v):
        return self.u1(v) and self.u2(v)

    def candidates(self):
        return {v for r in self.r for v in subs(r) if v}

def eps(g):
    c = Counter(g)
    u = c.most_common(1)[0][0]
    if len(g) == 3 and len(c) == 2:
        v = next(x for x in g if x != u)
        return fam(((u, u), tuple(sorted((u, v)))))
    if len(g) == 3 and len(c) == 1:
        return ((u, u), (u, u))
    if len(g) == 4 and len(c) == 1:
        return ((u, u), (u, u, u))
    if len(g) == 4 and sorted(c.values()) == [1, 3]:
        return fam(((u, u), minus(g, (u,))))
    raise ValueError(g)

def expand(f, x):
    return fam(h for g in f for h in (eps(g) if g in x else (g,)))
