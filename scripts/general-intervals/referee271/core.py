"""REF271: independent checks written from the definitions of paper 6 (Section 1).
Values are ints or tuples of ints (vectors). Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import product


def add(x, y):
    if isinstance(x, tuple):
        return tuple(a + b for a, b in zip(x, y))
    return x + y


def vsum(vals, zero):
    s = zero
    for v in vals:
        s = add(s, v)
    return s


def key(ms):
    return tuple(sorted(ms))


def submultisets(ms):
    """all submultisets (as sorted tuples) of the multiset ms (sorted tuple)."""
    c = Counter(ms)
    items = sorted(c)
    for counts in product(*[range(c[i] + 1) for i in items]):
        out = []
        for i, k in zip(items, counts):
            out += [i] * k
        yield tuple(out)


def msub(a, b):
    c = Counter(a)
    c.subtract(Counter(b))
    assert min(c.values(), default=0) >= 0
    return key(c.elements())


def contains(big, small):
    cb, cs = Counter(big), Counter(small)
    return all(cb[x] >= n for x, n in cs.items())


def realizations(W, y, zero):
    """all partitions of multiset W into classes (incl. singletons) with sums = multiset y.
    returned as sorted tuple of sorted tuples."""
    W = key(W)
    y = key(y)
    out = set()

    def rec(rem, targets, acc):
        if not targets:
            if not rem:
                out.add(key(acc))
            return
        t = targets[0]
        for s in set(submultisets(rem)):
            if s and vsum(s, zero) == t:
                rec(msub(rem, s), targets[1:], acc + [s])

    rec(W, list(y), [])
    return sorted(out)


def groups_M(reals):
    M = set()
    for R in reals:
        for cl in R:
            if len(cl) >= 2:
                for s in submultisets(cl):
                    if len(s) >= 2:
                        M.add(s)
    return M


def is_sumfree(W, M, zero):
    sw = set(W)
    return all(vsum(g, zero) not in sw for g in M)


def is_reduced(W, y, reals, zero):
    # every entry of y is sum of a class with >=2 elements in some realization
    good = set()
    for R in reals:
        for cl in R:
            if len(cl) >= 2:
                good.add(vsum(cl, zero))
    return all(t in good for t in y)


# ---------- interval by definition ----------

def le_top(Z, y, zero, cache):
    k = (Z, y)
    if k not in cache:
        cache[k] = len(realizations(Z, y, zero)) > 0
    return cache[k]


def interval(W, y, zero):
    """elements (sorted tuples) and covers (dict elem -> set of upper covers) of [W,y],
    computed from the definition (merging two entries)."""
    W = key(W)
    y = key(y)
    cache = {}
    assert le_top(W, y, zero, cache)
    elems = {W}
    frontier = [W]
    up = {}
    while frontier:
        nf = []
        for Z in frontier:
            ups = set()
            n = len(Z)
            seen = set()
            for i in range(n):
                for j in range(i + 1, n):
                    p = (Z[i], Z[j])
                    if p in seen:
                        continue
                    seen.add(p)
                    Zl = list(Z)
                    del Zl[j]
                    del Zl[i]
                    Z2 = key(Zl + [add(Z[i], Z[j])])
                    if le_top(Z2, y, zero, cache):
                        ups.add(Z2)
            up[Z] = ups
            for Z2 in ups:
                if Z2 not in elems:
                    elems.add(Z2)
                    nf.append(Z2)
        frontier = nf
    return sorted(elems, key=lambda z: (-len(z), z)), up


def automorphisms(elems, up):
    """all automorphisms of the poset given by cover relation (graded)."""
    down = {e: set() for e in elems}
    for e, us in up.items():
        for u in us:
            down[u].add(e)
    rank = {e: len(elems[0]) - len(e) for e in elems}
    inv = {e: (rank[e], len(up[e]), len(down[e])) for e in elems}
    order = sorted(elems, key=lambda e: rank[e])
    res = []
    cand = {e: [f for f in elems if inv[f] == inv[e]] for e in elems}

    def rec(i, mp, used):
        if i == len(order):
            res.append(dict(mp))
            return
        e = order[i]
        for f in cand[e]:
            if f in used:
                continue
            ok = True
            for d in down[e]:  # already assigned (lower rank)
                if mp[d] not in down[f]:
                    ok = False
                    break
            if ok:
                # images of lower covers must be exactly lower covers of f
                if {mp[d] for d in down[e]} != down[f]:
                    ok = False
            if ok:
                mp[e] = f
                used.add(f)
                rec(i + 1, mp, used)
                del mp[e]
                used.discard(f)

    rec(0, {}, set())
    return res


def rank_sizes(elems):
    top = min(len(e) for e in elems)
    n0 = max(len(e) for e in elems)
    c = Counter(n0 - len(e) for e in elems)
    return [c[r] for r in range(n0 - top + 1)]


def is_simple(Z, W):
    sw = set(W)
    return sum(1 for z in Z if z not in sw) == 1
