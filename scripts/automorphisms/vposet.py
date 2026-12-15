"""V_lambda: multiset partitions of the multiset {1^l1, 2^l2, ...} under refinement.
Standard library only.  Elements are sorted tuples of blocks; a block is a tuple
of length d (colour multiplicities).  Covers = merging two blocks."""
from itertools import permutations, product
from math import factorial
from collections import Counter


def unit(d, i):
    v = [0] * d
    v[i] = 1
    return tuple(v)


def build(lam):
    d = len(lam)
    bottom = tuple(sorted(unit(d, i) for i in range(d) for _ in range(lam[i])))
    idx = {bottom: 0}
    elems = [bottom]
    up = [[]]
    frontier = [bottom]
    while frontier:
        nxt = []
        for e in frontier:
            ie = idx[e]
            seen = set()
            k = len(e)
            for a in range(k):
                for b in range(a + 1, k):
                    m = tuple(x + y for x, y in zip(e[a], e[b]))
                    rest = list(e[:a] + e[a + 1:b] + e[b + 1:])
                    rest.append(m)
                    f = tuple(sorted(rest))
                    if f in seen:
                        continue
                    seen.add(f)
                    if f not in idx:
                        idx[f] = len(elems)
                        elems.append(f)
                        up.append([])
                        nxt.append(f)
                    up[ie].append(idx[f])
        frontier = nxt
    down = [[] for _ in elems]
    for i, us in enumerate(up):
        for j in us:
            down[j].append(i)
    rank = [sum(lam) - len(e) for e in elems]
    return elems, idx, up, down, rank


def refine(colors, up, down):
    """Equitable refinement; colours are canonical (label independent)."""
    n = len(colors)
    cur = list(colors)
    ncls = len(set(cur))
    while True:
        sig = [(cur[v], tuple(sorted(cur[u] for u in up[v])),
                tuple(sorted(cur[u] for u in down[v]))) for v in range(n)]
        keys = sorted(set(sig))
        rk = {k: i for i, k in enumerate(keys)}
        new = [rk[s] for s in sig]
        if len(keys) == ncls:
            return new, keys
        cur, ncls = new, len(keys)


def individualize(colors, v):
    c = [2 * x for x in colors]
    c[v] = 2 * colors[v] + 1
    return c


class Graph:
    def __init__(self, up, down):
        self.up, self.down = up, down
        self.n = len(up)
        self.edges = set((i, j) for i in range(self.n) for j in up[i])

    def is_auto(self, p):
        return all((p[i], p[j]) in self.edges for (i, j) in self.edges)


def search(G, ca, cb):
    """Find automorphism mapping coloring ca to coloring cb (both refined)."""
    ra, ka = refine(ca, G.up, G.down)
    rb, kb = refine(cb, G.up, G.down)
    if ka != kb:
        return None
    return _search(G, ra, rb)


def _search(G, ra, rb):
    cells_a = {}
    for v, c in enumerate(ra):
        cells_a.setdefault(c, []).append(v)
    cells_b = {}
    for v, c in enumerate(rb):
        cells_b.setdefault(c, []).append(v)
    big = [c for c in cells_a if len(cells_a[c]) > 1]
    if not big:
        p = [0] * G.n
        for c, (v,) in cells_a.items():
            p[v] = cells_b[c][0]
        return p if G.is_auto(p) else None
    c = min(big, key=lambda c: (len(cells_a[c]), c))
    v = cells_a[c][0]
    a2, ka = refine(individualize(ra, v), G.up, G.down)
    for w in cells_b[c]:
        b2, kb = refine(individualize(rb, w), G.up, G.down)
        if ka != kb:
            continue
        p = _search(G, a2, b2)
        if p is not None:
            return p
    return None


def orbits_of(n, gens, pts):
    parent = list(range(n))

    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for g in gens:
        for x in pts:
            a, b = f(x), f(g[x])
            if a != b:
                parent[a] = b
    return f


def aut_order(up, down, rank):
    """Order of Aut of the Hasse digraph via individualization/refinement
    stabilizer chain.  Returns (order, generators)."""
    G = Graph(up, down)
    cur, _ = refine(rank, up, down)
    order = 1
    allgens = []
    while True:
        cells = {}
        for v, c in enumerate(cur):
            cells.setdefault(c, []).append(v)
        big = [c for c in cells if len(cells[c]) > 1]
        if not big:
            break
        c = min(big, key=lambda c: (len(cells[c]), c))
        C = cells[c]
        v = C[0]
        cv = individualize(cur, v)
        stab_gens = []  # automorphisms preserving cur (stabilizer of base so far)
        orb = {v}
        for w in C[1:]:
            if w in orb:
                continue
            p = search(G, cv, individualize(cur, w))
            if p is not None:
                stab_gens.append(p)
                allgens.append(p)
                # close orbit of v under stab_gens
                orb = {v}
                stack = [v]
                while stack:
                    x = stack.pop()
                    for g in stab_gens:
                        y = g[x]
                        if y not in orb:
                            orb.add(y)
                            stack.append(y)
        order *= len(orb)
        cur, _ = refine(cv, up, down)
    return order, allgens


def partitions_of(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions_of(n - k, k):
            yield (k,) + rest


def G_order(lam):
    c = Counter(lam)
    r = 1
    for m in c.values():
        r *= factorial(m)
    return r


def G_image_order(lam, elems, idx):
    """Order of image of colour-permutation group in Aut (counts distinct
    induced permutations)."""
    d = len(lam)
    perms = [p for p in permutations(range(d))
             if all(lam[p[i]] == lam[i] for i in range(d))]
    imgs = set()
    for p in perms:
        img = []
        for e in elems:
            f = tuple(sorted(tuple(b[p.index(j)] for j in range(d)) for b in e))
            img.append(idx[f])
        imgs.add(tuple(img))
    return len(imgs)
