"""Implementation B (independent): V_lambda as the image of the set-partition lattice
Pi_n of a coloured n-set.  Element of V = multiset of colour-count vectors of the blocks.
x <= y in V  iff  some set partition X with image x refines some Y with image y
(enumerated literally over all pairs X <= Y in Pi_n).  Then chains are counted by
explicit enumeration in the finite poset (no use of covers-by-merging, no memo on
multisets of blocks).
"""
import sys
from itertools import combinations
from math import comb


def set_partitions(elems):
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def image(P, colour, d):
    out = []
    for blk in P:
        v = [0] * d
        for e in blk:
            v[colour[e]] += 1
        out.append(tuple(v))
    return tuple(sorted(out))


def refines(P, Q):
    # every block of P inside a block of Q
    where = {}
    for i, b in enumerate(Q):
        for e in b:
            where[e] = i
    return all(len({where[e] for e in b}) == 1 for b in P)


def build(lam):
    d = len(lam)
    colour = []
    for i, l in enumerate(lam):
        colour += [i] * l
    n = len(colour)
    parts = list(set_partitions(list(range(n))))
    imgs = [image(P, colour, d) for P in parts]
    elems = sorted(set(imgs))
    idx = {e: i for i, e in enumerate(elems)}
    rel = set()
    for a in range(len(parts)):
        for b in range(len(parts)):
            if refines(parts[a], parts[b]):
                rel.add((idx[imgs[a]], idx[imgs[b]]))
    return elems, rel


def analyse(lam):
    elems, rel = build(lam)
    N = len(elems)
    up = [[] for _ in range(N)]
    for (a, b) in rel:
        if a != b:
            up[a].append(b)
    nb = [len(e) for e in elems]
    bot = max(range(N), key=lambda i: nb[i])
    top = min(range(N), key=lambda i: nb[i])
    # strict chains by length via explicit DFS enumeration (no memo)
    counts = {}
    maxch = 0
    R = sum(lam) - 1

    def dfs(v, length):
        nonlocal maxch
        if v == top:
            counts[length] = counts.get(length, 0) + 1
            if length == R:
                maxch += 1
            return
        for w in up[v]:
            dfs(w, length + 1)
    dfs(bot, 0)
    b = [counts.get(i, 0) for i in range(max(counts) + 1)]
    # Moebius by definition
    order = sorted(range(N), key=lambda i: -nb[i])
    mu = {bot: 1}
    down = [[] for _ in range(N)]
    for (a, c) in rel:
        down[c].append(a)
    for v in order:
        if v == bot:
            continue
        mu[v] = -sum(mu[u] for u in down[v] if u != v)
    return N, maxch, tuple(b), mu[top]


if __name__ == "__main__":
    lam = tuple(int(t) for t in sys.argv[1].split(","))
    print(lam, analyse(lam))
