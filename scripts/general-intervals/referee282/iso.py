#!/usr/bin/env python3
"""Isomorphism classes of the intervals [W,y] of the enumerated types (own implementation).

Usage: python3 iso.py OUT.json mine-5.json mine-6.json ...
The interval is built from scratch from the integer witness: D = families packing into a
realization, elements [z] = (W - C(z)) + sums, covers = splitting one group of a family.
Isomorphism test: joint colour refinement on the cover graph + individualization with
backtracking; every accepted bijection is verified on all cover relations.
"""
import sys, json, itertools
from collections import Counter, defaultdict

def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]

def realizations(W, y):
    k = len(y)
    ys = sorted(y)
    res = set()
    for P in set_partitions(list(range(len(W)))):
        if len(P) != k:
            continue
        if sorted(sum(W[i] for i in b) for b in P) == ys:
            res.add(tuple(sorted(tuple(sorted(W[i] for i in b)) for b in P)))
    return sorted(res)

def class_options(C):
    res = set()
    idx = list(range(len(C)))
    for r in range(len(C) + 1):
        for sub in itertools.combinations(idx, r):
            for P in set_partitions(list(sub)):
                if any(len(b) < 2 for b in P):
                    continue
                res.add(tuple(sorted(tuple(sorted(C[i] for i in b)) for b in P)))
    return sorted(res)

def interval(W, y):
    R = realizations(W, y)
    D = set()
    for H in R:
        for choice in itertools.product(*[class_options(C) for C in H]):
            D.add(tuple(sorted(g for part in choice for g in part)))
    Wc = Counter(W)
    def elem(z):
        c = Counter(Wc)
        for g in z:
            for v in g:
                c[v] -= 1
        lst = [v for v, k in c.items() for _ in range(k)] + [sum(g) for g in z]
        return tuple(sorted(lst))
    elems = {}
    for z in D:
        elems.setdefault(elem(z), []).append(z)
    idx = {e: i for i, e in enumerate(sorted(elems))}
    covers = set()
    for e, zs in elems.items():
      for z in zs:  # lower covers come from splitting a group of ANY representative
        for t, g in enumerate(z):
            rest = z[:t] + z[t + 1:]
            for r in range(1, len(g)):
                for part in itertools.combinations(range(len(g)), r):
                    a = tuple(g[i] for i in part)
                    b = tuple(g[i] for i in range(len(g)) if i not in part)
                    z2 = tuple(sorted(list(rest) + [h for h in (a, b) if len(h) >= 2]))
                    covers.add((idx[elem(z2)], idx[e]))
    return len(idx), sorted(covers), len(R)

class G:
    def __init__(self, n, covers):
        self.n = n
        self.up = [[] for _ in range(n)]
        self.dn = [[] for _ in range(n)]
        for a, b in covers:
            self.up[a].append(b)
            self.dn[b].append(a)
        self.E = set(covers)

def refine(graphs, cols):
    """cols: list of colour lists (one per graph). Joint refinement until stable."""
    while True:
        sigs = []
        for g, c in zip(graphs, cols):
            sigs.append([(c[v], tuple(sorted(c[u] for u in g.up[v])), tuple(sorted(c[u] for u in g.dn[v])))
                         for v in range(g.n)])
        lut = {s: i for i, s in enumerate(sorted({s for sg in sigs for s in sg}))}
        new = [[lut[s] for s in sg] for sg in sigs]
        if all(len(set(a)) == len(set(b)) for a, b in zip(new, cols)) and \
           len({x for c in new for x in c}) == len({x for c in cols for x in c}):
            return new
        cols = new

def invariant(g):
    c = refine([g], [[0] * g.n])[0]
    # colour classes are canonical only jointly; use a canonical relabelling via signature strings
    sig = Counter()
    cols = [0] * g.n
    for _ in range(g.n + 1):
        s = [(cols[v], tuple(sorted(cols[u] for u in g.up[v])), tuple(sorted(cols[u] for u in g.dn[v]))) for v in range(g.n)]
        lut = {x: i for i, x in enumerate(sorted(set(s)))}
        new = [lut[x] for x in s]
        if len(set(new)) == len(set(cols)):
            break
        cols = new
    s = tuple(sorted(Counter((cols[v], len(g.up[v]), len(g.dn[v])) for v in range(g.n)).items()))
    return (g.n, len(g.E), hash(s))

def isomorphic(g1, g2):
    if g1.n != g2.n or len(g1.E) != len(g2.E):
        return False
    c = refine([g1, g2], [[0] * g1.n, [0] * g2.n])
    return _search(g1, g2, c[0], c[1])

def _search(g1, g2, c1, c2):
    if Counter(c1) != Counter(c2):
        return False
    cells = defaultdict(list)
    for v, x in enumerate(c1):
        cells[x].append(v)
    big = [x for x, vs in cells.items() if len(vs) > 1]
    if not big:
        inv = {x: v for v, x in enumerate(c2)}
        f = [inv[c1[v]] for v in range(g1.n)]
        return all((f[a], f[b]) in g2.E for a, b in g1.E)
    x = min(big, key=lambda t: (len(cells[t]), t))
    v = cells[x][0]
    top = max(max(c1), max(c2)) + 1
    for u in range(g2.n):
        if c2[u] != x:
            continue
        d1 = list(c1); d1[v] = top
        d2 = list(c2); d2[u] = top
        r = refine([g1, g2], [d1, d2])
        if _search(g1, g2, r[0], r[1]):
            return True
    return False

def main():
    outfn = sys.argv[1]
    items = []
    for fn in sys.argv[2:]:
        data = json.load(open(fn))
        for o in data["types"]:
            x = o["x"]
            W = [x[c] for c, mc in enumerate(o["m"]) for _ in range(mc)]
            items.append((data["n"], W, o["y"], o["vi"]))
    buckets = defaultdict(list)  # invariant -> list of class ids
    classes = []  # (graph, members)
    for it, (n, W, y, vi) in enumerate(items):
        size, covers, nR = interval(W, y)
        g = G(size, covers)
        inv = invariant(g)
        for cid in buckets[inv]:
            if isomorphic(classes[cid][0], g):
                classes[cid][1].append((n, vi, nR, it))
                break
        else:
            buckets[inv].append(len(classes))
            classes.append((g, [(n, vi, nR, it)]))
        if it % 500 == 0:
            print("done", it, "classes", len(classes), flush=True)
    ncls = len(classes)
    mixed = sum(1 for _, mem in classes if len({vi for _, vi, _, _ in mem}) > 1)
    nvi_cls = sum(1 for _, mem in classes if not mem[0][1])
    by_n = Counter(); by_n_nvi = Counter()
    for _, mem in classes:
        for n in {m[0] for m in mem}:
            by_n[n] += 1
            if not mem[0][1]:
                by_n_nvi[n] += 1
    nR_dist = Counter()
    nR_incons = 0
    for _, mem in classes:
        s = {m[2] for m in mem}
        if len(s) > 1:
            nR_incons += 1
        nR_dist[max(s)] += 1
    res = {"intervals": len(items), "classes": ncls, "nonVI_classes": nvi_cls,
           "classes_mixing_VI_and_nonVI": mixed, "classes_by_n": dict(by_n), "nonVI_classes_by_n": dict(by_n_nvi),
           "classes_by_num_realizations": dict(nR_dist), "classes_with_inconsistent_num_realizations": nR_incons,
           "class_members": [[m[3] for m in mem] for _, mem in classes]}
    json.dump(res, open(outfn, "w"))
    print({k: v for k, v in res.items() if k != "class_members"})

if __name__ == "__main__":
    main()
