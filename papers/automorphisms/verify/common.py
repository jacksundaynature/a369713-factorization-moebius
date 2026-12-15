"""Shared helpers for the verifier of the paper
"Automorphisms and reconstruction of the factorization posets".

Python 3 standard library only.  Nothing here is imported from the source
reports; the code was written for this paper.

Conventions (as in the paper).  A shape is a nonincreasing tuple of positive
integers lambda = (lambda_1, ..., lambda_d).  A block is a nonzero vector of
N^d.  An element of V_lambda is a multiset partition of lambda, stored as a
sorted tuple of blocks.  Covers are merges of two blocks; rank = N - #blocks.

What this module provides
  * shapes(n), vectors_below(v), mparts(v), kparts(v, k)
  * build(lam): the Hasse diagram of V_lambda (elements, index, up, down, rank)
  * refine(...): canonical colour refinement of a directed graph
  * aut_upper_bound(...): an upper bound for |Aut| along one individualization
    path (see the docstring; it is a bound, not an exact count)
  * all_automorphisms(...): exact enumeration of all automorphisms (small posets)
  * colour_group_image(...): the image of G_lambda as permutations of V_lambda
  * D_I(alpha, beta), D_V(nu): the invariant D of Section 6, combinatorially
  * rank_vector(lam), interval_rank_vector(alpha, beta)
  * check(...) / emit(...): uniform JSON output with time and peak memory
"""
import json
import resource
import sys
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

_T0 = time.monotonic()


# ----------------------------------------------------------------- shapes
def shapes(n, mx=None):
    """All partitions of n (nonincreasing tuples); shapes(0) yields ()."""
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in shapes(n - k, k):
            yield (k,) + r


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def leq(u, v):
    return all(x <= y for x, y in zip(u, v))


def vectors_below(v):
    """Nonzero vectors w <= v (componentwise)."""
    return [w for w in product(*[range(x + 1) for x in v]) if any(w)]


@lru_cache(maxsize=None)
def mparts(v, maxb=None):
    """All multiset partitions of the vector v, blocks in nonincreasing order."""
    if not any(v):
        return ((),)
    out = []
    for b in vectors_below(v):
        if maxb is not None and b > maxb:
            continue
        for rest in mparts(sub(v, b), b):
            out.append((b,) + rest)
    return tuple(out)


def kparts(v, k):
    """Multiset partitions of v into exactly k blocks, as sorted tuples."""
    v = tuple(v)
    out = []

    def rec(r, k, maxb, acc):
        if k == 0:
            if not any(r):
                out.append(tuple(sorted(acc)))
            return
        if not any(r):
            return
        for b in vectors_below(r):
            if maxb is not None and b > maxb:
                continue
            rec(sub(r, b), k - 1, b, acc + [b])
    rec(v, k, None, [])
    return out


def s_splits(v):
    """s(v): number of unordered splits v = v1 + v2 with v1, v2 nonzero."""
    P = 1
    for x in v:
        P *= x + 1
    eps = 1 if all(x % 2 == 0 for x in v) else 0
    return (P - 2 + eps) // 2


def coatoms(lam):
    """Coatoms {a, b} of V_lambda as sorted pairs of vectors."""
    seen = set()
    for a in vectors_below(lam):
        b = sub(lam, a)
        if not any(b):
            continue
        key = tuple(sorted((a, b)))
        if key not in seen:
            seen.add(key)
            yield key


def merges(pi):
    """Set of elements obtained from pi by merging two of its blocks."""
    out = set()
    k = len(pi)
    for i, j in combinations(range(k), 2):
        rest = [pi[t] for t in range(k) if t != i and t != j]
        rest.append(add(pi[i], pi[j]))
        out.add(tuple(sorted(rest)))
    return out


# ----------------------------------------------------------------- posets
def unit(d, i):
    v = [0] * d
    v[i] = 1
    return tuple(v)


def build(lam):
    """Hasse diagram of V_lambda.  Returns (elems, idx, up, down, rank)."""
    lam = tuple(lam)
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
            for f in merges(e):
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
    N = sum(lam)
    rank = [N - len(e) for e in elems]
    return elems, idx, up, down, rank


def down_set(down, top):
    S = {top}
    st = [top]
    while st:
        x = st.pop()
        for y in down[x]:
            if y not in S:
                S.add(y)
                st.append(y)
    return S


def induced(up, down, rank, S):
    """Induced subposet on the down-set S (its covers are covers of the ambient
    poset because S is a down-set of a graded poset).  Returns (up, down, rank)."""
    order = sorted(S)
    m = {v: i for i, v in enumerate(order)}
    dn = [[m[y] for y in down[v]] for v in order]
    upl = [[] for _ in order]
    for i, ds in enumerate(dn):
        for j in ds:
            upl[j].append(i)
    return upl, dn, [rank[v] for v in order]


# ------------------------------------------------------- colour refinement
def refine(colors, up, down):
    """Equitable colour refinement of the Hasse digraph.  Colours are replaced
    by their ranks among canonical signatures, so the result is independent of
    the vertex numbering.  Returns (colours, trace), where trace is the
    sequence of signature lists (an isomorphism invariant of the coloured
    digraph)."""
    n = len(colors)
    cur = list(colors)
    ncls = len(set(cur))
    trace = []
    while True:
        sig = [(cur[v], tuple(sorted(cur[u] for u in up[v])),
                tuple(sorted(cur[u] for u in down[v]))) for v in range(n)]
        keys = sorted(set(sig))
        trace.append(tuple(sorted(Counter(sig).items())))
        rk = {k: i for i, k in enumerate(keys)}
        new = [rk[s] for s in sig]
        if len(keys) == ncls:
            return new, tuple(trace)
        cur, ncls = new, len(keys)


def individualize(colors, v):
    c = [2 * x for x in colors]
    c[v] = 2 * colors[v] + 1
    return c


def cells_of(colors):
    cells = {}
    for v, c in enumerate(colors):
        cells.setdefault(c, []).append(v)
    return cells


def aut_upper_bound(up, down, rank):
    """Upper bound for |Aut| of a graded poset given by its Hasse digraph.

    Start from the rank colouring, refined.  Repeatedly pick the smallest
    nontrivial cell C, a vertex v in C, and count the vertices w in C such that
    individualizing w and refining gives the same trace as individualizing v.
    Every automorphism fixing the previously individualized vertices preserves
    the current colouring and maps v to such a w, so (orbit-stabilizer)
    |Aut| <= product of the counts.  Returns (bound, number_of_levels).
    If the refined rank colouring is already discrete the bound is 1.
    """
    cur, _ = refine(rank, up, down)
    bound = 1
    levels = 0
    while True:
        cells = cells_of(cur)
        big = [c for c in cells if len(cells[c]) > 1]
        if not big:
            return bound, levels
        c = min(big, key=lambda c: (len(cells[c]), c))
        C = cells[c]
        v = C[0]
        nv, tv = refine(individualize(cur, v), up, down)
        cnt = 1
        for w in C[1:]:
            _, tw = refine(individualize(cur, w), up, down)
            if tw == tv:
                cnt += 1
        bound *= cnt
        levels += 1
        cur = nv


def all_automorphisms(up, down, rank):
    """Exact list of all automorphisms of the Hasse digraph (as tuples).
    Backtracking over individualizations; every leaf is checked against all
    edges.  Intended for small posets only."""
    n = len(up)
    edges = set((i, j) for i in range(n) for j in up[i])
    base, _ = refine(rank, up, down)
    found = []

    def rec(ca, cb):
        ra, ta = refine(ca, up, down)
        rb, tb = refine(cb, up, down)
        if ta != tb:
            return
        cells_a, cells_b = cells_of(ra), cells_of(rb)
        big = [c for c in cells_a if len(cells_a[c]) > 1]
        if not big:
            p = [0] * n
            for c, (v,) in cells_a.items():
                p[v] = cells_b[c][0]
            if all((p[i], p[j]) in edges for (i, j) in edges):
                found.append(tuple(p))
            return
        c = min(big, key=lambda c: (len(cells_a[c]), c))
        v = cells_a[c][0]
        for w in cells_b[c]:
            rec(individualize(ra, v), individualize(rb, w))
    rec(base, base)
    return found


def colour_group_image(lam, elems, idx):
    """Distinct permutations of V_lambda induced by the colour permutations
    preserving lambda; each is checked to be an automorphism by the caller."""
    d = len(lam)
    perms = [p for p in permutations(range(d))
             if all(lam[p[i]] == lam[i] for i in range(d))]
    imgs = set()
    for p in perms:
        img = []
        for e in elems:
            f = tuple(sorted(tuple(b[p[j]] for j in range(d)) for b in e))
            img.append(idx[f])
        imgs.add(tuple(img))
    return imgs


def colour_generators(lam, elems, idx):
    """Permutations of V_lambda induced by the adjacent transpositions (i, i+1)
    with lambda_i = lambda_{i+1}; these generate the image of G_lambda."""
    d = len(lam)
    gens = []
    for i in range(d - 1):
        if lam[i] != lam[i + 1]:
            continue
        p = list(range(d))
        p[i], p[i + 1] = i + 1, i
        img = []
        for e in elems:
            f = tuple(sorted(tuple(b[p[j]] for j in range(d)) for b in e))
            img.append(idx[f])
        gens.append(((i, i + 1), tuple(img)))
    return gens


def singleton_coatom_indices(lam, idx):
    d = len(lam)
    out = []
    for i in range(d):
        e = unit(d, i)
        out.append(idx[tuple(sorted((e, sub(lam, e))))])
    return out


def G_order(lam):
    r = 1
    for m in Counter(lam).values():
        for t in range(2, m + 1):
            r *= t
    return r


def is_automorphism(p, up):
    n = len(up)
    edges = set((i, j) for i in range(n) for j in up[i])
    return all((p[i], p[j]) in edges for (i, j) in edges) and len(set(p)) == n


# ------------------------------------------------------------ invariant D
def in_I(pi, alpha):
    """pi (a multiset partition) is <= {alpha, beta} iff some sub-multiset of
    its blocks sums to alpha."""
    d = len(alpha)
    sums = {tuple([0] * d)}
    for b in pi:
        sums |= {add(s, b) for s in sums if leq(add(s, b), alpha)}
    return tuple(alpha) in sums


def D_I(alpha, beta):
    co = set()
    for k1 in (1, 2):
        for s in kparts(alpha, k1):
            for t in kparts(beta, 3 - k1):
                co.add(tuple(sorted(s + t)))
    c2 = set()
    for k1 in (1, 2, 3):
        for s in kparts(alpha, k1):
            for t in kparts(beta, 4 - k1):
                c2.add(tuple(sorted(s + t)))
    D = {c: 0 for c in co}
    for w in c2:
        ups = [m for m in merges(w) if in_I(m, alpha)]
        assert all(m in co for m in ups)
        if len(ups) == 2:
            for m in ups:
                D[m] += 1
    return D


def D_V(nu):
    nu = tuple(nu)
    D = {c: 0 for c in kparts(nu, 2)}
    total = 0
    for w in kparts(nu, 3):
        ups = merges(w)
        if len(ups) == 2:
            total += 1
            for m in ups:
                D[m] += 1
    return D, total


# ------------------------------------------------------------ rank vectors
def rank_vector(lam):
    """Rank vector (number of elements of each rank 0..N-1) of V_lambda,
    by enumerating multiset partitions."""
    N = sum(lam)
    cnt = [0] * N
    for e in mparts(tuple(lam)):
        cnt[N - len(e)] += 1
    return tuple(cnt)


def interval_elements(alpha, beta):
    S = set()
    for s in mparts(tuple(alpha)):
        for t in mparts(tuple(beta)):
            S.add(tuple(sorted(s + t)))
    return S


def interval_rank_vector(alpha, beta):
    """Rank vector of [0, {alpha, beta}] in V_{alpha+beta}: ranks 0..N-2."""
    N = sum(alpha) + sum(beta)
    cnt = [0] * N
    for e in interval_elements(alpha, beta):
        cnt[N - len(e)] += 1
    assert cnt[N - 1] == 0
    return tuple(cnt[:N - 1])


# ---------------------------------------------------------------- output
def peak_bytes():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r if sys.platform == "darwin" else r * 1024


def emit(name, ok, result):
    print(json.dumps({"check": name, "ok": bool(ok),
                      "seconds": round(time.monotonic() - _T0, 3),
                      "peak_rss_bytes": peak_bytes(),
                      "result": result}, sort_keys=True))
    sys.exit(0 if ok else 1)
