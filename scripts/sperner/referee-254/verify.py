"""ANS-254: independent check of ANS-253 (V_(a,1)). Standard library only.
Elements: multiset partitions of {1^a, 2}; a block = (n1, n2). Partition = sorted tuple of blocks.
rank = (a+1) - #blocks (finest = rank 0). Upper cover = merge two blocks."""
import sys, itertools
from collections import deque, defaultdict
from functools import lru_cache
from math import comb

def multiset_partitions(a):
    # generate partitions of multiset {1^a,2} by building block lists recursively
    res = set()
    def rec(n1, n2, blocks):
        if n1 == 0 and n2 == 0:
            res.add(tuple(sorted(blocks))); return
        # choose next block containing "first" remaining item
        if n2 == 1:
            for c in range(0, n1 + 1):
                rec(n1 - c, 0, blocks + [(c, 1)])
        else:
            for c in range(1, n1 + 1):
                rec(n1 - c, 0, blocks + [(c, 0)])
    rec(a, 1, [])
    return res

def ups(P):
    out = set(); P = list(P)
    for i, k in itertools.combinations(range(len(P)), 2):
        nb = (P[i][0] + P[k][0], P[i][1] + P[k][1])
        rest = [P[t] for t in range(len(P)) if t != i and t != k]
        out.add(tuple(sorted(rest + [nb])))
    return out

def downs(P):
    out = set(); P = list(P)
    for i, (n1, n2) in enumerate(P):
        rest = P[:i] + P[i+1:]
        for c1 in range(n1 + 1):
            for c2 in range(n2 + 1):
                b1 = (c1, c2); b2 = (n1 - c1, n2 - c2)
                if b1 == (0, 0) or b2 == (0, 0): continue
                out.add(tuple(sorted(rest + [b1, b2])))
    return out

def p_le(n, L):  # partitions of n into at most L parts
    @lru_cache(None)
    def f(n, L, m):
        if n == 0: return 1
        if L == 0: return 0
        return sum(f(n - s, L - 1, s) for s in range(1, min(n, m) + 1))
    return f(n, L, n)

def maxflow_nmp(lo, hi, E):
    # Edmonds-Karp, integer. s->x cap |hi|, y->t cap |lo|, edges inf. NMP iff flow = |lo||hi|
    A, B = len(lo), len(hi)
    il = {x: i for i, x in enumerate(lo)}; ih = {y: A + i for i, y in enumerate(hi)}
    n = A + B + 2; s, t = n - 2, n - 1
    cap = defaultdict(int); g = defaultdict(set)
    def add(u, v, c):
        cap[(u, v)] += c; g[u].add(v); g[v].add(u)
    INF = A * B + 1
    for x in lo: add(s, il[x], B)
    for y in hi: add(ih[y], t, A)
    for x, y in E: add(il[x], ih[y], INF)
    flow = 0
    while True:
        par = {s: None}; dq = deque([s])
        while dq and t not in par:
            u = dq.popleft()
            for v in g[u]:
                if v not in par and cap[(u, v)] > 0:
                    par[v] = u; dq.append(v)
        if t not in par: break
        f = INF; v = t
        while par[v] is not None:
            f = min(f, cap[(par[v], v)]); v = par[v]
        v = t
        while par[v] is not None:
            u = par[v]; cap[(u, v)] -= f; cap[(v, u)] += f; v = u
        flow += f
    return flow == A * B

def build(a):
    V = multiset_partitions(a)
    rank = {P: a + 1 - len(P) for P in V}
    levels = defaultdict(list)
    for P in V: levels[rank[P]].append(P)
    return V, rank, levels

def to_mu_j(P):
    mu = tuple(sorted((b[0] for b in P if b[1] == 0), reverse=True))
    j = [b[0] for b in P if b[1] == 1][0]
    return mu, j

def check_a(a, do_nmp=True):
    V, rank, levels = build(a)
    # total size
    from math import prod
    tot = sum(p_le(i, i) for i in range(a + 1))
    assert len(V) == tot, (a, len(V), tot)
    msgs = []
    for k in range(a + 1):
        # W_k formula: #{nu: |nu|<=k, l(nu)<=a-k}
        Wf = sum(p_le(i, a - k) for i in range(k + 1))
        assert len(levels[k]) == Wf, (a, k, len(levels[k]), Wf)
        if 2 * k <= a: assert Wf == sum(p_le(i, i) for i in range(k + 1))
    upbad = downbad = 0
    for P in V:
        mu, j = to_mu_j(P)
        assert rank[P] == a - len(mu)
        U = ups(P); D = downs(P)
        # covers really are rank+-1 (graded)
        assert all(rank[Q] == rank[P] + 1 for Q in U)
        assert all(rank[Q] == rank[P] - 1 for Q in D)
        d = len(set(mu)); m2 = sum(1 for s in set(mu) if mu.count(s) >= 2)
        if len(U) != d + comb(d, 2) + m2: upbad += 1
        if len(D) != j + sum(s // 2 for s in set(mu)): downbad += 1
        if rank[P] <= a - 2: assert len(U) >= 2
    # consistency of up/down
    for P in V:
        for Q in ups(P): assert P in downs(Q)
    W = [len(levels[k]) for k in range(a + 1)]
    assert all(W[k + 1] <= 2 * W[k] for k in range(a))
    # singleton inequalities by brute force
    for k in range(a):
        for P in levels[k]: assert len(ups(P)) * W[k] >= W[k + 1]
        for Q in levels[k + 1]: assert len(downs(Q)) * W[k + 1] >= W[k]
    nmp = None
    if do_nmp:
        nmp = []
        for k in range(a):
            E = [(P, Q) for P in levels[k] for Q in ups(P)]
            nmp.append(maxflow_nmp(levels[k], levels[k + 1], E))
    return len(V), W, upbad, downbad, nmp

def label(P):
    # a-independent label: non-singleton unmarked blocks (sizes) + marked block content
    lam = tuple(sorted((b[0] for b in P if b[1] == 0 and b[0] >= 2), reverse=True))
    j = [b[0] for b in P if b[1] == 1][0]
    return lam, j

def pair_graph_labels(a, k):
    V, rank, levels = build(a)
    lo = frozenset(label(P) for P in levels[k]); hi = frozenset(label(P) for P in levels[k + 1])
    assert len(lo) == len(levels[k]) and len(hi) == len(levels[k + 1])
    E = frozenset((label(P), label(Q)) for P in levels[k] for Q in ups(P))
    return lo, hi, E

if __name__ == "__main__":
    A = int(sys.argv[1]); K = int(sys.argv[2])
    for a in range(1, A + 1):
        n, W, ub, db, nmp = check_a(a)
        print(f"a={a} |V|={n} W={W} up_formula_bad={ub} down_formula_bad={db} NMP_pairs_all={all(nmp)} fails={[k for k,x in enumerate(nmp) if not x]}", flush=True)
    for k in range(K + 1):
        gs = {a: pair_graph_labels(a, k) for a in range(2 * k + 1, 2 * k + 5) if a >= k + 1}
        same = gs[2*k+2] == gs[2*k+3] == gs[2*k+4]
        prev = gs.get(2*k+1)
        diff = None if prev is None else (prev != gs[2*k+2])
        extra = None
        if prev is not None:
            extra = (sorted(gs[2*k+2][1] - prev[1]), len(gs[2*k+2][0]-prev[0]), len(prev[1]-gs[2*k+2][1]))
        print(f"k={k}: identical a=2k+2..2k+4: {same}; a=2k+1 differs: {diff}; (hi only at 2k+2, #lo only at 2k+2, #hi only at 2k+1) = {extra}", flush=True)
