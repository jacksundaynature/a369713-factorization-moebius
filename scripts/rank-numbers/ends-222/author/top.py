"""Uniform top-position inequalities W_{n-m}^2 >= W_{n-m-1} W_{n-m+1}, all shapes.
W_{n-m}(lam) = sum_{gamma<=lam} g_m(gamma), g_m = # multiset partitions of gamma into
blocks of size >= 2 with excess |gamma| - #blocks = m  (singleton blocks are forced).
Hence W_{n-m}(lam) = sum_c N_m(c) prod_v C(e_v, c_v), where e_v = #{i: min(lam_i, T) = v},
c ranges over class-count vectors, N_m(c) = # pattern structures on a fixed labelled set of
|c| colours (c_v of capacity v) using every colour."""
import sys, json, itertools
from functools import lru_cache
from math import comb
from fractions import Fraction

@lru_cache(maxsize=None)
def g_row(gamma):
    """g[m] for m=0..|gamma|: partitions of gamma into blocks of size>=2 by excess."""
    gamma = tuple(sorted(gamma, reverse=True)); n = sum(gamma)
    d = len(gamma)
    import numpy as np
    vecs = [v for v in itertools.product(*[range(a+1) for a in gamma]) if sum(v) >= 2]
    dp = {}
    zero = (0,)*d
    # dp[w] = polynomial in u (list), u^{excess}
    from collections import defaultdict
    dp = defaultdict(lambda: [0]*(n+1)); dp[zero] = [1] + [0]*n
    order = sorted(itertools.product(*[range(a+1) for a in gamma]))
    for v in vecs:
        ex = sum(v) - 1
        for w in order:  # increasing lexicographic order: w - v processed before w
            if all(w[i] >= v[i] for i in range(d)):
                prev = tuple(w[i]-v[i] for i in range(d))
                if prev in dp:
                    pw = dp[prev]; cur = dp[w]
                    for e in range(n+1-ex):
                        if pw[e]: cur[e+ex] += pw[e]
    return tuple(dp[tuple(gamma)])

def N_pattern(m, caps):
    """caps: tuple of capacities of |c| labelled colours, all must be used. Sum over gamma
    with 1<=gamma_i<=caps_i, |gamma|<=2m of g_m(gamma)."""
    k = len(caps); tot = 0
    if k > 2*m: return 0
    slack = 2*m - k
    def rec(i, rem, cur):
        nonlocal tot
        if i == k:
            row = g_row(tuple(cur))
            if m < len(row): tot += row[m]
            return
        for x in range(1, min(caps[i], 1+rem)+1):
            rec(i+1, rem-(x-1), cur+[x])
    rec(0, slack, [])
    return tot

def f_coeffs(m, T):
    """dict c (tuple length T, class v=1..T; class T means capacity >=T, treated as T,
    valid when T >= 2m) -> N_m(c)."""
    assert T >= 2*m
    out = {}
    for size in range(0, 2*m+1):
        for c in comps(size, T):
            caps = tuple(v+1 for v in range(T) for _ in range(c[v]))
            val = N_pattern(m, caps) if size > 0 else (1 if m == 0 else 0)
            if val: out[c] = val
    return out

def comps(total, parts):
    if parts == 1:
        yield (total,); return
    for x in range(total+1):
        for rest in comps(total-x, parts-1):
            yield (x,) + rest

def mul(A, B, T):
    """product of binomial-basis polynomials: C(e,a)C(e,b)=sum_c C(c,a)C(a,a+b-c)C(e,c)."""
    out = {}
    for a, x in A.items():
        for b, y in B.items():
            # per class expansions
            lists = []
            for v in range(T):
                av, bv = a[v], b[v]
                lists.append([(cv, comb(cv, av)*comb(av, av+bv-cv)) for cv in range(max(av, bv), av+bv+1)])
            for combo in itertools.product(*lists):
                c = tuple(t[0] for t in combo); w = x*y
                for t in combo: w *= t[1]
                out[c] = out.get(c, 0) + w
    return out

def evaluate(P, e):
    tot = 0
    for c, x in P.items():
        p = x
        for v in range(len(e)):
            p *= comb(e[v], c[v])
            if p == 0: break
        tot += p
    return tot

if __name__ == "__main__":
    m = int(sys.argv[1]); T = 2*m + 2
    F = {mm: f_coeffs(mm, T) for mm in (m-1, m, m+1)}
    D = mul(F[m], F[m], T)
    for c, x in mul(F[m-1], F[m+1], T).items():
        D[c] = D.get(c, 0) - x
    neg = {c: x for c, x in D.items() if x < 0}
    print("m", m, "terms", len(D), "negative terms", len(neg))
    for c, x in sorted(neg.items(), key=lambda t: sum(t[0]))[:40]:
        print(c, x)
    json.dump({str(k): v for k, v in D.items()}, open(f"D_m{m}.json", "w"))
