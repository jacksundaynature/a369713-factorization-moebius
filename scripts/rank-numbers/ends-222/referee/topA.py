"""Referee computation of the binomial-basis coefficients M_m(c) of
Delta_m = W_{n-m}^2 - W_{n-m-1} W_{n-m+1}, by a route different from the author's
product expansion:
  1. N_j(c) by direct enumeration (Lemma 1: blocks of size >= 2, excess j);
  2. values W_{n-j}(e) on the simplex |e| <= 4m by an axis-wise binomial transform;
  3. Delta_m(e) pointwise; 4. inverse binomial transform -> M_m(c).
M_m(c) = 0 for |c| > 4m (each N_j lives on |c| <= 2j), so the simplex is complete."""
import sys, json, time
from math import comb
from itertools import product as iprod
from functools import lru_cache

@lru_cache(maxsize=None)
def g_row(gam):
    """gam sorted tuple; returns dict excess -> number of multiset partitions into blocks of size>=2"""
    cells = list(iprod(*[range(x + 1) for x in gam]))
    n = sum(gam)
    dp = {w: [0] * (n + 1) for w in cells}  # index = number of blocks
    dp[tuple([0] * len(gam))][0] = 1
    for v in cells:
        if sum(v) < 2: continue
        for w in cells:
            if all(w[i] >= v[i] for i in range(len(gam))):
                p = tuple(w[i] - v[i] for i in range(len(gam)))
                s, t = dp[p], dp[w]
                for b in range(n):
                    if s[b]: t[b + 1] += s[b]
    res = {}
    for b, c in enumerate(dp[gam]):
        if c: res[n - b] = res.get(n - b, 0) + c
    return res

def g(gam, j):
    return g_row(tuple(sorted(gam, reverse=True))).get(j, 0) if gam else (1 if j == 0 else 0)

def simplex(T, S):
    def rec(v, left):
        if v == T: yield (); return
        for x in range(left + 1):
            for rest in rec(v + 1, left - x): yield (x,) + rest
    return list(rec(0, S))

def N_table(j, T, pts):
    out = {}
    for c in pts:
        if sum(c) > 2 * j: continue
        caps = [v + 1 for v in range(T) for _ in range(c[v])]
        if not caps:
            out[c] = 1 if j == 0 else 0; continue
        tot = 0
        for gam in iprod(*[range(1, min(cap, 2 * j) + 1) for cap in caps]):
            if sum(gam) <= 2 * j: tot += g(gam, j)
        if tot: out[c] = tot
    return out

def transform(vals, T, pts, inverse=False):
    cur = dict(vals)
    for ax in range(T):
        new = {}
        for e in pts:
            s = 0
            for cv in range(e[ax] + 1):
                key = e[:ax] + (cv,) + e[ax + 1:]
                x = cur.get(key, 0)
                if x:
                    s += (comb(e[ax], cv) * ((-1) ** (e[ax] - cv) if inverse else 1)) * x
            if s: new[e] = s
        cur = new
    return cur

def run(m):
    T = 2 * m + 2; S = 4 * m
    pts = simplex(T, S)
    Wv = {}
    for j in (m - 1, m, m + 1):
        N = N_table(j, T, pts)
        Wv[j] = transform(N, T, pts)
    Delta = {e: Wv[m].get(e, 0) ** 2 - Wv[m + 1].get(e, 0) * Wv[m - 1].get(e, 0) for e in pts}
    Mc = transform(Delta, T, pts, inverse=True)
    return T, pts, Wv, Mc

if __name__ == "__main__":
    m = int(sys.argv[1]); t = time.time()
    T, pts, Wv, Mc = run(m)
    neg = {str(c): v for c, v in Mc.items() if v < 0}
    u = lambda v: tuple(1 if i == v - 1 else 0 for i in range(T))
    pair = {v: Mc.get(tuple(a + b for a, b in zip(u(v), u(T))), 0) for v in range(1, T + 1)}
    print(json.dumps({"m": m, "T": T, "simplex_points": len(pts), "nonzero": len(Mc), "negative": neg,
                      "pair_with_top_class": pair, "sec": round(time.time() - t, 1)}))
    # save W values for validation
    json.dump({str(j): {str(e): v for e, v in Wv[j].items() if sum(e) <= 6} for j in Wv},
              open("topA_W_m%d.json" % m, "w"))
