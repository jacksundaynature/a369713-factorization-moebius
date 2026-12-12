#!/usr/bin/env python3
"""Check ANS-158 section 5 numerically (mod p): the residue maps of y_0 and y_1 cover
T_{<=1}; d_{y0} is injective onto T_0; and the full boundary map d is onto (Lemma 3)
and coker d = coker d_{>=2} (rank comparison). Computed in the support poset S."""
import sys
sys.setrecursionlimit(10000)
from check158 import *

def top_chains(I, y, a):
    """saturated chains x_1<...<x_a in L_S(y) (ranks 1..a), as tuples bottom->top"""
    P = I.open_below(y, S=True)
    nb = a + 3
    byrank = {}
    for x in P:
        byrank.setdefault(nb - len(x), []).append(x)
    res = []
    def ext(ch):
        if len(ch) == a:
            res.append(tuple(ch)); return
        r = len(ch) + 1
        for x in byrank.get(r, []):
            if not ch or I.le(ch[-1], x):
                ext(ch + [x])
    ext([])
    return res

def build(a, ls, p):
    """columns: top chains of L(y_l) for l in ls; rows: (face) boundary rows per l, then residue rows per z"""
    cols = []
    zrows = {}
    for l in ls:
        y = J(a - l, l, a)
        I = Interval(y)
        for ch in top_chains(I, y, a):
            col = {}
            for j in range(a):
                f = ch[:j] + ch[j + 1:]
                key = ('f', l, f)
                col[key] = (-1) ** j % p
            z = ch[-1]
            if len(z) == 3 and all(b[1] == 1 for b in z):  # z in B3
                key = ('r', z, ch[:-1])
                col[key] = (col.get(key, 0) + 1) % p
            cols.append((l, col))
    return cols

def rank_of(cols, p, rowfilter=None):
    keys = {}
    cc = []
    for (l, col) in cols:
        d = {}
        for k, v in col.items():
            if rowfilter and not rowfilter(k):
                continue
            if k not in keys: keys[k] = len(keys)
            d[keys[k]] = v
        cc.append(d)
    return rank_mod(cc, p)

def triples(a):
    out = []
    for p_ in range(0, a + 1):
        for q in range(p_, a + 1):
            r = a - p_ - q
            if r >= q:
                out.append((p_, q, r))
    return out

def topbetti(z, a, p):
    I = Interval(z)
    P = I.open_below(z, S=True)
    h, _ = homology(P, I, (p,), True)
    return h[p].get(a - 2, 0)

for a in range(3, 8):
    for p in (2, 3, 10007):
        allz = [t for t in triples(a) if not (list(t).count(1) >= 2)]
        dimz = {t: topbetti(D(*t, a), a, p) for t in allz}
        T0 = sum(dimz[t] for t in allz if 0 in t)
        T1 = sum(dimz[t] for t in allz if 1 in t)
        T01 = sum(dimz[t] for t in allz if 0 in t or 1 in t)
        Tall = sum(dimz.values())
        Tge2 = Tall - T01
        res = {}
        for name, ls, rf in [("y0", [0], lambda k: True), ("y1", [1], lambda k: True),
                             ("y0+y1", [0, 1], lambda k: True),
                             ("all", list(range(0, a + 1)), lambda k: True)]:
            cols = build(a, ls, p)
            n = len(cols)
            rk_bd = rank_of(cols, p, lambda k: k[0] == 'f')
            rk_all = rank_of(cols, p)
            dimker = n - rk_bd                      # = sum of top Betti numbers of the sources
            imrank = dimker - (n - rk_all)          # rank of d on the sum of sources
            res[name] = (dimker, imrank)
        # image of d modulo T_{<=1}: rank of d composed with projection to T_{>=2}
        cols = build(a, list(range(0, a + 1)), p)
        def ge2(k):
            if k[0] == 'f': return True
            z = k[1]; ent = sorted(b[0] for b in z if b[1] == 1)
            return min(ent) >= 2
        n = len(cols); rk_bd = rank_of(cols, p, lambda k: k[0] == 'f')
        rk_ge2 = rank_of(cols, p, ge2)
        im_ge2 = (n - rk_bd) - (n - rk_ge2)
        print(f"a={a} p={p}: dim T0={T0} T1={T1} T<=1={T01} T>=2={Tge2} T={Tall}; "
              f"(dim source, rank d): y0={res['y0']} y1={res['y1']} y0+y1={res['y0+y1']} all={res['all']}; "
              f"rank of d mod T<=1 = {im_ge2}")
        sys.stdout.flush()
