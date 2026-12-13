"""Explicit model of the support poset S_{a,3}.
An element is (B, f): B = sorted tuple of blue-containing blocks (r, c) (r reds, c>=1 blues, sum c = 3),
f in {0,1} = presence of one pure red block (2,0); all other reds are singletons.
Constraints: no (0,3); at most one (1,1); sum r + 2f <= a.
x <= y iff there is a surjection s from blue blocks of x onto blue blocks of y with
  blue counts adding up exactly and red counts sum_{s(X)=Y} r(X) <= r(Y), and if f_x = 1 > f_y the
  (2,0) block of x fits into some Y with two spare reds.
rank(x) = (a+3) - #blocks.
"""
import itertools
from functools import lru_cache

def blue_configs(maxr):
    res = []
    # one block
    for m in range(1, maxr+1): res.append(((m, 3),))
    # two blocks (k,2),(l,1)
    for k in range(0, maxr+1):
        for l in range(0, maxr+1-k):
            res.append(tuple(sorted([(k, 2), (l, 1)])))
    # three blocks
    for p in range(0, maxr+1):
        for q in range(p, maxr+1-p):
            for r in range(q, maxr+1-p-q):
                if [p, q, r].count(1) >= 2: continue
                res.append(((p, 1), (q, 1), (r, 1)))
    return res

def elements(a):
    E = []
    for B in blue_configs(a):
        s = sum(r for r, c in B)
        for f in (0, 1):
            if s + 2*f <= a: E.append((B, f))
    return E

def rank(x, a):
    B, f = x
    nred_single = a - sum(r for r, c in B) - 2*f
    return a + 3 - (len(B) + f + nred_single)

@lru_cache(None)
def leq(x, y):
    (Bx, fx), (By, fy) = x, y
    nx, ny = len(Bx), len(By)
    if ny > nx: return False
    for s in itertools.product(range(ny), repeat=nx):
        if len(set(s)) != ny: continue
        bl = [0]*ny; rd = [0]*ny
        for i, j in enumerate(s):
            rd[j] += Bx[i][0]; bl[j] += Bx[i][1]
        if any(bl[j] != By[j][1] or rd[j] > By[j][0] for j in range(ny)): continue
        if fx == 1 and fy == 0:
            if not any(By[j][0] - rd[j] >= 2 for j in range(ny)): continue
        return True
    return False

def name(x):
    B, f = x
    if len(B) == 3: s = 'D(%d,%d,%d)' % tuple(r for r, c in B)
    elif len(B) == 2:
        k = [r for r, c in B if c == 2][0]; l = [r for r, c in B if c == 1][0]
        s = 'J(%d,%d)' % (k, l)
    else: s = 'U(%d)' % B[0][0]
    return s + ('+' if f else '')

def J(k, l, f=0): return (tuple(sorted([(k, 2), (l, 1)])), f)
def D(p, q, r, f=0): return (tuple((t, 1) for t in sorted([p, q, r])), f)
def U(m, f=0): return (((m, 3),), f)
