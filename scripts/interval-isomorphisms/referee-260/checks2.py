# soundness of each rule application (direct iso), R2 sharpness (mass<=7), F1 count formula, coatom bound
import pickle, itertools
from core import *

def partitions(n):
    def rec(n, m):
        if n == 0: yield (); return
        for k in range(min(n, m), 0, -1):
            for r in rec(n - k, k): yield (k,) + r
    return list(rec(n, n))

# all multisets of non-unit blocks (not nec. connected) with mass <= 7, colors <= 4 (enough for sharing tests)
NC = 4; MAXM = 7
monos = [p for m in range(2, 6) for p in itertools.product(range(m + 1), repeat=NC) if sum(p) == m]
allx = set()
def grow(bl, tot):
    if bl: allx.add(canon(bl))
    for p in monos:
        if bl and p < bl[-1]: continue
        if tot + sum(p) <= MAXM: grow(bl + [p], tot + sum(p))
grow([], 0)
allx = sorted(allx)
print("multisets (<=4 colors, mass<=7):", len(allx))

def swapcol(m, u, v):
    m = list(m); m[u], m[v] = m[v], m[u]; return tuple(m)

H = {}
def g_of(x):
    if x not in H: H[x] = hasse(list(x))[0]
    return H[x]

r3_ok = r3_bad = 0; r3_onesided = [0, 0]
for x in allx:
    nc = len(x[0]); ext = [tuple(b) + (0,) for b in x]
    for ti in range(len(ext)):
        T = ext[ti]; R = ext[:ti] + ext[ti + 1:]
        if not R: continue
        for u in range(nc + 1):
            for v in range(u + 1, nc + 1):
                sT = swapcol(T, u, v)
                if sT == T: continue
                MR = M_of(R); S = M_of([T]) & MR; S2 = M_of([sT]) & MR
                inv = all(swapcol(s, u, v) == s for s in S)
                y = canon(R + [sT])
                if S == S2 and inv:
                    if isomorphic(g_of(x), g_of(y)): r3_ok += 1
                    else: r3_bad += 1; print("R3 FAIL", x, y)
                elif inv and S < S2:  # one-sided: sharing grows
                    r3_onesided[0] += 1
                    if not isomorphic(g_of(x), g_of(y)): r3_onesided[1] += 1
print("R3 applications iso", r3_ok, "non-iso", r3_bad, "| one-sided (S strictly grows) cases", r3_onesided[0], "of which non-iso", r3_onesided[1])

# R2 sharpness on all multisets (mass of result <= 8 -> source <= 7)
from collections import Counter
tab = Counter()
for x in allx:
    nc = len(x[0])
    for ti in range(len(x)):
        T = x[ti]; R = list(x[:ti] + x[ti + 1:])
        for u in range(nc):
            k = T[u]
            if k < 2: continue
            others = [c for c in range(nc) if c != u and T[c] > 0]
            if len(others) > 1 or (others and T[others[0]] != 1): continue
            eps = len(others)
            cond = all(C[u] <= 1 for C in R)
            u2 = tuple(2 if c == u else 0 for c in range(nc))
            Tm = tuple(T[c] - (1 if c == u else 0) for c in range(nc))
            y = canon(R + [u2, Tm])
            iso = isomorphic(g_of(x), g_of(y))
            kk = k if k <= 4 else ">=5"
            tab[(kk, eps, cond, iso)] += 1
print("R2 sharpness (k, eps, cond, iso): count")
for key in sorted(tab, key=str): print("   ", key, tab[key])

# F1 count formula |down{a^2,B}| = 2|V(B)| - |V(B-a^2)|
fails = 0; n_chk = 0
for n in range(2, 7):
    for p in partitions(n):
        nc = len(p) + 1
        for a in range(nc):
            B = tuple(list(p) + [0])
            a2 = tuple(2 if c == a else 0 for c in range(nc))
            lhs = hasse([a2, B])[0].n
            VB = hasse([B])[0].n
            if B[a] >= 2:
                Bm = tuple(B[c] - (2 if c == a else 0) for c in range(nc))
                VBm = hasse([Bm])[0].n if any(Bm) else 1
            else:
                VBm = 0
            n_chk += 1
            if lhs != 2 * VB - VBm: fails += 1; print("formula fail", B, a)
print("F1 element-count formula checked", n_chk, "fails", fails)

# coatom count of V_B = floor((d(B)-1)/2), and enumeration of B with floor((d-1)/2) > 2^(|B|-2), |B|<=12
def d(p):
    r = 1
    for e in p: r *= e + 1
    return r
cfail = 0
for n in range(2, 8):
    for p in partitions(n):
        g = hasse([p])[0]
        top = max(range(g.n), key=lambda i: 0)  # placeholder
        # top = element with no out edges
        tops = [i for i in range(g.n) if not g.out[i]]
        assert len(tops) == 1
        cnt = len(g.inn[tops[0]])
        if cnt != (d(p) - 1) // 2: cfail += 1
print("coatom formula fails (|B|<=7):", cfail)
odd = []
for n in range(2, 13):
    for p in partitions(n):
        cond = (d(p) - 1) // 2 > 2 ** (n - 2)
        twos = sum(1 for e in p if e == 2); big = sum(1 for e in p if e >= 3)
        pred = big == 0 and ((twos == 0 and n >= 3) or (twos == 1 and n >= 4) or (twos == 2 and n >= 6))
        if cond != pred: odd.append(p)
print("enumeration mismatches (|B|<=12):", odd)
