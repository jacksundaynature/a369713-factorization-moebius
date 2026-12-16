# Independent checks: Lemma 1 (model), base isos of R2 (+ s-equivariance), F1, families 3 and W.
import pickle, itertools, time
from core import *

def pack(z, w):
    """exists f: z -> w with fiber sums <= target"""
    z = sorted(z, key=lambda m: -sum(m))
    cap = [list(e) for e in w]
    def bt(i):
        if i == len(z): return True
        D = z[i]; tried = set()
        for j in range(len(cap)):
            key = tuple(cap[j])
            if key in tried: continue
            tried.add(key)
            if all(d <= c for d, c in zip(D, cap[j])):
                for t in range(len(D)): cap[j][t] -= D[t]
                ok = bt(i + 1)
                for t in range(len(D)): cap[j][t] += D[t]
                if ok: return True
        return False
    return bt(0)

def model(xbar):
    """elements of down-set of xbar under pack: multisets of non-unit monomials"""
    Ms = sorted(M_of(xbar))
    res = {()}
    frontier = [()]
    while frontier:
        nf = []
        for z in frontier:
            for m in Ms:
                if z and m < z[-1]: continue
                w = z + (m,)
                if pack(w, xbar) and w not in res:
                    res.add(w); nf.append(w)
        frontier = nf
    return sorted(res)

def model_graph(xbar):
    el = model(xbar)
    n = len(el)
    rel = [[pack(el[i], el[j]) if i != j else False for j in range(n)] for i in range(n)]
    # Hasse
    edges = []
    for i in range(n):
        for j in range(n):
            if rel[i][j] and not any(rel[i][k] and rel[k][j] for k in range(n)):
                edges.append((i, j))
    return el, rel, G(n, edges)

# ---- Lemma 1: z -> zbar is an order iso from direct interval to model
factors, classes = pickle.load(open("classes7.pkl", "rb"))
t0 = time.time(); nchk = 0; bad = 0; pairs = 0
for f in factors:
    el, idx, ed = direct_interval(f)
    if len(el) > 300: continue
    # direct order: transitive closure of Hasse
    n = len(el); up = [set() for _ in range(n)]
    for i, j in ed: up[i].add(j)
    order = []
    for i in range(n):
        st = [i]; seen = {i}
        while st:
            a = st.pop()
            for b in up[a]:
                if b not in seen: seen.add(b); st.append(b)
        order.append(seen)
    xbar = [b for b in f if sum(b) >= 2]
    mel = model(xbar)
    bars = [tuple(sorted(m for m in z if sum(m) >= 2)) for z in el]
    if sorted(bars) != mel: bad += 1; print("BIJ FAIL", f); continue
    for i in range(n):
        for j in range(n):
            pairs += 1
            if (j in order[i]) != pack(bars[i], bars[j]):
                bad += 1; print("ORDER FAIL", f, el[i], el[j]); break
    nchk += 1
print(f"Lemma1: factors checked {nchk} (size<=300), pairs {pairs}, failures {bad}, {time.time()-t0:.1f}s")

# ---- R2 base isomorphisms: count all isos and s-equivariant ones (model posets)
def equivariant(f, elX, elY, s):
    ix = {z: i for i, z in enumerate(elX)}; iy = {z: i for i, z in enumerate(elY)}
    def ok(src, dst, phi):
        for i, w in enumerate(src):
            w2 = tuple(sorted(w + (s,)))
            if w2 in (ix if src is elX else iy):
                j = (ix if src is elX else iy)[w2]
                if dst[phi[j]] != tuple(sorted(dst[phi[i]] + (s,))): return False
        return True
    inv = [0] * len(f)
    for i, j in enumerate(f): inv[j] = i
    return ok(elX, elY, f) and ok(elY, elX, inv)

for T in [(3, 0), (4, 0), (3, 1), (4, 1)]:
    u2 = (2, 0); Tm = (T[0] - 1, T[1])
    elX, _, gX = model_graph([T]); elY, _, gY = model_graph([u2, Tm])
    isos = all_isos(gX, gY)
    s = (1, 1)
    neq = sum(1 for f in isos if equivariant(f, elX, elY, s))
    print("R2 base", T, "sizes", gX.n, gY.n, "isos", len(isos), "s-equivariant", neq)
    if T == (4, 1):
        for f in isos:
            if equivariant(f, elX, elY, s):
                print("   ", [(elX[i], elY[f[i]]) for i in range(len(elX)) if elX[i] != elY[f[i]]])

# ---- F1: {a^2, B} vs V(B+a), |B| <= 6 (so mass(B+a) <= 7)
def partitions(n):
    def rec(n, m):
        if n == 0: yield (); return
        for k in range(min(n, m), 0, -1):
            for r in rec(n - k, k): yield (k,) + r
    return list(rec(n, n))
res = []
for n in range(2, 7):
    for p in partitions(n):
        nc = len(p) + 1
        for a in range(nc):  # a = existing color (index < len(p)) or new color (index len(p))
            if a < len(p) and a > 0 and p[a] == p[a - 1]: continue  # same exponent -> same case
            B = tuple(list(p) + [0])
            a2 = tuple(2 if c == a else 0 for c in range(nc))
            Ba = tuple(B[c] + (1 if c == a else 0) for c in range(nc))
            g1, _, _ = hasse([a2, B]); g2, _, _ = hasse([Ba])
            same = g1.n == g2.n
            iso = isomorphic(g1, g2) if same else False
            if same: res.append((B, a, g1.n, iso))
print("F1 cases with equal size (|B|<=6):")
for r in res: print("   B =", r[0], "a = color", r[1], "size", r[2], "iso", r[3])

# ---- family 3 and W family
print("family 3:")
for l in (1, 2):
    for j in range(0, 5):
        for k in range(0, 5):
            if j + k > 5 or j == k: continue
            x = [(0, 2)] * j + [(1, 1)] * k + [(1, 2)] * l
            y = [(1, 1)] * j + [(0, 2)] * k + [(1, 2)] * l
            g1, _, _ = hasse(x); g2, _, _ = hasse(y)
            print(f"   j={j} k={k} l={l} sizes {g1.n},{g2.n} iso {isomorphic(g1, g2)}")
print("W family:")
for h, i, k, l, m in itertools.product(range(2), range(2), range(2), range(1, 3), range(1, 3)):
    if h + i + k + l + m > 4: continue
    x = [(1, 0, 1)] * h + [(0, 1, 1)] * i + [(0, 0, 2)] * k + [(0, 1, 2)] * l + [(1, 0, 2)] * m
    y = [(2, 0, 0)] * h + [(0, 2, 0)] * i + [(1, 1, 0)] * k + [(1, 2, 0)] * l + [(2, 1, 0)] * m
    g1, _, _ = hasse(x); g2, _, _ = hasse(y)
    print(f"   h,i,k,l,m={h,i,k,l,m} sizes {g1.n},{g2.n} iso {isomorphic(g1, g2)}")
