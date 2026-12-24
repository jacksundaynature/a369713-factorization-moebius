"""Finite checks of the ingredients of Sections 2, 4, 6 and 7 of paper.md (exact integers, a few seconds).
Every claim checked here is proved in the paper, except where the paper says 'computation'."""
from itertools import combinations, product
from core import A, cPQ, canon, w, cores_below
from abs_chain import Kinv
from lemma_Estar import theta

# 1. Alternating sums over the down-closed families of subsets of the three atoms (Lemma 2.2).
subs = [frozenset(s) for r in range(4) for s in combinations(range(3), r)]
hist = {}; nfam = 0
for bits in product((0, 1), repeat=8):
    F = {s for s, b in zip(subs, bits) if b}
    if all(t in F for s in F for t in subs if t <= s):
        nfam += 1; v = sum((-1) ** len(s) for s in F); hist[v] = hist.get(v, 0) + 1
print("1. down-closed families:", nfam, "value: frequency", dict(sorted(hist.items())))

# 2. Inverse on the level of a single block (6.4).
print("2. K^-1({(7,6)},{(r,6)}), r=7..1:", [Kinv(((7, 6),), ((r, 6),)) for r in range(7, 0, -1)])

# 3. Steps of the chains of Section 6: coefficient 1 and strict decrease of Theta'.
x, y = (2, 1), (1, 2)
def mul(k, v): return (k * v[0], k * v[1])
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for p in range(min(n, m), 0, -1):
        for r in parts(n - p, p): yield (p,) + r
def splits(lam):
    out = set()
    for i, p in enumerate(lam):
        for s in range(1, p // 2 + 1):
            out.add(tuple(sorted(lam[:i] + lam[i + 1:] + (s, p - s), reverse=True)))
    return out
steps = bad = 0; drops = {"x-ray": set(), "y-ray": set()}
for N in range(1, 5):
    for lam in parts(N):
        for kap in parts(N):
            st = lambda l, k: canon([mul(i, x) for i in l] + [mul(i, y) for i in k])
            P = st(lam, kap)
            for name, Qs in (("x-ray", [st(l, kap) for l in splits(lam)]), ("y-ray", [st(lam, k) for k in splits(kap)])):
                for Q in Qs:
                    steps += 1; d = theta(P) - theta(Q); drops[name].add(d)
                    if cPQ(P, Q) != 1 or d <= 0: bad += 1
print("3a. refinement steps, N<=4:", steps, "violations", bad, "drops of Theta'", {k: sorted(v) for k, v in drops.items()})
print("3b. first split (3N,3N)->{Nx,Ny}, N=1..4: (c, drop)",
      [(cPQ(((3 * N, 3 * N),), canon([mul(N, x), mul(N, y)])), theta(((3 * N, 3 * N),)) - theta((mul(N, x), mul(N, y)))) for N in range(1, 5)])
bl = [(a, b) for a in range(1, 7) for b in range(3, 11)]
print("3c. blue decrements {(a,b)}->{(a,b-1)}, a<=6, 3<=b<=10:", len(bl), "with c=1 and drop 2:",
      sum(cPQ((p,), ((p[0], p[1] - 1),)) == 1 and theta((p,)) - theta(((p[0], p[1] - 1),)) == 2 for p in bl))

# 4. Number of refinement chains, by enumeration of the multisets; control: count equal splits with multiplicity.
def f(lam): return 1 if lam[0] == 1 else sum(f(m) for m in splits(lam))
def fbad(lam):
    if lam[0] == 1: return 1
    return sum(fbad(tuple(sorted(lam[:i] + lam[i + 1:] + (s, p - s), reverse=True))) for i, p in enumerate(lam) for s in range(1, p // 2 + 1))
print("4. f(n), n=1..9:", [f((n,)) for n in range(1, 10)], " control with multiplicity:", [fbad((n,)) for n in range(1, 7)])

# 5. Terminal values.
print("5. w(x^r y^s) for r,s<=3 all equal to 1:", all(w(canon([x] * r + [y] * s)) == 1 for r in range(4) for s in range(4)),
      " w(y^n), n<=6:", [w(canon([y] * n)) for n in range(7)])

# 6. Examples of Section 7.
U, V, W = (2, 1), (1, 2), (2, 2)
print("6. c(UV,empty) =", cPQ(canon([U, V]), ()), " w(UV) =", w(canon([U, V])), " w(W) =", w((W,)), " w(W^2) =", w((W, W)), " w(UW^2) =", w(canon([U, W, W])))
