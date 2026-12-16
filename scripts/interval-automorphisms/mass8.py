"""(4) For every multiset t of non-unit monomials of mass <= BOUND (up to renaming):
direct |Aut(down t)| (method A, on t itself, not normalised) against the formula
  prod over iso classes c of components of N(t):  m_c! * (|G_K| * r_K)^{m_c},
|G_K| = number of self-gluings of K (monomial level), r_K = |Aut|/|G| of the nine kinds
(table9.py), r_K = 1 otherwise.  For BOUND6 also method B (full enumeration)."""
import math, sys, time, json
from autlib import *
from common import tops_mass, iso_exists

BOUND = int(sys.argv[1])
ENUM = int(sys.argv[2]) if len(sys.argv) > 2 else 0
R = {"u5": 4, "u3,u2": 2, "u3,u3": 2, "u4,u2": 2, "u2v,u2": 2, "u2v,uv": 2,
     "u2v,uv2": 2, "u2v,u2w": 2, "u2v,u2v": 2}
NP = [(Poset(parse(s)), R[s]) for s in NINE]
gcache = {}

def comp_data(K):
    if K in gcache:
        return gcache[K]
    q = Poset(K)
    r = 1
    for p9, rr in NP:
        if p9.key == q.key and iso_exists(p9, q):
            r = rr
    g = len(gluings(K)[1])
    gcache[K] = (q, g, r)
    return gcache[K]

rows = []
bad = []
t0 = time.time()
n = 0
for t in tops_mass(BOUND):
    if not t:
        continue
    n += 1
    p = Poset(t)
    A = aut_order(p)
    B = (len(aut_list(p)) if ENUM == 1 else len(all_auts(p))) if ENUM else None
    comps = components(nf(t))
    classes = []  # [poset, g, r, m]
    for K in comps:
        K = canon(K)
        q, g, r = comp_data(K)
        for c in classes:
            if c[0].key == q.key and iso_exists(c[0], q):
                c[3] += 1
                break
        else:
            classes.append([q, g, r, 1])
    F = 1
    for q, g, r, m in classes:
        F *= math.factorial(m) * (g * r) ** m
    ok = (A == F) and (B is None or B == A)
    if not ok:
        bad.append((fmt(t), A, B, F))
    rows.append((fmt(t), len(p.el), A, F))
print(json.dumps({"bound": BOUND, "multisets": n, "mismatches": bad, "seconds": round(time.time()-t0,1),
                  "max_aut": max(rows, key=lambda r: r[2]), "max_size": max(rows, key=lambda r: r[1])}))
with open(f"mass{BOUND}_rows.txt", "w") as fh:
    for r in rows:
        fh.write("%s\t%d\t%d\t%d\n" % r)
