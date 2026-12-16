"""Extra referee checks: (1) the 6 mass-11 pairs listed in search_cex_*.txt (data copied by hand, code not used);
(2) mass <= 8: the 4 rules (I3, R3, R2 both ways, product) + renaming generate exactly the isomorphism classes;
(3) the non-monomial automorphisms of the section-4 examples are twin transpositions."""
import time
from collections import defaultdict
from itertools import combinations
from lib264 import *
import cex as C   # reuses r3_moves / r2_moves / prod_moves defined in cex.py (referee code)
t0 = time.time()
pairs = [
 ([(0,0,0,2),(0,0,1,1),(0,1,1,1),(1,1,0,2)], [(0,0,0,2),(0,1,1,0),(0,1,1,1),(1,0,1,2)]),
 ([(0,0,1,1),(0,1,0,1),(1,0,1,1),(1,1,0,2)], [(0,1,0,1),(0,1,1,2),(1,0,1,0),(1,0,1,1)]),
 ([(0,0,1,1),(0,1,0,1),(1,0,2,1),(1,1,0,1)], [(0,1,0,1),(0,2,1,1),(1,0,1,0),(1,0,1,1)]),
 ([(0,1,0,1),(0,1,1,1),(1,0,0,1),(1,0,2,1)], [(0,1,0,1),(0,1,1,1),(1,0,1,0),(1,0,1,2)]),
 ([(0,0,2),(0,2,2),(1,0,1),(1,1,1)], [(0,0,2),(0,2,2),(1,1,0),(1,1,1)]),
 ([(0,0,0,1,1),(0,0,1,0,1),(0,1,0,1,1),(1,1,1,0,1)], [(0,0,1,0,1),(0,0,1,1,1),(0,1,0,1,0),(1,1,0,1,1)]),
]
print('(1) mass-11 pairs')
reps = []
for a, b in pairs:
    Ea, da, ua = down_set(a); Eb, db, ub = down_set(b)
    oa, _ = C.orbit(a); ob, _ = C.orbit(b)
    print('  sizes', len(Ea), len(Eb), 'iso', isomorphic((da, ua), (db, ub)), 'psi', bool(find_psi(a, b)),
          'orbits', len(oa), len(ob), 'joined by rules', canon(b) in oa, 'mass', sum(map(deg, a)))
    reps.append((da, ua))
print('  pairwise isomorphic between different pairs:',
      [(i, j) for i, j in combinations(range(6), 2) if len(reps[i][0]) == len(reps[j][0]) and isomorphic(reps[i], reps[j])])

print('(2) 4 rules at mass <= 8')
def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k): yield (k,) + r
facs = set()
for n in range(2, 9):
    for lam in partitions(n):
        facs.add(canon([lam]))
        for p in down_set([lam])[0]:
            if len(p) >= 2 and all(deg(b) >= 2 for b in p) and connected(list(p)): facs.add(canon(list(p)))
facs = sorted(facs)
H = {f: down_set(list(f))[1:] for f in facs}
par = {}
def find(a):
    par.setdefault(a, a)
    while par[a] != a: par[a] = par[par[a]]; a = par[a]
    return a
def union(a, b): par[find(a)] = find(b)
for f in facs:
    find(f)
    for g in C.r3_moves(list(f)) | C.r2_moves(list(f)): union(f, g)   # R2 images may have mass 9 (kept as nodes)
low = [f for f in facs if all(deg(b) <= 3 for b in f)]
for a, b in combinations(low, 2):                                      # I3: labelled divisibility posets
    if find(a) != find(b) and find_psi(list(a), list(b)): union(a, b)
# product: V(u^2 v) ~ V(u^2) x V(uv) -- no factor of mass <= 8 other than V(2,1) itself is 2x2 (checked below)
cls = defaultdict(list)
for f in facs: cls[find(f)].append(f)
byh = defaultdict(list)
for f in facs: byh[wl_hash(*H[f])].append(f)
act = {}
for fs in byh.values():
    cl = []
    for f in fs:
        for c in cl:
            if isomorphic(H[c[0]], H[f]): c.append(f); break
        else: cl.append([f])
    for c in cl:
        for f in c: act[f] = c[0]
rule_not_iso = sum(1 for c in cls.values() for a, b in combinations(c, 2) if act[a] != act[b])
iso_not_rule = sum(1 for a, b in combinations(facs, 2) if act[a] == act[b] and find(a) != find(b))
print('  factors', len(facs), 'rule classes', len(cls), 'actual classes', len(set(act.values())),
      'rule-joined but non-iso pairs', rule_not_iso, 'iso but not rule-joined pairs', iso_not_rule)
print('  factors with |[0,x]| = 4:', [f for f in facs if len(H[f][0]) == 4])

print('(3) automorphisms of section-4 examples')
for bl in [[(0,1,2),(1,0,2)], [(0,2),(1,2)], [(1,1),(1,3)], [(0,2),(1,2),(3,1)]]:
    E, dn, up = down_set(bl)
    for m in find_isos((dn, up), (dn, up), want_all=True):
        moved = [E[i] for i in m if m[i] != i]
        nu = lambda p: tuple(b for b in p if deg(b) >= 2)
        print('  ', bl, 'moves', len(moved), [nu(p) for p in moved])
print('%.1fs' % (time.time() - t0))
