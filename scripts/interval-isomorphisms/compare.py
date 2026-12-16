"""(2) mechanical comparison, factor level, mass <= MAXN.
Factors: connected multi-block components (from REQ-257 reps9.pkl, which enumerates every x of mass<=9)
and single blocks V_B.  Actual classes: recomputed here (model posets of lib.py + exact isomorphism test
of REQ-257 vposet.isomorphic, after WL hashing).  Rule classes: union-find over
  rule I  : monomial-induced isomorphism (find_psi), tested on all pairs with equal invariants;
  rule II : {u^k v^e} + R  ->  {u^2, u^(k-1) v^e} + R, k in {3,4}, e in {0,1}, all C in R with C_u <= 1.
"""
import sys, pickle, time
sys.path.insert(0, '../REQ-257')
from vposet import Poset, wl_hash, isomorphic, partitions
from q23help import canon_blocks
from lib import *
from typeI import find_psi, sig_table
MAXN = int(sys.argv[1]); t0 = time.time()
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
def mass(bl): return sum(map(sum, bl))
def key_of(blocks):
    blocks = [b for b in blocks if sum(b) >= 2]
    d = max(len(b) for b in blocks); blocks = [tuple(b) + (0,) * (d - len(b)) for b in blocks]
    if len(blocks) == 1: return ('V', tuple(sorted((c for c in blocks[0] if c), reverse=True)))
    return ('C', canon_blocks(blocks))
F = sorted({f for key in reps for f in key if f[0] == 'C' and mass(f[1]) <= MAXN})
F += [('V', lam) for n in range(2, MAXN + 1) for lam in partitions(n)]
def blocks_of(f): return [tuple(f[1])] if f[0] == 'V' else [tuple(b) for b in f[1]]
P = {f: fast_with_order(blocks_of(f)) for f in F}
print('factors', len(F), 'posets built %.1f' % (time.time() - t0)); sys.stdout.flush()
# ---- actual classes
def to_vposet(p):
    q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank
    return q
VP = {f: to_vposet(P[f]) for f in F}
from collections import defaultdict
H = defaultdict(list)
for f in F: H[wl_hash(VP[f])].append(f)
actual = {}
for h, ks in H.items():
    cl = []
    for k in ks:
        for c in cl:
            if isomorphic(VP[c[0]], VP[k]): c.append(k); break
        else: cl.append([k])
    for c in cl:
        for k in c: actual[k] = c[0]
print('actual classes', len(set(actual.values())), '%.1f' % (time.time() - t0)); sys.stdout.flush()
# ---- rule classes
par = {f: f for f in F}
def find(a):
    while par[a] != a: par[a] = par[par[a]]; a = par[a]
    return a
def union(a, b): par[find(a)] = find(b)
inv = defaultdict(list)
for f in F:
    p = P[f]; M = sorted({m for e in p.elems for m in e})
    inv[(p.n, tuple(sorted(sig_table(p, M).values())))].append(f)
nI = 0
for k, fs in inv.items():
    for i in range(len(fs)):
        for j in range(i + 1, len(fs)):
            if find(fs[i]) == find(fs[j]): continue
            x, y = blocks_of(fs[i]), blocks_of(fs[j]); d = max(len(x[0]), len(y[0]))
            x = [b + (0,) * (d - len(b)) for b in x]; y = [b + (0,) * (d - len(b)) for b in y]
            if find_psi(x, y, P[fs[i]], P[fs[j]]) is not None: union(fs[i], fs[j]); nI += 1
print('rule I unions', nI, '%.1f' % (time.time() - t0)); sys.stdout.flush()
Fset = set(F); nII = 0; II_out = []
def rule2_images(bl):
    d = len(bl[0]); out = []
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        for u in range(d):
            k = T[u]
            if k not in (3, 4): continue
            others = [c for c in range(d) if c != u and T[c]]
            if not (len(others) == 0 or (len(others) == 1 and T[others[0]] == 1)): continue
            if any(C[u] >= 2 for C in R): continue
            u2 = tuple(2 if c == u else 0 for c in range(d))
            Tm = tuple(T[c] - (1 if c == u else 0) for c in range(d))
            out.append((T, u, R + [u2, Tm]))
    return out
for f in F:
    for T, u, ybl in rule2_images(blocks_of(f)):
        g = key_of(ybl)
        II_out.append((f, g, g in Fset))
        if g in Fset: union(f, g); nII += 1
print('rule II applications', len(II_out), 'inside range', nII)
rule = {f: find(f) for f in F}
# ---- compare partitions
from itertools import combinations
bad_merge = [(a, b) for a, b in combinations(F, 2) if rule[a] == rule[b] and actual[a] != actual[b]]
cls = defaultdict(list)
for f in F: cls[actual[f]].append(f)
unexpl = []
for c in cls.values():
    rs = {rule[f] for f in c}
    if len(rs) > 1: unexpl.append(c)
print('rule-equivalent but non-isomorphic pairs:', len(bad_merge))
print('actual classes split by rules:', len(unexpl))
for c in unexpl: print('  UNEXPLAINED', c)
nontriv = [c for c in cls.values() if len(c) > 1]
print('nontrivial actual classes', len(nontriv))
for c in sorted(nontriv, key=lambda c: P[c[0]].n): print(' ', P[c[0]].n, c)
# soundness of rule II on every application (both inside and outside the range)
bad2 = 0
for f, g, inside in II_out:
    x = blocks_of(f); T = None
for f, g, inside in II_out:
    y = blocks_of(g); py = fast_with_order(y)
    if not (py.n == P[f].n and isomorphic(VP[f], to_vposet(py))): bad2 += 1; print('RULE II FAILS', f, g)
print('rule II instances checked', len(II_out), 'failures', bad2, '%.1f' % (time.time() - t0))
