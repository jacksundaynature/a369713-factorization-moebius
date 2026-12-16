"""(2) mechanical comparison with the LOCAL rules only (factor level, mass <= MAXN).
 R2 : {u^k v^e}+R -> {u^2, u^(k-1) v^e}+R  (k in {3,4}, e in {0,1}, every C in R has C_u <= 1)
 R3 : swap two colours u<->v inside ONE block T (v may be a fresh colour), provided the set of nonunit
      monomials dividing T and some other block is the same for T and for the swapped block, and each
      of them is invariant under u<->v
 I3 : all blocks of degree <= 3 on both sides and an isomorphism of labelled divisibility posets
      (M(x), <=, block multiplicities)
Colour permutations are built into the canonical keys. Actual classes: WL hash + exact isomorphism
(REQ-257 vposet.isomorphic) on Hasse diagrams built by lib.FastPos."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257')
from vposet import Poset, wl_hash, isomorphic, partitions
from q23help import canon_blocks
from lib import *
from collections import defaultdict
from itertools import combinations
MAXN = int(sys.argv[1]); t0 = time.time()
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
def mass(bl): return sum(map(sum, bl))
def norm(blocks):
    blocks = [tuple(b) for b in blocks if sum(b) >= 2]
    d = max(len(b) for b in blocks); return [b + (0,) * (d - len(b)) for b in blocks]
def key_of(blocks):
    blocks = norm(blocks)
    if len(blocks) == 1: return ('V', tuple(sorted((c for c in blocks[0] if c), reverse=True)))
    return ('C', canon_blocks(blocks))
F = sorted({f for key in reps for f in key if f[0] == 'C' and mass(f[1]) <= MAXN})
F += [('V', lam) for n in range(2, MAXN + 1) for lam in partitions(n)]
Fset = set(F)
def blocks_of(f): return [tuple(f[1])] if f[0] == 'V' else [tuple(b) for b in f[1]]
def vp(x):
    p = FastPos(x); q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
VP = {f: vp(blocks_of(f)) for f in F}
print('factors', len(F), '(components %d)' % sum(f[0] == 'C' for f in F), '%.1fs' % (time.time() - t0)); sys.stdout.flush()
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
print('actual classes', len(set(actual.values())), '%.1fs' % (time.time() - t0)); sys.stdout.flush()
par = {f: f for f in F}
def find(a):
    while par[a] != a: par[a] = par[par[a]]; a = par[a]
    return a
used = defaultdict(int); outside = defaultdict(int); witness = {}
def link(f, g, rule):
    if g not in Fset: outside[rule] += 1; return
    if find(f) != find(g):
        par[find(f)] = find(g); used[rule] += 1; witness[(f, g)] = rule
# R2
for f in F:
    bl = norm(blocks_of(f)); d = len(bl[0])
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        for u in range(d):
            if T[u] not in (3, 4): continue
            oth = [c for c in range(d) if c != u and T[c]]
            if not (len(oth) == 0 or (len(oth) == 1 and T[oth[0]] == 1)): continue
            if any(C[u] >= 2 for C in R): continue
            link(f, key_of(R + [tuple(2 * (c == u) for c in range(d)), tuple(T[c] - (c == u) for c in range(d))]), 'R2')
# R3
def submonos(T):
    from itertools import product as pr
    return {m for m in pr(*[range(e + 1) for e in T]) if sum(m) >= 2}
for f in F:
    bl = norm(blocks_of(f)); bl = [b + (0,) for b in bl]; d = len(bl[0])
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        shared = {m for m in submonos(T) if any(le(m, C) for C in R)}
        for u in range(d):
            for v in range(u + 1, d):
                if T[u] == T[v]: continue
                sw = lambda m: tuple(m[v] if c == u else m[u] if c == v else m[c] for c in range(d))
                shared2 = {m for m in submonos(sw(T)) if any(le(m, C) for C in R)}
                if all(sw(m) == m for m in shared) and shared2 == shared:
                    link(f, key_of(R + [sw(T)]), 'R3')
# I3
def lab(x):
    M = sorted({m for b in x for m in submonos(b)})
    mult = defaultdict(int)
    for b in x: mult[b] += 1
    return M, mult
def I3_iso(x, y):
    Mx, mx = lab(x); My, my = lab(y)
    if len(Mx) != len(My): return False
    sx = {D: (mx[D], sum(le(D, E) for E in Mx), sum(le(E, D) for E in Mx)) for D in Mx}
    sy = {D: (my[D], sum(le(D, E) for E in My), sum(le(E, D) for E in My)) for D in My}
    if sorted(sx.values()) != sorted(sy.values()): return False
    psi = {}; usedy = set()
    def rec(i):
        if i == len(Mx): return True
        D = Mx[i]
        for E in My:
            if E in usedy or sy[E] != sx[D]: continue
            if all(le(D, D2) == le(E, psi[D2]) and le(D2, D) == le(psi[D2], E) for D2 in psi):
                psi[D] = E; usedy.add(E)
                if rec(i + 1): return True
                del psi[D]; usedy.discard(E)
        return False
    return rec(0)
small = [f for f in F if all(sum(b) <= 3 for b in blocks_of(f))]
G = defaultdict(list)
for f in small: G[VP[f].n].append(f)
for n, fs in G.items():
    for a, b in combinations(fs, 2):
        if find(a) != find(b) and I3_iso(norm(blocks_of(a)), norm(blocks_of(b))): link(a, b, 'I3')
print('unions used', dict(used), 'images outside the range', dict(outside), '%.1fs' % (time.time() - t0))
rule = {f: find(f) for f in F}
bad = [(a, b) for a, b in combinations(F, 2) if rule[a] == rule[b] and actual[a] != actual[b]]
cls = defaultdict(list)
for f in F: cls[actual[f]].append(f)
unexpl = [c for c in cls.values() if len({rule[f] for f in c}) > 1]
print('rule-equivalent but NOT isomorphic pairs:', len(bad))
for p in bad[:20]: print('  BAD', p)
print('actual classes not connected by the rules:', len(unexpl))
for c in unexpl: print('  UNEXPLAINED', VP[c[0]].n, c)
nontriv = sorted([c for c in cls.values() if len(c) > 1], key=lambda c: (VP[c[0]].n, c))
print('nontrivial actual classes:', len(nontriv))
for c in nontriv:
    print(' ', VP[c[0]].n, c)
    for (f, g), r in witness.items():
        if f in c: print('      %s: %s -> %s' % (r, f, g))
