"""Conjecture N check (factor level, mass <= MAXN): F ~ G (isomorphic lower intervals) iff the R2-normal forms
N(F), N(G) are related by a monomial-induced isomorphism (Theorem I).  N = split every R2-splittable block
(k in {3,4}, e in {0,1}, all other blocks C with C_u <= 1); splits commute and do not create new splittable blocks."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259')
from vposet import Poset, wl_hash, isomorphic, partitions
from lib import fast_with_order
from typeI import find_psi, sig_table
from collections import defaultdict
from itertools import combinations
MAXN = int(sys.argv[1]); t0 = time.time()
def norm(bl):
    bl = [tuple(b) for b in bl if sum(b) >= 2]; d = max(len(b) for b in bl)
    return [b + (0,) * (d - len(b)) for b in bl]
def splittable(bl):
    out = []
    d = len(bl[0])
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        for u in range(d):
            if T[u] not in (3, 4): continue
            oth = [c for c in range(d) if c != u and T[c]]
            if not (len(oth) == 0 or (len(oth) == 1 and T[oth[0]] == 1)): continue
            if any(C[u] >= 2 for C in R): continue
            out.append((t, u))
    return out
def N(bl):
    bl = norm(bl); d = len(bl[0])
    sp = splittable(bl)
    assert len({t for t, u in sp}) == len(sp), 'a block splittable in two colours'
    new = [b for t, b in enumerate(bl) if t not in {t for t, u in sp}]
    for t, u in sp:
        T = bl[t]
        new += [tuple(2 * (c == u) for c in range(d)), tuple(T[c] - (c == u) for c in range(d))]
    assert not splittable(norm(new)), 'normal form not stable'
    return norm(new)
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
F = sorted({f for key in reps for f in key if f[0] == 'C' and sum(map(sum, f[1])) <= MAXN})
F += [('V', lam) for n in range(2, MAXN + 1) for lam in partitions(n) if lam != (2, 1)]
def blocks_of(f): return [tuple(f[1])] if f[0] == 'V' else [tuple(b) for b in f[1]]
def vp(p):
    q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
P = {f: fast_with_order(blocks_of(f)) for f in F}
NF = {f: N(blocks_of(f)) for f in F}
PN = {f: fast_with_order(NF[f]) for f in F}
nsplit = sum(NF[f] != norm(blocks_of(f)) for f in F)
print('factors', len(F), 'changed by N:', nsplit, '%.1fs' % (time.time() - t0)); sys.stdout.flush()
H = defaultdict(list)
for f in F: H[wl_hash(vp(P[f]))].append(f)
actual = {}
for h, ks in H.items():
    cl = []
    for k in ks:
        for c in cl:
            if isomorphic(vp(P[c[0]]), vp(P[k])): c.append(k); break
        else: cl.append([k])
    for c in cl:
        for k in c: actual[k] = c[0]
cls = defaultdict(list)
for f in F: cls[actual[f]].append(f)
bad = []
for c in cls.values():
    for a, b in combinations(c, 2):
        x, y = NF[a], NF[b]; d = max(len(x[0]), len(y[0]))
        x = [t + (0,) * (d - len(t)) for t in x]; y = [t + (0,) * (d - len(t)) for t in y]
        if find_psi(x, y, PN[a], PN[b]) is None: bad.append((a, b))
print('actual classes', len(cls), 'nontrivial', sum(len(c) > 1 for c in cls.values()))
print('isomorphic pairs whose normal forms are NOT monomial-isomorphic:', len(bad))
for p in bad[:30]: print('  ', p, NF[p[0]], NF[p[1]])
print('%.1fs' % (time.time() - t0))
