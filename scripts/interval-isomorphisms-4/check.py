"""REQ-265 (1): compare actual isomorphism classes of [0,x] (pooled connected x from gen.py pickles) with the
criterion 'N(x), N(y) related by a gluing psi' (= Theorem I applied to the R2 normal forms, via find_psi).
Reports every isomorphic pair violating the criterion; classes are tagged by whether a member has a maximal block
(not dividing another block) of shape in X."""
import sys, pickle, time, gc
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from vposet import Poset, wl_hash, isomorphic
from lib import FastPos, fast_with_order, le
from typeI import find_psi
from collections import defaultdict
from itertools import combinations
t0 = time.time()
X = {(3,), (4,), (5,), (2, 1), (3, 1), (4, 1)}
def shape(b): return tuple(sorted((e for e in b if e), reverse=True))
def norm(bl):
    bl = [tuple(b) for b in bl if sum(b) >= 2]; d = max(len(b) for b in bl)
    return [b + (0,) * (d - len(b)) for b in bl]
def splittable(bl):
    out = []; d = len(bl[0])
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
    bl = norm(bl); d = len(bl[0]); sp = splittable(bl)
    assert len({t for t, u in sp}) == len(sp)
    new = [b for t, b in enumerate(bl) if t not in {t for t, u in sp}]
    for t, u in sp:
        T = bl[t]; new += [tuple(2 * (c == u) for c in range(d)), tuple(T[c] - (c == u) for c in range(d))]
    assert not splittable(norm(new))
    return norm(new)
def xmax(bl):
    return any(shape(B) in X and not any(j != i and le(B, C) for j, C in enumerate(bl)) for i, B in enumerate(bl))
def vp(p):
    q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
pool = {}
for fn in sys.argv[1:]:
    for s, key in pickle.load(open(fn, 'rb')): pool[key] = s
print('pool', len(pool)); sys.stdout.flush()
H = defaultdict(list)
for key in pool:
    p = FastPos([tuple(b) for b in key])
    H[(p.n, wl_hash(vp(p)))].append(key)
print('WL groups', len(H), 'nontrivial', sum(len(v) > 1 for v in H.values()), '%.1fs' % (time.time() - t0)); sys.stdout.flush()
ncls = 0; nontriv = 0; nontrivX = 0; pairs = 0; bad = []
for h, ks in H.items():
    if len(ks) == 1: ncls += 1; continue
    Ps = {k: FastPos([tuple(b) for b in k]) for k in ks}
    cl = []
    for k in ks:
        for c in cl:
            if isomorphic(vp(Ps[c[0]]), vp(Ps[k])): c.append(k); break
        else: cl.append([k])
    ncls += len(cl)
    for c in cl:
        if len(c) == 1: continue
        nontriv += 1; hasX = any(xmax(list(k)) for k in c); nontrivX += hasX
        NF = {k: N(list(k)) for k in c}
        d = max(len(NF[k][0]) for k in c)
        NF = {k: [t + (0,) * (d - len(t)) for t in v] for k, v in NF.items()}
        PN = {k: fast_with_order(NF[k]) for k in c}
        for a, b in combinations(c, 2):
            pairs += 1
            if find_psi(NF[a], NF[b], PN[a], PN[b]) is None: bad.append((hasX, a, b))
        del PN; gc.collect()
    del Ps
print('classes', ncls, 'nontrivial', nontriv, 'nontrivial with an X maximal block', nontrivX, 'pairs', pairs)
print('isomorphic pairs violating the criterion:', len(bad))
for b in bad[:40]: print('  ', b)
print('%.1fs' % (time.time() - t0))
