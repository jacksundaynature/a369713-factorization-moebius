"""(2,1)-crossing, case (ii), second stage.  Colours: u=0, v=1, c=2, d=3.
S1: t = {u^2 v, A, B} with A, B among the neighbour types {u^2, uv, uv^2, u^2 c, u^2 v} (u^2 c / u^2 d variants);
S2: t = {u^2 v, uv^2, v^2} and t = {u^2 v, u^2 c, uc} (blocks attached to a neighbour but not to u^2 v).
For each t: is there an isomorphism [0,t] -> [0,t'] (any t', partners.py) sending {u^2 v} to a non-simple element?
TINY: for the five 2-block components K = {u^2 v, A}, compare the crossing patterns (which twin pairs of K are
crossed) of all isomorphisms [0,K] -> [0,K'] with those of the automorphisms of [0,K]."""
import sys, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from local_31 import auts_iso
from partners import partners
from collections import defaultdict
t0 = time.time(); cache = {}
def cands(r, a):
    if (r, a) not in cache: cache[(r, a)] = partners(r, a)
    return cache[(r, a)]
def pad(bl):
    d = max(len(b) for b in bl); return [tuple(b) + (0,) * (d - len(b)) for b in bl]
def isos_all(t):
    t = pad(t); P = FastPos(t); r = max(P.rank); a = sum(1 for k in P.rank if k == 1)
    out = []
    for tp in cands(r, a):
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n or sum(1 for k in Q.rank if k == 1) != a: continue
        for f in auts_iso(P, Q): out.append((tp, Q, f))
    return P, out
def crossing_possible(t):
    P, out = isos_all(t)
    ip = P.elems.index((pad(t)[0],))
    return P.n, sorted({tp for tp, Q, f in out if len(Q.elems[f[ip]]) != 1})
U2V = (2, 1); types = {'u2': (2, 0), 'uv': (1, 1), 'uv2': (1, 2), 'u2c': (2, 0, 1), 'u2v': (2, 1)}
tests = []
names = list(types)
for i in range(len(names)):
    for j in range(i, len(names)):
        tests.append(('S1', names[i] + '+' + names[j], [U2V, types[names[i]], types[names[j]]]))
tests.append(('S1', 'u2c+u2d', [U2V, (2, 0, 1, 0), (2, 0, 0, 1)]))
tests.append(('S2', 'uv2+v2', [U2V, (1, 2), (0, 2)]))
tests.append(('S2', 'u2c+uc', [U2V, (2, 0, 1), (1, 0, 1)]))
which = sys.argv[1] if len(sys.argv) > 1 else 'all'
for kind, name, t in tests:
    if which != 'all' and kind != which: continue
    n, bad = crossing_possible(t)
    print(kind, name, '|[0,t]| =', n, 'crossing possible' if bad else 'no crossing', bad[:4], '%.0fs' % (time.time() - t0))
    sys.stdout.flush()
if which in ('all', 'TINY'):
    for name in names:
        K = pad([U2V, types[name]]); P, out = isos_all(K)
        LC = defaultdict(list)
        for i in range(P.n):
            if P.rank[i] >= 2: LC[tuple(sorted(P.dn[i]))].append(i)
        pairs = [tuple(v) for v in LC.values() if len(v) == 2]
        def pattern(Q, f): return tuple(len(P.elems[i]) != len(Q.elems[f[i]]) for pr in pairs for i in pr[:1])
        pat_all = {pattern(Q, f) for tp, Q, f in out}
        pat_aut = {pattern(Q, f) for tp, Q, f in out if Q.elems == P.elems and tuple(map(tuple, tp)) == tuple(map(tuple, sorted(K)))}
        Pself = P; A = auts_iso(P, P); pat_aut = {tuple(len(P.elems[i]) != len(P.elems[f[i]]) for pr in pairs for i in pr[:1]) for f in A}
        print('TINY', K, 'twin pairs', [[P.elems[i] for i in pr] for pr in pairs], 'patterns(all isos)', sorted(pat_all),
              'patterns(Aut)', sorted(pat_aut), 'OK' if pat_all <= pat_aut else 'NOT COVERED')
