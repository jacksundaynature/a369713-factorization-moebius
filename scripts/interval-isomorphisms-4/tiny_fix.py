"""(Isomorphisms having a bad element without a twin inside [0,K] are skipped: Theorem A excludes them.)
Tiny components K (the 9 types where crossings occur): for every isomorphism f: [0,K] -> [0,K'] (any K',
partners.py) there is beta in Aut[0,K] such that f o beta has no bad element (simple <-> simple)."""
import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from local_31 import auts_iso
from partners import partners
from nf import N, norm, shape
def meet(a, b): return sum(min(p, q) for p, q in zip(a, b))
def normal(bl):
    bl = norm(list(bl))
    if N(bl) != bl: return False
    return not any(shape(B) == (2, 1) and all(meet(B, C) < 2 for j, C in enumerate(bl) if j != i) for i, B in enumerate(bl))
Ks = [[(5,)], [(3,), (2,)], [(3,), (3,)], [(4,), (2,)], [(2, 1), (2, 0)], [(2, 1), (1, 1)], [(2, 1), (1, 2)],
      [(2, 1, 0), (2, 0, 1)], [(2, 1), (2, 1)]]
allok = True
for K in Ks:
    P = FastPos(K); r = max(P.rank); a = sum(1 for k in P.rank if k == 1)
    A = auts_iso(P, P); simple = [len(e) == 1 for e in P.elems]
    from collections import defaultdict
    byLC = defaultdict(list)
    for i in range(P.n):
        if P.rank[i] >= 2: byLC[tuple(sorted(P.dn[i]))].append(i)
    twin = {}
    for v in byLC.values():
        if len(v) == 2: twin[v[0]] = v[1]; twin[v[1]] = v[0]
    nf = 0; nbad = 0; nfixed = 0
    for tp in partners(r, a):
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n: continue
        for f in auts_iso(P, Q):
            nf += 1
            if all(simple[i] == (len(Q.elems[f[i]]) == 1) for i in range(P.n)): continue
            badi = [i for i in range(P.n) if simple[i] != (len(Q.elems[f[i]]) == 1)]
            if not all(i in twin for i in badi): continue      # excluded by Theorem A (bad elements lie in twin pairs present in [0,K])
            nbad += 1
            if any(all(simple[i] == (len(Q.elems[f[b[i]]]) == 1) for i in range(P.n)) for b in A): nfixed += 1
    ok = nbad == nfixed; allok &= ok
    print(K, '|[0,K]| =', P.n, '|Aut| =', len(A), 'isos', nf, 'bad', nbad, 'fixed by Aut', nfixed, 'OK' if ok else 'FAIL')
print('all OK' if allok else 'SOME FAIL')
