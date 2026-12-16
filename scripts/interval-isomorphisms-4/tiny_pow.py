"""Tiny single-colour components {u^5}, {u^3,u^2}, {u^3,u^3}, {u^4,u^2}: crossing patterns of all isomorphisms
[0,K] -> [0,K'] (any K', partners.py) versus those of Aut[0,K]."""
import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from local_31 import auts_iso
from partners import partners
from collections import defaultdict
for K in [[(5,)], [(3,), (2,)], [(3,), (3,)], [(4,), (2,)]]:
    P = FastPos(K); r = max(P.rank); a = sum(1 for k in P.rank if k == 1)
    LC = defaultdict(list)
    for i in range(P.n):
        if P.rank[i] >= 2: LC[tuple(sorted(P.dn[i]))].append(i)
    pairs = [v for v in LC.values() if len(v) == 2]
    pat_all = set(); npart = 0
    for tp in partners(r, a):
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n: continue
        F = auts_iso(P, Q); npart += bool(F)
        pat_all |= {tuple(len(P.elems[pr[0]]) != len(Q.elems[f[pr[0]]]) for pr in pairs) for f in F}
    pat_aut = {tuple(len(P.elems[pr[0]]) != len(P.elems[f[pr[0]]]) for pr in pairs) for f in auts_iso(P, P)}
    print(K, 'partners', npart, 'pairs', [[P.elems[i] for i in pr] for pr in pairs], 'all', sorted(pat_all), 'Aut', sorted(pat_aut),
          'OK' if pat_all <= pat_aut else 'NOT COVERED')
