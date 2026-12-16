# cross-check of local_31 results with the atom-organised partner generator
import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from local_31 import auts_iso
from partners import partners
for t, Ds in [([(3, 1), (2, 0)], [(3, 1), (2, 1), (3, 0)]), ([(4, 1), (2, 0)], [(4, 1), (2, 1), (3, 0), (4, 0), (3, 1)])]:
    P = FastPos(t); r = max(P.rank); a = sum(1 for k in P.rank if k == 1)
    res = {D: [] for D in Ds}; npart = 0
    for tp in partners(r, a):
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n: continue
        F = auts_iso(P, Q)
        if F: npart += 1
        for D in Ds:
            i = P.elems.index((D,))
            if any(len(Q.elems[f[i]]) != 1 for f in F): res[D].append(tp)
    print(t, 'partners', npart, res)
