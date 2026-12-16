"""Degree-4 neighbour tests needed for case (ii): t = {u^2 v, T}, T in {u^2 c^2, u^2 c d, u v^3}
(every other degree-4 T divisible by u^2 or uv contains u^3, uvc or a proper multiple of u^2 v, already excluded)."""
import sys, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from local_31 import auts_iso
from partners import partners
t0 = time.time()
for T in [(2, 0, 2), (1, 3), (2, 0, 1, 1)]:
    t = [(2, 1) + (0,) * (len(T) - 2), T]
    P = FastPos(t); r = max(P.rank); a = sum(1 for k in P.rank if k == 1); ip = P.elems.index((t[0],))
    bad = []; npart = 0
    for tp in partners(r, a):
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n: continue
        F = auts_iso(P, Q); npart += bool(F)
        if any(len(Q.elems[f[ip]]) != 1 for f in F): bad.append(tp)
    print('T =', T, '|[0,t]| =', P.n, 'rank', r, 'atoms', a, 'partners', npart, 'crossing possible' if bad else 'no crossing', bad, '%.0fs' % (time.time() - t0))
    sys.stdout.flush()
