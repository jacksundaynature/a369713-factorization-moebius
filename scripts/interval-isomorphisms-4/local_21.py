"""(2,1)-crossing, case (ii): finite local checks.  For t = {u^2 v, T} with T a monomial of degree 2..4 that is
divisible by u^2 or by uv (T up to renaming the colours other than u, v), decide whether some isomorphism
[0,t] -> [0,t'] (t' anywhere in the nonunit model) sends {u^2 v} to a non-simple element.
Partner completeness: partners.py (all elements with the same rank and number of atoms, up to colours)."""
import sys, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from itertools import product
from lib import FastPos
from local_31 import auts_iso
from partners import partners
MAXDEG = int(sys.argv[1])
cache = {}
def cands(r, a):
    if (r, a) not in cache: cache[(r, a)] = partners(r, a)
    return cache[(r, a)]
def test(T):
    d = len(T); t = [(2, 1) + (0,) * (d - 2), tuple(T)]
    P = FastPos(t); r = max(P.rank); a = sum(1 for k in P.rank if k == 1)
    ip = P.elems.index(((2, 1) + (0,) * (d - 2),))
    bad = []
    for tp in cands(r, a):
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n or sum(1 for k in Q.rank if k == 1) != a: continue
        F = auts_iso(P, Q)
        nb = sum(1 for f in F if len(Q.elems[f[ip]]) != 1)
        if nb: bad.append(tp)
    return P.n, r, a, bad
seen = set(); t0 = time.time()
for deg in range(2, MAXDEG + 1):
    for T in product(range(deg + 1), repeat=4):
        if sum(T) != deg: continue
        if not (T[0] >= 2 or (T[0] >= 1 and T[1] >= 1)): continue
        if T[3] > T[2]: continue                       # fresh colours c, d up to swap
        if T[2] == 0 and T[3] > 0: continue
        Tt = T if T[2] or T[3] else T[:2] + (0,) * 2
        if Tt in seen: continue
        seen.add(Tt)
        dims = 2 + (T[2] > 0) + (T[3] > 0)
        n, r, a, bad = test(T[:dims] if dims > 2 else T[:2])
        print('T =', T[:dims], '|[0,t]| =', n, 'rank', r, 'atoms', a, ' crossing possible' if bad else ' no crossing', bad[:3], '%.0fs' % (time.time() - t0))
        sys.stdout.flush()
