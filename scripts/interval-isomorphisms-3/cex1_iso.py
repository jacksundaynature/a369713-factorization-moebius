import sys, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259')
from vposet import Poset, isomorphic, wl_hash
from lib import fast_with_order
from typeI import find_psi
t0 = time.time()
x = [(2,1,1,0,0,0), (2,0,0,1,0,0), (1,1,0,0,1,0), (1,0,0,0,1,1)]
y = [(1,2,1,0,0,0), (0,2,0,1,0,0), (1,1,0,0,1,0), (1,0,0,0,1,1)]
def vp(p):
    q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
P, Q = fast_with_order(x), fast_with_order(y)
print('sizes', P.n, Q.n)
print('isomorphic:', P.n == Q.n and isomorphic(vp(P), vp(Q)))
psi = find_psi(x, y, P, Q)
print('monomial-induced psi:', psi is not None)
if psi: print({k: v for k, v in psi.items() if k != v})
print('%.1fs' % (time.time() - t0))
