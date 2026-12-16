import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259')
from vposet import Poset, isomorphic
from lib import fast_with_order
from typeI import find_psi
from rules import closure, canon
def vp(p):
    q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
x = [(0,0,0,2),(0,0,1,1),(0,1,1,1),(1,1,0,2)]   # d2, cd, bcd, abd2
y = [(0,0,0,2),(0,1,1,0),(0,1,1,1),(1,0,1,2)]   # d2, bc, bcd, acd2
P, Q = fast_with_order(x), fast_with_order(y)
print('sizes', P.n, Q.n, 'isomorphic', isomorphic(vp(P), vp(Q)))
psi = find_psi(x, y, P, Q); print('monomial-induced', psi is not None)
print({k: v for k, v in psi.items() if k != v})
cx = closure(x); print('R2/R3 closure of x:', cx, ' y in it:', canon(y) in cx)
