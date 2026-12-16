# family 1: [0,{a^2,B}] vs V(B+a), exact isomorphism test (FastPos + REQ-257 isomorphic), B with |B|<=7
import sys
sys.path.insert(0, '../REQ-257')
from vposet import Poset, isomorphic, partitions
from lib import FastPos
def vp(x):
    p = FastPos(x); q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
ok = []; eqcount = []
for n in range(2, 8):
    for lam in partitions(n):
        # B has shape lam on colours 1..len(lam); colour 0 is 'a' with exponent t in {0} or one of lam's parts
        choices = {(0, lam)} | {(lam[i], lam[:i] + lam[i + 1:]) for i in range(len(lam))}
        for t, rest in choices:
            d = 1 + len(rest)
            B = (t,) + rest; A2 = (2,) + (0,) * len(rest); Ba = (t + 1,) + rest
            P, Q = vp([A2, B]), vp([Ba])
            iso = P.n == Q.n and isomorphic(P, Q)
            if iso: ok.append((t, rest))
            elif P.n == Q.n: eqcount.append((t, rest, P.n))
print('isomorphic (t=a-exponent of B, other exponents):', ok)
print('equal size but not isomorphic:', eqcount)
