"""Conjecture C, the step at |B| = 6.  If V_B ~ [0,x] (x with >= 2 nonunit blocks), each singleton coatom
{q, B/q} goes to a coatom w with [0,w] ~ V(B/q).  Either w has >= 2 nonunit blocks (then shape(B/q) is in the
size-5 list {(4,1)} by base_small.txt) or w has one nonunit block ('case A': x = {D, B_j}, deg D = 2,
shape(B_j) = shape(B/q)), and case A happens for at most one coatom.  We list the shapes B of size 6 that survive,
and test every case-A candidate x exactly."""
import sys
from itertools import product
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259')
from vposet import Poset, isomorphic, partitions
from lib import FastPos
LIST5 = {(4, 1)}
def vp(x):
    p = FastPos(x); q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
def shape(v): return tuple(sorted((c for c in v if c), reverse=True))
for lam in partitions(6):
    d = len(lam)
    caseA = [q for q in range(d) if shape(tuple(e - (i == q) for i, e in enumerate(lam))) not in LIST5]
    if len(caseA) > 1:
        print(lam, 'excluded: colours needing case A =', len(caseA)); continue
    q = caseA[0]
    Bq = shape(tuple(e - (i == q) for i, e in enumerate(lam)))
    # case A: x = {D, B_j}, B_j of shape Bq on colours 0..len(Bq)-1, D of degree 2 on those colours + 2 fresh ones
    m = len(Bq) + 2
    Bj = tuple(Bq) + (0, 0)
    Ds = {D for D in product(range(3), repeat=m) if sum(D) == 2}
    VBP = vp([lam])
    res = []
    for D in sorted(Ds):
        P = vp([D, Bj])
        iso = P.n == VBP.n and isomorphic(P, VBP)
        res.append((D, P.n, iso))
    print(lam, 'case-A colour', q, 'B/q shape', Bq, '|V_B| =', VBP.n, ' candidates (D, size, iso):', res)
