"""Checks using the independent multiset-packing implementation from REQ-378."""
import signal
from collections import Counter
from packing import Diagram, canon, content, covers, expand, isos, minus, overlap

signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
signal.alarm(58)

def describe(name, a):
    print(name, 'families', len(a.d), 'realizations', sorted(a.r), flush=True)

def verify_map(a, b, p):
    assert set(p) == a.d and set(p.values()) == b.d and len(p) == len(set(p.values()))
    for f in a.d:
        assert {p[h] for h in covers(f)} == set(covers(p[f]))
    fibmap = {}
    for fib in a.fib.values():
        imagekeys = {(content(p[f]), canon(sum(g) for g in p[f])) for f in fib}
        assert len(imagekeys) == 1
        key = next(iter(imagekeys))
        assert key not in fibmap
        fibmap[key] = fib
    assert len(fibmap) == len(b.fib)

a = Diagram([2,3,4,5]+[9]*3+[11,31], [7,38,38])
b = Diagram([2,3,4,5]+[9]*4+[11,31], [7,18,29,38])
g, m = (9,9,9,11), (3,4,31)
x = {(9,9,9), g}
describe('T6 A', a); describe('T6 B', b)
assert len(a.d) == len(b.d) == 112 and len(a.r) == len(b.r) == 2
assert all(g in r for r in a.r)
assert sum(m in r for r in a.r) == 1
assert all(c == m for r in a.r for c in r if minus(c,m) is not None)
p = {f: expand(f,x) for f in a.d}
verify_map(a,b,p)
assert a.m-x == b.m
assert {p[r] for r in a.r} == set(b.r)
for t in x:
    apex=Counter(t).most_common(1)[0][0]
    assert expand((t,),x) not in a.d
    for r in a.r:
        for c in r:
            if minus(c,t) is not None:
                assert c in x and (c==t or t==(9,9,9) and c==g)
        if t in r:
            assert all(c.count(apex)<=1 for c in r if c!=t)
print('T6 expansion: bijection, covers, equivalence in both directions verified', flush=True)

a = Diagram([7]*4+[10]*5+[23], [27,37,37])
b = Diagram([7]*5+[10]*5+[23], [14,27,30,37])
g=(7,7,23)
describe('T2 A',a); describe('T2 C1',b)
assert len(a.d)==84 and len(b.d)==117 and len(a.r)==1 and len(b.r)==2
assert all(not overlap(g,c) for r in a.r for c in r if c!=g)
f=canon([g,(10,10,10)])
h=canon([(7,10,10,10),(7,23)])
assert f in a.d and h in a.d and content(f)==content(h)
assert canon(map(sum,f)) == canon(map(sum,h)) == (30,37)
print('T2 U2 violation verified', f, h, flush=True)

# A concrete C=v^4 u example with u=3 and v=2.
a = Diagram([3]*4+[2]*5,[11,11])
b = Diagram([3]*5+[2]*5,[6,8,11])
g=(2,3,3,3)
describe('Claim2 v4u A',a); describe('Claim2 v4u rewritten B',b)
assert all(r.count(g)==1 and all(c.count(3)<=1 for c in r if c!=g) for r in a.r)
assert sum((2,2,2)) == sum((3,3))
print('Claim2 C=v4u C1 and proper collision verified', flush=True)
local=Diagram([2]*4+[3],[11])
normal=Diagram([2]*5+[3],[4,9])
lm=isos(local,normal)
assert len(lm)==1
assert lm[0][((2,2,2,2,3),)] == canon([(2,2),(2,2,2,3)])
assert lm[0][canon([(2,3),(2,2,2)])] == canon([(2,3),(2,2),(2,2)])
print('Claim2 v4u local R2 two-versus-three images verified; unique isomorphism',flush=True)

# Deliberately exercises Claim 1's exceptional P=ww normal-form gluing.
a = Diagram([3]*4+[5]*2,[8,14])
b = Diagram([2]*4+[7]*2,[9,13])
aa=isos(a,b)
print('Claim1 candidate',len(a.d),len(b.d),'diagram isomorphisms',len(aa),flush=True)
assert len(aa)==2
non_simple=0
for p in aa:
    verify_map(a,b,p)
    if len(p[((3,3,3,5),)])>1:
        non_simple+=1
        assert p[canon([(3,5),(3,3,5)])] == ((2,2,2,7),)
        assert p[canon([(3,5),(3,5)])] == ((2,2,2),)
        print('Claim1 nonsimple image',p[((3,3,3,5),)],'uu',p[((3,3),)],
              'uv',p[((3,5),)],'uuv',p[((3,3,5),)],flush=True)
assert non_simple==1

print('PASS examples',flush=True)
