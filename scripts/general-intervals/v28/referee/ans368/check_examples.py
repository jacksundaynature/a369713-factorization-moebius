"""Independent full-family checks of closure locality and the reported obstruction."""
from check_core import *
import json

def admissible(p, x):
    assert x <= p.m
    for g in x:
        u = Counter(g).most_common(1)[0][0]
        assert eps(g) not in p.d
        for r in p.r:
            for c in r:
                if inside(g,c):
                    assert c in x and (c == g or len(g) == 3 and len(set(g)) == 1
                                       and len(c) == 4 and len(set(c)) == 2)
            if g in r:
                assert all(c.count(u) <= 1 and
                           (not (len(g) == 3 and len(set(g)) == 2) or not overlap(c,g))
                           for c in minus(r,(g,)))
        if len(g) == 4 and len(set(g)) == 2:
            assert (u,u,u) in x

def verify_map(p, q, alpha):
    assert set(alpha) == p.d and set(alpha.values()) == q.d
    assert len(set(alpha.values())) == len(alpha)
    assert {alpha[r] for r in p.r} == q.real
    for f in p.d:
        for h in p.d:
            assert (f in down(h)) == (alpha[f] in down(alpha[h]))
            assert (p.value(f) == p.value(h)) == (q.value(alpha[f]) == q.value(alpha[h]))
    return len(p.d)**2

def rewritten_unit(p, x, u):
    rr = tuple(expand(r, x) for r in p.r)
    assert any(inside(u, r) for r in rr)
    for r in rr:
        if inside(u, r):
            assert not any(overlap(c, e) for c in minus(r, u) for e in u)
        else:
            assert not any(overlap(c, e) for c in r for e in u)
    for fs in p.fibers:
        rs = {restrict(expand(f, x), u) for f in fs}
        assert len(rs) == 1 or rs <= {(), u}

out = {}
# Two expanded sources connected through one unit; the closure is proper.
g1, g2 = (10,10,13), (100,100,103)
c, d = (1000,10000), (20000,100000)
p = Pair(content((g1,g2,c,d)), [33,303,11000,120000])
x = {g1,g2}
admissible(p,x)
q = Pair(tuple(sorted(p.w + (10,100))), [20,23,200,203,11000,120000])
u = fam(((10,10),(100,100),c))
rewritten_unit(p, x, u)
assert q.unit(u)
swap = {(10,10):c, c:(10,10)}
local = lambda f: fam(swap.get(g,g) for g in f)
assert {local(f) for f in down(u)} == set(down(u))
assert all((f in down(h)) == (local(f) in down(local(h))) for f in down(u) for h in down(u))
alpha = {f: local(expand(f,x)) for f in p.d}
comparisons = verify_map(p,q,alpha)
uc = fam((g1,g2,c)); vc = alpha[uc]
assert p.unit(uc) and q.unit(vc)
for f in p.d:
    assert restrict(alpha[f],vc) == alpha[restrict(f,uc)]
    rest = fam(g for g in f if g not in restrict(f,uc))
    assert alpha[f] == fam(alpha[restrict(f,uc)] + tuple(swap.get(g,g) for g in rest))
out['two_sources_one_unit'] = {'source_realizations':len(p.r), 'families':len(p.d),
    'ordered_comparisons':comparisons,'source_closure':uc,'target_closure':vc,
    'locality_checks':len(p.d), 'formula_checks':len(p.d)}

# A T3a kernel expansion contributes two copies of the same target pair.
g, c, d = (10,10,10), (100,1000), (2000,10000)
p = Pair(content((g,c,d)), [30,1100,12000])
q = Pair(tuple(sorted(p.w + (10,))), [20,20,1100,12000])
alpha = {f:expand(f,{g}) for f in p.d}
admissible(p,{g})
comparisons = verify_map(p,q,alpha)
uc, vc = (g,), alpha[(g,)]
assert p.unit(uc) and q.unit(vc)
for f in p.d:
    assert restrict(alpha[f],vc) == alpha[restrict(f,uc)]
out['T3a_double_pair_kernel'] = {'families':len(p.d),'ordered_comparisons':comparisons,
    'source_closure':uc,'target_closure':vc,'locality_checks':len(p.d)}

# A non-common union, independent of the census and its implementations.
p = Pair(range(101,107), [205,207,209])
tests = 0
for v in p.candidates():
    if p.u1(v) and not all(inside(v,r) for r in p.r):
        assert p.u2(v)
        tests += 1
out['non_common_pair_unions'] = {'realizations':p.r,'families':len(p.d),'U1_non_common_unions':tests}

# Recheck the actual-class T3b counterexample from ANS-367.
p = Pair([1,1,1,1,4,4], [5,7])
q = Pair([1,1,1,1,1,4,4], [2,5,6])
x = {(1,1,1),(1,1,1,4)}
admissible(p,x)
alpha = {f:expand(f,x) for f in p.d}
comparisons = verify_map(p,q,alpha)
assert (1,1,1,4) in p.r[0] and (1,4) in p.r[0]
assert overlap((1,1,1,4),(1,4))
out['T3b_actual_class_counterexample'] = {'source_realizations':p.r,'target_realizations':q.r,
    'families':len(p.d),'ordered_comparisons':comparisons}

# A singleton T2 class with (U1), for which (U2) really fails.
p = Pair([4,7,7,10,10,24,24,27], [14,44,55])
v = ((10,10,24),)
assert p.u1(v) and not p.u2(v)
witness = next((f,h) for fs in p.fibers for f in fs for h in fs
               if restrict(f,v) != restrict(h,v) and not {restrict(f,v),restrict(h,v)} <= {(),v})
out['U1_does_not_imply_U2_for_T2'] = {'realizations':p.r,'families':len(p.d),'witness':witness,
    'restrictions':[restrict(f,v) for f in witness], 'represented':p.value(witness[0])}

with open('check_examples_results.json','w') as f:
    json.dump(out,f,indent=2)
print(json.dumps(out,indent=2))
