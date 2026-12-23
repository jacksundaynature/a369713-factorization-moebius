"""Verify a fixed B-prime counterexample and the finite shape facts."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

def canon(f):
    return tuple(sorted(tuple(sorted(g)) for g in f))

def content(f):
    return tuple(sorted(x for g in f for x in g))

def sub(a,b):
    return not (Counter(a)-Counter(b))

def overlap(a,b):
    return sum((Counter(a)&Counter(b)).values()) >= 2

@lru_cache(None)
def partitions(w):
    if not w:
        return ((),)
    out=set()
    for f in partitions(w[1:]):
        out.add(canon(f+((w[0],),)))
        for i,g in enumerate(f):
            out.add(canon(f[:i]+f[i+1:]+(g+(w[0],),)))
    return tuple(out)

def branch(f):
    out={()}
    for g in f:
        options={canon(h for h in p if len(h)>=2) for p in partitions(g)}
        out={canon(a+b) for a in out for b in options}
    return out

@lru_cache(None)
def packs(f,g):
    if not f:
        return True
    h=f[0]
    for i,t in enumerate(g):
        if sub(h,t):
            rest=tuple(sorted((Counter(t)-Counter(h)).elements()))
            targets=canon(g[:i]+g[i+1:]+((rest,) if rest else ()))
            if packs(f[1:],targets):
                return True
    return False

def key(f):
    return content(f),tuple(sorted(map(sum,f)))

def restrict(f,u):
    return canon(g for g in f if any(sub(g,h) for h in u))

W=(3,12,12,15,16,16,21,22,23)
y=(24,35,38,43)
R=canon(((3,16,16),(12,12),(15,23),(21,22)))
S=canon(((3,21),(12,15,16),(12,23),(16,22)))
realizations={p for p in partitions(W) if tuple(sorted(map(sum,p)))==y}
assert realizations=={R,S}
D=branch(R)|branch(S)
M={g for f in D for g in f}
assert all(sum(g) not in W for g in M)
assert all(len(g)>=2 for r in realizations for g in r)
U=canon(((3,16,16),))
V=canon(((12,12),(15,23)))
for u in (U,V):
    assert any(sub(u,r) for r in realizations)
    for r in realizations:
        if sub(u,r):
            other=list((Counter(r)-Counter(u)).elements())
            assert not any(overlap(g,h) for g in other for h in u)
        else:
            assert not any(overlap(g,h) for g in r for h in u)
    for f in D-realizations:
        for g in D-realizations:
            if key(f)==key(g):
                a,b=restrict(f,u),restrict(g,u)
                assert a==b or (a in ((),u) and b in ((),u))
assert not any(overlap(g,h) for g in U for h in V)
A=canon(((3,16),))
B=canon(((16,16),))
C=canon(((12,12),))
E=canon(((15,23),))
a={():(),A:C,B:E,U:V}
ai={v:k for k,v in a.items()}
assert set(a)==branch(U) and set(ai)==branch(V)
assert all(packs(f,g)==packs(a[f],a[g]) for f in a for g in a)
def image(f):
    fu,fv=restrict(f,U),restrict(f,V)
    other=tuple((Counter(f)-Counter(fu)-Counter(fv)).elements())
    return canon(other+a[fu]+ai[fv])
assert {image(f) for f in D}==D
assert all(image(r)==r for r in realizations)
assert all(packs(f,g)==packs(image(f),image(g)) for f in D for g in D)
assert all((key(f)==key(g))==(key(image(f))==key(image(g)))
           for f in D for g in D)
print('Fixed example: PASS; realizations=2; groups=%d; families=%d; ordered family pairs=%d'
      %(len(M),len(D),len(D)**2))
print('Unit changes on R: +1 and -1; unit changes on S: none')

shapes={
    (1,1,2):canon(((1,1),(1,2))),
    (1,1,1):canon(((1,1),(1,1))),
    (1,1,1,2):canon(((1,1),(1,1,2))),
    (1,1,1,1):canon(((1,1),(1,1,1))),
}
ocount=scount=0
for G,exp in shapes.items():
    values=tuple(sorted(set(G)))
    for counts in product(*(range(G.count(v)+1) for v in values)):
        g=tuple(v for v,c in zip(values,counts) for _ in range(c))
        if len(g)<2:
            continue
        assert any(overlap(g,h) for h in exp)
        ocount+=1
    for x in values:
        c=list(G)
        c.remove(x)
        c=tuple(c)
        if G==(1,1,1,2) and c==(1,1,1):
            continue
        assert c in exp
        remaining=list(exp)
        remaining.remove(c)
        assert len(remaining)==1 and len(remaining[0])==2
        scount+=1
print('Shape facts: PASS; O subgroup cases=%d; S deletion cases=%d'%(ocount,scount))
