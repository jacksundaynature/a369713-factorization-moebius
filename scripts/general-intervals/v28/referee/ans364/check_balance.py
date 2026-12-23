"""Independent finite certificate search for the wording of Consequence 1.2."""
from collections import Counter, defaultdict
from itertools import permutations, product
from functools import lru_cache
import random
import time
import sympy as sp

START = time.monotonic()
random.seed(364)

def canon(f):
    return tuple(sorted(tuple(sorted(g)) for g in f))

@lru_cache(None)
def partitions(w):
    if not w:
        return ((),)
    out = set()
    for f in partitions(w[1:]):
        out.add(canon(f + ((w[0],),)))
        for i, g in enumerate(f):
            out.add(canon(f[:i] + f[i+1:] + (g + (w[0],),)))
    return tuple(out)

def leq(a,b):
    return not (Counter(a)-Counter(b))

def overlap(a,b):
    return sum((Counter(a)&Counter(b)).values()) >= 2

def branch(f):
    out = {()}
    for g in f:
        sub = set()
        for part in partitions(g):
            sub.add(canon(h for h in part if len(h)>=2))
        out = {canon(a+b) for a in out for b in sub}
    return out

def content(f):
    return tuple(sorted(x for g in f for x in g))

def equivkey(f):
    return content(f), tuple(sorted(map(sum,f)))

def restriction(f,u):
    return canon(g for g in f if any(leq(g,h) for h in u))

def unit(u,realizations,D):
    for r in realizations:
        if leq(u,r):
            rest=list((Counter(r)-Counter(u)).elements())
            if any(overlap(g,h) for g in rest for h in u):
                return False
        elif any(overlap(g,h) for g in r for h in u):
            return False
    eq=defaultdict(list)
    for f in D-set(realizations):
        eq[equivkey(f)].append(restriction(f,u))
    return all(a==b or (a in ((),u) and b in ((),u))
               for v in eq.values() for a in v for b in v)

r1=((0,0,1),(2,2),(3,4),(5,6))
word=content(r1)
NV=7
symbolic=partitions(word)
tried=0
for r2 in symbolic:
    if len(r2)!=len(r1) or min(map(len,r2))<2 or r2==canon(r1):
        continue
    if any(overlap(g,h) for g in r1 for h in r2):
        continue
    for perm in permutations(r2):
        mat=sp.Matrix([[g.count(i)-h.count(i) for i in range(NV)]
                       for g,h in zip(r1,perm)])
        basis=mat.nullspace()
        for _ in range(30):
            if time.monotonic()-START>50:
                print('TIME LIMIT; candidates',tried)
                raise SystemExit
            v=sum((b*random.randint(-25,25) for b in basis),sp.zeros(NV,1))
            if any(x<=0 or x.q!=1 for x in v) or len(set(v))!=NV:
                continue
            vals=list(map(int,v))
            R1=canon(tuple(vals[i] for i in g) for g in r1)
            W=content(R1)
            y=tuple(sorted(map(sum,R1)))
            realizations=tuple(sorted(r for r in partitions(W)
                                      if tuple(sorted(map(sum,r)))==y))
            if len(realizations)!=2:
                continue
            M={h for r in realizations for f in branch(r) for h in f}
            if any(sum(g) in W for g in M):
                continue
            D=set().union(*(branch(r) for r in realizations))
            U=canon((tuple(vals[i] for i in r1[0]),))
            V=canon(tuple(vals[i] for i in g) for g in r1[1:3])
            tried+=1
            if not(unit(U,realizations,D) and unit(V,realizations,D)):
                continue
            atomsU=sorted(branch(U)-{(),U})
            atomsV=sorted(branch(V)-{(),V})
            fmap=dict(zip([(),U]+atomsU,[(),V]+atomsV))
            vmap={b:a for a,b in fmap.items()}
            def image(f):
                fu,fv=restriction(f,U),restriction(f,V)
                rest=tuple((Counter(f)-Counter(fu)-Counter(fv)).elements())
                return canon(rest+fmap[fu]+vmap[fv])
            if not all(image(f) in D for f in D):
                continue
            if not all((equivkey(f)==equivkey(g)) ==
                       (equivkey(image(f))==equivkey(image(g)))
                       for f in D for g in D):
                continue
            print('FOUND', {'values':vals,'W':W,'y':y,
                'realizations':realizations,'U':U,'V':V,
                'D_size':len(D),'M_size':len(M),'checked_equivalence_pairs':len(D)**2,
                'atom_map':list(zip(atomsU,atomsV))})
            raise SystemExit
print('NO EXAMPLE; candidates',tried)
