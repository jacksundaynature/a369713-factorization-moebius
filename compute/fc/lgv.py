import itertools, sys
from middle import packs_mid
def S(q,r):
    # q,r sorted ascending tuples
    a=len(q)
    if q==r: return 1
    # r must be sort(q+e)
    from collections import Counter
    c=Counter(q); keys=sorted(c)
    for xs in itertools.product(*[range(c[p]+1) for p in keys]):
        if not any(xs): continue
        y=[]
        for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
        if tuple(sorted(y))==r:
            return 0 if packs_mid(tuple(sorted(q,reverse=True)),tuple(sorted(r,reverse=True))) else 1
    return 0
a=2; P=6
pairs=[]
confs=[tuple(sorted(t)) for t in itertools.product(range(P),repeat=a)]
confs=sorted(set(confs))
D=3
for c in range(0,4):
    # unknown s(d) for d in [-D..D]
    rng=list(range(-D,D+1))
    sols=0
    for vals in itertools.product([-1,0,1],repeat=len(rng)):
        s=dict(zip(rng,vals))
        def sv(d): return s.get(d,0)
        ok=True
        for q in confs:
            for r in confs:
                if any(abs((r[j]+c*j)-(q[i]+c*i))>D+3 for i in range(a) for j in range(a)) and False: pass
                det=sv(r[0]-q[0])*sv(r[1]+c-q[1]-c) - sv(r[1]+c-q[0])*sv(r[0]-q[1]-c)
                if det!=S(q,r): ok=False;break
            if not ok: break
        if ok: sols+=1; print("c",c,"s",s)
    print("c",c,"solutions",sols)
