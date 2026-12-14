from audit195 import *
import random
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

rng=random.Random(195)
for case in range(400):
    a=rng.randrange(1,18); b=rng.randrange(1,18)
    mat=[[rng.randrange(-4,5) if rng.random()<0.4 else 0 for _ in range(b)] for _ in range(a)]
    r,t=smith_stream([{i:mat[i][j] for i in range(a) if mat[i][j]} for j in range(b)])
    D=smith_normal_form(Matrix(mat),domain=ZZ)
    inv=[abs(int(D[i,i])) for i in range(min(a,b)) if D[i,i]]
    assert r==len(inv) and t==[v for v in inv if v>1],(case,r,t,inv)

def packing(p,q):
    @functools.lru_cache(None)
    def go(i,bins):
        if i==len(p): return not any(any(b) for b in bins)
        w=p[i]
        for b in set(bins):
            if all(x<=y for x,y in zip(w,b)):
                z=list(bins);z.remove(b); z.append(tuple(y-x for x,y in zip(w,b)))
                if go(i+1,tuple(sorted(z))):return True
        return False
    return go(0,q)

counts=0;raw=0
for shape in [(2,2),(2,2,1),(2,2,2),(4,),(3,2)]:
    P=Poset(shape)
    for i,p in enumerate(P.p):
        for j,q in enumerate(P.p):
            assert packing(p,q)==(i==j or bool((P.up[i]>>j)&1))
            counts+=1
    for i in range(P.n):
        for j in bits(P.up[i]):
            h=homology(P,P.up[i]&P.down[j]); hr=homology(P,P.up[i]&P.down[j],raw=True,clearing=False)
            assert h['groups']==hr['groups'] and h['euler']==hr['euler']
            raw+=1
out={'random_integer_matrices':400,'packing_order_pairs':counts,'raw_vs_reduced_intervals':raw,'status':'PASS'}
(ROOT/'validation.json').write_text(json.dumps(out,indent=2));print(out)
