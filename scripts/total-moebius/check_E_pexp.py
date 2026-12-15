# verify prod_{lam} (1-x^lam)^{-E(lam)} = 1 + x1+...+xd  (d=3, total degree <= 9)
import itertools
from fractions import Fraction
from analyze import E
d=3; N=9
def key_ok(v): return sum(v)<=N
series={tuple([0]*d):Fraction(1)}
def mul(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            c=tuple(i+j for i,j in zip(a,b))
            if sum(c)<=N: C[c]=C.get(c,0)+x*y
    return C
for v in itertools.product(range(N+1),repeat=d):
    if sum(v)==0 or sum(v)>N: continue
    lam=tuple(sorted([x for x in v if x],reverse=True))
    e=E(lam)
    # (1-t)^{-e} = sum_k binom(e+k-1,k) t^k  (generalised binomial)
    fac={tuple([0]*d):Fraction(1)}; coef=Fraction(1); k=0
    while True:
        k+=1
        if k*sum(v)>N: break
        coef=coef*(e+k-1)/k
        fac[tuple(k*x for x in v)]=coef
    series=mul(series,fac)
nz={k:v for k,v in series.items() if v!=0}
print(nz)
