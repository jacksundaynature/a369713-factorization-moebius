import json
from fractions import Fraction
import core2
N=13
M={}
for a in range(N+1):
    for b in range(N+1-a):
        if a+b==0: continue
        M[(a,b)]=core2.total_mu((a,b))
def mul(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            c=(a[0]+b[0],a[1]+b[1])
            if sum(c)<=N: C[c]=C.get(c,0)+x*y
    return C
def pexp(F):
    s={(0,0):Fraction(1)}
    for v,e in F.items():
        fac={(0,0):Fraction(1)}; coef=Fraction(1); k=0
        while (k+1)*sum(v)<=N:
            k+=1; coef=coef*(e+k-1)/k; fac[(k*v[0],k*v[1])]=coef
        s=mul(s,fac)
    return s
G=pexp(M)
print({k:int(v) for k,v in sorted(G.items(),key=lambda t:(sum(t[0]),t[0])) if v!=0})
