"""Compare the formula in rankvec.py with a direct generation of all partitions (all types of mass <= 8)."""
from rankvec import parts,table
from fractions import Fraction
from itertools import product
def brute(lam):
    d=len(lam); s=tuple(sorted(tuple(int(i==j) for j in range(d)) for i in range(d) for _ in range(lam[i])))
    lev={s}; out=[]
    while lev:
        out.append(len(lev)); nx=set()
        for P in lev:
            for i in range(len(P)):
                for j in range(i):
                    nx.add(tuple(sorted([P[k] for k in range(len(P)) if k!=i and k!=j]+[tuple(a+b for a,b in zip(P[i],P[j]))])))
        lev=nx
    return out[::-1]
def form(lam):
    n=sum(lam); A=[0]
    for k in range(1,n+1):
        rows,z=table(k,n); t=Fraction(0)
        for r,w in zip(rows,z):
            p=1
            for e in lam: p*=r[e]
            t+=Fraction(p,w)
        assert t.denominator==1; A.append(int(t))
    return [A[k]-A[k-1] for k in range(1,n+1)]
c=0
for n in range(1,9):
    for l in parts(n):
        assert brute(l)==form(l),l; c+=1
print('brute = formula for',c,'types, n<=8')
