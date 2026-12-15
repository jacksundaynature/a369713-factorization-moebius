import json,glob,sys
from fractions import Fraction as F
from math import factorial
D={}
for f in ['data_Z.jsonl']+sorted(glob.glob('data_Z_sym*.jsonl')):
    for r in map(json.loads,open(f)): D[tuple(r['lam'])]=r['C']
M=lambda n: F(factorial(n)*factorial(n-1),2**(n-1))
def interp(pts):  # Lagrange -> coefficients low->high
    k=len(pts); coeffs=[F(0)]*k
    for i,(xi,yi) in enumerate(pts):
        basis=[F(1)]; den=F(1)
        for j,(xj,_) in enumerate(pts):
            if j==i: continue
            basis=[F(0)]+basis
            for t in range(len(basis)-1): basis[t]-=xj*basis[t+1]
            den*=(xi-xj)
        for t in range(k): coeffs[t]+=yi*basis[t]/den
    return coeffs
def ev(c,x): return sum(a*x**i for i,a in enumerate(c))
for base in [(2,),(3,),(4,),(5,),(6,),(2,2),(3,2),(4,2),(3,3),(2,2,2)]:
    s=sum(base); den=1
    for l in base: den*=factorial(l)
    pts=[]
    for j in range(0,12):
        lam=base+(1,)*j
        if lam in D and j>=1:
            n=s+j; pts.append((n, D[lam]/(M(n)/den)))
    found=None
    for dd in range(0,5):  # denominator prod_{k=1..dd}(n-k)
        Q=lambda n: eval('*'.join(['1']+[f'(n-{k})' for k in range(1,dd+1)]))
        P=[(n,y*Q(n)) for n,y in pts]
        if len(P)>=dd+2:
            c=interp(P[:dd+1])
            ok=all(ev(c,n)==y for n,y in P)
            if ok: found=(dd,[str(x) for x in c],len(P)-dd-1); break
    print(base,"points",len(pts),"fit(denominator deg, numerator coeffs, spare checks):",found)
