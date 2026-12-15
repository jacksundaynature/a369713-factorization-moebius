import json, glob
from fractions import Fraction
from core import zeta_poly
D={}
for f in ['data_Z.jsonl']+sorted(glob.glob('data_Z_sym*.jsonl')):
    for r in map(json.loads,open(f)): D[tuple(r['lam'])]=r
def pdiv_rem(a,b):  # coeff lists low->high
    a=a[:]
    while len(a)>=len(b) and any(a):
        c=a[-1]/b[-1]; s=len(a)-len(b)
        for i,v in enumerate(b): a[s+i]-=c*v
        a.pop()
    while a and a[-1]==0: a.pop()
    return a
def deriv(p): return [i*p[i] for i in range(1,len(p))]
def sturm_count(p):  # number of distinct real roots
    seq=[p,deriv(p)]
    while len(seq[-1])>1 or (len(seq[-1])==1 and False):
        r=pdiv_rem(seq[-2],seq[-1])
        if not r: break
        seq.append([-c for c in r])
    def V(sgnfun):
        s=[sgnfun(q) for q in seq]; s=[x for x in s if x!=0]
        return sum(1 for i in range(len(s)-1) if s[i]!=s[i+1])
    lead=lambda q: (1 if q[-1]>0 else -1) if q else 0
    neg=lambda q: ((1 if q[-1]>0 else -1)*(-1)**(len(q)-1)) if q else 0
    return V(neg)-V(lead)
def evalp(p,x): return sum(c*x**i for i,c in enumerate(p))
out=open('zeta_table.txt','w')
for lam,r in sorted(D.items(), key=lambda t:(sum(t[0]),t[0])):
    b=r['b']; R=sum(lam)-1
    if R<1: continue
    p=zeta_poly(b)
    # remove known roots m=0 (Z(0)=0 for R>=1) 
    nreal=sturm_count(p)
    signs=''.join('+' if c>0 else ('-' if c<0 else '0') for c in p)
    # roots in (-1,0)? count sign changes on grid
    tot=sum(b)
    line=f"{lam} R={R} N={r.get('N')} C={r['C']} chains_total={tot} real_roots={nreal}/{R} coeff_signs(low->high)={signs} Z(-1)={evalp(p,-1)}"
    out.write(line+'\n')
    if nreal<R: print(line)
print("done")
