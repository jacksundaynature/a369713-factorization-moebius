import json, glob, re
from math import comb, factorial
from fractions import Fraction
from core import zeta_poly
D={}
for f in ['data_Z.jsonl']+sorted(glob.glob('data_Z_sym*.jsonl')):
    for r in map(json.loads,open(f)): D[tuple(r['lam'])]=r
# mu table
T={}
for line in open('../../scripts/total-moebius/table.md'):
    m=re.match(r'\|\s*(\d+)\s*\|\s*([\d,]+)\s*\|\s*(-?\d+)',line)
    if m: T[tuple(map(int,m.group(2).split(',')))]=int(m.group(3))
nmu=nN=nsimple=0; bad=[]
for lam,r in sorted(D.items(), key=lambda t:(sum(t[0]),t[0])):
    b=r['b']; n=sum(lam)
    mu=sum(v*(-1)**i for i,v in enumerate(b))
    if lam in T:
        nmu+=1
        if T[lam]!=mu: bad.append(('mu',lam))
    if 1 in lam:
        den=1
        for l in lam: den*=factorial(l)
        exp=(-1)**(n-1)*factorial(n-1)//den
        nsimple+=1
        if mu!=exp: bad.append(('simple',lam,mu,exp))
    if len(lam)==1 and n>=3 and mu!=0: bad.append(('onecol',lam))
    if 'N' in r:
        nN+=1
        # Z(2)=b0+2b1+b2 = #elements (n>=2)
        if n>=2 and b[0]+2*b[1]+(b[2] if len(b)>2 else 0)!=r['N']: bad.append(('N',lam))
    if b[-1]!=r['C']: bad.append(('C',lam))
print("mu checked vs table:",nmu,"simple-colour formula:",nsimple,"Z(2)=N:",nN,"bad:",bad)
