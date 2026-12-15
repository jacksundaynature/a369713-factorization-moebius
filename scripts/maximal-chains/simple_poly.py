"""P_{lam'}(j) = C(lam',1^j)/M_j, M_j=j!(j-1)!/2^(j-1); proven polynomial of degree <= 2k (k=|lam'|).
Interpolate from 2k+1 values, verify on 6 more, cross-check with data files."""
import json, glob, sys
from fractions import Fraction as F
from math import factorial, comb
from simple_dp import make
from fit import interp, ev
from core import partitions
M=lambda j: F(factorial(j)*factorial(j-1),2**(j-1))
D={}
for f in ['data_Z.jsonl']+sorted(glob.glob('data_Z_sym*.jsonl')):
    for r in map(json.loads,open(f)): D[tuple(r['lam'])]=r['C']
out={}
ncheck=0; bad=0
for k in range(1,int(sys.argv[1])+1):
    for lamp in partitions(k):
        if 1 in lamp: continue   # lam' without simple colours (they are absorbed into 1^j)
        bottom,H=make(lamp)
        vals=[(j, H(bottom,j)/M(j)) for j in range(1,2*k+8)]
        c=interp(vals[:2*k+1])
        ok=all(ev(c,j)==v for j,v in vals)
        assert ok and len(c)==2*k+1
        for j in range(1,40):
            lam=tuple(sorted(lamp+(1,)*j,reverse=True))
            if lam in D:
                ncheck+=1
                if D[lam]!=ev(c,j)*M(j): bad+=1; print("BAD",lam)
        # convert to rational function of n: C/(M_n/prod lam'!)
        den=1
        for l in lamp: den*=factorial(l)
        out[lamp]=[str(x) for x in c]
        print(lamp,"P(j) coeffs low->high:",[str(x) for x in c])
print("cross-checked against brute/core data:",ncheck,"bad",bad)
json.dump({','.join(map(str,k)):v for k,v in out.items()},open('simple_polys.json','w'),indent=0)
