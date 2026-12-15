import json, glob
from math import factorial, comb
from fractions import Fraction as F
from simple_dp import make
from core import partitions
D={}
for f in ['data_C12_pure.jsonl','data_Z.jsonl']+sorted(glob.glob('data_Z_sym*.jsonl')):
    for r in map(json.loads,open(f)): D[tuple(r['lam'])]=r
O={}
for f in ['orbits_le8.txt','orbits_9.txt']:
    for line in open(f):
        if 'orbits=' in line:
            lam=tuple(int(x) for x in line.split('(')[1].split(')')[0].split(',') if x.strip())
            O[lam]=int(line.split('orbits=')[1].split()[0])
cache={}
def Csimple(lam):
    lp=tuple(x for x in lam if x>1); j=lam.count(1)
    if j==0: return None
    if lp not in cache: cache[lp]=make(lp)
    b,H=cache[lp]; return H(b,j)
out=open('C_table.md','w')
out.write("| n | λ | C(λ) | 由来 | 元の数 | 鎖の総数 Σb_i | μ=Z(−1) | 軌道数 O | O−C | C/(M_n/∏λ_i!) |\n|---:|---|---:|---|---:|---:|---:|---:|---:|---:|\n")
for n in range(1,13):
    Mn=F(factorial(n)*factorial(n-1),2**(n-1))
    for lam in partitions(n):
        r=D.get(lam); cs=Csimple(lam)
        if r: C=r['C']; src='A' + ('+C' if cs is not None else '')
        elif cs is not None: C=cs; src='C のみ'
        else: continue
        if r and cs is not None: assert cs==C,(lam,cs,C)
        den=1
        for l in lam: den*=factorial(l)
        b=r.get('b') if r else None
        N=r.get('N','') if r else ''
        if b and not N and n>=2: N=b[0]+2*b[1]+(b[2] if len(b)>2 else 0)
        tot=sum(b) if b else ''
        mu=sum(v*(-1)**i for i,v in enumerate(b)) if b else ''
        o=O.get(lam,''); d=(o-C) if o!='' else ''
        out.write(f"| {n} | {','.join(map(str,lam))} | {C} | {src} | {N} | {tot} | {mu} | {o} | {d} | {float(C/(Mn/den)):.4f} |\n")
print("ok")
