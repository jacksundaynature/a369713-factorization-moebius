# factor-level classification: connected multi-block components and V_lambda (single block), mass<=MAXN
import sys, pickle, time
from vposet import *
from q23help import explain, shape, canon_blocks
from collections import defaultdict
MAXN=int(sys.argv[1]); t0=time.time()
reps=pickle.load(open(f'reps{MAXN}.pkl','rb'))
Vup={}
def lower_poset(blocks):
    d=len(blocks[0]); lam=[sum(b[i] for b in blocks) for i in range(d)]
    order=sorted([i for i in range(d) if lam[i]],key=lambda i:-lam[i])
    x=tuple(sorted(tuple(b[i] for i in order) for b in blocks)); lamt=tuple(lam[i] for i in order)
    if lamt not in Vup:
        up=build_up(bottom_of(lamt)); Vup[lamt]=(up,down_covers(up))
    up,dn=Vup[lamt]; D=lower_interval(x,dn)
    return Poset(list(D),{e:up[e] for e in D})
factors={}
for key in reps:
    for f in key:
        if f[0]=='C' and f not in factors: factors[f]=lower_poset([tuple(r) for r in f[1]])
for n in range(2,MAXN+1):
    for lam in partitions(n):
        factors[('V',lam)]=lower_poset([lam])
H=defaultdict(list)
for k,p in factors.items(): H[wl_hash(p)].append(k)
out=[]
for h,keys in H.items():
    classes=[]
    for k in keys:
        for c in classes:
            if isomorphic(factors[c[0]],factors[k]): c.append(k); break
        else: classes.append([k])
    for c in classes:
        if len(c)>1: out.append((factors[c[0]].n,c))
print('factors',len(factors))
for n,c in sorted(out): print(n,c)
pickle.dump({k:(p.n) for k,p in factors.items()},open('factors.pkl','wb'))
print(time.time()-t0)
