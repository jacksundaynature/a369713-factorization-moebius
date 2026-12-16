# explanation-level iso classes vs factor-level classes: are all interval isos explained by factor isos?
import sys, pickle
from vposet import *
from rule import lower_poset
from collections import defaultdict
from math import prod
MAXN=int(sys.argv[1])
reps=pickle.load(open(f'reps{MAXN}.pkl','rb'))
fac={}
for key in reps:
    for f in key:
        if f not in fac: fac[f]=lower_poset([tuple(r) for r in f[1]] if f[0]=='C' else [f[1]])
# factor classes
H=defaultdict(list); fid={}
for k,p in fac.items():
    h=wl_hash(p)
    for (rep,i) in H[h]:
        if isomorphic(fac[rep],p): fid[k]=i; break
    else:
        i=len(fid and set(fid.values()) or [])+0
        i=k; H[h].append((k,k)); fid[k]=k
P={k:lower_poset(list(reps[k][1])) for k in reps}
EH=defaultdict(list)
for k,p in P.items(): EH[wl_hash(p)].append(k)
unexpl=[]; ncls=0
for h,keys in EH.items():
    classes=[]
    for k in keys:
        for c in classes:
            if isomorphic(P[c[0]],P[k]): c.append(k); break
        else: classes.append([k])
    ncls+=len(classes)
    for c in classes:
        sigs={tuple(sorted(fid[f] for f in k)) for k in c}
        if len(sigs)>1: unexpl.append(c)
# also: different factor signatures in different classes?  (would contradict unique factorisation only if equal sig -> different class)
sig2cls=defaultdict(set)
for h,keys in EH.items():
    pass
print('explanations',len(reps),'interval iso classes',ncls,'classes not explained by factor isos:',len(unexpl))
for c in unexpl[:10]: print(c)
