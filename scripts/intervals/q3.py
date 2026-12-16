import sys, time, pickle
from vposet import *
from collections import defaultdict, Counter
from math import prod
MAXN=int(sys.argv[1]); t0=time.time()
reps=pickle.load(open(f'reps{MAXN}.pkl','rb'))
from q23help import explain, vsize, shape
Vup={}
def getV(lam):
    if lam not in Vup:
        up=build_up(bottom_of(lam)); Vup[lam]=(up,down_covers(up))
    return Vup[lam]
def lower_poset(blocks):
    """[0,x] for x given as list of vectors (any number of colors)"""
    d=len(blocks[0]); lam=[sum(b[i] for b in blocks) for i in range(d)]
    cols=[i for i in range(d) if lam[i]]
    order=sorted(cols,key=lambda i:-lam[i])
    x=tuple(sorted(tuple(b[i] for i in order) for b in blocks))
    lamt=tuple(lam[i] for i in order)
    up,dn=getV(lamt)
    D=lower_interval(x,dn)
    return Poset(list(D),{e:up[e] for e in D})
hashes=defaultdict(list); P={}
compcheck=Counter()
for key,(lam,x,sz) in reps.items():
    p=lower_poset(list(x)); P[key]=p
    ok,k2,comps=explain(x)
    csz=prod(lower_poset(c).n if len(c)>1 else vsize(shape(c[0])) for c in comps)
    compcheck[csz==p.n]+=1
    hashes[wl_hash(p)].append(key)
print('component product size check',compcheck)
nontriv=[]
for h,keys in hashes.items():
    if len(keys)<2: continue
    # exact classes
    classes=[]
    for k in keys:
        for c in classes:
            if isomorphic(P[c[0]],P[k]): c.append(k); break
        else: classes.append([k])
    for c in classes:
        if len(c)>1: nontriv.append((P[c[0]].n,c,[reps[k][:2] for k in c]))
print('WL collisions groups',sum(1 for k in hashes.values() if len(k)>1))
for t in sorted(nontriv): print(t)
print('time',time.time()-t0)
