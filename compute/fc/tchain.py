import sys, functools, collections, math
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
F,mu=moebius([K])
P=[tuple(sorted([v[0] for v in f],reverse=True)) for f in F]
MU={p:m for p,m in zip(P,mu)}
idx={p:i for i,p in enumerate(P)}
# up-sets
covers={}
for p in P:
    s=set(); l=list(p)
    for a in range(len(l)):
        for b in range(a+1,len(l)):
            s.add(tuple(sorted(l[:a]+l[a+1:b]+l[b+1:]+[l[a]+l[b]],reverse=True)))
    covers[p]=s
up={}
for p in sorted(P,key=len):
    u={p}
    for c in covers[p]: u|=up[c]
    up[p]=u
top=(K,)
def A_of(x):
    l=sorted(x); a,b=l[0],l[1]
    return tuple(sorted(l[2:]+[a+b],reverse=True))
# chain count: mu(x) = - sum_{y in (x,top), y not>= A} mu(y)  ; check & count survivors
mx=0; tot=0
for x in P:
    if x==top or x.count(1)>1: continue
    A=A_of(x)
    if A==top: continue
    S=[y for y in up[x] if y!=x and y!=top and y not in up[A]]
    val=-sum(MU[y] for y in S) - (0 if top in up[A] else 1)
    if val!=MU[x]: print("FAIL",x,val,MU[x])
    tot+=1; mx=max(mx,len(S))
print(K,"checked",tot,"max survivors",mx)
