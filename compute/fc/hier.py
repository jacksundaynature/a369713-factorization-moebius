import sys, collections, math
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
F,mu=moebius([K])
P=[tuple(sorted([v[0] for v in f],reverse=True)) for f in F]
MU={p:m for p,m in zip(P,mu)}
def tup(l): return tuple(sorted(l,reverse=True))
covers={}
for p in P:
    s=set(); l=list(p)
    for a in range(len(l)):
        for b in range(a+1,len(l)):
            s.add(tup(l[:a]+l[a+1:b]+l[b+1:]+[l[a]+l[b]]))
    covers[p]=s
up={}
for p in sorted(P,key=len):
    u={p}
    for c in covers[p]: u|=up[c]
    up[p]=u
top=(K,)
def Aof(y):
    c=collections.Counter(y)
    rep=[v for v in sorted(c) if c[v]>=2]
    if not rep: return None
    s=rep[0]; l=list(y); l.remove(s); l.remove(s); l.append(2*s)
    A=tup(l)
    return None if A==top else A
order=sorted(P,key=lambda y:-len(y))
term=lambda y: Aof(y) is None
SUR={}
def surv(y):
    if y not in SUR:
        A=Aof(y); SUR[y]=[z for z in up[y] if z!=y and z!=top and z not in up[A]]
    return SUR[y]
bad=0; maxH=0; termset=set()
for x in P:
    if x==top: continue
    H=collections.defaultdict(int); H[x]=1
    for y in order:
        if H[y]==0 or term(y): continue
        for z in surv(y): H[z]-=H[y]
    val=sum(H[z]*MU[z] for z in H if term(z))
    if val!=MU[x]: bad+=1
    for z in H:
        if term(z) and H[z]: termset.add(z); maxH=max(maxH,abs(H[z]))
mt=max(abs(MU[z]) for z in termset)
print(K,"identity failures",bad,"max|H|",maxH,"#terminal used",len(termset),"max|mu(terminal)|",mt,"max|mu|",max(abs(m) for m in mu))
