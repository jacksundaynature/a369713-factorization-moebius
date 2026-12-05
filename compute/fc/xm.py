import sys, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
cores=[(2,2),(3,2),(2,2,2),(3,2,2),(3,3,2),(2,2,2,2),(3,2,2,2),(3,3,2,2),(3,3,3,2),(2,2,2,2,2)]
res=collections.defaultdict(dict)
def tup(l): return tuple(sorted(l,reverse=True))
for K in range(8,int(sys.argv[1])+1):
    F,mu=moebius([K])
    P=[tuple(sorted([v[0] for v in f],reverse=True)) for f in F]
    MU=dict(zip(P,mu))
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
    for nu in cores:
        m=K-sum(nu)
        if m<0: continue
        l=list(nu); As=set()
        for i in range(len(l)):
            for j in range(i+1,len(l)):
                As.add(tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]+[1]*m))
        U=set()
        for A in As: U|=up[A]
        X=sum(MU[y] for y in U)
        res[nu][m]=X
for nu in cores:
    print(''.join(map(str,nu)), [res[nu].get(m) for m in range(0,max(res[nu])+1)])
