import sys, collections, itertools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
exec(open('mergecancel.py').read().split("K=int(sys.argv[1])")[0])
def bumps(nu):
    c=collections.Counter(nu); keys=sorted(c); out=set()
    for xs in itertools.product(*[range(c[p]+1) for p in keys]):
        if not any(xs): continue
        bumped=[p for p,x in zip(keys,xs) if x]
        if any(p+1 in bumped for p in bumped): continue
        y=[]
        for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
        out.add(tuple(sorted(y,reverse=True)))
    return out
cores=[(3,2,2),(3,3,2),(3,2,2,2),(3,3,2,2),(3,3,3,2)]
res=collections.defaultdict(dict)
def tup(l): return tuple(sorted(l,reverse=True))
for K in range(9,int(sys.argv[1])+1):
    F,mu=moebius([K])
    P=[tuple(sorted([v[0] for v in f],reverse=True)) for f in F]
    MU=dict(zip(P,mu)); MUN={tuple(x for x in p if x>=2):m for p,m in MU.items()}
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
        if m<2: continue
        x=tup(list(nu)+[1]*m)
        l=list(nu); As=set()
        for i in range(len(l)):
            for j in range(i+1,len(l)):
                As.add(tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]+[1]*m))
        U=set()
        for A in As: U|=up[A]
        X=sum(MU[y] for y in U)
        pred=-sum(MUN.get(y,0) for y in bumps(nu) if sum(y)<=K)
        M=-(MU[x]-pred)   # merged survivors sum: mu = -bumpsum - M
        res[nu][m]=(X,M)
for nu in cores: print(''.join(map(str,nu)), [res[nu][m] for m in sorted(res[nu])])
