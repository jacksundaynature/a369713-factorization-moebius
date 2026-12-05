import sys, collections, itertools, functools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
F,mu=moebius([K])
MUN={tuple(sorted([v[0] for v in f if v[0]>=2],reverse=True)):m for f,m in zip(F,mu)}
def bumps(nu):
    c=collections.Counter(nu); keys=sorted(c); out=set()
    for xs in itertools.product(*[range(c[p]+1) for p in keys]):
        if not any(xs): continue
        bumped=[p for p,x in zip(keys,xs) if x]
        if any(p+1 in bumped for p in bumped): continue
        y=[]
        for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
        y=tuple(sorted(y,reverse=True))
        if sum(y)<=K: out.add(y)
    return out
term=lambda y: K-sum(y)<=1 or len(y)==0
# M(y) for nonterminal y with len>=1: mu = -sum_bumps mu - M  => M = -mu - sum_bumps mu
M={}
for y,m in MUN.items():
    if term(y) or len(y)<1: continue
    if y==(K,): continue
    M[y]=-m-sum(MUN.get(z,0) for z in bumps(y))
# unroll W
order=sorted(MUN,key=sum)
bad=0
for nu,m in MUN.items():
    if term(nu) or len(nu)<1: continue
    W=collections.defaultdict(int); W[nu]=1
    val=0
    for y in order:
        if W[y]==0: continue
        if term(y): val+=W[y]*MUN[y]; continue
        val+=W[y]*(-M[y])
        for z in bumps(y): W[z]-=W[y]
    if val!=m: bad+=1
maxM=max(abs(v) for v in M.values()); argM=max(M,key=lambda y:abs(M[y]))
maxT=max(abs(MUN[y]) for y in MUN if term(y))
print(K,"identity failures",bad,"max|M|",maxM,argM,"max|mu|",max(abs(v) for v in mu),"max|terminal mu|",maxT)
