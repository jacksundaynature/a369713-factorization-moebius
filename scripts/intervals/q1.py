# Q1: upper intervals [x,1] = U(x) vs V_mu (mu = type multiplicities of x)
import sys, time
from vposet import *
from itertools import product
from collections import Counter
MAXN=int(sys.argv[1])
t0=time.time()
Vcache={}
def Vposet(mu):
    mu=tuple(sorted(mu,reverse=True))
    if mu not in Vcache:
        up=build_up(bottom_of(mu)); Vcache[mu]=Poset(list(up),up)
    return Vcache[mu]
def submultisets(x):
    c=Counter(x); keys=list(c)
    for ks in product(*[range(c[k]+1) for k in keys]):
        yield tuple(ks), keys
def dissociated(x):
    c=Counter(x); keys=list(c); seen={}
    for ks in product(*[range(c[k]+1) for k in keys]):
        s=tuple(sum(k[i]*v[i] for k,i2 in [(0,0)] for v in [0]) for i in range(0)) # dummy
        tot=[0]*len(keys[0])
        for k,m in zip(keys,ks):
            for i in range(len(tot)): tot[i]+=m*k[i]
        tot=tuple(tot)
        if tot in seen: return False
        seen[tot]=1
    return True
stats=Counter(); bad=[]
for n in range(2,MAXN+1):
  for lam in partitions(n):
    up=build_up(bottom_of(lam))
    done=set()
    for x in up:
        # canonical-ish key: multiset of types multiplicities + sorted; dedupe exact x only
        U=upper_set(x,up)
        mu=tuple(sorted(Counter(x).values(),reverse=True))
        V=Vposet(mu)
        d=dissociated(x)
        inj = (len(U)==V.n)
        iso = inj and isomorphic(Poset(list(U),{e:up[e] for e in U}),V)
        stats[(d,inj,iso)]+=1
        if inj and not iso: bad.append((lam,x))
        if d and not iso: bad.append(('D',lam,x))
print(stats); print('bad',bad[:5])
print('time',time.time()-t0)
