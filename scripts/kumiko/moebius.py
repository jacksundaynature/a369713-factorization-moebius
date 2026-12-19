"""容量が等しい場合 F(k,c) = {ブロック数 <= k, 各ブロック <= c} ⊂ Π_n に 0^,1^ を付けた poset の階数ごとの数と μ(0^,1^)。"""
from kumiko_core import *
import sys

def leq(p,q):
    blockof={}
    for j,b in enumerate(q):
        for x in b: blockof[x]=j
    return all(len({blockof[x] for x in b})==1 for b in p)

def mu_hat(F):
    # F を細かい順(ブロック数の多い順)に並べ、μ(0^, x) を計算、最後に 1^
    F=sorted(F,key=lambda p:-len(p))
    mu={}
    for i,x in enumerate(F):
        mu[i]=-1-sum(mu[j] for j in range(i) if leq(F[j],x) and F[j]!=x)
    return -1-sum(mu.values())

n=int(sys.argv[1])
P=[canon_partition(p) for p in set_partitions(range(n))]
for k in range(1,n+1):
    for c in range(1,n+1):
        if k*c<n: continue
        F=[p for p in P if len(p)<=k and max(len(b) for b in p)<=c]
        ranks=Counter(len(p) for p in F)
        print(n,k,c,len(F),[ranks[r] for r in range(n,0,-1)],"mu",mu_hat(F))
