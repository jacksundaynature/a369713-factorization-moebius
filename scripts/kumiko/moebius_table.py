"""F(k,c) = {π ∈ Π_n : ブロック数 <= k, 各ブロック <= c} に Π_n の最小元・最大元を加えた半順序集合 P の
階数ごとの数と μ_P(0^,1^)。(Π_n の 0^,1^ が F に入っていればそれ自身。)"""
from kumiko_core import *
import sys

def leq(p,q):
    blockof={}
    for j,b in enumerate(q):
        for x in b: blockof[x]=j
    return all(len({blockof[x] for x in b})==1 for b in p)

def mu_bottom_top(n,F):
    bot=canon_partition([[i] for i in range(n)]); top=canon_partition([list(range(n))])
    P=sorted(set(F)|{bot,top},key=lambda p:-len(p))
    mu={bot:1}
    for x in P[1:]:
        mu[x]=-sum(mu[y] for y in mu if leq(y,x) and y!=x)
    return mu[top]

for n in range(3,int(sys.argv[1])+1):
    Pn=[canon_partition(p) for p in set_partitions(range(n))]
    for k in range(1,n+1):
        for c in range(1,n+1):
            if k*c<n: continue
            F=[p for p in Pn if len(p)<=k and max(len(b) for b in p)<=c]
            ranks=Counter(len(p) for p in F)
            print(n,k,c,len(F),"blocks n..1:",[ranks[r] for r in range(n,0,-1)],"mu",mu_bottom_top(n,F))
