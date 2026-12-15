# brute force: all rank-preserving bijections, check cover relation; for |V| small
import sys
from itertools import permutations, product
from vlam import build, aut_order, partitions_int
def brute(up, rank):
    n=len(rank); levels={}
    for v in range(n): levels.setdefault(rank[v],[]).append(v)
    ls=[levels[r] for r in sorted(levels)]
    E=set((v,w) for v in range(n) for w in up[v])
    cnt=0
    for combo in product(*[permutations(l) for l in ls]):
        f=[0]*n
        for l,p in zip(ls,combo):
            for a,b in zip(l,p): f[a]=b
        if all((f[v],f[w]) in E for (v,w) in E): cnt+=1
    return cnt
for N in range(1,7):
    for lam in partitions_int(N):
        e,i,up,dn,rk=build(lam)
        from collections import Counter
        import math
        sz=math.prod(math.factorial(c) for c in Counter(rk).values())
        if sz>3_000_000: print(lam,"skip",sz); continue
        b=brute(up,rk); a=aut_order(up,dn,rk)
        print(lam,len(e),"brute",b,"method",a,"OK" if a==b else "MISMATCH")
