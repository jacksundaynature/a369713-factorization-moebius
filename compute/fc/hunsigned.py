import sys, collections, math
exec(open('hchain.py').read().split("maxH=0; bad=0")[0])
best=0; bestH=0
for nu in E:
    if term(nu) or nu==top or len(nu)<1: continue
    T=collections.defaultdict(int); H=collections.defaultdict(int); T[nu]=1; H[nu]=1
    for y in order:
        if T[y]==0 or term(y): continue
        for z in surv(y): T[z]+=T[y]; H[z]-=H[y]
    m=max((T[z] for z in T if term(z)),default=0); best=max(best,m)
    bestH=max(bestH,max((abs(H[z]) for z in H if term(z)),default=0))
print(K,"max unsigned H-chain count",best,"max|H|",bestH,"log2/k",round(math.log2(best)/K,3))
