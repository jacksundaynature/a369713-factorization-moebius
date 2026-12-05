import sys, functools, collections, math
K=int(sys.argv[1])
exec(open('mfG.py').read().split("@functools.lru_cache(None)\ndef G(nu)")[0].replace("K=int(sys.argv[1])","K=%d"%K))
@functools.lru_cache(None)
def mfrel(y,z):
    can,non=packings_kinds(y,z); return can and not non
Es=[e for e in E if e!=(K,)]
order=sorted(Es,key=lambda y:(sum(y),-len(y)))
succ={y:[z for z in Es if z!=y and sum(z)>=sum(y) and len(z)>=len(y) and mfrel(y,z)] for y in Es}
best=(0,None); bestg=0
for nu in Es:
    if len(nu)<2: continue
    t=collections.defaultdict(int); g=collections.defaultdict(int); t[nu]=1; g[nu]=1
    for y in order:
        if t[y]==0: continue
        for z in succ[y]: t[z]+=t[y]; g[z]-=g[y]
    m=max(t.values()); mg=max(abs(v) for v in g.values())
    if m>best[0]: best=(m,nu)
    bestg=max(bestg,mg)
print(K,"max unsigned chain count",best,"max|G|",bestg, "log2/k", round(math.log2(best[0])/K,3))
