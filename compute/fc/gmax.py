import sys, functools, collections, math
K=int(sys.argv[1])
exec(open('mfG.py').read().split("@functools.lru_cache(None)\ndef G(nu)")[0].replace("K=int(sys.argv[1])","K=%d"%K))
@functools.lru_cache(None)
def mfrel(y,z):
    can,non=packings_kinds(y,z); return can and not non
Es=[e for e in E if e!=(K,)]
order=sorted(Es,key=lambda y:(sum(y),-len(y)))
succ={}
for y in Es:
    succ[y]=[z for z in Es if z!=y and sum(z)>=sum(y) and len(z)>=len(y) and (not y or (z and max(z)>=max(y))) and mfrel(y,z)]
best=(0,None,None)
for nu in Es:
    if len(nu)<2: continue
    g=collections.defaultdict(int); g[nu]=1
    for y in order:
        if g[y]==0: continue
        for z in succ[y]: g[z]-=g[y]
    for y,v in g.items():
        if abs(v)>best[0]: best=(abs(v),nu,y)
print(K,"max|G|",best,flush=True)
