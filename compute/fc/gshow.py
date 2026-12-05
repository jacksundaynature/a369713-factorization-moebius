import sys, functools, collections
K=int(sys.argv[1])
exec(open('mfG.py').read().split("@functools.lru_cache(None)\ndef G(nu)")[0].replace("K=int(sys.argv[1])","K=%d"%K))
@functools.lru_cache(None)
def mfrel(y,z):
    can,non=packings_kinds(y,z); return can and not non
Es=[e for e in E if e!=(K,)]
order=sorted(Es,key=lambda y:(sum(y),-len(y)))
nu=tuple(int(c) for c in sys.argv[2])
g=collections.defaultdict(int); g[nu]=1
for y in order:
    if g[y]==0: continue
    for z in Es:
        if z!=y and sum(z)>=sum(y) and len(z)>=len(y) and mfrel(y,z): g[z]-=g[y]
for y in sorted(g,key=lambda y:(len(y),sum(y),y)):
    if g[y]: print(y,g[y])
