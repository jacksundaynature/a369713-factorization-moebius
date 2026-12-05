import sys, functools, collections
K=int(sys.argv[1])
exec(open('mfG.py').read().split("@functools.lru_cache(None)\ndef G(nu)")[0].replace("K=int(sys.argv[1])","K=%d"%K))
@functools.lru_cache(None)
def mfrel(y,z):
    can,non=packings_kinds(y,z); return can and not non
Es=[e for e in E if e!=(K,)]
order=sorted(Es,key=lambda y:(sum(y),-len(y)))
succ={y:[z for z in Es if z!=y and sum(z)>=sum(y) and len(z)>=len(y) and mfrel(y,z)] for y in Es}
def Grow(nu):
    g=collections.defaultdict(int); g[nu]=1
    for y in order:
        if g[y]==0: continue
        for z in succ[y]: g[z]-=g[y]
    return g
for nu in [(2,2),(3,2),(4,2),(5,2),(3,3),(4,3),(5,3),(4,4)]:
    g=Grow(nu)
    rows=collections.defaultdict(dict)
    for y,v in g.items():
        if len(y)==3 and y[2]==2 and v: rows[y[1]][y[0]]=v
    print(nu, {b:[rows[b].get(a,0) for a in range(b,K)] for b in sorted(rows)})
