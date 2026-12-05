import sys, functools, collections
K=int(sys.argv[1])
exec(open('mfG.py').read().split("@functools.lru_cache(None)\ndef G(nu)")[0].replace("K=int(sys.argv[1])","K=%d"%K))
@functools.lru_cache(None)
def inj(y,z):
    # exists injective packing of y into z
    y=sorted(y,reverse=True); z=sorted(z,reverse=True)
    if len(y)>len(z): return False
    return all(y[i]<=z[i] for i in range(len(y)))
@functools.lru_cache(None)
def mfrel(y,z):
    can,non=packings_kinds(y,z); return can and not non
Es=[e for e in E if e!=(K,)]
def Grow(nu):
    order=sorted(Es,key=lambda y:(sum(y),-len(y)))
    g=collections.defaultdict(int); g[nu]=1
    for y in order:
        if g[y]==0: continue
        for z in Es:
            if z!=y and sum(z)>=sum(y) and mfrel(y,z): g[z]-=g[y]
    return g
def mu_poset(nu, elems, le):
    order=sorted(elems,key=lambda y:(sum(y),-len(y)))
    m={nu:1}
    for z in order:
        if z==nu: continue
        if not le(nu,z): continue
        m[z]=-sum(m[y] for y in m if y!=z and le(y,z) and le(nu,y))
    return m
for nu in [(2,2),(3,2,2),(2,2,2)]:
    g=Grow(nu)
    # candidate a: elements merge-free over nu, order = injective
    Q=[z for z in Es if z==nu or mfrel(nu,z)]
    ma=mu_poset(nu,Q,lambda y,z: y==z or inj(y,z))
    mb=mu_poset(nu,Es,lambda y,z: y==z or inj(y,z))
    mc=mu_poset(nu,Q,lambda y,z: y==z or mfrel(y,z))
    ys=[y for y in Es if g[y]!=0 or ma.get(y,0)!=0]
    da=sum(1 for y in ys if g[y]!=ma.get(y,0)); db=sum(1 for y in ys if g[y]!=mb.get(y,0)); dc=sum(1 for y in ys if g[y]!=mc.get(y,0))
    print(K,nu,"diffs a,b,c:",da,db,dc,"of",len(ys))
