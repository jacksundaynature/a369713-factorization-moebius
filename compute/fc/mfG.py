import sys, functools
K=int(sys.argv[1])
def parts(n, m=None, mn=2):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),mn-1,-1):
        for r in parts(n-p,p,mn): yield (p,)+r
E=[y for s in range(0,K+1) for y in parts(s)]  # elements of N with size <= K
@functools.lru_cache(None)
def packings_kinds(items, bins):
    # returns (can_pack, can_pack_noninjective)
    items=tuple(sorted(items,reverse=True))
    res=[False,False]
    def rec(i,load,cnt):
        if res[0] and res[1]: return
        if i==len(items):
            res[0]=True
            if max(cnt)>=2: res[1]=True
            return
        seen=set()
        for j,b in enumerate(bins):
            key=(b-load[j],cnt[j]>0)
            if load[j]+items[i]<=b and key not in seen:
                seen.add(key)
                load[j]+=items[i]; cnt[j]+=1
                rec(i+1,load,cnt)
                load[j]-=items[i]; cnt[j]-=1
    rec(0,[0]*len(bins),[0]*len(bins))
    return tuple(res)
def MF(y):
    out=[]
    for z in E:
        if z==y or sum(z)<sum(y) or len(z)<len(y): continue
        if z==(K,) : continue
        can,non=packings_kinds(y,z)
        if can and not non: out.append(z)
    return out
@functools.lru_cache(None)
def G(nu):
    # signed chain counts from nu to every y: dict
    pass
import collections
def Gfrom(nu):
    # DP forward: g[y] = sum over chains nu->...->y of (-1)^r
    order=sorted(E,key=lambda y:(sum(y),-len(y)))
    g=collections.defaultdict(int); g[nu]=1
    # topological: z > y implies sum(z)>=sum(y); ties sum equal: z has fewer... MF requires injective with len(z)>=len(y), equal sum => z==y permutation? equal sum & injective & len>= => z==y
    for y in order:
        if g[y]==0: continue
        for z in MF(y): g[z]-=g[y]
    return g
for nu in [(2,2),(2,2,2),(3,2,2),(2,2,2,2),(3,3,2,2),(2,2,2,2,2)]:
    if sum(nu)>K: continue
    g=Gfrom(nu); m=max(abs(v) for v in g.values())
    print(K,nu,"max|G|",m,"nonzero",sum(1 for v in g.values() if v),flush=True)
