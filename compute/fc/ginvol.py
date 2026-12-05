import sys, functools, collections, itertools
K=int(sys.argv[1])
exec(open('mfG.py').read().split("@functools.lru_cache(None)\ndef G(nu)")[0].replace("K=int(sys.argv[1])","K=%d"%K))
MFc={}
def mf(y):
    if y not in MFc: MFc[y]=set(MF(y))
    return MFc[y]
def tup(l): return tuple(sorted([x for x in l if x>=2],reverse=True))
def unit_preds(z):
    # z minus one unit at some part (part 2 -> removed)
    res=set()
    for i,p in enumerate(z):
        l=list(z); l[i]-=1
        res.add(tup(l))
    return sorted(res)
@functools.lru_cache(None)
def split(y,z):
    # canonical z' with z' in MF(y), z in MF(z'), z' != y ; None if unsplittable
    for zp in unit_preds(z):
        if zp==y: continue
        if zp in mf(y) and z in mf(zp): return zp
    return None
def chains(nu,maxlen=None):
    res=[]
    def dfs(y,path):
        res.append(tuple(path))
        for z in mf(y): dfs(z,path+[z])
    dfs(nu,[nu])
    return res
def toggle(c):
    # c: tuple of states
    L=len(c)-1
    for t in range(L):
        y,zp=c[t],c[t+1]
        if t+1<L:
            z=c[t+2]
            if z in mf(y) and split(y,z)==zp:
                return c[:t+1]+c[t+2:]
        s=split(y,zp)
        if s is not None:
            return c[:t+1]+(s,)+c[t+1:]
    return None
for nu in [(2,2),(3,2,2),(2,2,2),(3,3,2)]:
    if sum(nu)>K: continue
    C=chains(nu)
    G=collections.defaultdict(int); F=collections.defaultdict(int); bad=0
    for c in C:
        G[c[-1]]+=(-1)**(len(c)-1)
        u=toggle(c)
        if u is None: F[c[-1]]+=1; continue
        if (len(u)-len(c))%2==0 or toggle(u)!=c or u[-1]!=c[-1]: bad+=1
    mism=sum(1 for y in G if abs(G[y])!=F[y])
    print(K,nu,"chains",len(C),"bad",bad,"ends",len(G),"|G|!=#fixed",mism, "max|G|",max(abs(v) for v in G.values()),"max#fixed",max(F.values()) if F else 0,flush=True)
