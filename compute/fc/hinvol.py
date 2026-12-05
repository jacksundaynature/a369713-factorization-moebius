import sys, collections, functools
exec(open('hchain.py').read().split("maxH=0; bad=0")[0])
SURV={}
def S(y):
    if y not in SURV: SURV[y]=set(surv(y))
    return SURV[y]
def tup(l): return tuple(sorted(l,reverse=True))
def elem(y):
    # canonical ordered list of elementary successors: merges (slack 0) then unit bumps
    out=[]; l=list(y)
    seen=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            z=tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]])
            if z not in seen: seen.add(z); out.append(z)
    for i in range(len(l)):
        z=list(l); z[i]+=1; z=tup(z)
        if z not in seen: seen.add(z); out.append(z)
    return out
def is_elem(y,z): return z in elem(y)
@functools.lru_cache(None)
def split(y,z):
    for e in elem(y):
        if e==z: return None   # elementary step: unsplittable
        if e in S(y) and not term(e) and z in S(e): return e
    return None
def chains(nu):
    res=[]
    def dfs(y,path):
        if term(y): res.append(tuple(path)); return
        for z in S(y): dfs(z,path+[z])
    dfs(nu,[nu]); return res
def toggle(c):
    L=len(c)-1
    for t in range(L):
        y,zp=c[t],c[t+1]
        if t+1<L and is_elem(y,zp) and not term(zp):
            z=c[t+2]
            if z in S(y) and split(y,z)==zp: return c[:t+1]+c[t+2:]
        s=split(y,zp)
        if s is not None: return c[:t+1]+(s,)+c[t+1:]
    return None
tot=bad=0; mism=0
for nu in [(2,2),(3,2),(2,2,2),(3,2,2),(4,2)]:
    if sum(nu)>K-2: continue
    C=chains(nu)
    Hs=collections.defaultdict(int); Fx=collections.defaultdict(int)
    for c in C:
        Hs[c[-1]]+=(-1)**(len(c)-1); tot+=1
        u=toggle(c)
        if u is None: Fx[c[-1]]+=1; continue
        if (len(u)-len(c))%2==0 or toggle(u)!=c or u[-1]!=c[-1]: bad+=1
    mism+=sum(1 for z in Hs if abs(Hs[z])!=Fx[z])
print(K,"chains",tot,"bad",bad,"ends |H|!=#fixed",mism)
cnt=0
for nu in [(2,2),(3,2),(2,2,2),(3,2,2),(4,2)]:
    if sum(nu)>K-2: continue
    for c in chains(nu):
        u=toggle(c)
        if u is None: continue
        if (len(u)-len(c))%2==0 or toggle(u)!=c:
            print("c ",c); print("u ",u); print("uu",toggle(u)); cnt+=1
            if cnt>=4: raise SystemExit
