import itertools, functools, random
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
@functools.lru_cache(None)
def covers(y):
    out=set(); l=list(y)
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            z=l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]
            out.add(tuple(sorted(z,reverse=True)))
    return out
@functools.lru_cache(None)
def up(y):
    s={y}
    for c in covers(y): s|=up(c)
    return frozenset(s)
@functools.lru_cache(None)
def mu(x,w):
    if x==w: return 1
    if w not in up(x): return 0
    return -sum(mu(x,z) for z in up(x) if z!=w and w in up(z))
def P(*a): return tuple(sorted(a,reverse=True))
print(mu(P(2,2,1,1,1,1),P(3,3,2)))
# random test of support lemma and of the l(w)=l(nu)+1 recursion
def packs(nu,w):
    # can multiset nu be packed into bins w (sum<=size)
    nu=sorted(nu,reverse=True); 
    def rec(i,b):
        if i==len(nu): return True
        seen=set()
        for j in range(len(b)):
            if b[j]>=nu[i] and b[j] not in seen:
                seen.add(b[j]); bb=list(b); bb[j]-=nu[i]
                if rec(i+1,bb): return True
        return False
    return rec(0,list(w))
def muN(nu,w):
    k=sum(w); m=k-sum(nu)
    if m<0: return 0
    return mu(P(*(list(nu)+[1]*m)),P(*w))
def bumps(nu):
    res=set()
    for e in itertools.product([0,1],repeat=len(nu)):
        if any(e):
            v=P(*[a+b for a,b in zip(nu,e)])
            if not packs(list(nu)+[2],v): res.add(v)
    return res
bad=0;cnt=0
for k in range(4,13):
    for w in parts(k):
        if 1 in w: continue
        for s in range(2,k+1):
            for nu in parts(s):
                if 1 in nu: continue
                if len(w)!=len(nu)+1: 
                    if len(w)>=len(nu)+2 and muN(nu,w)!=0: print("support fail",nu,w)
                    continue
                v=muN(nu,w)
                if P(*(list(nu)+[2]))==w: pred=-1
                else: pred=-sum(muN(b,w) for b in bumps(nu) if packs(b,w))
                cnt+=1
                if v!=pred: bad+=1; print("rec fail",nu,w,v,pred)
print("checked",cnt,"bad",bad)
