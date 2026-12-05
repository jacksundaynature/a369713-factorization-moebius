# generic core: nu with l huge, generic parts; interval [nu u 1^m, top] depends only on (l,m)
import sys, itertools, functools
from collections import Counter
def setparts(s):
    if not s: yield []; return
    f,rest=s[0],s[1:]
    for p in setparts(rest):
        for i in range(len(p)): yield p[:i]+[p[i]|{f}]+p[i+1:]
        yield p+[frozenset([f])]
def partitions(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in partitions(n-a,a): yield (a,)+r
def comps(t,k):
    if k==0:
        if t==0: yield ()
        return
    for a in range(t+1):
        for r in comps(t-a,k-1): yield (a,)+r
def elements(l,m):
    out=[]
    for p in setparts(list(range(l))):
        p=[frozenset(b) for b in p]
        for t in range(m+1):
            for c in comps(t,len(p)):
                for lam in partitions(m-t):
                    out.append((frozenset(zip(p,c)),lam))
    return out
def packs(items,bins):
    items=sorted(items,reverse=True); bins=list(bins)
    if sum(items)!=sum(bins): return False
    def bt(i):
        if i==len(items): return all(b==0 for b in bins)
        seen=set()
        for j in range(len(bins)):
            if bins[j]>=items[i] and bins[j] not in seen:
                seen.add(bins[j]); bins[j]-=items[i]
                if bt(i+1): bins[j]+=items[i]; return True
                bins[j]+=items[i]
        return False
    return bt(0)
def leq(y,z):
    (Y,ly),(Z,lz)=y,z
    bins=[]
    for B,c in Z:
        inside=[cy for S,cy in Y if S<=B]
        if sum(len(S) for S,_ in Y if S<=B)!=len(B): return False
        d=c-sum(inside)
        if d<0: return False
        if d: bins.append(d)
    return packs(ly,bins+list(lz))
def mu(l,m):
    E=elements(l,m); E.sort(key=lambda e:(-len(e[0])-len(e[1])))
    # rank-ish order: number of blocks decreasing ensures y<z => more blocks
    M={}
    for i,z in enumerate(E):
        if i==0: M[z]=1; continue
        M[z]=-sum(M[y] for y in E[:i] if len(y[0])+len(y[1])>len(z[0])+len(z[1]) and leq(y,z))
    top=(frozenset([(frozenset(range(l)),m)]),())
    return M[top],len(E)
for l in range(1,int(sys.argv[1])+1):
    print(l,[mu(l,m)[0] for m in range(0,int(sys.argv[2])+1)],flush=True)
