import sys, itertools, functools
from middle import packs_mid
def forbidden(q,r):
    return packs_mid(tuple(sorted(q,reverse=True)),tuple(sorted(r,reverse=True)))
def apply(q,E):
    # q sorted asc tuple, E set of indices (upper-closed within blocks); returns sorted r
    r=list(q)
    for i in E: r[i]+=1
    return tuple(sorted(r))
def valid_E(q,E):
    # upper-closed within blocks of equal values
    for i in E:
        j=i+1
        if j<len(q) and q[j]==q[i] and j not in E: return False
    return True
@functools.lru_cache(None)
def steps(q,n):
    a=len(q); out=[]
    for k in range(1,a+1):
        for E in itertools.combinations(range(a),k):
            E=frozenset(E)
            if not valid_E(q,E): continue
            r=apply(q,E)
            if max(r)>n: continue
            if forbidden(q,r): continue
            out.append((E,r))
    return out
def walks(a,n):
    res=[]
    def dfs(q,path):
        if all(x==n for x in q): res.append(tuple(path)); return
        for E,r in steps(q,n): dfs(r,path+[(q,E)])
    dfs(tuple([0]*a),[])
    return res
def allowed(q,E,n):
    if not valid_E(q,E): return False
    r=apply(q,E)
    if max(r)>n or forbidden(q,r): return False
    return True
def toggle(w,n):
    # w: tuple of (q,E)
    L=len(w)
    for t in range(L):
        q,E=w[t]
        # merge (t,t+1)?
        if t+1<L and len(E)==1:
            (i,)=tuple(E); q2,F=w[t+1]
            if i>max(F) and allowed(q,E|F,n) and apply(q,E|F)==apply(q2,F):
                return w[:t]+((q,E|F),)+w[t+2:]
        if len(E)>=2:
            i=max(E); F=E-{i}
            if allowed(q,frozenset([i]),n):
                q2=apply(q,[i])
                if allowed(q2,F,n):
                    return w[:t]+((q,frozenset([i])),(q2,F))+w[t+1:]
    return None
a=int(sys.argv[1]); n=int(sys.argv[2])
W=walks(a,n)
fixed=[]; bad=0; signed=0
for w in W:
    signed+=(-1)**len(w)
    u=toggle(w,n)
    if u is None: fixed.append(w); continue
    if (len(u)-len(w))%2==0: bad+=1; continue
    if toggle(u,n)!=w: bad+=1
fs=[(-1)**len(w) for w in fixed]
print("a",a,"n",n,"walks",len(W),"signed",signed,"fixed",len(fixed),"fixed signed",sum(fs),"bad",bad)
