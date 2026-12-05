# Independent implementation of the Babson-Hersh lexicographic discrete Morse function on [x,(k)] in P_k
# (integer partitions, coarsening order, covers = merge two parts).
# Chain order: edge label of u -> v (merge p+q) is (-(p+q), v) with v the sorted-descending tuple; label sequences compared
# lexicographically (smaller first). This is an edge labelling with distinct labels at each branching (Remark 1.2),
# hence a poset lexicographic order (Def. 1.2).
# For each saturated chain: minimal skipped intervals I (Remark 2.1/2.2), truncation J (Sec. 2 algorithm), critical iff the
# J-intervals cover all interior ranks; Prop. 3.1: mu = sum_crit (-1)^{|J|+1}.
import sys
from functools import lru_cache
from collections import Counter
def covers(u):
    out=set()
    n=len(u)
    for i in range(n):
        for j in range(i+1,n):
            v=tuple(sorted(u[:i]+u[i+1:j]+u[j+1:]+(u[i]+u[j],),reverse=True))
            out.add(v)
    # label: (-(new part), v)  -- the new part is determined by u,v as the multiset difference
    lab=[]
    for v in out:
        cu=Counter(u); cv=Counter(v); new=[p for p in cv if cv[p]>cu[p]]
        lab.append(((-max(new) if new else 0, v), v))
    lab.sort()
    return [v for _,v in lab]
@lru_cache(None)
def le(v,w):
    # v finer than or equal to w (w a coarsening of v), same total
    v=sorted(v,reverse=True); bins=list(w)
    def go(i):
        if i==len(v): return all(b==0 for b in bins)
        seen=set()
        for j in range(len(bins)):
            if bins[j]>=v[i] and bins[j] not in seen:
                seen.add(bins[j]); bins[j]-=v[i]
                if go(i+1): bins[j]+=v[i]; return True
                bins[j]+=v[i]
        return False
    return go(0)
@lru_cache(None)
def lexfirst(u,w):
    if u==w: return (u,)
    for v in covers(u):
        if le(v,w): return (u,)+lexfirst(v,w)
    raise Exception('no chain')
def chains(x,k):
    top=(k,)
    def dfs(c):
        u=c[-1]
        if u==top: yield c; return
        for v in covers(u):
            yield from dfs(c+(v,))
    yield from dfs((x,))
def analyse(C):
    r=len(C)-1; R=list(range(1,r))  # interior ranks
    skipped=[]
    for a in range(1,r):
        for b in range(a,r):
            if lexfirst(C[a-1],C[b+1])!=C[a-1:b+2]: skipped.append((a,b))
    I=[(a,b) for (a,b) in skipped if not any((c,d)!=(a,b) and a<=c and d<=b for (c,d) in skipped)]
    # J algorithm
    J=[]; cur=list(I)
    while cur:
        a,b=min(cur,key=lambda t:(t[0],t[1]))
        J.append((a,b))
        cur=[(max(c,b+1),d) for (c,d) in cur if d>b]
        cur=[t for t in cur if not any(s!=t and t[0]<=s[0] and s[1]<=t[1] for s in cur)]
        cur=list(set(cur))
    coveredI=set(i for a,b in I for i in range(a,b+1))
    coveredJ=set(i for a,b in J for i in range(a,b+1))
    crit = all(i in coveredJ for i in R)
    return crit, I, J
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    from muN import muN
    K=int(sys.argv[1])
    def parts(n,m):
        if n==0: yield (); return
        for p in range(min(n,m),0,-1):
            for r in parts(n-p,p): yield (p,)+r
    tot=0; bad=0
    for k in range(2,K+1):
        for x in parts(k,k):
            if len(x)<2: continue
            crit=0; s=0
            for C in chains(x,k):
                c,I,J=analyse(C)
                if c: crit+=1; s+=(-1)**(len(J)+1)
            m=muN(tuple(p for p in x if p>=2),(k,))
            tot+=1
            if s!=m: bad+=1; print('MISMATCH',x,s,m)
            if crit!=abs(m): print('excess',x,'mu',m,'#crit',crit)
    print('checked',tot,'bad',bad)
