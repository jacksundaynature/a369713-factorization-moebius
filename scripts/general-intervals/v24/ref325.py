"""Independent recomputation for the referee report on ANS-325. Intervals are built from the definition: integer multisets
between W and y, covers = merging two entries. No family theory, no catalogue, none of the author's programs."""
import sys,itertools
from collections import Counter,defaultdict
T=lambda s:tuple(sorted(s))
def merges(Z):
    out=set()
    for i in range(len(Z)):
        for j in range(i): out.add(T(Z[:j]+Z[j+1:i]+Z[i+1:]+(Z[i]+Z[j],)))
    return out
class P:
    def __init__(s,W,y):
        W,y=T(W),T(y);s.W,s.y=W,y;lev=[{W}];up={}
        while len(next(iter(lev[-1])))>len(y):
            n=set()
            for Z in lev[-1]: up[Z]=merges(Z);n|=up[Z]
            lev.append(n)
        assert y in lev[-1]
        keep=[{y}]
        for L in reversed(lev[:-1]): keep.append({Z for Z in L if up[Z]&keep[-1]})
        s.lev=[sorted(k) for k in reversed(keep)];s.rk={Z:i for i,L in enumerate(s.lev) for Z in L}
        s.lc={Z:frozenset() for Z in s.rk}
        for i,L in enumerate(s.lev[:-1]):
            for Z in L:
                for V in up[Z]:
                    if V in s.rk: s.lc[V]|={Z}
        s.uc=defaultdict(set)
        for V in s.lc:
            for Z in s.lc[V]: s.uc[Z].add(V)
        s.dn={}
        for L in s.lev:
            for Z in L: s.dn[Z]=frozenset({Z}).union(*[s.dn[V] for V in s.lc[Z]])
        s.n=len(s.rk);s.r=len(s.lev)-1
        s.at={Z:frozenset(V for V in s.dn[Z] if s.rk[V]==1) for Z in s.rk}
        prof=lambda t:(len(s.at[t]),T(len(s.lc[k]) for k in s.lc[t])) if s.rk[t]==3 else None
        s.delta=[t for t in (s.lev[3] if s.r>=3 else []) if prof(t)==(4,(1,2,2,2,3))]
        s.xi=[t for t in (s.lev[3] if s.r>=3 else []) if prof(t)==(4,(2,2,2,2,3))]
        s.mark={t:s.mk(t) for t in s.delta}
    def normal(s,t):
        c=Counter(t);new=[v for v in t if v not in s.W];assert len(new)==2 and new[0]%2==0 and new[0]*3==new[1]*2,(s.W,s.y,t)
        k=new[0]//2;un=c-Counter(new);cont=T((Counter(s.W)-un).elements())
        xe=[v for v in cont if v!=k];assert cont.count(k)==3 and len(xe)==2 and xe[0]+xe[1]==2*k and xe[0]!=xe[1]
        return k,xe[0],xe[1]
    def atom(s,a,b):
        L=list(s.W);L.remove(a);L.remove(b);return T(L+[a+b])
    def mk(s,t):
        c,x,e=s.normal(t);m=s.atom(x,e);assert m in s.at[t];return m
    def outer(s,t): return [a for a in s.at[t] if len([k for k in s.lc[t] if a in s.lc[k]])==2]
def realiz(W,y):
    out=set()
    def rec(rem,ys,cur):
        if not ys:
            if not rem: out.add(T(cur))
            return
        a,rest=rem[0],rem[1:]
        for r in range(1,len(rest)+1):
            for ix in set(itertools.combinations(range(len(rest)),r)):
                g=(a,)+tuple(rest[i] for i in ix)
                if sum(g) in ys:
                    y2=list(ys);y2.remove(sum(g));rec(tuple(rest[i] for i in range(len(rest)) if i not in ix),y2,cur+[g]) if (len(rest)-len(ix)>0)==(len(y2)>0) else None
    rec(T(W),list(y),[]);return out
def groups(R): return {T(h) for r in R for g in r for k in range(2,len(g)+1) for h in itertools.combinations(g,k)}
def good(W,y):
    if set(W)&set(y): return False
    return not any(sum(g) in W for g in groups(realiz(W,y)))
def isos(A,B,cap=10**9):
    """all isomorphisms by propagating lower-cover sets upward"""
    if [len(l) for l in A.lev]!=[len(l) for l in B.lev]: return
    def col(X):
        c={Z:(X.rk[Z],len(X.lc[Z]),len(X.uc[Z])) for Z in X.rk}
        for _ in range(3): c={Z:hash((c[Z],T(c[V] for V in X.lc[Z]),T(c[V] for V in X.uc[Z]))) for Z in c}
        return c
    ca,cb=col(A),col(B)
    if Counter(ca.values())!=Counter(cb.values()): return
    ix=defaultdict(list)
    for Z in B.rk: ix[(B.rk[Z],B.lc[Z])].append(Z)
    E=[Z for L in A.lev for Z in L]
    # order: an element as soon as its atoms are placed
    pos={a:i for i,a in enumerate(A.lev[1])};E.sort(key=lambda Z:(max([pos[a] for a in A.at[Z]],default=-1),A.rk[Z]))
    f={};used=set();cnt=[0]
    def rec(i):
        if cnt[0]>=cap: return
        if i==len(E): cnt[0]+=1;yield dict(f);return
        Z=E[i]
        for V in ix.get((A.rk[Z],frozenset(f[u] for u in A.lc[Z])),()):
            if V in used or ca[Z]!=cb[V]: continue
            f[Z]=V;used.add(V);yield from rec(i+1);used.discard(V);del f[Z]
    yield from rec(0)
