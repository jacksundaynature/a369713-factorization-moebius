# Homology-level local prover.  TC(t,D): H~(L(t) - D) is concentrated in degree a-2 (a = sum t); returns its rank,
# or None if the rules below do not apply.  D is a subset of W(t).
# Rules (all valid for any finite poset):
#  (beat) w in Q=W-D whose up-set in Q is nonempty with a minimum can be deleted (homotopy equivalence);
#  (empty) Q empty  =>  P = L-W is contractible (flag lemma)  => rank 0;
#  (cone) c maximal in P:  P = P' u {c},  link = L(c) - (removed set);  LES:
#      if c has rank a-1 and P', link are TC:  P is TC, rank = rank P' + rank link;
#      if link is acyclic (rank 0 and TC, any rank of c) and P' is TC: P is TC with rank P'.
import sys
from itertools import product
from model3 import le
sys.setrecursionlimit(100000)
def valid(u): return min(u)>=0 and list(u).count(1)<=1
def lt(x,y): return x!=y and le((x,0),(y,0))
Wm={}
def W(t):
    if t in Wm: return Wm[t]
    a=sum(t); out=set()
    for d in product((0,1),repeat=3):
        if not any(d): continue
        x=tuple(sorted(t[i]-d[i] for i in range(3)))
        if not valid(x) or x==(0,0,0): continue
        if sum(x)+2<=a and le((x,1),(t,0)): continue
        out.add(x)
    Wm[t]=frozenset(out); return Wm[t]
memo={}
def tc(t,D):
    key=(t,D)
    if key in memo: return memo[key]
    a=sum(t)
    if t[2]<2:
        res = 0 if False else (None if D else ('sm',)) # L(t) empty for (0,0,1); (0,0,0) not used
        memo[key]=None; return None
    Q=set(W(t))-set(D); B=set()
    ch=True
    while ch:
        ch=False
        for w in sorted(Q,key=lambda x:(sum(x),x)):
            up=[y for y in Q if lt(w,y)]
            if up and any(all(m==y or lt(m,y) for y in up) for m in up):
                Q.discard(w); B.add(w); ch=True; break
    if not Q: memo[key]=0; return 0
    rem=set(D)|B
    res=None
    for c in sorted(Q,key=lambda x:(-sum(x),x)):
        if any(lt(c,y) for y in Q): continue
        Pp=tc(t,frozenset(rem|{c}))
        if Pp is None: continue
        Dc=frozenset(x for x in rem|Q if lt(x,c) and x in rem)
        if sum(c)<2 or max(c)<2:
            lk = 1 if not Dc else None   # L(c) empty (sphere S^-1) -- only relevant for tiny c
            if lk is None: continue
            # empty link = S^{-1}: cone point; P = P' u {pt}: H~_0 grows -> only ok if a-2==0
            if a-2==0: res=Pp+1; break
            continue
        lk=tc(c,Dc)
        if lk is None: continue
        if sum(c)==a-1: res=Pp+lk; break
        if lk==0: res=Pp; break
    memo[key]=res; return res
if __name__=="__main__":
    N=int(sys.argv[1]); fails=[]
    for a in range(3,N+1):
        for p in range(0,a+1):
            for q in range(p,a+1):
                r=a-p-q
                if r<q or not valid((p,q,r)): continue
                v=tc((p,q,r),frozenset())
                if v is None: fails.append((p,q,r))
                elif a<=int(sys.argv[2]): print((p,q,r),v)
    print("N",N,"fails",fails[:20],len(fails),"memo",len(memo))
