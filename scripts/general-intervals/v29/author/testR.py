"""moves.md, 34.23: isomorphisms (automorphisms of random small pairs with a class uuuv or uuuu) that are neither (N*), (B'), (R) [all admissible* X,X'],
nor such a map composed with admissible flips (T3b: uuv<->uu,uv; T4a: uuu<->uu,uu).  testR.py seed"""
import time,random,sys
from combo import *
from testP import adm
from testF4 import flip4
def flip(f,u,v):
    c=Counter(f);a=T((u,u,v));b=T((u,v));d=(u,u)
    if c[a]: c[a]-=1;c[d]+=1;c[b]+=1
    elif c[d] and c[b]: c[a]+=1;c[d]-=1;c[b]-=1
    return T(c.elements())
def isauto(P,t):
    RR=set(P.R)
    if not all(x in P.D for x in t.values()) or len(set(t.values()))!=len(t) or any((f in RR)!=(t[f] in RR) for f in t): return False
    if any(len({P.val[t[f]] for f in fs if f not in RR})>1 for fs in P.fib.values()): return False
    return all({t[h] for h in lcov(f) if h in P.D}=={h for h in lcov(t[f]) if h in P.D} for f in P.D)
def flips(P):
    out=[]
    for G in {c for R in P.R for c in R if shape(c) in('T3b','T4a')}:
        u=uval(G)
        t={f:flip4(f,u) for f in P.D} if shape(G)=='T4a' else {f:flip(f,u,[x for x in G if x!=u][0]) for f in P.D}
        if any(t[f]!=f for f in t): out.append((G,t))
    return out
def single(P,S,XA,a):
    X0,X1,psi=canon(P,P,a)
    if all(shape(g) for g in X0|X1) and not(hypstar(P,X0)+hypstar(P,X1)) and isform(P,P,a,X0,X1,psi): return 'N*'
    for X in XA:
        for Y in XA:
            if bprime(S[X],S[Y],{S[X].e[f]:S[Y].e[a[f]] for f in P.D})[0]: return 'R'
    return None
if __name__=='__main__':
    random.seed(int(sys.argv[1]));st=Counter();t0=time.time();ex=[]
    while time.time()-t0<52:
        vals=random.sample(range(1,16),random.randint(3,5));u,v=vals[:2]
        L=[u,u,u,random.choice((u,v,v))]+[random.choice(vals) for _ in range(random.randint(3,6))];cl=[L[:4]];i=4
        while i<len(L): n=random.choice((2,3,3));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2: continue
        try: P=Diag(T(L),T(sum(c) for c in cl))
        except Exception: continue
        if len(P.R)<2 or any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>120: continue
        _,XA=adm(P)
        if len(XA)>12: st['skipped: many X']+=1;continue
        S={X:Sys(P,X) for X in XA};fl=[(G,t) for G,t in flips(P)];good=[t for G,t in fl if isauto(P,t)];st['pairs']+=1
        for a in isos(P,P,8):
            r=single(P,S,XA,a)
            if r is None:
                comp=[{f:f for f in P.D}]
                for t in good: comp+=[{f:t[c[f]] for f in P.D} for c in comp]
                r='flip * single' if any(single(P,S,XA,{f:a[c[f]] for f in P.D}) for c in comp[1:]) else 'UNEXPLAINED'
            st[r]+=1
            if r=='UNEXPLAINED':
                pw=max(max(c.count(x) for x in set(c)) for R in P.R for c in R if len(set(c))==1) if any(len(set(c))==1 for R in P.R for c in R) else 0
                st['unexplained: largest pure power class',pw,'moved atoms all powers',all(len(set(g))==1 or a[(g,)]!=(g,) and False or a[(g,)]==(g,) or True for g in P.M)]+=1
                ex.append((len(P.D),P.W,P.y,P.R,{g:a[(g,)] for g in P.M if a[(g,)]!=(g,)}))
    for k,v in sorted(st.items(),key=str): print(v,k)
    for e in sorted(ex,key=lambda e:e[0])[:6]: print(e)
