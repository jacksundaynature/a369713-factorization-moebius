"""moves.md, Section 34, Open, item 1: is every move (R) with T2/T3a sets X,X' (and units) that is not (N*) a single (B')?
Random small pairs (general generator), all automorphisms (cap 8); for each: N*, B' (X=Y=empty), or (R) only with nonempty X or Y.  testV.py seed"""
import time,random,sys
from combo import *
from testP import adm
random.seed(int(sys.argv[1]));st=Counter();t0=time.time();ex=[]
while time.time()-t0<52:
    vals=random.sample(range(1,14),random.randint(2,4))
    L=[random.choice(vals) for _ in range(random.randint(6,9))];random.shuffle(L);cl=[];i=0
    while i<len(L): n=random.choice((2,2,3,3,4));cl.append(L[i:i+n]);i+=n
    if len(cl[-1])<2 or len(cl)<2: continue
    try: P=Diag(T(L),T(sum(c) for c in cl))
    except Exception: continue
    if len(P.R)<2 or any(sum(g) in P.W for g in P.M) or len(P.D)>150: continue
    _,XA=adm(P)
    if len(XA)>12: st['skipped: many X']+=1;continue
    XA=[X for X in XA if all(shape(g) in('T2','T3a') for g in X)]
    S={X:Sys(P,X) for X in XA};st['pairs']+=1;e0=frozenset()
    for a in isos(P,P,8):
        X0,X1,psi=canon(P,P,a)
        if all(shape(g) for g in X0|X1) and not(hypstar(P,X0)+hypstar(P,X1)) and isform(P,P,a,X0,X1,psi): st['N*']+=1;continue
        if bprime(S[e0],S[e0],a)[0]: st["B'"]+=1;continue
        R=[(X,Y) for X in XA for Y in XA if bprime(S[X],S[Y],{S[X].e[f]:S[Y].e[a[f]] for f in P.D})[0]]
        if not R: st['none']+=1;continue
        def Q(X,Y):
            eY={m for g in Y for m in eps(g)}
            return not any(len(a[(m,)])==1 and a[(m,)][0] in eY for g in X for m in eps(g))
        RQ=[(X,Y) for X,Y in R if Q(X,Y)]
        st['R only (T2/T3a X)','some (X,Y) with Q',bool(RQ)]+=1
        if RQ: ex.append((len(P.D),P.W,P.y,RQ[0],{g:a[(g,)] for g in P.M if a[(g,)]!=(g,)}))
for k,v in sorted(st.items(),key=str): print(v,k)
for e in sorted(ex,key=lambda e:e[0])[:5]: print(e)
