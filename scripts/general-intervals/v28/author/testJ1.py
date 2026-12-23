"""moves.md, Section 33: does (*) fail for moves (N*) (automorphisms of random small pairs, and census pairs)?  Record by X'=empty or not, and the kind of overlap."""
import sys,random,time,pickle
from collections import Counter
from lib import *; from moveN import *
rng=random.Random(int(sys.argv[1]));t0=time.time();st=Counter();ex=[]
def kind(P,X,X1):
    out=set()
    for g in X:
        for R in P.R:
            for c in R:
                if c!=g and overlap(c,g): out.add('X-class' if c in X else 'other')
    return out
while time.time()-t0<50:
    n=rng.randint(6,9);vals=rng.sample(range(2,40),rng.randint(2,4));W=T(rng.choice(vals) for _ in range(n))
    L=list(W);rng.shuffle(L);k=rng.randint(2,3);cuts=sorted(rng.sample(range(1,n),k-1));pt=[L[i:j] for i,j in zip([0]+cuts,cuts+[n])]
    if any(len(p)<2 for p in pt): continue
    try: P=Diag(W,T(sum(p) for p in pt))
    except Exception: continue
    if len(P.R)<2: continue
    st['pairs']+=1
    for a in isos(P,P,300):
        X,X1,psi=canon(P,P,a)
        if not X or hypstar(P,X)+hypstar(P,X1): continue
        kd=kind(P,X,X1);sh=tuple(sorted({shape(g) for g in X}))
        if "X-class" in kd and len(ex)<8: ex.append(("XX",P.W,P.y,P.R,sorted(X),sorted(X1)))
        st[('X1 empty' if not X1 else 'X1 nonempty',sh,tuple(sorted(kd)))]+=1
        if kd and len(ex)<4 and all(e[0]!=P.W or e[1]!=P.y for e in ex): ex.append((P.W,P.y,P.R,sorted(X),sorted(X1),sorted(kd)))
for k,v in sorted(st.items(),key=str): print(k,v)
for e in ex: print(e)
