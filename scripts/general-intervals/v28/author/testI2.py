"""moves.md, Proposition 33.6 and Lemma 33.9, on automorphisms of random small pairs (moves (N*) from A to A).
For each class-type crossing (g in X∩R2, h in eps(g) a class of another realization, h ⊊ g) and each R4 of Lemma 2.2: check the count formula, and that B has a crossing between R2', R4'."""
import sys,random,time
from collections import Counter
from lib import *; from moveN import *
rng=random.Random(int(sys.argv[1]));t0=time.time();st=Counter();viol=[]
def crossing(P,X,S,Tt):
    eT=Counter(eX(Tt,X))
    return any(g in X and g not in Tt and any(eT[k] for k in eps(g)) for g in S)
def sumfree(W,y):
    try: P=Diag(W,y)
    except Exception: return None
    if len(P.R)<2: return None
    if any(sum(g) in W for g in P.M): return None
    return P
while time.time()-t0<50:
    n=rng.randint(6,9);vals=rng.sample(range(2,40),rng.randint(2,4))
    W=T(rng.choice(vals) for _ in range(n))
    L=list(W);rng.shuffle(L);k=rng.randint(2,3);cuts=sorted(rng.sample(range(1,n),k-1));parts=[L[i:j] for i,j in zip([0]+cuts,cuts+[n])]
    if any(len(p)<2 for p in parts): continue
    y=T(sum(p) for p in parts);P=sumfree(W,y)
    if P is None: continue
    st['pairs']+=1
    try: I=isos(P,P,500)
    except Exception: continue
    for a in I:
        X,X1,psi=canon(P,P,a)
        if hypstar(P,X)+hypstar(P,X1): continue
        st['N*']+=1
        for R2 in P.R:
            for g in R2:
                if g not in X: continue
                for h in set(eps(g)):
                    if not any(h in R for R in P.R if R!=R2): continue
                    y_=minus(g,h)
                    for C in set(R2):
                        if C==g or sum(C)!=sum(h): continue
                        Lr=list(R2);Lr.remove(g);Lr.remove(C);R4=T(Lr+[h,T(C+y_)])
                        if R4 not in P.R: st['R4 missing?!']+=1;continue
                        R2b,R4b=a[R2],a[R4]
                        d=sum(1 for q in R4b if q in X1)-sum(1 for q in R2b if q in X1)
                        pred=-1-(C in X)+(T(C+y_) in X)
                        st[(shape(g),len(y_),'pred',pred,'got',d)]+=1
                        cr=crossing(P,X1,R2b,R4b) or crossing(P,X1,R4b,R2b)
                        st[('B crossing',cr)]+=1
                        if d!=pred or not cr: viol.append((W,y,R2,R4,X,X1))
print(dict(st),'viol',len(viol),viol[:2])
