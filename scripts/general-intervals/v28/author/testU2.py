"""moves.md, Lemma 33.17 and Theorem 33.20.
mode L seed : random reduced sum-free pairs; submultisets {P,Q} of two pairs with (U1): is (U2) automatic?  Same count for one class aab / aaa.
mode C      : census isomorphisms (N*) with X'=empty, X nonempty: (*) no other class overlaps a g in X; units {g} and (B')."""
import sys,random,time,pickle
from itertools import combinations
from combo import *
st=Counter();t0=time.time();ex=[]
def U1(P,U):
    c=Counter(U)
    for R in P.R:
        r=Counter(R)
        if not c-r:
            if any(overlap(C,E) for C in (r-c).elements() for E in U): return False
        elif any(overlap(C,E) for C in R for E in U): return False
    return True
if sys.argv[1]=='L':
    rng=random.Random(int(sys.argv[2]))
    while time.time()-t0<50:
        n=rng.randint(7,10);vals=rng.sample(range(2,30),rng.randint(3,7));W=T(rng.choice(vals) for _ in range(n));L=list(W);rng.shuffle(L)
        k=rng.randint(3,4);cuts=sorted(rng.sample(range(1,n),k-1));pt=[L[i:j] for i,j in zip([0]+cuts,cuts+[n])]
        if any(len(p)<2 for p in pt): continue
        try: P=Diag(W,T(sum(p) for p in pt))
        except NotFaithful: continue
        if len(P.R)<2 or len(P.D)>1500: continue
        st['pairs']+=1;S=Sys(P,frozenset())
        c2={T(x) for R in P.R for x in combinations(R,2) if len(x[0])==len(x[1])==2};c1={(g,) for R in P.R for g in R if shape(g) in('T2','T3a')}
        for U in c2|c1:
            if not U1(P,U): continue
            com=all(not Counter(U)-Counter(R) for R in P.R);k=('two pairs'+(' equal' if len(set(U))==1 else '')) if len(U)==2 else shape(U[0])
            ok=isunit(S,U);st[k,'common' if com else 'not common','U2',ok]+=1
            if not ok and len(ex)<3: ex.append((P.W,P.y,U))
else:
    for g,P,res in pickle.load(open('../../v27/census/stage2.pkl','rb')):
        if time.time()-t0>55: st['stopped']+=1;break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);st['pairs']+=1
            for a in isos(A,B,6):
              for (C,D,b) in ((A,B,a),(B,A,{y:x for x,y in a.items()})):
                X,X1,psi=canon(C,D,b)
                if X1 or not X or not all(shape(x) for x in X) or hypstar(C,X): continue
                star=not any(overlap(x,c) for x in X for R in C.R for c in R if c!=x)
                sh=tuple(sorted(shape(x) for x in X));S=Sys(C,frozenset());S1=Sys(D,frozenset())
                direct=all(isunit(S,(x,)) for x in X) and all(isunit(S1,b[(x,)]) for x in X)
                com=all(x in R for x in X for R in C.R)
                st[sh,'(*)',star,'units {g}',direct,'common',com,"B'",bprime(S,S1,b)[0]]+=1
for k,v in st.items(): print(k,v)
print(ex)
