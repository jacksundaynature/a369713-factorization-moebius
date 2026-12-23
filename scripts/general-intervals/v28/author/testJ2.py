"""moves.md, Lemma 33.12 (unique sources) on census expansions (N*): a member occurring in e_X(R), e_X(S) has the same source. Also (*) for T2,T3a,T4a. Control: X' nonempty."""
import pickle,time
from combo import *
st=Counter();t0=time.time()
for g,P,res in reversed(pickle.load(open('../../v27/census/stage2.pkl','rb'))):
    if time.time()-t0>50: st['stopped']+=1;break
    for k,v in res.items():
        if v==('gluing',) or v[0]==0: continue
        A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);st['pairs']+=1
        for a in isos(A,B,6):
            for C,D,b in ((A,B,a),(B,A,{y:x for x,y in a.items()})):
                X,X1,psi=canon(C,D,b)
                if not X or not all(shape(x) for x in X|X1) or hypstar(C,X)+hypstar(D,X1): continue
                src={}
                for R in C.R:
                    for c in R:
                        for m in (eps(c) if c in X else [c]): src.setdefault(m,set()).add(c)
                star=not any(overlap(x,c) for x in X if shape(x)!='T3b' for R in C.R if x not in R or 1 for c in R if c!=x and any(x in S for S in C.R))
                st['X1 empty' if not X1 else 'X1 nonempty','principle',all(len(s)==1 for s in src.values()),'(*)',star,'shapes',tuple(sorted({shape(x) for x in X}))]+=1
for k,v in sorted(st.items(),key=str): print(k,v)
