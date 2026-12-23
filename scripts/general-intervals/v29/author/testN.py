"""moves.md, 34.14 to 34.16: does the unit sum depend on R?  census moves (N*), both directions.
(i) two-sided: replace expansion h in X by the unit {h} (h only in some realizations): X-{h}, unit {h}->eps image; check move (R) data
    [admissible, (B') of the two rewritten systems].  The unit sum is [h in R]: not constant.
(ii) intrinsic part: N = groups of X in no unit U of A with alpha(U) a unit of B; N' likewise. Is |N&R|-|N'&R'| constant?
usage testN.py seed 1|2 (|X1|>0 or X1 empty)"""
import pickle,time,random,sys
from combo import *
random.seed(int(sys.argv[1]));two=sys.argv[2]=='2'
st=Counter();t0=time.time();ex=None;ex2=None
S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
for _,P,res in S7:
    if time.time()-t0>55: st['stopped']+=1;break
    for k,v in res.items():
        if v==('gluing',) or v[0]==0: continue
        A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);st['pairs']+=1
        for a in isos(A,B,2):
            for C,D,b in ((A,B,a),(B,A,{y:x for x,y in a.items()})):
                X,X1,psi=canon(C,D,b)
                if not X or bool(X1)!=two or not all(shape(x) in('T2','T3a') for x in X|X1) or hypstar(C,X)+hypstar(D,X1): continue
                st['moves']+=1
                S0,S1=Sys(C,frozenset()),Sys(D,frozenset());ib={y:x for x,y in b.items()}
                us=[U for U in allunits(S0) if b[U] in S1.D and isunit(S1,b[U])]
                N={g for g in X if not any(g in U for U in us)};N1={h for h in X1 if not any(h in b[U] for U in us)}
                w={sum(g in R for g in N)-sum(h in b[R] for h in N1) for R in C.R}
                st['intrinsic','N',len(N)>0,"N'",len(N1)>0,'values',len(w)]+=1
                if len(w)>1 and (ex2 is None or len(C.D)<ex2[0]): ex2=(len(C.D),C.W,C.y,D.W,D.y,sorted(X),sorted(X1),sorted(N),sorted(N1),C.R,[b[R] for R in C.R])
                for h in X:
                    if (h,) not in us or all(h in R for R in C.R): continue
                    if two and any(m in {q for z in X1 for q in eps(z)} for m in b[(h,)]): st['image meets eps(X1)']+=1;continue
                    Y=X-{h}
                    SX,SX1=Sys(C,Y),Sys(D,X1);b2={SX.e[f]:SX1.e[b[f]] for f in C.D}
                    V=b2[(h,)]
                    ok=not hypstar(C,Y) and isunit(SX,(h,)) and isunit(SX1,V) and bprime(SX,SX1,b2)
                    st['(R) with X-h and unit {h}',bool(ok and ok[0]),'units used',len(ok[1]) if ok else None]+=1
                    if ok and ok[0] and Y and (ex is None or len(C.D)<ex[0]): ex=(len(C.D),C.W,C.y,D.W,D.y,'X',sorted(Y),"X'",sorted(X1),'unit',ok[1],V,C.R,[b[R] for R in C.R])
for k,v in sorted(st.items(),key=str): print(v,k)
print('smallest (R):',ex);print('smallest intrinsic non-constant:',ex2)
