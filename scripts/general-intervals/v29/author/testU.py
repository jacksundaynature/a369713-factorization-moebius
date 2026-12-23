"""A test of the analogue of moves.md, Theorem 34.12, for moves with units (Open, item 1; not proved in Section 34).  Census moves (N*) alpha: C->D with X,X' nonempty (T2/T3a) and (Q).  U a unit of the rewritten system of X
containing a member of eps(g) and another pair member outside eps(X); U'=alpha(U) a unit of the rewritten system of X' with no member in eps(X') (Q_U).
alpha' = (swap of two pairs P,Q of U') o alpha  is a move (R) with the unit U.  Check: alpha' is a diagram isomorphism, and a single (B') [bprime on ordinary systems].
usage testU.py seed"""
import pickle,time,random,sys
from combo import *
st=Counter();t0=time.time();S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(int(sys.argv[1])).shuffle(S7);ex=None
for _,P_,res in S7:
    if time.time()-t0>52: break
    for k,v in res.items():
        if v==('gluing',) or v[0]==0: continue
        A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]])
        for a in isos(A,B,3):
          for C,D,b in ((A,B,a),(B,A,{y:x for x,y in a.items()})):
            X,X1,psi=canon(C,D,b)
            if not X or not X1 or not all(shape(x) in('T2','T3a') for x in X|X1) or hypstar(C,X)+hypstar(D,X1): continue
            eX_={m for x in X for m in eps(x)};eX1={m for x in X1 for m in eps(x)}
            if any(psi.get(m) in eX1 for m in eX_): st['Q fails']+=1;continue
            if not isform(C,D,b,X,X1,psi): continue
            SX,SX1=Sys(C,X),Sys(D,X1);S0,S1=Sys(C,frozenset()),Sys(D,frozenset());st['moves with Q']+=1;done=0
            for U in allunits(SX):
                if done>=3: break
                if not set(U)&eX_ : continue
                U1=T(psi[m] for m in U)
                if set(U1)&eX1 or not isunit(SX1,U1): st['U1 not unit or meets eps(X1)']+=1;continue
                inn=[m for m in set(U) if m in eX_];out=[m for m in set(U) if len(m)==2 and m not in eX_]
                if not out or U.count(inn[0])>1 or U.count(out[0])>1: continue
                p,q=psi[inn[0]],psi[out[0]]
                if any(contains(psi[m],z) and psi[m]!=z for m in U for z in (p,q)): continue
                sw={p:q,q:p}
                b2={f:cX(T(sw.get(m,m) if any(m==z for z in U1) else m for m in eX(T(psi[h] for h in eX(f,X)),())),X1) for f in C.D}
                # swap acts inside e_X'(D) on the members of U1, then decode
                R1=set(D.R);iso=all(h in D.D for h in b2.values()) and len(set(b2.values()))==len(b2) and all((b2[f] in R1)==(f in set(C.R)) for f in C.D)
                if iso: iso=len({(C.val[f],D.val[b2[f]]) for f in C.D})==len(C.fib)==len(D.fib) and all({b2[h] for h in lcov(f) if h in C.D}=={h for h in lcov(b2[f]) if h in D.D} for f in C.D)
                if not iso: st['swap not an isomorphism']+=1;continue
                r=classify(C,D,b2);ok=r["B'"];info=r.get('info');done+=1;st['alpha\' is (N*)',r['N*']]+=1
                st['alpha\' iso, single (B\')',ok,'g common',all(any(x in R for R in C.R) and all(x in R for R in C.R) for x in X if any(m in U for m in eps(x)))]+=1
                if not ok and ex is None: ex=(C.W,C.y,D.W,D.y,sorted(X),sorted(X1),U,U1,p,q,info)
for k,v in sorted(st.items(),key=str): print(v,k)
print(ex)
