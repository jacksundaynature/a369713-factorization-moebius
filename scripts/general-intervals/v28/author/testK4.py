"""moves.md, Theorem 33.20, on moves (R) whose own unit violates (K).  Start: census (N*) alpha: C->D, X'=empty.  U a unit of the rewritten system meeting eps(g), with another member; U'=image, two different pairs P,Q in U', P image of a member of eps(g), Q image of another member of U outside eps(g).
s = swap of P,Q in the families f|_{U'} (automorphism of the down-set of U' when P,Q lie in no other member; else skipped).  alpha' = s o alpha is a move (R) with unit U.  Checks: alpha' is a diagram isomorphism; it has the form (B') with closure units (formula, units, on all families)."""
import pickle,time,random
from combo import *
st=Counter();t0=time.time();S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(7).shuffle(S7)
for _,P_,res in S7:
    if time.time()-t0>50: break
    for k,v in res.items():
        if v==('gluing',) or v[0]==0: continue
        A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]])
        for a in isos(A,B,1):
          for C,D,b in ((A,B,a),(B,A,{y:x for x,y in a.items()})):
            X,X1,psi=canon(C,D,b)
            if X1 or not X or not all(shape(x) in('T2','T3a') for x in X) or hypstar(C,X): continue
            SX,S,S1=Sys(C,X),Sys(C,frozenset()),Sys(D,frozenset());done=0
            for U in allunits(SX):
                if done>=3: break
                for g in X:
                    inn=[e for e in set(eps(g)) if e in U];out=[e for e in set(U) if len(e)==2 and all(e not in eps(x) for x in X)]
                    if not inn or not out or U.count(inn[0])>1 or U.count(out[0])>1: continue
                    p,q=psi[inn[0]],psi[out[0]]
                    if any(contains(psi[m],z) and psi[m]!=z for m in U for z in (p,q)): st['skipped: pair inside another member']+=1;continue
                    sw={p:q,q:p};b2={f:T(sw.get(m,m) for m in h) for f,h in b.items()}
                    ok=all(h in D.D for h in b2.values()) and len(set(b2.values()))==len(b2)
                    if ok:
                        R1=set(D.R);ok=all((b2[f] in R1)==(f in set(C.R)) for f in C.R) and len({(C.val[f],D.val[b2[f]]) for f in C.D})==len(C.fib)==len(D.fib)
                    gs=[x for x in X if any(e in U for e in eps(x))];rest=Counter(U)
                    for x in gs: rest-=Counter(eps(x))
                    Ut=T(list(rest.elements())+gs);Vt=b2[Ut]
                    others=[(x,) for x in X if x not in gs]
                    sysA=[Ut]+others;sysB=[b2[u] for u in sysA]
                    un=all(isunit(S,u) for u in sysA) and all(isunit(S1,u) for u in sysB)
                    form=True
                    for f in C.D:
                        parts=[restr(f,u) for u in sysA];ker=[m for m in f if not any(contains(E,m) for u in sysA for E in u)]
                        if T(sum((b2[z] for z in parts if z),())+tuple(psi[m] for m in ker))!=b2[f]: form=False;break
                    st['partial eps' if len(inn)<len(set(eps(g))) else 'full eps','common' if all(g in R for R in C.R) else 'not common','isomorphism',ok,'closures units',un,'formula',form]+=1;done+=1
for k,v in sorted(st.items(),key=str): print(k,v)
