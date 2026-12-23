"""moves.md, Theorem 35.11: a move (R) with X,X' of shapes T2/T3a and (Q_U) is a single (B').
(Q_U): (i) no kernel member of an expansion for X is mapped by psi to a member of an expansion for X';
(ii) no unit pair (U,U') with U containing a member of an expansion for X and U' one for X'.
Random small pairs, all automorphisms (cap 8), all admissible T2/T3a sets X,X' with a presentation (R); count presentations with units.
usage testW.py seed [C]   (C: census pairs, both directions)"""
import time,random,sys,pickle
from combo import *
from testP import adm
st=Counter();t0=time.time();ex=[]
def run(A,B,isoN):
    _,XA=adm(A);_,XB=adm(B)
    if len(XA)>12 or len(XB)>12: st['skipped']+=1;return
    XA=[X for X in XA if all(shape(g) in('T2','T3a') for g in X)];XB=[X for X in XB if all(shape(g) in('T2','T3a') for g in X)]
    SA={X:Sys(A,X) for X in XA};SB={X:Sys(B,X) for X in XB};e0=frozenset();st['pairs']+=1
    for a in isos(A,B,isoN):
        single=bprime(SA[e0],SB[e0],a)[0];st['maps']+=1
        for X in XA:
            for Y in XB:
                if not X and not Y: continue
                b={SA[X].e[f]:SB[Y].e[a[f]] for f in A.D};ok,U=bprime(SA[X],SB[Y],b)
                if not ok: continue
                eX_={m for g in X for m in eps(g)};eY={m for g in Y for m in eps(g)}
                inU=lambda m,L:any(contains(E,m) for V in L for E in V)
                U1=[b[V] for V in U]
                qi=not any(not inU(m,U) and len(b[(m,)])==1 and b[(m,)][0] in eY for m in eX_ if (m,) in b)
                qii=not any(set(V)&eX_ and set(b[V])&eY for V in U)
                meet=any(set(V)&eX_ or set(b[V])&eY for V in U)
                key=('units',bool(U),'a unit meets an expansion',meet,'X,X\' both nonempty',bool(X) and bool(Y),'Q_U',qi and qii,'single (B\')',single)
                st[key]+=1
                if qi and qii and not single: ex.append((len(A.D),A.W,A.y,B.W,B.y,sorted(X),sorted(Y),U))
if len(sys.argv)>2:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(int(sys.argv[1])).shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>50: break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]]);run(A,B,3);run(B,A,3)
else:
    random.seed(int(sys.argv[1]))
    while time.time()-t0<50:
        vals=random.sample(range(1,14),random.randint(2,4))
        L=[random.choice(vals) for _ in range(random.randint(6,9))];random.shuffle(L);cl=[];i=0
        while i<len(L): n=random.choice((2,2,3,3,4));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2 or len(cl)<2: continue
        try: P=Diag(T(L),T(sum(c) for c in cl))
        except Exception: continue
        if len(P.R)<2 or any(sum(g) in P.W for g in P.M) or len(P.D)>150: continue
        run(P,P,8)
for k,v in sorted(st.items(),key=str): print(v,k)
print('counterexamples',len(ex));[print(e) for e in ex[:5]]
