"""moves.md, Lemma 33.17 and Theorem 33.20.  mode L seed: random pairs; V = union of blocks (units / single pairs) with (U1): is (U2) automatic?  Also V={tt,ttt}.
mode C: census (N*) with X'=empty (T2,T3a,T4a); every unit U of the rewritten system with a member of some eps(g) and not equal to eps(g) or one member: closure in A and image in B units?"""
import sys,random,time,pickle
from itertools import combinations
from combo import *
from testU2lib import U1
st=Counter();ex=[];t0=time.time()
if sys.argv[1]=='L':
    rng=random.Random(int(sys.argv[2]))
    while time.time()-t0<50:
        n=rng.randint(7,11);vals=rng.sample(range(2,30),rng.randint(2,7));W=T(rng.choice(vals) for _ in range(n));L=list(W);rng.shuffle(L)
        k=rng.randint(3,4);cuts=sorted(rng.sample(range(1,n),k-1));pt=[L[i:j] for i,j in zip([0]+cuts,cuts+[n])]
        if any(len(p)<2 for p in pt): continue
        try: P=Diag(W,T(sum(p) for p in pt))
        except NotFaithful: continue
        if len(P.R)<2 or len(P.D)>1200: continue
        st['pairs']+=1;S=Sys(P,frozenset());us=set(allunits(S));R0=P.R
        for R in R0:
            for r in range(2,len(R)+1):
                for V in {T(x) for x in combinations(R,r)}:
                    if not U1(P,V): continue
                    # can V be written as a disjoint union of >=2 blocks?
                    def split(v):
                        if not v: return True
                        f=v[0]
                        for q in range(0,len(v)):
                            for rest in combinations(range(1,len(v)),q):
                                b=T([f]+[v[i] for i in rest])
                                if b==T(V): continue
                                if (b in us or (len(b)==1 and len(b[0])==2)) and split([v[i] for i in range(1,len(v)) if i not in rest]): return True
                        return False
                    com=all(not Counter(V)-Counter(Q) for Q in R0)
                    ok=V in us
                    if split(list(V)): st['blocks','common' if com else 'not common','whole' if len(V)==len(R) else 'part','U2',ok]+=1
                    elif len(V)==2 and len(V[0])==2 and len(set(V[0]+V[1]))==1 and len(V[1])==3: st['tt,ttt','common' if com else 'not common','U2',ok]+=1
else:
    for g,P,res in pickle.load(open('../../v27/census/stage2.pkl','rb')):
        if time.time()-t0>50: st['stopped']+=1;break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);st['pairs']+=1
            for a in isos(A,B,2):
              for C,D,b in ((A,B,a),(B,A,{y:x for x,y in a.items()})):
                X,X1,psi=canon(C,D,b)
                if X1 or not X or not all(shape(x) in('T2','T3a','T4a') for x in X) or hypstar(C,X): continue
                SX,S,S1=Sys(C,X),Sys(C,frozenset()),Sys(D,frozenset());st['moves']+=1
                for U in allunits(SX):
                    gs=[g for g in X if any(e in U for e in eps(g))]
                    if not gs: continue
                    rest=Counter(U)
                    for g in gs: rest-=Counter(eps(g))
                    if not rest and len(gs)==1: continue
                    V=T(list(rest.elements())+gs);partial=any(Counter(eps(g))-Counter(U) for g in gs)
                    com=all(not Counter(V)-Counter(R) for R in C.R)
                    st['K fails','partial eps' if partial else 'full eps','common' if com else 'not common','closure unit in A',isunit(S,V),'image unit in B',isunit(S1,b[V])]+=1
for k,v in sorted(st.items(),key=str): print(k,v)
