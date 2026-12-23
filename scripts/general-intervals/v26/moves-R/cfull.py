"""condition (c_full) of ANS-356 and the exact criterion there (given alpha, X, X'), tested directly: Example 4.1, Example 4.2, and Codex's counterexample"""
import pickle,time,sys
from combo import *
def cfull(S,S1,b):
    """k~l <=> b(k)~b(l) for all non-realizations: b maps the classes of non-realizations of S onto those of S1"""
    def cls(S,f=lambda x:x):
        d={}
        for k,v in S.val.items():
            if k not in S.real: d.setdefault(v,set()).add(f(k))
        return {frozenset(x) for x in d.values()}
    return cls(S,lambda k:b[k])==cls(S1)
def test(A,B,a):
    X0,X1,_=canon(A,B,a);X=maxopen(A,X0);Y=maxopen(B,X1);SA,SB=Sys(A,X),Sys(B,Y);b={SA.e[f]:SB.e[a[f]] for f in A.D}
    assert not hypstar(A,X) and not hypstar(B,Y)
    ok,U=bprime(SA,SB,b)
    if ok: # local maps are order isomorphisms, target units pairwise without overlap
        for V in (U,[b[u] for u in U]):
            assert not any(overlap(C,E) or C==E for i in range(len(V)) for j in range(i) for C in V[i] for E in V[j])
    return ok,cfull(SA,SB,b),len(X),len(Y),tuple(U) if ok else U
if __name__=='__main__':
    # counterexample: Phi must fail c_full
    P=Diag((27,30,30,33,33,37,37),(60,74,93));p,q,r=(27,33),(30,30),(37,37);S=Sys(P,frozenset({(30,30,33),(27,33,33)}))
    sw={p:r,r:p};b={}
    for k in S.D: b[k]=k if (p in k)==(r in k) else T(sw.get(g,g) for g in k)
    print('counterexample: unit',isunit(S,T((p,r))),'bijection',set(b.values())==S.D,'realizations fixed',all(b[R]==R for R in S.Rs),'c_full',cfull(S,S,b))
    A=Diag((27,30,30,33,33,37,37,37,37),(60,93,148));B=Diag((1,)*5+(6,8,8,10,10),(2,3,16,26))
    for a in isos(A,B): c=classify(A,B,a);print('4.1',c['N*'],c["B'"],test(A,B,a))
    L=pickle.load(open('L18.pkl','rb'));a,b=L[1][2][0][0],L[1][2][1][0];k=1000
    A=Diag([k*v for v in a[0]]+[1]*4+[10],[k*v for v in a[1]]+[14]);B=Diag([k*v for v in b[0]]+[1]*5+[10],[k*v for v in b[1]]+[2,13])
    I=isos(A,B,100);st=Counter()
    for x in I:
        c=classify(A,B,x);t=test(A,B,x);st[c['N*'],c["B'"],t]+=1
    print('4.2 isos',len(I));[print(k,v) for k,v in st.items()]
