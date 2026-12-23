"""Lemma 4.1 for isomorphisms down R -> down R' with R' != R (formal families), including the pure-square control."""
import sys
from collections import Counter
from lem41 import down,lcovers,T
def poset(R):
    D=down(R);N=sorted(D,key=lambda z:(sum(len(g)-1 for g in z),z));idx={z:i for i,z in enumerate(N)}
    lc=[[idx[w] for w in lcovers(z)] for z in N];uc=[[] for _ in N]
    for i,L in enumerate(lc):
        for j in L: uc[j].append(i)
    return N,idx,lc,uc
def isos(R,R2,limit=200):
    A=poset(R);B=poset(R2)
    if len(A[0])!=len(B[0]): return A,B,[]
    res=[]
    def ref(a,b):
        while True:
            fa=[(a[i],T(sorted(a[j] for j in A[2][i])),T(sorted(a[j] for j in A[3][i]))) for i in range(len(a))]
            fb=[(b[i],T(sorted(b[j] for j in B[2][i])),T(sorted(b[j] for j in B[3][i]))) for i in range(len(b))]
            if Counter(fa)!=Counter(fb): return None,None
            ks={k:n for n,k in enumerate(sorted(set(fa)))};na=[ks[k] for k in fa];nb=[ks[k] for k in fb]
            if len(set(na))==len(set(a)): return na,nb
            a,b=na,nb
    def search(a,b):
        if a is None or len(res)>=limit: return
        if len(set(a))==len(a):
            m={i:b.index(a[i]) for i in range(len(a))}
            if all(T(sorted(m[j] for j in A[2][i]))==T(sorted(B[2][m[i]])) for i in range(len(a))): res.append(m)
            return
        cl=Counter(a);k=min((v for v in cl if cl[v]>1),key=lambda v:cl[v]);i=a.index(k)
        for j in [j for j in range(len(b)) if b[j]==k]:
            x=list(a);y_=list(b);x[i]=y_[j]=max(a)+1;search(*ref(x,y_))
    search(*ref([0]*len(A[0]),[0]*len(B[0])));return A,B,res
def test(J,c,H,R2,name):
    J=T(J);cJ=T(J+(c,));R=T([J,cJ]+[T(h) for h in H]);f=T([J,J]+[T(h) for h in H]);R2=T(T(g) for g in R2)
    A,B,res=isos(R,R2);ok=0;bad=[]
    for m in res:
        g=B[0][m[A[1][f]]]
        good=any(Counter(g)==Counter(R2)-Counter([Tq])+Counter([Q]) for Tq in set(R2) for Q in set(R2) if len(Tq)==len(Q)+1 and not Counter(Q)-Counter(Tq))
        ok+=good
        if not good: bad.append(g)
    print(name,'->',R2,'isomorphisms',len(res),'Lemma 4.1 form',ok,'failures',len(bad),bad[:2])
test((1,1),2,[],[(1,1,1,2)],'control {aa,aab}')
test((11,13),12,[(8,14),(12,14),(12,16)],[(1,2),(1,2,3),(4,4),(5,6),(7,8)],'195')
test((11,13),12,[(8,14),(12,14),(12,16)],[(1,2),(1,2,3),(4,5),(3,6),(3,7)],'195 (shared letter kept)')
test((31,40,49),60,[(44,1000),(60,1002),(60,1004),(76,975)],[(1,2,3),(1,2,3,4),(5,5),(4,6),(4,7),(8,8)],'9.2 R_K')
test((5,5,7),6,[(1,2),(6,3)],[(1,1,3),(1,1,3,2),(4,4),(2,5)],'J=aab')
