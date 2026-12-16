# Theorem C base (|B|<=5, all multi-monomial xbar of rank <=4) and |B|=6 (A)-candidates {D,G}
import time
from core import *
t=time.time()
# all multi-monomial xbar of rank r <= 4 up to recolouring
cands={}
for m in range(4,9):
    for lam in partitions(m):
        for xb in nonunit_multisets_of_content(lam):
            if len(xb)>=2 and rank(xb)<=4:
                cands.setdefault(canon(xb),None)
print('multi-monomial xbar of rank<=4 up to recolouring:',len(cands))
byrank={}
for xb in cands:
    P=Poset(xb); byrank.setdefault(rank(xb),[]).append((xb,P))
for m in range(2,6):
    for lam in partitions(m):
        VB=Poset([tuple(lam)])
        partners=[xb for xb,P in byrank.get(m-1,[]) if len(P)==len(VB) and find_iso(VB,P) is not None]
        print(lam,'|V_B|=',len(VB),'partners:',partners)
# |B|=6: every shape, every colour q; and all {D,G} with deg D=2, shape(G)=shape(B/q)
print('--- |B| = 6 ---')
def Dlist(k):
    # all degree-2 monomials over k colours + 2 new colours
    K=k+2; out=[]
    for a in range(K):
        for b in range(a,K):
            e=[0]*K; e[a]+=1; e[b]+=1; out.append(tuple(e))
    return out
for lam in partitions(6):
    VB=Poset([tuple(lam)])
    needA=[]
    for q in range(len(lam)):
        mu=tuple(sorted([lam[i]-(i==q) for i in range(len(lam)) if lam[i]-(i==q)>0],reverse=True))
        if mu!=(4,1): needA.append(mu)
    line=f'{lam} |V_B|={len(VB)} colours whose B/q is not (4,1): {needA}'
    # exhaustive: every shape G of degree 5 (not only shape(B/q))
    hits=[]; eq=[]
    for g in partitions(5):
        G=tuple(g)+(0,0)
        for D in Dlist(len(g)):
            xb=tuple(sorted([G,D]))
            P=Poset(xb)
            if len(P)==len(VB):
                iso=find_iso(VB,P) is not None
                eq.append((canon(xb),iso))
                if iso: hits.append(canon(xb))
    print(line,' equal-size {D,G}:',sorted(set(eq)),' iso:',hits)
print('time',round(time.time()-t,1))
