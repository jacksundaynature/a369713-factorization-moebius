"""Last clause of the first version of Proposition 36.8 (1) of moves.md, see 36.9 ("m is a class of every realization"): search g=uuuv common, {abx,cd} <-> {cdx,ab}, a+b=c+d, sum(abx)=sum(g)."""
import random
from crit import *
random.seed(1);n=0;found=[]
for _ in range(20000):
    u,v,a,b,c=(random.randint(3,60) for _ in range(5));d=a+b-c;x=3*u+v-a-b
    if min(d,x)<1 or len({u,v,a,b,c,d,x})<7: continue
    try: A=Diag(T([u,u,u,v,a,b,c,d,x]),T([3*u+v,3*u+v,a+b]))
    except Exception: continue
    g=T((u,u,u,v));X=frozenset({(u,u,u),g})
    if len(A.R)<2 or not all(g in R for R in A.R) or any(len(C)<2 for R in A.R for C in R) or hypstar(A,X): continue
    try: B=Diag(T([u]*4+[v,a,b,c,d,x]),T([2*u,2*u+v,3*u+v,a+b]))
    except Exception: continue
    n+=1;al={f:eX(f,X) for f in A.D}
    if set(al.values())!=set(B.D) or len(set(al.values()))!=len(A.D): continue
    if not all({al[y] for y in lcov(f)}==set(lcov(al[f])) for f in A.D): continue
    if {frozenset(al[f] for f in F) for F in A.fib.values()}!={frozenset(F) for F in B.fib.values()}: continue
    m=T((a,b,x));found.append((sum(A.W),A.W,A.y,A.R,B.W,B.y,B.R,m,sum(m),sum(g),[m in R for R in A.R],len(A.D),len(B.D)))
print('tested',n,'counterexamples',sum(not all(f[10]) for f in found),'of',len(found));print(min(found) if found else None)
