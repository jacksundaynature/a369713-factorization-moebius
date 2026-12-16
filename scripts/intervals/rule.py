# Rule R test: x = {a^2} + {B} + R with B_a>=2  vs  x' = {B+a} + R
import pickle, sys
from vposet import *
from collections import Counter
from itertools import combinations
Vup={}
def lower_poset(blocks):
    d=len(blocks[0]); lam=[sum(b[i] for b in blocks) for i in range(d)]
    order=sorted([i for i in range(d) if lam[i]],key=lambda i:-lam[i])
    x=tuple(sorted(tuple(b[i] for i in order) for b in blocks)); lamt=tuple(lam[i] for i in order)
    if lamt not in Vup:
        up=build_up(bottom_of(lamt)); Vup[lamt]=(up,down_covers(up))
    up,dn=Vup[lamt]; D=lower_interval(x,dn)
    return Poset(list(D),{e:up[e] for e in D})
if __name__=='__main__':
    MAXN=int(sys.argv[1]); res=Counter(); fails=[]
    seen=set()
    for n in range(3,MAXN+1):
      for lam in partitions(n):
        up,_=(build_up(bottom_of(lam)),None)
        for x in up:
            x=list(x)
            for i,A in enumerate(x):
                if sum(A)!=2 or max(A)!=2: continue
                a=A.index(2)
                for j,B in enumerate(x):
                    if j==i or B[a]<2: continue
                    R=[x[k] for k in range(len(x)) if k not in (i,j) and sum(x[k])>=2]
                    key=(tuple(sorted(R)),B,a)
                    if key in seen: continue
                    seen.add(key)
                    Bp=tuple(v+(1 if t==a else 0) for t,v in enumerate(B))
                    P=lower_poset([A,B]+R); Q=lower_poset([Bp]+R)
                    ok=P.n==Q.n and isomorphic(P,Q)
                    # feature: how many blocks of R have a-mult >=2 ; >=1
                    f=(sum(1 for r in R if r[a]>=2), sum(1 for r in R if r[a]==1), sum(1 for r in R if sum(min(p,q) for p,q in zip(r,B))>=2))
                    res[(ok,f)]+=1
                    if not ok and len(fails)<6: fails.append((A,B,R))
    for k in sorted(res): print(k,res[k])
    print(fails)
