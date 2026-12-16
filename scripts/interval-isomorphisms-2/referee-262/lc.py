# Lemma LC: inside each V_lam (|lam|<=8), no two non-simple elements share their set of lower covers.
# Also: the numeric inequalities used for |B|>=7 (u^n case).
import time
from core import *
t=time.time()
tot=0; bad=[]; mixed=set()
for m in range(2,9):
    for lam in partitions(m):
        P=Poset([tuple(lam)])
        seen={}
        for i,z in enumerate(P.els):
            if rank(z)==0: continue
            key=frozenset(P.els[j] for j in P.down[i])
            assert key==frozenset(lower_covers(z))
            seen.setdefault(key,[]).append(z)
            tot+=1
        for key,zs in seen.items():
            ns=[z for z in zs if len(z)>=2]
            if len(ns)>=2: bad.append((lam,ns))
            if len(zs)>=2:
                mixed.add(tuple(sorted(canon(z) for z in zs)))
print('elements of rank>=1 checked:',tot,' non-simple collisions:',len(bad),bad[:5])
print('collision classes (up to recolouring of the pair):',len(mixed))
print('kinds (#monomials of each member):',sorted(set(tuple(sorted(len(z) for z in g)) for g in mixed)))
print('examples:',sorted(mixed)[:6])
# partitions numbers
N=300; p=[1]+[0]*N
for k in range(1,N+1):
    for n in range(k,N+1): p[n]+=p[n-k]
print('n>=7 with p(n)==2p(n-1)-p(n-3):',[n for n in range(7,N+1) if p[n]==2*p[n-1]-p[n-3]])
print('n in 3..N with p(n)>=2p(n-1):',[n for n in range(3,N+1) if p[n]>=2*p[n-1]])
print('time',round(time.time()-t,1))
