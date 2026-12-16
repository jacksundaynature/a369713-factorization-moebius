import time
from core import *
t=time.time()
def V(lam): return Poset([tuple(lam)])
print('Bell', [len(V((1,)*n)) for n in range(2,8)])
print('p(n)', [len(V((n,))) for n in range(2,10)])
# covers vs pack on all V_lam, |lam|<=6
bad=0; tot=0
for m in range(2,7):
    for lam in partitions(m):
        P=V(lam)
        for i,z in enumerate(P.els):
            for j,w in enumerate(P.els):
                if P.rk[j]==P.rk[i]+1:
                    tot+=1
                    if pack(z,w)!=(i in P.down[j]): bad+=1
print('cover/pack mismatches',bad,'of',tot)
for lam in [(1,1,1,1),(4,),(5,),(2,1),(3,1),(2,2),(3,),(6,),(1,1,1,1,1),(2,1,1)]:
    print(lam, len(V(lam)), aut_group(V(lam))[0])
print('time',round(time.time()-t,1))
