from core import *
X={(3,),(4,),(5,),(2,1),(3,1),(4,1)}
hyp=lambda xb: all(shape(E) not in X for E in maximal_blocks(xb))
facs=set()
for m in range(2,9):
    for lam in partitions(m):
        for xb in nonunit_multisets_of_content(lam):
            if connected(xb): facs.add(canon(xb))
facs=[f for f in facs if hyp(f)]
Ps={f:Poset(f) for f in facs}
fl=sorted(facs)
for i in range(len(fl)):
    for j in range(i+1,len(fl)):
        P,Q=Ps[fl[i]],Ps[fl[j]]
        if len(P)==len(Q):
            f=find_iso(P,Q)
            if f: print(fl[i],fl[j],'induced',induced(P,Q,f))
