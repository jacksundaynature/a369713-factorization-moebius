# Theorem W check on factors (connected xbar, incl. single blocks) of mass <= 7:
#  (i) all automorphisms monomial-induced iff ... (reported per hypothesis class)
#  (ii) isomorphisms between distinct factors both satisfying the hypothesis are induced.
import time, sys
from core import *
MAXM=int(sys.argv[1]) if len(sys.argv)>1 else 7
X={(3,),(4,),(5,),(2,1),(3,1),(4,1)}
t=time.time()
facs={}
for m in range(2,MAXM+1):
    for lam in partitions(m):
        for xb in nonunit_multisets_of_content(lam):
            if connected(xb): facs.setdefault(canon(xb),None)
facs=sorted(facs,key=lambda x:(sum(map(sum,x)),x))
print('factors of mass <=',MAXM,':',len(facs),' single blocks:',sum(1 for f in facs if len(f)==1))
hyp=lambda xb: all(shape(E) not in X for E in maximal_blocks(xb))
stats={}; fails=[]; info={}
for xb in facs:
    P=Poset(xb)
    order,gens=aut_group(P)
    ok=all(induced(P,P,g) for g in gens)
    h=hyp(xb)
    stats[(h,ok)]=stats.get((h,ok),0)+1
    if h!=True or not ok: pass
    if not ok: fails.append((h,xb,order))
    info[xb]=(P,h)
for k in sorted(stats): print('hypothesis holds:',k[0],' all Aut induced:',k[1],' count:',stats[k])
print('factors with non-induced automorphisms:')
for f in fails: print('  hyp',f[0],f[1],'|Aut|=',f[2])
# isomorphism classes
from collections import defaultdict
cls=defaultdict(list)
for xb,(P,h) in info.items(): cls[(len(P),tuple(sorted(P.rk)))].append(xb)
pairs=0; badpairs=[]; mixedpairs=[]
for key,lst in cls.items():
    for i in range(len(lst)):
        for j in range(i+1,len(lst)):
            a,b=lst[i],lst[j]; P,ha=info[a]; Q,hb=info[b]
            f=find_iso(P,Q)
            if f is None: continue
            if ha and hb:
                pairs+=1
                if not induced(P,Q,f): badpairs.append((a,b))
            else: mixedpairs.append((a,ha,b,hb,induced(P,Q,f)))
print('isomorphic pairs of distinct factors, both satisfying hypothesis:',pairs,' with non-induced iso:',badpairs)
print('isomorphic pairs with hypothesis failing on at least one side:',len(mixedpairs))
for r in mixedpairs: print('  ',r)
print('time',round(time.time()-t,1))
