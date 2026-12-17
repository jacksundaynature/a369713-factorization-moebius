from sconj3 import *
from sconj2 import conj_equiv
u=(1,0); v=(0,1)
A=Interval([u]*4+[v]*2+[(0,2),(0,2),(0,3)],[(3,1),(0,4),(1,4)])
B=Interval([u]*5+[v]*2+[(0,2),(0,2),(0,3)],[(2,0),(2,1),(0,4),(1,4)])
for nm,I in [('A',A),('B',B)]:
    print(nm,'weakSF',hyp_weak(I),'strongSF',hyp_strong(I),'fixed',fixed_groups(I),'rewrite',find_rewrite(I))
for sp in (False,True):
    DA=conj_data2(A,'P',sp); DB=conj_data2(B,'P',sp)
    print("S'" if sp else "S", [len(d[1].M) for d in DA],[len(d[1].M) for d in DB],'equiv',conj_equiv(DA,DB))
print(REWRITE_LOG, SANITY)

from pc_summary import summary, summary2
summary("test87.py")
summary2("test87.py")
