import sys, time
from bh import run_x, mu
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for f in range(min(n,m),0,-1):
        for r in parts(n-f,f): yield (f,)+r
k=int(sys.argv[1]); t0=time.time()
Scrit=0; S=0; bad=0; maxm=(0,None); maxd=(0,None)
for x in parts(k):
    if len(x)==1: continue
    c,sg,trees,md=run_x(x)
    m=mu(x); S+=abs(m); Scrit+=c
    if sg!=m: bad+=1; print("MISMATCH",x,sg,m)
    if trees:
        mm=max(trees.values())
        if mm>maxm[0]: maxm=(mm,x)
    if md>maxd[0]: maxd=(md,x)
print(k,"Scrit",Scrit,"S",S,"ratio %.3f"%(Scrit/S),"maxm",maxm,"maxdesc",maxd,"bad",bad,"%.0fs"%(time.time()-t0),flush=True)
