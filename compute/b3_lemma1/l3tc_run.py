import sys, time
import l3tc
from l3tc import tc, valid, W, memo
N=int(sys.argv[1]); fails=[]; t0=time.time()
for a in range(3,N+1):
    for p in range(0,a+1):
        for q in range(p,a+1):
            r=a-p-q
            if r<q or not valid((p,q,r)): continue
            if tc((p,q,r),frozenset()) is None: fails.append((p,q,r))
print("N",N,"fails",len(fails),fails[:10],"memo",len(memo),"time %.0fs"%(time.time()-t0))
# type stability: class of (t,D) (None/0/pos) as a function of kappa3(t) and D as deficit patterns
def kap(t): p,q,r=t; return (min(p,3),min(q-p,3),min(r-q,3))
def dpat(t,D): return frozenset(tuple(t[i]-x for i,x in enumerate(sorted(x))) if False else tuple(sorted(x)) for x in D)
cls={}; bad=0
for (t,D),v in memo.items():
    if sum(t)<14: continue
    k=(kap(t),frozenset(tuple(t[i]-x[i] for i in range(3)) for x in D))
    c=None if v is None else (v>0)
    if k in cls and cls[k]!=c: bad+=1
    cls.setdefault(k,c)
print("type classes (a>=14):",len(cls),"inconsistent:",bad)
