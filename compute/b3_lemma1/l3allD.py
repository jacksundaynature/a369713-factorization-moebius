# Independent all-D base check (author's own code) for the induction of ANS-154 sec. 4.3:
# for 14<=a<=32, every valid t, every D subset of W(t): status of tc(t,D) in {None,0,+}; key (kappa3(t), pattern(D)).
import sys
from itertools import product, combinations
from l3tc import tc, W, valid
def kap(t,c=3): p,q,r=t; return (min(p,c),min(q-p,c),min(r-q,c))
def reps(t,x):  # all deficit vectors d with sort(t-d)==x
    return frozenset(d for d in product((0,1),repeat=3) if tuple(sorted(t[i]-d[i] for i in range(3)))==x)
cls={}; npairs=0; incons=0; fail0=0
for a in range(14,33):
    for p in range(a+1):
        for q in range(p,a+1):
            r=a-p-q
            if r<q or not valid((p,q,r)): continue
            t=(p,q,r); Wt=sorted(W(t))
            for k in range(len(Wt)+1):
                for D in combinations(Wt,k):
                    v=tc(t,frozenset(D)); npairs+=1
                    s=None if v is None else (v>0)
                    if k==0 and v is None: fail0+=1
                    key=(kap(t),frozenset(reps(t,x) for x in D))
                    if key in cls and cls[key]!=s: incons+=1
                    cls.setdefault(key,s)
    print("a",a,"pairs so far",npairs,flush=True)
print("pairs",npairs,"classes",len(cls),"inconsistent",incons,"failures at D=empty",fail0)
