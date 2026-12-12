# all-D type-consistency check using the author's l3tc.tc (read-only import), keyed as in l3tc_run.py
import sys
from itertools import combinations
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import l3tc
A0, A1 = int(sys.argv[1]), int(sys.argv[2])
def kap(t): p,q,r=t; return (min(p,3),min(q-p,3),min(r-q,3))
cls = {}; bad = 0; n = 0
for a in range(A0, A1+1):
    for p in range(a+1):
        for q in range(p, a+1):
            r = a-p-q
            if r < q or not l3tc.valid((p,q,r)): continue
            t = (p,q,r); Wt = sorted(l3tc.W(t))
            for k in range(len(Wt)+1):
                for D in combinations(Wt, k):
                    D = frozenset(D); v = l3tc.tc(t, D); n += 1
                    key = (kap(t), frozenset(tuple(t[i]-x[i] for i in range(3)) for x in D))
                    c = None if v is None else (v > 0)
                    if key in cls and cls[key] != c:
                        bad += 1
                        if bad <= 5: print("INCONSISTENT", t, sorted(D), c, cls[key])
                    cls.setdefault(key, c)
print(f"l3tc all-D for {A0}<=a<={A1}: {n} pairs, {len(cls)} classes, inconsistencies {bad}")
