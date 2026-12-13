import sys, time
from poset import *
from homology import *
for a in range(2, 7):
    for sup in [True, False]:
        if not sup and a > 5: continue
        t=time.time()
        P = V_poset(a, 3, support=sup)
        n = len(P.E)
        bot = P.idx[tuple(sorted([(1,0)]*a+[(0,1)]*3))]
        top = P.idx[((a,3),)]
        inner = [i for i in range(n) if i not in (bot, top)]
        res = {p: reduced_betti(inner, P.up, p) for p in (2, 3, 32003)}
        print(a, 'S' if sup else 'V', n, res, round(time.time()-t,1), flush=True)
