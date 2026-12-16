from explore1 import *
from univ import universal
import sys
def Dinv(c):
    dn = down(c)
    cnt = 0
    for w in dn:
        if len(w) == 4:
            ups = [y for y in upcovers(w) if y in dn]
            if len(ups) == 2: cnt += 1
    return cnt
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for Om in range(lo, hi+1):
    for lam in partitions(Om):
        if max(lam) < 3 or len(lam) == 1: continue
        if max(lam) >= 6 and sorted(lam)[-2] <= 2: continue
        S = {}; N = {}
        for c in coatoms(lam):
            k = kind(c, lam)
            if k == 'S3': S[c] = Dinv(c)
            elif k == 'N' and universal(c, lam): N[c] = Dinv(c)
        coll = [(s, t) for s in S for t in N if S[s] == N[t]]
        mx = max(S.values()); mn = min(N.values())
        print(Om, lam, 'maxS', mx, 'minN', mn, 'COLL' if coll else ('' if mx < mn else 'nonsep-order'), coll[:3], flush=True)
