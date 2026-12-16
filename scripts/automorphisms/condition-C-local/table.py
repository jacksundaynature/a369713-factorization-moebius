from explore1 import *
from univ import universal
import sys
def depthcount(f):
    o = f['outs']
    for j, v in enumerate(o):
        if v: return (j+1, v)
    return (None, 0)
def outs_full(c, lam):
    Om = sum(lam); dn = down(c)
    cnt = Counter(Om - len(x) for x in F(lam) if x not in dn)
    return tuple(cnt.get(j, 0) for j in range(1, Om))
for Om in range(6, int(sys.argv[1])+1):
    for lam in partitions(Om):
        if max(lam) < 3 or len(lam) == 1: continue
        if max(lam) >= 6 and sorted(lam)[-2] <= 2: continue
        f = features(lam)
        rows = []
        for c in coatoms(lam):
            k = kind(c, lam)
            if k == 'S3' or (k == 'N' and f[c]['U']):
                o = outs_full(c, lam)
                d = next((j+1, v) for j, v in enumerate(o) if v) if any(o) else None
                rows.append((k, c, d, f[c]['ups'].count(2), o))
        print(Om, lam)
        for r in rows: print('   ', *r)
