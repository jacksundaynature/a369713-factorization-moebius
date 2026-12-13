import sys, time, smodel
from whitney import Whitney
a = int(sys.argv[1])
for p in [2, 3, 32003]:
    t = time.time()
    W = Whitney(a, p)
    bad = []
    for x in W.E:
        R = W.rk[x]
        if R < 2: continue
        h = W.complex_below(x)
        exp = {R-1: W.dimK(x)} if W.dimK(x) else {}
        if h != exp: bad.append((smodel.name(x), h, W.dimK(x)))
    print('p', p, 'elements', len(W.E), 'non-CM lower intervals:', bad[:10], len(bad), round(time.time()-t, 1), flush=True)
