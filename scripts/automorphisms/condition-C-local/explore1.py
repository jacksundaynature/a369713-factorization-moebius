import sys, itertools
from poset import *
from collections import Counter, defaultdict

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for p in partitions(n-k, k): yield (k,) + p

def adj(c, d):
    return c != d and bool(lowercovers(c) & lowercovers(d))

def features(lam):
    lam = tuple(lam); Om = sum(lam)
    allE = F(lam)
    bycard = defaultdict(list)
    for x in allE: bycard[len(x)].append(x)
    cs = coatoms(lam)
    lc = {c: lowercovers(c) for c in cs}
    feats = {}
    for c in cs:
        U = all(d == c or (lc[c] & lc[d]) for d in cs)
        dn = down(c)
        outs = tuple(sum(1 for x in bycard[Om-k] if x not in dn) for k in range(1, 5))
        prof = tuple(sum(1 for x in dn if len(x) == k) for k in range(1, Om+1))
        L = len(lc[c])
        ups = tuple(sorted(len(upcovers(w)) for w in lc[c]))
        deg = sum(1 for d in cs if d != c and (lc[c] & lc[d]))
        feats[c] = dict(U=U, outs=outs, prof=prof, L=L, ups=ups, deg=deg)
    return feats

def kind(c, lam):
    # 'S3' singleton with exponent>=3, 'S' small singleton, 'N' nonsingleton
    for i, b in enumerate(c):
        if sum(b) == 1:
            j = b.index(1)
            return 'S3' if lam[j] >= 3 else 'S'
    return 'N'

def check(lam, keys):
    f = features(lam)
    big = defaultdict(list); non = defaultdict(list)
    for c, d in f.items():
        k = kind(c, lam); v = tuple(d[x] for x in keys)
        if k == 'S3': big[v].append(c)
        elif k == 'N': non[v].append(c)
    coll = [(v, big[v], non[v]) for v in big if v in non]
    return coll, f

if __name__ == '__main__':
    keys = sys.argv[1].split(',')
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for Om in range(lo, hi+1):
        for lam in partitions(Om):
            if max(lam) < 3: continue
            if len(lam) > 1 and max(lam) >= 6 and sorted(lam)[-2] <= 2: continue  # done in Lean
            coll, f = check(lam, keys)
            tag = 'OK' if not coll else 'COLL'
            print(Om, lam, tag, [(b, n) for v, b, n in coll][:3], flush=True)
