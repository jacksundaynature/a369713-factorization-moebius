import sys
from explore1 import *
# features: U, o1..o4 separately
def run(lo, hi, sel):
    for Om in range(lo, hi+1):
        for lam in partitions(Om):
            if max(lam) < 3 or len(lam) == 1: continue
            if max(lam) >= 6 and sorted(lam)[-2] <= 2: continue
            f = features(lam)
            big = {}; non = {}
            for c, d in f.items():
                k = kind(c, lam)
                v = sel(d)
                (big if k == 'S3' else non if k == 'N' else {}).setdefault(v, []).append(c)
            coll = [(big[v], non[v], v) for v in big if v in non]
            if coll: print(Om, lam, coll[:2], flush=True)
sels = {
 'U,o1,o2': lambda d: (d['U'], d['outs'][:2]),
 'U,o2': lambda d: (d['U'], d['outs'][1]),
 'o1,o2,o3': lambda d: d['outs'][:3],
 'U,o1,o2,o3': lambda d: (d['U'], d['outs'][:3]),
}
for name in sys.argv[3].split(';'):
    print('==', name); run(int(sys.argv[1]), int(sys.argv[2]), sels[name])
