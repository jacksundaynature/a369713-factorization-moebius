# rule II sharpness: blocks T=u^k v^e (k=3..6) in components of mass<=MAXN, with and without condition C_u<=1
import sys, pickle, time
sys.path.insert(0, '../REQ-257')
from vposet import Poset, isomorphic
from lib import *
MAXN = int(sys.argv[1]); t0 = time.time()
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
F = sorted({f for key in reps for f in key if f[0] == 'C' and sum(map(sum, f[1])) <= MAXN})
def vp(x):
    p = FastPos(x); q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
from collections import Counter
stat = Counter(); ex = {}
for f in F:
    bl = [tuple(b) for b in f[1]]; d = len(bl[0])
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        for u in range(d):
            k = T[u]
            if k < 2: continue
            others = [c for c in range(d) if c != u and T[c]]
            if not (len(others) == 0 or (len(others) == 1 and T[others[0]] == 1)): continue
            cond = all(C[u] <= 1 for C in R)
            u2 = tuple(2 if c == u else 0 for c in range(d))
            Tm = tuple(T[c] - (c == u) for c in range(d))
            P, Q = vp(bl), vp(R + [u2, Tm])
            iso = P.n == Q.n and isomorphic(P, Q)
            key = (k, len(others), cond, iso); stat[key] += 1
            ex.setdefault(key, (f, u))
for k in sorted(stat): print('k=%d v=%d cond=%s iso=%s : %d   e.g. %s' % (k + (stat[k],) + (ex[k],)))
print('time %.1f' % (time.time() - t0))
