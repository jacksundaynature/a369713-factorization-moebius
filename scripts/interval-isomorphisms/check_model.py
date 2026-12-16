# sanity: model posets == V_lambda lower intervals (REQ-257 vposet) for all components mass<=MAXN
import sys, pickle, time
sys.path.insert(0, '../REQ-257')
from vposet import isomorphic, Poset
from rule import lower_poset
from lib import *
MAXN = int(sys.argv[1]); t0 = time.time()
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
fs = sorted({f for key in reps for f in key if f[0] == 'C' and sum(map(sum, f[1])) <= MAXN})
bad = 0
for f in fs:
    x0 = [tuple(b) for b in f[1]]
    d = len(x0[0]); lam = [sum(b[i] for b in x0) for i in range(d)]
    order = sorted([i for i in range(d) if lam[i]], key=lambda i: -lam[i])
    x = [tuple(b[i] for i in order) for b in x0]
    P = lower_pos(x)
    Q = lower_poset(x)
    # direct identification: map V element -> its nonunit blocks
    E = {tuple(sorted(b for b in e if sum(b) >= 2)) for e in Q.elems}
    ok = (E == set(P.elems))
    if ok:
        idx = {e: i for i, e in enumerate(P.elems)}
        for i, e in enumerate(Q.elems):
            ke = tuple(sorted(b for b in e if sum(b) >= 2))
            ups = sorted(idx[tuple(sorted(b for b in Q.elems[j] if sum(b) >= 2))] for j in Q.up[i])
            if ups != sorted(P.up[idx[ke]]): ok = False; break
    if not ok: bad += 1; print('MISMATCH', f)
print('components', len(fs), 'mismatch', bad, 'time %.1f' % (time.time() - t0))
