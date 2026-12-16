"""Theorem W check: for every factor of mass <= MAXN whose maximal blocks avoid the shapes
X = {(3),(4),(5),(2,1),(3,1),(4,1)}, |Aut [0,x]| equals the number of monomial-induced automorphisms.
Also the converse direction for factors with a maximal block in X (how often extra automorphisms appear)."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259')
from vposet import refine, partitions
from lib import fast_with_order, le
from typeI import find_psi
from collections import defaultdict
MAXN = int(sys.argv[1]); LIMIT = int(sys.argv[2]); t0 = time.time()
X = {(3,), (4,), (5,), (2, 1), (3, 1), (4, 1)}
def shape(v): return tuple(sorted((c for c in v if c), reverse=True))
def count_aut(P):
    """plain backtracking over Hasse-diagram automorphisms, candidates restricted to equal stable WL colour"""
    n = P.n
    col = refine(P.up, P.dn, [(r,) for r in P.rank])
    order = sorted(range(n), key=lambda i: (P.rank[i], i))
    upS = [set(u) for u in P.up]; dnS = [set(d) for d in P.dn]
    f = [None] * n; used = [False] * n; cnt = [0]
    def rec(k):
        if k == n: cnt[0] += 1; return
        i = order[k]
        for j in range(n):
            if used[j] or col[j] != col[i]: continue
            ok = True
            for a in P.dn[i]:
                if f[a] is not None and f[a] not in dnS[j]: ok = False; break
            if ok:
                for a in P.up[i]:
                    if f[a] is not None and f[a] not in upS[j]: ok = False; break
            if not ok: continue
            f[i] = j; used[j] = True; rec(k + 1); f[i] = None; used[j] = False
    rec(0); return cnt[0]
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
F = sorted({f for key in reps for f in key if f[0] == 'C' and sum(map(sum, f[1])) <= MAXN})
F += [('V', lam) for n in range(2, MAXN + 1) for lam in partitions(n)]
res = defaultdict(lambda: [0, 0, []])
for f in F:
    bl = [tuple(f[1])] if f[0] == 'V' else [tuple(b) for b in f[1]]
    maxb = [b for b in bl if not any(b != c and le(b, c) for c in bl)]
    inX = any(shape(b) in X for b in maxb)
    P = fast_with_order(bl)
    if P.n > LIMIT: continue
    a = count_aut(P)
    m = len(find_psi(bl, bl, P, P, want_all=True))
    k = (inX, a == m); res[k][0] += 1
    if a != m: res[k][2].append((f, a, m))
for k, v in sorted(res.items()):
    print('maximal block in X:', k[0], ' |Aut| == #monomial-induced:', k[1], ' count:', v[0], ' examples:', v[2][:6])
print('time %.1f' % (time.time() - t0))
