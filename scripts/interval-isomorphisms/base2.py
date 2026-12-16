"""Rule II base cases: all isomorphisms Phi0: [0,{T}] -> [0,{u^2,T-u}], and which are s-equivariant (s=uv):
Phi0(w+s) = Phi0(w)+s whenever w+s in domain, and the same for the inverse."""
import sys
sys.path.insert(0, '../REQ-257')
from lib import *
def all_isos(P, Q):
    n = P.n; res = []
    if n != Q.n: return res
    rk = lambda p, i: p.rank[i]
    order = sorted(range(n), key=lambda i: P.rank[i])
    f = {}; used = set()
    def ok(i, j):
        if P.rank[i] - min(P.rank) != Q.rank[j] - min(Q.rank): return False
        for a, b in f.items():
            if P.L[a][i] != Q.L[b][j] or P.L[i][a] != Q.L[j][b]: return False
        return True
    def rec(k):
        if k == n: res.append(dict(f)); return
        i = order[k]
        for j in range(n):
            if j not in used and ok(i, j):
                f[i] = j; used.add(j); rec(k + 1); del f[i]; used.discard(j)
    rec(0); return res
def show(e): return '{' + ','.join(mono(m) for m in e) + '}'
def mono(m):
    s = ''
    for c, x in zip('uv', m):
        if x: s += c + (str(x) if x > 1 else '')
    return s
for T in [(3, 0), (4, 0), (3, 1), (4, 1)]:
    Y = [(2, 0), (T[0] - 1, T[1])]
    P, Q = lower_pos([T]), lower_pos(Y)
    isos = all_isos(P, Q)
    s = (1, 1)
    def equiv(f, A, B):
        idxA = {e: i for i, e in enumerate(A.elems)}; idxB = {e: i for i, e in enumerate(B.elems)}
        for i, e in enumerate(A.elems):
            e2 = tuple(sorted(e + (s,)))
            if e2 in idxA:
                img = B.elems[f[idxA[e2]]]; want = tuple(sorted(B.elems[f[i]] + (s,)))
                if img != want: return False
        return True
    good = []
    for f in isos:
        finv = {j: i for i, j in f.items()}
        if equiv(f, P, Q) and equiv(finv, Q, P): good.append(f)
    print('T =', mono(T), ' |V(T)| =', P.n, ' isos:', len(isos), ' s-equivariant:', len(good))
    if good:
        f = good[0]
        print('   ', '; '.join(show(P.elems[i]) + '->' + show(Q.elems[f[i]]) for i in range(P.n) if P.elems[i] != Q.elems[f[i]]))
