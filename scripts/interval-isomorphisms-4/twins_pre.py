"""Twin pairs (p simple {D}, q non-simple, same lower covers) with D in {u^3, u^2 v, u^4} in [0,x] for x in R2-normal
form (pooled, connected), restricted to the 'precondition' of a minimal bad element: every monomial T in M(x) with
D | T has shape in X.  Compare up-set sizes |up(p)| vs |up(q)| and whether UC(p) = UC(q) (swap is an automorphism)."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos, fast_with_order, le
from collections import Counter, defaultdict
from nf import N, norm, shape, X
t0 = time.time()
pool = {}
for fn in sys.argv[1:]:
    for s, key in pickle.load(open(fn, 'rb')): pool[key] = s
stat = Counter(); ex = defaultdict(list)
nn = 0
for key in pool:
    bl = norm(list(key))
    if N(bl) != bl: continue
    nn += 1
    P = fast_with_order(bl)
    M = {m for e in P.elems for m in e}
    byLC = defaultdict(list)
    for i in range(P.n):
        if 2 <= P.rank[i] <= 3: byLC[tuple(sorted(P.dn[i]))].append(i)
    for L, ids in byLC.items():
        if len(ids) < 2: continue
        a, b = ids
        if len(P.elems[a]) > len(P.elems[b]): a, b = b, a
        D = P.elems[a][0]
        if shape(D) not in {(3,), (2, 1), (4,)}: continue
        if not all(shape(T) in X for T in M if le(D, T)): continue
        upa = sum(P.L[a]); upb = sum(P.L[b])
        eq = set(P.up[a]) == set(P.up[b])
        sgn = 'p>q' if upa > upb else 'p<q' if upa < upb else 'p=q'
        r = (shape(D), sgn, 'UCequal' if eq else 'UCdiff')
        stat[r] += 1
        if len(ex[r]) < 4: ex[r].append((key, P.elems[a], P.elems[b], upa, upb))
    del P
print('normal-form x', nn, '%.1fs' % (time.time() - t0))
for r in sorted(stat): print(r, stat[r])
for r in sorted(ex):
    print(r)
    for e in ex[r]: print('   ', e)
