"""(2b) data: for x in R2-normal form (pooled, |[0,x]| <= LIMIT), enumerate Aut[0,x] (cap CAP) and check
  (T) every element p that alpha moves across the simple/non-simple divide lies in a twin pair {p, q}
      (same lower covers) with alpha(p) in the image twin pair, and UC(p) = UC(q) (so the transposition (p q) is an
      automorphism);
  (G) after composing alpha with the product of those transpositions it maps simples to simples.
Since all isomorphisms [0,x] -> [0,y] are Psi o alpha with Psi monomial-induced (conjecture N, checked in check.py),
(T)/(G) for automorphisms is the iso-level statement in this range."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from vposet import refine
from lib import FastPos
from collections import Counter, defaultdict
from nf import N, norm, shape, X
LIMIT = int(sys.argv[1]); CAP = int(sys.argv[2]); t0 = time.time()
def auts(P):
    n = P.n
    col = refine(P.up, P.dn, [(r,) for r in P.rank])
    order = sorted(range(n), key=lambda i: (P.rank[i], i))
    upS = [set(u) for u in P.up]; dnS = [set(d) for d in P.dn]
    f = [None] * n; used = [False] * n; out = []
    def rec(k):
        if len(out) >= CAP: return
        if k == n: out.append(list(f)); return
        i = order[k]
        for j in range(n):
            if used[j] or col[j] != col[i]: continue
            if any(f[a] is not None and f[a] not in dnS[j] for a in P.dn[i]): continue
            if any(f[a] is not None and f[a] not in upS[j] for a in P.up[i]): continue
            f[i] = j; used[j] = True; rec(k + 1); f[i] = None; used[j] = False
    rec(0); return out
pool = {}
for fn in sys.argv[3:]:
    for s, key in pickle.load(open(fn, 'rb')): pool[key] = s
st = Counter(); bad_ex = []
for key in sorted(pool, key=lambda k: pool[k]):
    if pool[key] > LIMIT: continue
    bl = norm(list(key))
    if N(bl) != bl: continue
    P = FastPos(bl); simple = [len(e) == 1 for e in P.elems]
    twin = {}
    byLC = defaultdict(list)
    for i in range(P.n):
        if P.rank[i] >= 2: byLC[tuple(sorted(P.dn[i]))].append(i)
    for ids in byLC.values():
        if len(ids) == 2: twin[ids[0]] = ids[1]; twin[ids[1]] = ids[0]
    A = auts(P); st['x'] += 1; st['auts'] += len(A); st['capped'] += len(A) >= CAP
    idx = {e: k for k, e in enumerate(P.elems)}; upS = [set(u) for u in P.up]
    for a in A:
        badp = [i for i in range(P.n) if simple[i] != simple[a[i]]]
        if not badp: st['good auts'] += 1; continue
        st['bad auts'] += 1
        for i in badp:
            if simple[i]: st['bad simple ' + str(shape(P.elems[i][0])) + ' rank %d' % P.rank[i]] += 1
        # twin rule: psi(D) = monomial of the simple member of the twin pair containing alpha({D})
        psi = {}; ok = True
        for i in range(P.n):
            if not simple[i]: continue
            j = a[i]
            if not simple[j]:
                if j not in twin or not simple[twin[j]]: ok = False; st['FAIL no simple twin'] += 1; break
                j = twin[j]
            psi[P.elems[i][0]] = P.elems[j][0]
        if ok and len(set(psi.values())) != len(psi): ok = False; st['FAIL psi not injective'] += 1
        if ok:
            img = []
            for e in P.elems:
                f = tuple(sorted(psi[m] for m in e))
                if f not in idx: ok = False; break
                img.append(idx[f])
            if ok and (len(set(img)) != P.n or any({img[j] for j in P.up[i]} != upS[img[i]] for i in range(P.n))): ok = False
            if not ok: st['FAIL twin-rule psi not an automorphism'] += 1
        if ok: st['bad auts whose twin-rule psi is a monomial-induced automorphism'] += 1
        if len(bad_ex) < 40: bad_ex.append((ok, key, [(P.elems[i], P.elems[a[i]]) for i in badp if simple[i]]))
print(dict(st), '%.1fs' % (time.time() - t0))
for e in bad_ex: print('  ', e)
