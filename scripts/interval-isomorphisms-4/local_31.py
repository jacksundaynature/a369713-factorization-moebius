"""Step 2 (finite check): for t = {u^3 v, u^2} and t = {u^4 v, u^2} (and controls), list every element t' of the
nonunit model (up to colours) with [0,t] = [0,t'], enumerate all isomorphisms f: [0,t] -> [0,t'] and report whether
some f sends the simple element {D} (D = u^3 v resp. u^4 v) to a non-simple element.
Completeness of the partner list: an isomorphism preserves rank and the number of atoms; atoms of [0,t'] are the
distinct degree-2 monomials dividing monomials of t', every colour of t' occurs in one of them, so
#colours <= 2 * #atoms; all multisets of nonunit monomials of the given rank in that many colours are enumerated."""
import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from itertools import product
from vposet import refine
from lib import FastPos
from rules import canon
def auts_iso(P, Q, cap=100000):
    """all isomorphisms P -> Q (Hasse diagrams), by backtracking on joint WL colours"""
    n = P.n
    if Q.n != n: return []
    up = P.up + [[j + n for j in l] for l in Q.up]; dn = P.dn + [[j + n for j in l] for l in Q.dn]
    col = refine(up, dn, [(r,) for r in P.rank] + [(r,) for r in Q.rank])
    if sorted(col[:n]) != sorted(col[n:]): return []
    order = sorted(range(n), key=lambda i: (P.rank[i], i))
    upS = [set(u) for u in Q.up]; dnS = [set(d) for d in Q.dn]
    f = [None] * n; used = [False] * n; out = []
    def rec(k):
        if len(out) >= cap: return
        if k == n: out.append(list(f)); return
        i = order[k]
        for j in range(n):
            if used[j] or col[n + j] != col[i]: continue
            if any(f[a] is not None and f[a] not in dnS[j] for a in P.dn[i]): continue
            if any(f[a] is not None and f[a] not in upS[j] for a in P.up[i]): continue
            f[i] = j; used[j] = True; rec(k + 1); f[i] = None; used[j] = False
    rec(0); return out
def elements_of_rank(r, C):
    monos = sorted([m for m in product(range(r + 2), repeat=C) if 2 <= sum(m) <= r + 1], key=lambda m: (sum(m), m))
    out = set()
    def rec(start, left, cur):
        if left == 0:
            if all(any(m[c] for m in cur) for c in range(C)): out.add(canon(list(cur)))
            return
        for i in range(start, len(monos)):
            d = sum(monos[i]) - 1
            if d <= left: rec(i, left - d, cur + [monos[i]])
    rec(0, r, []); return out
def run(t, D, Dlist=None):
    t = [tuple(b) for b in t]; P = FastPos(t); r = max(P.rank)
    atoms = sum(1 for e in P.elems if P.rank[P.elems.index(e)] == 1)
    iD = P.elems.index((tuple(D),))
    cands = set()
    for C in range(1, 2 * atoms + 1): cands |= elements_of_rank(r, C)
    partners = 0; bad = []
    for tp in cands:
        Q = FastPos([tuple(b) for b in tp])
        if Q.n != P.n or sum(1 for k in Q.rank if k == 1) != atoms: continue
        F = auts_iso(P, Q)
        if not F: continue
        partners += 1
        nb = sum(1 for f in F if len(Q.elems[f[iD]]) != 1)
        if nb: bad.append((tp, nb, len(F), sorted({Q.elems[f[iD]] for f in F})))
    print('t =', t, 'D =', D, '|[0,t]| =', P.n, 'rank', r, 'atoms', atoms, 'candidates', len(cands), 'partners', partners)
    print('   isomorphisms sending {D} to a non-simple element:', bad if bad else 'none')
    for D2 in (Dlist or []):
        i2 = P.elems.index((tuple(D2),)); bad2 = []
        for tp in cands:
            Q = FastPos([tuple(b) for b in tp])
            if Q.n != P.n: continue
            F = auts_iso(P, Q)
            nb = sum(1 for f in F if len(Q.elems[f[i2]]) != 1)
            if nb: bad2.append((tp, nb, len(F)))
        print('   isomorphisms sending {%s} to a non-simple element:' % (D2,), bad2 if bad2 else 'none')
if __name__ == "__main__": run([(3, 1), (2, 0)], (3, 1), [(2, 1), (3, 0)])
if __name__ == "__main__": run([(4, 1), (2, 0)], (4, 1), [(2, 1), (3, 0), (4, 0), (3, 1)])
if __name__ == "__main__": run([(3, 1)], (3, 1), [(2, 1)])      # control: R2 base, expected bad
if __name__ == "__main__": run([(4, 1)], (4, 1))      # control
if __name__ == "__main__": run([(4, 0), (2, 0)], (4, 0))  # control: twin swap expected
