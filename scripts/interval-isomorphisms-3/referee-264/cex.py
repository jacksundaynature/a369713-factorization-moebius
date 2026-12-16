"""Referee checks of ANS-263 Proposition 1 and the other examples, from the definition (multiset partitions)."""
import sys, time
from collections import defaultdict
from lib264 import *

t0 = time.time()
# colours a,b,c = 0,1,2
x = [(0, 0, 2), (0, 2, 2), (1, 0, 1), (1, 1, 1)]   # c^2, b^2c^2, ac, abc
y = [(0, 0, 2), (0, 2, 2), (1, 1, 0), (1, 1, 1)]   # c^2, b^2c^2, ab, abc
Ex, dx, ux = down_set(x); Ey, dy, uy = down_set(y)
print('Prop 1: |[0,x]| =', len(Ex), ' |[0,y]| =', len(Ey))

# explicit bijection: psi = (ab <-> ac) on non-unit blocks, units refilled
AB, AC = (1, 1, 0), (1, 0, 1)
def psi(m): return AC if m == AB else AB if m == AC else m
Sy = add_all(y)
def phi(z):
    nu = [psi(b) for b in z if deg(b) >= 2]
    s = add_all(nu) if nu else (0, 0, 0)
    rest = sub(Sy, s)
    assert min(rest) >= 0
    units = [tuple(int(c == k) for c in range(3)) for k in range(3) for _ in range(rest[k])]
    return tuple(sorted(nu + units))
img = [phi(z) for z in Ex]
setY = set(Ey)
print('  phi maps into [0,y]:', all(w in setY for w in img), ' injective:', len(set(img)) == len(Ex))
bad = 0; npairs = 0; nle = 0
for i, z in enumerate(Ex):
    for j, w in enumerate(Ex):
        a = refines(z, w); b = refines(img[i], img[j]); npairs += 1; nle += a
        if a != b: bad += 1
print('  all ordered pairs checked:', npairs, ' relations z<=w:', nle, ' mismatches:', bad)
# the order computed by refines must agree with the transitive closure of the binary-split covers
def closure_le(E, down):
    n = len(E); below = [None] * n
    order = sorted(range(n), key=lambda i: len(E[i]), reverse=True)  # more blocks = lower
    for i in order:
        s = {i}
        for k in down[i]: s |= below[k]
        below[i] = s
    return below
bel = closure_le(Ex, dx)
print('  refines() agrees with closure of covers:', all((i in bel[j]) == refines(Ex[i], Ex[j]) for i in range(len(Ex)) for j in range(len(Ex))))
print('  Hasse-diagram isomorphism test (independent search):', isomorphic((dx, ux), (dy, uy)))
print('  canon(x) != canon(y):', canon(x) != canon(y))

# ---------------------------------------------------------------- the 4 rules (+ colour renaming) as moves
def r3_moves(bl):
    d = len(bl[0]) + 1; bl = pad(bl, d); out = set()
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        sh = {m for m in submonos(T, 2) if any(le(m, C) for C in R)}
        for u in range(d):
            for v in range(u + 1, d):
                if T[u] == T[v]: continue
                sw = lambda m: tuple(m[v] if c == u else m[u] if c == v else m[c] for c in range(d))
                T2 = sw(T)
                sh2 = {m for m in submonos(T2, 2) if any(le(m, C) for C in R)}
                if sh2 == sh and all(sw(m) == m for m in sh):
                    out.add(canon(R + [T2]))
    return out
def r2_moves(bl):
    d = len(bl[0]); out = set()
    for t, u in splittable(bl): out.add(canon(split(bl, t, u)))
    for i, A in enumerate(bl):        # inverse: merge u^2 into T = u^j v^e (j in {2,3}) -> u^{j+1} v^e
        if sorted(A) != sorted([2] + [0] * (d - 1)): continue
        u = A.index(2)
        for j, T in enumerate(bl):
            if j == i or T[u] not in (2, 3): continue
            oth = [c for c in range(d) if c != u and T[c]]
            if len(oth) > 1 or (oth and T[oth[0]] != 1): continue
            R = [b for k, b in enumerate(bl) if k not in (i, j)]
            if any(C[u] >= 2 for C in R): continue
            out.add(canon(R + [tuple(T[c] + (c == u) for c in range(d))]))
    return out
def prod_moves(bl):
    d = len(bl[0]); out = set()
    for t in iso21(bl):               # u^2 v (isolated) -> u^2, uv
        T = bl[t]; u = T.index(2); v = T.index(1)
        out.add(canon(bl[:t] + bl[t + 1:] + [tuple(2 * (c == u) for c in range(d)), tuple(int(c in (u, v)) for c in range(d))]))
    iso = lambda k, L: all(sum(min(p, q) for p, q in zip(L[k], C)) < 2 for j, C in enumerate(L) if j != k)
    for i, A in enumerate(bl):        # isolated u^2 and isolated uv -> u^2 v (must be isolated afterwards)
        if sorted(A) != sorted([2] + [0] * (d - 1)) or not iso(i, bl): continue
        u = A.index(2)
        for j, B in enumerate(bl):
            if j == i or B[u] != 1 or deg(B) != 2 or not iso(j, bl): continue
            new = [b for k, b in enumerate(bl) if k not in (i, j)] + [add(A, sub(B, tuple(int(c == u) for c in range(d))))]
            if iso(len(new) - 1, new): out.add(canon(new))
    return out
def orbit(bl, limit=10000):
    s = canon(bl); seen = {s}; st = [s]; i3 = False
    while st and len(seen) < limit:
        z = list(st.pop())
        if all(deg(b) <= 3 for b in z): i3 = True
        for w in r3_moves(z) | r2_moves(z) | prod_moves(z):
            if w not in seen: seen.add(w); st.append(w)
    return seen, i3
for name, bl in [('x', x), ('y', y)]:
    orb, i3 = orbit(bl)
    print('  orbit of %s under R2 (both ways), R3 (incl. a fresh colour), product (both ways):' % name, len(orb), 'element(s); I3 ever applicable:', i3)
print('  connected:', connected(x), connected(y))

# ---------------------------------------------------------------- other examples of ANS-263
ex2 = ([(0, 0, 0, 2), (0, 0, 1, 1), (0, 1, 1, 1), (1, 1, 0, 2)], [(0, 0, 0, 2), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 1, 2)])
# mass 13: {u^2 v p, u^2 q, u v w, u w t} vs {u v^2 p, v^2 q, u v w, u w t}; colours u v p q w t
ex1 = ([(2, 1, 1, 0, 0, 0), (2, 0, 0, 1, 0, 0), (1, 1, 0, 0, 1, 0), (1, 0, 0, 0, 1, 1)],
       [(1, 2, 1, 0, 0, 0), (0, 2, 0, 1, 0, 0), (1, 1, 0, 0, 1, 0), (1, 0, 0, 0, 1, 1)])
for name, (a, b) in [('ex2 (4 colours, mass 11)', ex2), ('ex1 (mass 13)', ex1)]:
    Ea, da, ua = down_set(a); Eb, db, ub = down_set(b)
    oa, ia = orbit(a); ob, ib = orbit(b)
    print(name, ': sizes', len(Ea), len(Eb), ' isomorphic:', isomorphic((da, ua), (db, ub)),
          ' monomial-induced psi:', bool(find_psi(a, b)), ' orbits:', len(oa), len(ob), ' I3:', ia or ib, ' distinct:', canon(a) != canon(b))
print('psi for Prop 1 found by search:', [{k: v for k, v in p.items() if k != v} for p in find_psi(x, y, want_all=True)])

# ---------------------------------------------------------------- local automorphisms
print('local automorphisms (all / monomial-induced):')
for B in [(2, 1), (3, 1), (4,), (5,), (2, 2), (3,), (1, 1, 1), (4, 1), (2, 1, 1)]:
    E, dn, upp = down_set([B])
    print('  ', B, '|V| =', len(E), ' Aut =', len(find_isos((dn, upp), (dn, upp), want_all=True)), ' monomial =', len(find_psi([B], [B], want_all=True)))
for bl in [[(0, 1, 2), (1, 0, 2)], [(0, 2), (1, 2)], [(1, 1), (1, 3)], [(0, 2), (1, 2), (3, 1)]]:
    E, dn, upp = down_set(bl)
    print('  ', bl, '|V| =', len(E), ' Aut =', len(find_isos((dn, upp), (dn, upp), want_all=True)), ' monomial =', len(find_psi(bl, bl, want_all=True)))
print('%.1fs' % (time.time() - t0))
