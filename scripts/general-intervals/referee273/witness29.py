"""Check the 29-element example of ANS-273 Section 2.2 and the example of Section 2.1."""
import time
from collections import Counter
from core273 import *

T0 = time.time()


def v(*xs):
    return [(x,) for x in xs]


def show(g):
    return ''.join(str(x[0]) for x in g)


def analyse(name, W, y):
    P = Interval(v(*W), v(*y), 1)
    print('==', name, 'W', W, 'y', y)
    print('sumfree', P.sumfree, 'reduced', P.reduced, 'value_injective', P.value_injective())
    print('realizations', [[show(cl) for cl in R] for R in P.reals])
    print('M', sorted(show(g) for g in P.M), 'sums', sorted({vsum(g, 1)[0] for g in P.M}))
    print('size', P.size(), 'rank_sizes', P.rank_sizes(), 'covers', sum(len(u) for u in P.up))
    auts = isomorphisms(P, P)
    sp = [t for t in auts if psi_of_iso(P, P, t) is not None]
    loc_iso = [t for t in sp if is_local(P, P, psi_of_iso(P, P, t))]
    direct = local_gluings_direct(P, P)
    print('automorphisms', len(auts), 'simple_preserving', len(sp), 'local(via iso)', len(loc_iso),
          'local(direct psi search)', len(direct))
    # realization-preserving among simple-preserving
    rp = 0
    for t in sp:
        psi = psi_of_iso(P, P, t)
        R = {key(cl for cl in r if len(cl) >= 2) for r in P.reals}
        if {key(psi[g] for g in r) for r in R} == R:
            rp += 1
    print('simple_preserving_and_realization_preserving', rp)
    # group structure: element orders
    n = P.size()

    def order(t):
        k, cur = 1, t
        while cur != tuple(range(n)):
            cur = tuple(t[i] for i in cur)
            k += 1
        return k
    print('element_orders', sorted(Counter(order(t) for t in auts).items()))
    print('splittings(P1,P2)', splittings(P))
    return P, auts


P, auts = analyse('2.2 witness', [1, 2, 3, 4, 4, 6, 6], [5, 7, 14])
# coatoms and their lower-cover counts
top = P.size() - 1
co = [i for i in range(P.size()) if P.rank[i] == 3]
print('coatoms', [(P.elems[i], len(P.dn[i])) for i in co])
# proper part components after deleting bottom, top and the 6-lower-cover coatom
z = [i for i in co if len(P.dn[i]) == 6]
print('z', [P.elems[i] for i in z])
rest = set(range(P.size())) - {0, top} - set(z)
adj = {i: (P.up[i] | P.dn[i]) & rest for i in rest}
comp, seen = [], set()
for i in rest:
    if i in seen:
        continue
    st, cc = [i], set()
    while st:
        a = st.pop()
        if a in cc:
            continue
        cc.add(a)
        st += list(adj[a] - cc)
    seen |= cc
    comp.append(len(cc))
print('components_after_deleting_bottom_top_z', sorted(comp))
# all rank-3 subintervals [x, x'] with rk x' - rk x = 3: sizes


def below(i):
    out, st = set(), [i]
    while st:
        a = st.pop()
        if a in out:
            continue
        out.add(a)
        st += list(P.dn[a])
    return out


def above(i):
    out, st = set(), [i]
    while st:
        a = st.pop()
        if a in out:
            continue
        out.add(a)
        st += list(P.up[a])
    return out


sizes = Counter()
for a in range(P.size()):
    for b in range(P.size()):
        if P.rank[b] - P.rank[a] == 3 and b in above(a):
            sizes[len(above(a) & below(b))] += 1
print('rank3_subinterval_sizes', sorted(sizes.items()))
# the explicit non-local automorphism of the report: exchange P=14 and R=26 in copy one
nonsimple = [t for t in auts if psi_of_iso(P, P, t) is None]
print('non_simple_preserving_automorphisms', len(nonsimple))

analyse('2.1 example', [1, 3, 3, 3, 5], [6, 9])
print('SECONDS', round(time.time() - T0, 3))
