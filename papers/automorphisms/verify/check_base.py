"""check_base: the starting point of the induction (Section 7 of the paper) and
the small exceptions (Theorem 1.1(b)).

For every shape of mass 1..6 (1+2+3+5+7+11 = 29 shapes):
  (a) |Aut(V_lambda)| by exact enumeration of all automorphisms
      (common.all_automorphisms) and, independently of the search, the upper
      bound common.aut_upper_bound; both must agree.
  (b) the image of G_lambda: every colour permutation induces an automorphism,
      and the number of distinct induced permutations is recorded.
  (c) Aut = image of G_lambda exactly except for the five shapes
      (1,1), (2,1), (3,1), (4), (5); for these the expected orders are
      Aut = 1, 2, 2, 2, 4 and the image has order 1; G_(1,1) has order 2
      (non-faithful).  For (5) every non-identity automorphism is an
      involution, so Aut(V_(5)) = (Z/2)^2.  The moved elements are recorded.
  (d) H1(6): all 11 shapes of mass 6 have |Aut| = |G_lambda| = |image|.
  (e) H2 at masses <= 6: rank vectors of distinct shapes of the same mass are
      distinct, except (2) and (1,1); rank vectors from the Hasse diagram agree
      with those from enumeration of multiset partitions.
"""
from common import (shapes, build, all_automorphisms, aut_upper_bound,
                    colour_group_image, G_order, is_automorphism, rank_vector, emit)

EXPECTED_EXC = {(1, 1): (1, 1, 2), (2, 1): (2, 1, 1), (3, 1): (2, 1, 1),
                (4,): (2, 1, 1), (5,): (4, 1, 1)}

ok = True
table = {}
exceptions = {}
for N in range(1, 7):
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        autos = all_automorphisms(up, dn, rk)
        ub, _ = aut_upper_bound(up, dn, rk)
        imgs = colour_group_image(lam, el, idx)
        if not all(is_automorphism(p, up) for p in imgs):
            ok = False
        if not imgs <= set(autos):
            ok = False
        a, im, g = len(autos), len(imgs), G_order(lam)
        if ub != a:
            ok = False
        table[str(lam)] = [len(el), a, im, g]
        if (a, im, g) != (g, g, g):
            exceptions[str(lam)] = [a, im, g]
            if EXPECTED_EXC.get(lam) != (a, im, g):
                ok = False
            ident = tuple(range(len(el)))
            moved = []
            for p in autos:
                if p == ident:
                    continue
                comp = tuple(p[p[i]] for i in range(len(p)))
                if comp != ident:
                    ok = False  # every non-identity automorphism is an involution
                moved.append(sorted({tuple(sorted((el[i], el[p[i]])))
                                     for i in range(len(p)) if p[i] != i}))
            exceptions[str(lam)].append([[str(x) for x in m] for m in moved])
        if N == 6 and not (a == im == g):
            ok = False
if set(exceptions) != {str(x) for x in EXPECTED_EXC}:
    ok = False

# (e) rank vectors
rv_ok = True
collisions = []
for N in range(1, 7):
    seen = {}
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        rv_h = tuple(rk.count(r) for r in range(N))
        rv = rank_vector(lam)
        if rv != rv_h:
            rv_ok = False
        seen.setdefault(rv, []).append(lam)
    for v in seen.values():
        if len(v) > 1:
            collisions.append([str(x) for x in v])
if collisions != [["(2,)", "(1, 1)"]]:
    rv_ok = False
ok = ok and rv_ok

emit("base", ok, {"shapes_checked": len(table),
                  "mass6_all_equal_G": all(table[str(l)][1] == table[str(l)][3]
                                           for l in shapes(6)),
                  "exceptions[|Aut|,|image|,|G|,moved pairs]": exceptions,
                  "rank_vector_collisions_mass_le_6": collisions,
                  "table[|V|,|Aut|,|image|,|G|]": table})
