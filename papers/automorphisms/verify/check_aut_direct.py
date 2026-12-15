"""check_aut_direct: direct confirmation of Aut(V_lambda) = G_lambda at masses 7, 8, 9
(Remark 7.3 of the paper; NOT used in any proof, the induction starts at mass 6).

For every shape of mass 7 (15 shapes), 8 (22 shapes) and 9 (30 shapes):
  lower bound |Aut| >= |G_lambda|: the adjacent transpositions of equal-valued
      colours (generators of G_lambda) induce permutations of V_lambda; each is
      checked against all Hasse edges, and each is checked to act on the
      singleton coatoms c_i = {lambda - e_i, e_i} as the transposition itself.
      The singleton coatoms are checked to be pairwise distinct, so the
      generated group acts on them as G_lambda acts on the colours, hence the
      induced group has order |G_lambda| (faithfulness, Proposition 2.3).
  upper bound: common.aut_upper_bound (individualization along one path with
      colour refinement; a valid upper bound by orbit-stabilizer).
PASS iff upper bound == |G_lambda| for every shape.  Only generators are
stored, so memory stays small even for (1^9) (21,147 elements, |G| = 362,880).
"""
import sys
from common import (shapes, build, aut_upper_bound, colour_generators,
                    singleton_coatom_indices, G_order, is_automorphism, emit)

masses = [int(x) for x in sys.argv[1:]] or [7, 8, 9]
ok = True
res = {}
for N in masses:
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        cs = singleton_coatom_indices(lam, idx)
        good = len(set(cs)) == len(cs)
        for (i, j), p in colour_generators(lam, el, idx):
            good = good and is_automorphism(p, up)
            good = good and p[cs[i]] == cs[j] and p[cs[j]] == cs[i]
            good = good and all(p[cs[k]] == cs[k] for k in range(len(cs)) if k not in (i, j))
        ub, levels = aut_upper_bound(up, dn, rk)
        g = G_order(lam)
        this = good and ub == g
        ok = ok and this
        res[str(lam)] = [len(el), ub, g, levels]
emit("aut_direct", ok, {"masses": masses,
                   "shapes[|V|,upper_bound,|G|,levels]": res,
                   "shapes_checked": len(res)})
