"""check_D: the invariant D and Lemmas 6.2, 6.3 (Section 6 of the paper).
None of these checks is a premise of a proof; Lemmas 6.2 and 6.3 are proved.

D(c), for a coatom c of a graded poset P with top, is the number of corank-2
elements w < c of P having exactly two upper covers in P.  For an interval
I = [0, {alpha, beta}] of V_lambda the poset is P = I (coatoms of I have three
blocks, the counted w have four blocks, upper covers are counted inside I).

  (1) The combinatorial D (functions D_I, D_V below, which never build a Hasse
      diagram) agrees with D read off the Hasse diagram (common.build), for
      every coatom interval of every shape of mass 2..MASS1 and for every
      V_lambda of these masses.
  (2) Lemma 6.2: D(c) <= 3 for every coatom c of every V_nu, |nu| <= 12; the
      maximum over this range is 3.  Hand counts of Section 6: the multisets
      of D over the coatoms of V_(6), V_(4,4), V_(2,2,2), and the total numbers
      of three-block elements with exactly two upper covers (1, 7, 6).
  (3) Lemma 6.3, lower bounds: for every non-singleton coatom {alpha, beta}
      of every shape of mass <= MASS3, both orientations, and every admissible
      split (alpha != beta: a split of alpha with no part equal to beta), the
      coatom a = {alpha_1, alpha_2, beta} of I has D(a) >= s(beta) - 3
      (alpha != beta) or D(a) >= s(alpha) - 1 (alpha = beta).
  (4) Lemma 6.3(a), existence: for every non-singleton coatom of every shape
      of mass <= 12, both orientations with alpha != beta, an admissible split
      of alpha exists unless (alpha, beta) = (3e_i, 2e_i); and every such
      exceptional orientation indeed has none.  (The source verification
      checked only (3) and therefore missed the false existence claim.)
"""
import sys
from common import (shapes, coatoms, kparts, s_splits, build, down_set,
                    D_I, D_V, emit)

MASS1 = 8
MASS3 = 10


ok = True
out = {}

# (1)
n_int = 0
good1 = True
for N in range(2, MASS1 + 1):
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)

        def Dhasse(top):
            S = down_set(dn, top)
            r0 = rk[top]
            res = {}
            for c in S:
                if rk[c] != r0 - 1:
                    continue
                res[el[c]] = sum(1 for w in dn[c]
                                 if sum(1 for u in up[w] if u in S) == 2)
            return res
        topv = max(range(len(el)), key=lambda i: rk[i])
        good1 &= Dhasse(topv) == D_V(lam)[0]
        for a, b in coatoms(lam):
            good1 &= Dhasse(idx[tuple(sorted((a, b)))]) == D_I(a, b)
            n_int += 1
ok &= good1
out["(1)_hasse_vs_combinatorial"] = {"masses": [2, MASS1], "coatom_intervals": n_int, "agree": good1}

# (2)
mx = 0
good2 = True
for n in range(1, 13):
    for nu in shapes(n):
        D, _ = D_V(nu)
        m = max(D.values(), default=0)
        mx = max(mx, m)
        good2 &= m <= 3
hand = {}
for nu, exp_ms, exp_tot in [((6,), [0, 1, 1], 1),
                            ((4, 4), [0] * 3 + [1] * 6 + [2, 3, 3], 7),
                            ((2, 2, 2), [0] * 4 + [1] * 6 + [2] * 3, 6)]:
    D, tot = D_V(nu)
    ms = sorted(D.values())
    hand[str(nu)] = {"D_multiset": ms, "two_cover_triples": tot}
    good2 &= ms == exp_ms and tot == exp_tot
ok &= good2 and mx == 3
out["(2)_lemma_6.2"] = {"max_D_over_V_nu_mass_le_12": mx, "hand_counts": hand, "ok": good2}

# (3)
viol = 0
tested = 0
for N in range(4, MASS3 + 1):
    for lam in shapes(N):
        for a, b in coatoms(lam):
            if min(sum(a), sum(b)) < 2:
                continue
            D = D_I(a, b)
            for al, be in ((a, b), (b, a)):
                for sp in kparts(al, 2):
                    if al != be and be in sp:
                        continue
                    key = tuple(sorted(sp + (be,)))
                    bound = s_splits(be) - 3 if al != be else s_splits(al) - 1
                    tested += 1
                    if D[key] < bound:
                        viol += 1
ok &= viol == 0
out["(3)_lemma_6.3_bounds"] = {"masses": [4, MASS3], "instances": tested, "violations": viol}

# (4)
fails = []
nexc = 0
good4 = True
for N in range(4, 13):
    for lam in shapes(N):
        for a, b in coatoms(lam):
            if min(sum(a), sum(b)) < 2 or a == b:
                continue
            for al, be in ((a, b), (b, a)):
                exists = any(be not in sp for sp in kparts(al, 2))
                exc = (sorted(x for x in al if x) == [3] and sorted(x for x in be if x) == [2]
                       and [i for i, x in enumerate(al) if x] == [i for i, x in enumerate(be) if x])
                nexc += exc
                if not exists:
                    fails.append([list(lam), list(al), list(be)])
                good4 &= (not exists) == exc
ok &= good4
out["(4)_lemma_6.3a_existence"] = {"masses": [4, 12], "orientations_without_split": len(fails),
                                   "all_are_(3e_i,2e_i)": good4, "exceptional_orientations": nexc,
                                   "first_examples": fails[:5]}
emit("D", ok, out)
