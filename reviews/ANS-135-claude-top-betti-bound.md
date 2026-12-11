ANS-135 — Referee of ANS-132 (short) and an attempt at beta_d(a,b) <= C^{a+b}

Written 2026-12-11 (JST from `date`: start 21:07, computations finished by 21:10, report after).
Folder: working folder, not published. No Lean, no git, no outward writes; `nice -n 15`, one run at a time, each < 15 min.

## A. Referee of ANS-132 (independent re-derivation of each step; numbers recomputed where cheap)

| Item | Verdict | Basis |
|---|---|---|
| Lemma 1 (attachment lemma), l.51-61 | ACCEPT | Re-derived: the relation on M = P ⊔ Q is transitive (p'<=p<q gives f(p')<=f(p)<=q; p<q<=q' gives f(p)<=q'); r = f ⊔ id is order preserving and r^{-1}(Q_{<=q}) has maximum q, so Quillen gives Δ(M) ≃ Δ(Q). Adding q_j in a linear extension: nothing in M_j lies above q_j, the elements below are f^{-1}(Q_{<=q_j}) ∪ Q_{<q_j}, so each step is a cone attachment and H_i(M_j,M_{j-1}) ≅ H~_{i-1}(L_j). The opposite version gives the pieces Z_u with w < sigma iff w <= f(sigma); correct. The "crude criterion" consequence (l.59) follows from the LES because H~_i(Pi_bar_n) = 0 for i != d. |
| Lemma 2 (structure of Z_u), l.63-73 | ACCEPT | (i) lifting: group the blocks of tau according to the grouping g(tau) -> w. (ii) a lift sigma (g(sigma)=u) is minimal in Z_u: a finer sigma' has more blocks so g(sigma') != u, and no w > u is <= g(sigma) = u; its upper link is (sigma,1hat) ≅ Pi_bar_m. (iii) the map x -> g(x) (on A_u), id (on B_u) is order preserving and the upper fibre over b has minimum b (b < sigma iff b <= g(sigma)); Quillen on opposite posets. The LES with dim W_bar(u) = m-3 gives H~_{m-2}(Z_u) = ker g_u*, H~_{m-3}(Z_u) = coker g_u*, and equality below. One wording point: the attaching map of each cone is the restriction of g to (sigma,1hat), i.e. the sum map of u, only after composing with the equivalence A∪B ≃ B; the text says this implicitly. Not recomputed numerically (zcheck example 3*6-3=15 not re-run). |
| Prop. 1 (BWW cannot apply at (5,2)), l.25-26, 80-81 | ACCEPT | With G acting trivially on V_bar, the equivariant BWW conclusion is an isomorphism of G-modules; taking invariants, and using (Ind M)^G ≅ M^{G_q} of nonnegative dimension, gives dim H~_r(V_bar) <= dim H~_r(Pi_bar)^G. At (5,2): dim H~_d(Pi_bar)^G = |E(5,2)| = 3 (ANS-120 (25), refereed CORRECT in ANS-123) and beta_d(V_bar_{5,2}) = |nu(5,2)| = 4 (homology concentrated for b = 2, ANS-127). Contradiction, so the hypotheses fail in both orientations. |
| Prop. 3 (rational reformulation), l.75-81 | ACCEPT | A group element fixing a chain fixes it pointwise (ranks distinct), so Y is a Δ-complex and H~(Y;Q) = H~(Pi_bar;Q)^G by transfer, concentrated in degree d. The type map is a surjective chain map (faces of lifts are lifts of faces; every chain lifts), the augmentation parts agree so K_{-1} = 0, and the LES gives H~_i(X) ≅ H_{i-1}(K) for i <= d-1 and the stated exact sequence at d. |
| Table (b), l.90-92 (orbit-lift top cells vs maximal chains) | ACCEPT (recomputed) | `orbits.py`, my own code: (3,2) 27/26, (4,1) 16/15, (4,2) 123/111, (3,3) 152/144, all equal to the table. |

No errors found. Conjecture G and the numerical claims of l.37-42 were not re-checked.

## B. Toward beta_d(a,b) <= C^{a+b}

### B.1 PROVED: the top-degree coatom inequality
**Proposition.** Let Q be a finite bounded graded poset of rank r >= 2, Q_bar its open interval, C its set of coatoms.
Then
  beta_{r-2}(Q_bar) <= sum_{c in C} beta_{r-3}((0hat,c)),
i.e. the top Betti number of an interval is at most the sum of the top Betti numbers of the lower intervals of its coatoms.
*Proof.* Let X = Δ(Q_bar) and X' = Δ(Q_bar \ C). Coatoms are maximal in Q_bar and pairwise incomparable, so
X = X' ∪ ⋃_c (c * Δ((0hat,c))), the cones meeting X' in Δ((0hat,c)) and each other only inside X'. A chain avoiding C has
at most r-2 elements (ranks 1..r-2), so dim X' <= r-3 and H_{r-2}(X') = 0. By excision
H_{r-2}(X,X') ≅ ⊕_c H~_{r-3}((0hat,c)). The LES of the pair gives 0 = H_{r-2}(X') -> H_{r-2}(X) -> ⊕_c H~_{r-3}((0hat,c)),
an injection. Each (0hat,c) has dimension r-3. ∎
Applied to V_{a,b} (rank a+b-1): beta_d(a,b) <= sum over coatoms {u,v} of beta_top((0hat,{u,v})), and the same for every
lower interval [0hat,x] (coatoms of [0hat,x] split one block of x in two).

**NUMERICAL tightness** (`coatsum.py`, exact ranks mod 2^31-1 on S-intervals, using ANS-133's S ≃ V and the same
fibre argument for lower intervals; all (a,b) with a+b <= 9, b >= a):
coatom sum / beta_d: (1,j) 2/1 for j=2..8; (2,2) 3/1; (2,3) 4/2; (2,4) 6/3; (3,3) 8/3; (2,5) 9/4; (3,4) 13/5;
(2,6) 12/5; (3,5) 21/8; (4,4) 24/8; (2,7) 16/7; (3,6) 34/13; (4,5) 41/14. The loss is a factor 2-3 per application. Iterating the inequality down to
the bottom bounds beta_d by the number of maximal chains, which is superexponential (ANS-125 §2.1 has the same
phenomenon for chains of the tag poset). So the inequality must be closed after one step by an independent bound on
the coatom lower intervals.

### B.2 The natural closure (a Künneth bound) is FALSE
If beta_top((0hat,{u,v})) <= K beta(u) beta(v) held with a constant K (beta(u) := top Betti of V_bar_u, with
beta = 1 for |u| <= 2 and 0 for pure blocks of size >= 3), B.1 would give beta_d(w) <= K sum_{u+v=w} beta(u)beta(v),
whose majorant has the algebraic generating function F = x + y + K F^2/2 and hence exponential coefficients. This is
the smallest closing statement in this framework, but it fails:

- NUMERICAL (`testT.py`, all 100 elements x of S_{a,b}, a+b <= 8): beta_top((0hat,x)) = prod beta(x_i) except for
  {(1,3),(1,2)}: 2 vs 1; {(1,4),(1,2)}: 2 vs 1; {(2,3),(1,2)}: 3 vs 2; {(2,2),(2,2)}: 0 vs 1. In `coatsum.py` also
  {(1,4),(1,3)}: 3 vs 1, {(2,4),(1,2)}: 5 vs 3, {(2,3),(1,3)}: 4 vs 2.
- PROVED (the ratio is unbounded): take x = {(1,i),(1,i)} (colour-swapped thin pair). By ANS-120 Thm 3 (refereed
  CORRECT), mu(0hat,x) = f(i,i) = F_{i-1}, so the total Betti number of (0hat,x) is >= F_{i-1}; by ANS-133 §B,
  V_bar_{1,i} ≃ S^{i-2}, so beta(1,i) = 1 and the product of block Betti numbers is 1. Hence no constant K works for
  total homology; if the homology of (0hat,x) is concentrated in its top degree (true in all computed cases with a
  block of first coordinate 1), the same holds for beta_top. The ratio grows like phi^{i}.
- With an exponential correction K^{min(|u|,|v|)} the majorant becomes G(z) <= z + 2G(Kz)G(z), a q-type equation
  whose solutions are not forced to have positive radius (HEURISTIC; not analysed further).

So the product structure of lower intervals is broken exactly by the identifications behind ANS-120 Thm 3 (refinements
that can be assigned to either block), the same mechanism that created H~_{d-1} at (5,4) (ANS-133 §C).

### B.3 What would close it (smallest statements)
(Z1) A closed class with a convolution bound: for every multiset x of vectors, beta_top((0hat,x)) <= K^{|x|} T(x)
where T satisfies T(x) <= sum over coatom-splittings of products of T of the parts **without** the factor coming from
the identification — not true for T = prod beta (B.2), so T must include the thin-pair growth. Concretely it would
suffice to show beta_top((0hat,{u,v})) <= K^{|u|+|v|} with K < (the growth that the convolution can absorb), i.e. an
**absolute** exponential bound for all two-block lower intervals; with B.1 this gives beta_d(w) <= (number of coatoms)
* K^{|w|} <= (a+1)(b+1) K^{a+b}. This is a two-block statement and is weaker than the target only in being restricted
to lower intervals of coatoms; but it is not proved, and two-block lower intervals already contain the full
complexity (e.g. {(w-(1,0)),(1,0)} has lower interval V_{w-(1,0)}).
(Z2) Hence (Z1) restricted to coatoms with both blocks of size >= 3 (the others are V_{w-e} or a product with a
small factor) plus induction: beta_d(w) <= 2 beta_d(w - (1,0)) ... + sum over "large" coatoms. Numerically the
large-coatom part is the main term at a+b = 9 (e.g. (4,5): 41 = sum of 2-block terms with both blocks large), so
nothing is gained without a bound on those.

### B.4 beta_{d-1} (target 2)
Assuming H~_i(V_bar) = 0 for i < d-1 (assumption stated, not proved), the same LES gives
  beta_{d-1}(X) <= beta_{d-1}(X') + sum_c beta_{top-1}((0hat,c)),
where X' = V_bar minus its coatoms has dimension d-1 and its own top homology. Since X' is not an interval, this does
not close; no bound obtained. Data (ANS-127 addendum): beta_{d-1} overtakes beta_d at (7,6), so any bound on |nu| via
beta_d + beta_{d-1} needs target 2 as much as target 1.

## Files (working folder, not published)
`betatab.py` (beta_d table loader with small-case conventions), `testT.py` (product test), `coatsum.py` and
`coatsum_9.txt` (coatom inequality data), `orbits.py` (recheck of ANS-132 table (b)).

---

*Editorial note (added on publication; not part of the report, lines 1–84 unchanged).* Conjecture G of ANS-132 (line 16) was later found false for upper intervals (numerically, ANS-139, not refereed): W_bar(v) for v = {(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)} in V_{10,5} has H~_3 = 30 in dimension 5. Concentration for the full V_bar_{a,b} is not refuted and holds for all intervals with a+b ≤ 10. ANS-139 also shows that the coatom statement needed in §B.3 is not implied by conditions on proper intervals.
