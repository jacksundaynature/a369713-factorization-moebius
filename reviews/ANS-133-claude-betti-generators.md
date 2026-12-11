ANS-133 — Generators of H~_{d-1}, the case b = 1, and S ≃ V

Written 2026-12-11 (JST from `date`; started 15:45, main computations done by 15:56).
Folder: working folder, not published. No Lean, no git, no outward writes; runs < 5 min, `nice -n 15`.
Input data: the ANS-127 table `data/nu_homology_table.csv` (used for the list of (a,b); the Betti numbers I quote for
a+b <= 9 were recomputed by my own code `hom.py`, exact elimination mod 2^31-1 on the order complex).

**Summary.**
- PROVED (general): Δ(open interval of S_{a,b}) ≃ Δ(open interval of V_{a,b}) for all a,b (Quillen fibre
  lemma). This turns ANS-127's computational check (a+b <= 11) into a theorem.
- PROVED: for b = 1 the open interval of S_{a,1} is an ordinal sum of a-1 two-element antichains, so its order
  complex is the boundary of the (a-1)-dimensional cross-polytope, ≅ S^{a-2}. Hence V_bar_{a,1} ≃ S^{a-2}.
- NUMERICAL: the first H~_{d-1} over Q is at (5,4) (and (4,5)); an explicit generator is given: its "seed" is a
  22-element subposet K below the coatom x = {(3,2),(2,2)} whose order complex is a 4-dimensional pseudomanifold with
  H~ = H~_4 = Q, and the global class is cone_x(K) - W with ∂W = K in the interval minus x.
- NOT DONE: proofs for b = 2, 3; the b = 4 counting formula (only a guess); the "two positive recurrences" test.

## A. S ≃ V (PROVED)
S ⊂ V_{a,b}: elements whose non-singleton blocks contain no pure block of size >= 3 and no repeated block of size 2.
Let S_bar, V_bar be the open intervals (a+b >= 3). Claim: the inclusion S_bar -> V_bar is a homotopy equivalence.

*Proof.* Quillen's fibre lemma: it suffices that for every x in V_bar the fibre F_x = {s in S_bar : s <= x} is
contractible. If x in S_bar, F_x has maximum x. Let x notin S.
(i) x contains two copies of some z in A = {(2,0),(1,1),(0,2)}. For Q in F_x, Q has at most one z. Define
phi(Q) = Q + z if z notin Q, phi(Q) = Q otherwise. Since a z-slot of x can receive only z or singletons and Q has at
most one z, some z-slot of x receives only singletons, so Q + z <= x; Q + z is in S (one copy of z) and differs from x
(x notin S) and from 0hat. phi is order preserving: let Q <= Q'. If z in Q, phi(Q)=Q <= Q' <= phi(Q'). If z notin Q and
z in Q', the z-slot of Q' receives from Q only singletons, so Q + z <= Q'. If z notin Q, Q', then Q+z <= Q'+z.
Thus Q <= phi(Q) >= {z} for all Q (here {z} denotes the element whose only non-singleton block is z; it lies in F_x),
so F_x is contractible (Quillen's conical contraction: id <= phi >= const).
(ii) x contains a pure block (s,0), s >= 3 (or (0,s), symmetric), and no repeated atom. Take z = (2,0). A Q in F_x has
at most one (2,0) and no pure block of size >= 3, so the slot (s,0) receives from Q at most one (2,0); if z notin Q it
receives only singletons and Q + z <= x. Q + z has no pure block of size >= 3, so Q + z != x. Order preservation is as
in (i) (a (2,0)-slot of Q' receives only (2,0) or singletons). Same conclusion. ∎
Consequence: all homology statements may be made on S, which is about half the size (e.g. 169 vs 337 at (5,5)).

## B. b = 1 (PROVED)
Elements of S_{a,1} besides 0hat: A=(2,0), B=(1,1), AB={(2,0),(1,1)}, C_i=(i,1) (2<=i<=a, C_a = 1hat),
D_i={(i,1),(2,0)} (2<=i<=a-2) (no (0,2), at most one mixed block since b=1). Put C_1 = B, D_0 = A, D_1 = AB. From the
packing order one checks: C_i < C_j iff i<j; D_i < D_j iff i<j; C_i < D_j iff i<=j; D_i < C_j iff i+2<=j (e.g.
D_i < C_j needs (i+2,1) <= (j,1); C_i < D_j needs (i,1) in the (j,1)-slot). Hence with level k = {C_k, D_{k-1}},
k = 1..a-1, every element of level k is below every element of level k' > k, and the two elements of a level are
incomparable. So S_bar_{a,1} is the ordinal sum of a-1 copies of the 2-antichain, Δ = (S^0)^{*(a-1)} = boundary of the
(a-1)-cross-polytope ≅ S^{a-2}. With A: V_bar_{a,1} ≃ S^{a-2}, beta_d = 1 = |nu(a,1)|, no other homology.
(`cuts.py` confirms the ordinal-sum cuts for (5,1); for b >= 2 there are no ordinal-sum cuts at all, so b=2,3 need a
different argument.)

## C. The first H~_{d-1} and its generator (NUMERICAL, exact over GF(2^31-1), agrees with ANS-127 over Q, F2, F3)
Recomputed (`hom.py`, S-intervals): (3,3) H3=3; (4,3) H4=5; (4,4) H5=8; (5,3) H5=8; (5,4) **H5=1, H6=14**.
Together with ANS-127's table (all a+b <= 13, b <= 3 never has H~_{d-1}): the smallest pair with rational H~_{d-1} is
(5,4)/(4,5), a+b = 9. ((4,4) has only 2-torsion in H~_4(Z), per ANS-127.)

**Localisation** (`local.py`, `local2.py`): for each x in S_bar_{5,4} I computed H~ of (0hat,x) and (x,1hat) in S. Apart
from atoms (whose upper intervals just carry the global class), the only element with homology outside the top degree
is the coatom
  x = {(3,2),(2,2)}:  H~(0hat,x) = H~_4 = Q (one below top), H~_5 = Q^2 (top).
Inside (0hat,x) there is no smaller such element. Note (0hat,x) is the image of the product of the lower intervals of
(3,2) and (2,2) (top homology 2 x 1 = 2, matching H~_5 = Q^2); the extra H~_4 comes from the identification of
refinements that can be assigned to either block (every block <= (2,2) fits in both).

**Explicit seed cycle** (`shrink.py`): greedy deletion inside (0hat,x) leaves a 22-element subposet K, levels of
3,5,6,5,3 elements (8 to 4 blocks):
- 8 blocks: {(2,0),1^3_r,1^4_b}, {(1,1),1^4_r,1^3_b}, {1^5_r,(0,2),1^2_b} (1_r=(1,0), 1_b=(0,1));
- 7: {(2,1),...}, {(2,0),(1,1),...}, {(2,0),(0,2),...}, {(1,2),...}, {(1,1),(0,2),...};
- 6: {(2,1),(2,0)}, {(2,1),(1,1)}, {(2,1),(0,2)}, {(2,0),(1,2)}, {(2,0),(1,1),(0,2)}, {(1,2),(1,1)} (+singletons);
- 5: {(2,1),(2,0),(1,1)}, {(2,1),(2,0),(0,2)}, {(2,1),(1,2)}, {(2,1),(1,1),(0,2)}, {(2,0),(1,2),(1,1)};
- 4: {(2,1),(2,0),(1,2),(0,1)}, {(2,1),(2,0),(1,1),(0,2)}, {(2,1),(1,2),(1,1),(1,0)}.
Δ(K) has f-vector (22,136,344,380,152), every 3-face lies in exactly two 4-faces, and H~(K) = H~_4 = Q: a closed
4-pseudomanifold (Euler characteristic 2), whose fundamental class is nonzero in H~_4(0hat,x).
Its fundamental class is a boundary ∂W in S_bar_{5,4} - {x} (indeed already in S_bar minus all coatoms) (`boundary.py`),
so cone_x(K) - W is a 5-cycle of S_bar_{5,4}; this is the generator of H~_5 = Q (the connecting map of the pair
(Δ(S_bar), Δ(S_bar - x)) sends it to [K]). Only the blocks (2,1),(1,2),(1,1),(2,0),(0,2) occur in K.

**Mechanism (CONJECTURE, see §F).** H~_{d-1} is created at coatoms {u,v} whose lower interval is a non-injective
image of the product of the lower intervals of u and v (refinements that can be assigned to either block), and it is
carried along through coatoms {w,(1,0)} / {w,(0,1)} whose lower interval is V_w. At (5,4) the only creating coatom is
{(3,2),(2,2)}.

## D. b = 4 (CONJECTURE, weak; see §F, which undercuts the mechanism)
Data (ANS-127): beta_{d-1}(5,4)=1, (6,4)=2, (7,4)=3. Guess: beta_{d-1}(a,4) = a-4 (a >= 5), i.e. one class inherited
from (a-1,4) through the coatom {(a-1,4),(1,0)} plus one new seed per step. At (6,4) the coatom {(5,4),(1,0)} indeed
has H~ = (H5=1, H6=14) (lower interval ≅ V_{5,4}); the search for the new seed at (6,4) is in §F.
Three data points only; the row b=4 beyond a=7 was not computed.

## E. Not done
- b = 2, 3 vanishing of H~_{d-1}: no proof. There are no ordinal-sum cuts; the natural route is the long exact sequence
  of removing coatoms (as in C): H~_{d-1} = 0 would follow if (1) every coatom lower interval has homology only in its
  top degree and (2) the complement of the coatoms has no homology in degree d-2 surviving. For b <= 3 every coatom
  {u,v} has min(u_2,v_2) <= 1, and for second coordinate 1 the lower interval of {u,v} should be a product (a block
  with one blue fits in a slot only in one way up to the identification of (i,1)-blocks); not proved.
- Item 4 (splitting ANS-120's recurrence into two positive recurrences for beta_d and beta_{d-1}): not tested; it needs
  Betti numbers of all lower intervals, which I did not compute.

## F. (6,4) seed search (NUMERICAL, `coat.py`, coatoms with two non-singleton blocks, the two coatoms
{(5,4),(1,0)}, {(6,3),(0,1)} handled separately)
Coatom lower intervals with homology below the top degree:
- {(5,4),(1,0)}: H~ = (H5=1, H6=14) (it is V_{5,4}: inherited);
- {(4,2),(2,2)}: H5=1, H6=3;
- {(3,2),(3,2)}: H5=1, H6=4 (equal blocks also create a class).
That is 3 candidate classes against beta_{d-1}(6,4) = 2, so the counting is **not additive**: the connecting maps of
the coatom-removal sequence kill one combination. The guess of §D ("inherited + one new") is therefore only a
numerical coincidence at best and is withdrawn as a mechanism.
**Refined CONJECTURE (fits all ANS-127 data, a+b <= 13).** A coatom lower interval (0hat,{u,v}) has homology below its
top degree only if both u and v have both coordinates >= 2. Such a coatom exists iff a >= 4, b >= 4; at (4,4) the only
one is {(2,2),(2,2)} and gives only 2-torsion (ANS-127: H~_4(Z) torsion at (4,4)). This matches "rational H~_{d-1}
appears exactly for a,b >= 4, (a,b) != (4,4)" in the computed range, and explains why b <= 3 is clean: for b <= 3 one
block of every coatom has second coordinate <= 1.
Smallest proposition that would prove item 2 (b <= 3): (i) for every coatom {u,v} with v_2 <= 1 the lower interval has
homology only in its top degree; (ii) the subposet obtained by removing all coatoms has no H~_{d-2} that survives.
Neither is proved.

## Files (working folder, not published)
`hom.py` (Betti numbers of S or V intervals), `local.py`, `local2.py`, `shrink.py`, `boundary.py`, `cuts.py`, `coat.py`.

---

*Editorial note (added on publication; not part of the report, lines 1–113 unchanged).* §A and §B were refereed by a separate Claude instance in ANS-136: both ACCEPT. The rest of this report (§§C–F) is not refereed. The referee noted one gap in the write-up of §A: the operation Q+z (lines 25–33) is not defined explicitly. The intended reading is "merge two singletons of the types making up z into one block z"; as a multiset the result is unique, so it does not depend on which pair is merged. The referee also notes that the hypothesis "no repeated atom" in case (ii) is not needed. ANS-136 itself is not refereed.
