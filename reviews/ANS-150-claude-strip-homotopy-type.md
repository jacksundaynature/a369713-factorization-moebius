ANS-150 — Homotopy type of V̄_{a,2} and V̄_{a,3} (Krstic's final question)

Written 2026-12-12 (JST from `date`; started about 11:00).
No Lean. Every run was made one process at a time, within fixed resource limits.


Notation. V_{a,b} is the poset of multiset partitions of the multiset {r^a, s^b} into blocks, ordered by merging.
This equals Π_n/(S_a × S_b), where n = a+b. A block is written as a vector (red, blue), and the red singletons (1,0)
are usually not written. V̄ is the open interval (0̂,1̂), with 0̂ = all singletons and 1̂ = {(a,b)}.
S_{a,b} ⊂ V_{a,b} is the support subposet: no pure block of size ≥ 3, and each of (2,0), (1,1), (0,2) appears at
most once. ANS-133 §A proves Δ(S̄) ≃ Δ(V̄) by the Quillen fibre lemma. The same proof works verbatim for every lower
interval (0̂,t) with t ∈ S, because each fibre F_x = {s ∈ S : s ≤ x} with x < t lies inside (0̂,t). I re-checked this
today, so lower intervals may be computed in S. ν(a,b) = μ_V(0̂,1̂) = χ̃(Δ(V̄)).

## Summary

- **PROVED (b = 2, all a ≥ 2).** V̄_{a,2} ≃ a wedge of |ν(a,2)| spheres S^{a−1}. This answers Krstic's question
  for λ = (a,2). More precisely:
  V̄_{a,2} ≃ ⋁_{0 ≤ i ≤ a/2} Σ L(i,a−i), where L(i,j) = open interval (0̂, {(i,1),(j,1)}).
  - For i < j, L(i,j) ≃ ⋁_{F_i} S^{i+j−2}.
  - For i = j ≥ 2, L(i,i) ≃ ⋁_{F_{i−2}} S^{2i−2}.
  - Here F_0 = F_1 = 1 and F_i = F_{i−1} + F_{i−2} (the Fibonacci numbers).
  - Hence |ν(a,2)| = Σ_{0≤i<a/2} F_i + [a even, a ≥ 4]·F_{a/2−2}, i.e. 1,2,3,4,5,7,9,12,15,20,25,33 for a = 2..13.
    This agrees with an earlier computed table of ν(a,2) (not part of this repository).
  - The proof uses only closure operators, beat points and cone attachments. It does not rely on shellability, and
    it is not a computer proof. The combinatorial facts it uses are proved by hand below, and they were also
    machine-checked for all i ≤ j with i+j ≤ 22 (`verify_b2.py`: 141 intervals, 0 failures).
- **b = 3: reduced to three lemmas (PROVED reduction, §B).**
  1. Homology of the lower intervals below three-blue-block elements is concentrated in the top degree.
  2. The same for the lower intervals below elements {(k,2),(l,1)}.
  3. A boundary map ∂ between their top homologies is surjective.
  If all three hold for all a, then V̄_{a,3} ≃ ⋁ S^a with |ν(a,3)| spheres.
  - Lemmas 1 and 2 are checked over Z for a ≤ 9.
  - Lemma 3 is checked over Z for a ≤ 8, through an integral triangular cover.
  - Hence **V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a is PROVED, computer-assisted, for a ≤ 8, and for a = 9 using in addition ANS-151.** For a = 9 the homology is
    integrally concentrated by ANS-151 (H_9 = Z^42, H_8 = 0), and Lemmas 1 and 2 hold integrally (§B.3). So
    the wedge V̄_{9,3} ≃ ⋁_{42} S^9 is also computer-assisted. For a = 10, ANS-151 gives H_10 = Z^60 and
    H_9 = 0. I did not check Lemmas 1 and 2 at a = 10, so π_1 there is not checked by me.
  - Lemma 1 is the three-block analogue of the b = 2 argument. Lemmas 2 and 3 are the real obstacle (§B.4).
  - Some cases are PROVED for all a (§B.2): the l = 0 and l = a pieces, and the first step of the cover.
- **NUMERICAL.**
  - S_{a,2} has a recursive atom ordering (so it is CL-shellable) for a ≤ 14.
  - S_{a,3} has one for a ≤ 7.
  - V_{a,2} itself has an RAO for a ≤ 6, but only with non-default atom orders.
  - The abstract model of S_{a,2} (§A.2) agrees with S_{a,2} computed from multisets for a ≤ 9.

## A. b = 2 (PROVED)

### A.1 Reduction to the lower intervals L(i,a−i)
Let C_i = {(i,1),(a−i,1)} for 0 ≤ i ≤ a/2. These are exactly the elements of V̄ with two blocks, both containing
blue. They are coatoms, so {C_i} is an antichain of maximal elements of V̄. Put P' = V̄ ∖ {C_i}.

For x ∈ P', let c(x) be x with its (one or two) blue-containing blocks merged into one block.
- c(x) ≥ x.
- c is monotone: if x ≤ y, the merged blue block of x goes inside the merged blue block of y.
- c is idempotent.
- c(x) ≠ 0̂.
- c(x) ≠ 1̂: c(x) = 1̂ would mean that x has no pure-red block besides the blue-containing ones and has two blue
  blocks, i.e. x = C_i, which is excluded. (If x has one blue block, c(x) = x ≠ 1̂.)
- c(x) ∉ {C_i}, since c(x) has a single blue block.

So c is a closure operator on P'. By Quillen, Δ(P') ≃ Δ(c(P')). The image c(P') is the set of elements with one
block (k,2). It has the minimum {(0,2)} (plus singletons), so Δ(P') is contractible.

Each C_i is maximal, and its link in Δ(V̄) is Δ(V̄_{<C_i}) ⊂ Δ(P'). Since the C_i form an antichain, two cones meet
only inside Δ(P'). Therefore
  Δ(V̄_{a,2}) ≃ Δ(V̄)/Δ(P') = ⋁_i Σ Δ(0̂, C_i).
For a = 2 and i = 1, the interval (0̂, {(1,1),(1,1)}) is the single point {(1,1)}, so its suspension is
contractible and drops out. In every other case C_i ∈ S, and by the fibre lemma the interval may be computed in
S_{a,2}. Write L(i,j) for it (j = a−i).

### A.2 The model of S_{a,2} below C_i
An element of S_{a,2} below C_i has its two blues in different blocks (i',1), (j',1). It also has either no (2,0)
or one (2,0) (a flag f ∈ {0,1}), and the rest of its blocks are red singletons. Write it D(i',j',f), with i' ≤ j'.
The constraints are (i',j') ≠ (1,1) (at most one (1,1)) and 0̂ = D(0,0,0).

Order. D(p,q,f) ≤ D(p',q',f') iff there is a matching of the blue blocks (identity or swap) with p ≤ p' and
q ≤ q' componentwise, and, if f = 1 and f' = 0, one of the two blue blocks gains ≥ 2 reds.

Proof of the order. Blue blocks must go to distinct blue blocks of the larger element. A (2,0) can only go to the
(2,0) of the larger element, or into a blue block: a pure block of size ≥ 3 is not in S. A red singleton can go
anywhere. Totals match automatically, so these are the only conditions.

Rank. rk D(p,q,f) = p+q+f. The top C_i = D(i,j,0) has rank a.

Independence of a. For p+q ≤ a, deleting the a−(p+q) red singletons that every element below D(p,q,0)
must keep is an isomorphism from the closed interval [0̂, D(p,q,0)] in S_{a,2} onto [0̂, D(p,q,0)] in S_{p+q,2}.
An element below D(p,q,0) has exactly that many surplus red singletons, and the order conditions above do not
mention a. Hence the lower interval below D(p,q,0) is L(p,q) for every a ≥ p+q.

### A.3 The flag lemma
Hypothesis: i ≤ j, j ≥ 2 and (i,j) ≠ (1,1). The remaining case L(0,1) = ∅ is the base of A.4. Let L = L(i,j),
and let h(D(p,q,0)) = D(p,q,1) (add a (2,0)) whenever D(p,q,1) is an element, i.e. p+q+2 ≤ a. In particular h is
undefined at rank a−1. Let
  W = {x = D(p,q,0) ∈ L : h(x) is undefined, or h(x) ∉ L}.

(a) W is an upper set of L. If x ∈ W, y ≥ x and y ∈ L, then y is flagless, because a flagged y ≥ x would give
h(x) ≤ y. Also y ∈ W, because h(x) ≤ h(y).

(b) h is a closure operator on L ∖ W.
- x ≤ h(x).
- Monotone. If x ≤ y and y is flagged, then h(x) ≤ y: the (2,0) of y is formed from two red singletons of x, or
  x's flag is already there. If both are flagless, use the same matching.
- Idempotent.
- h(x) ∈ L ∖ W: h(x) ≠ top, and flagged elements are not in W.

The image is the flagged part of L, which has the minimum e = D(0,0,1) = {(2,0)}. Here e ∈ L because j ≥ 2 (hypothesis). So
**Δ(L ∖ W) is contractible.**

(c) W explicitly. D(p,q,0) ∈ W iff it lies below (i,j) but under every matching both blocks gain ≤ 1. Hence:
- w1 = D(i,j−1,0) (if i ≤ j−1);
- w2 = D(i−1,j,0) (if i ≥ 1);
- w3 = D(i−1,j−1,0), exactly when i ≥ 1 and j ≥ i+2, or when i = j.
  When j = i+1, the swap matching gives D(i−1,i,·) ≤ D(i,i+1,·) with a gain of 2, so w3 ∉ W.
- Elements equal to D(1,1,·) are dropped.

(d) Up-sets. w1 and w2 have rank a−1, so they are maximal. w3 has rank a−2, and in L its up-set is the set of
rank-(a−1) elements above it. This set is {w1, w2} if j ≥ i+2, and {w1} if i = j: the flagged element D(i−1,j−1,1)
is not ≤ top.

### A.4 The recursion
Two standard facts are used.
- (F1) If Δ(Q) is contractible and m ∉ Q is maximal in Q ∪ {m}, then Δ(Q ∪ {m}) ≃ Σ Δ(Q_{<m}). This holds with
  Σ∅ = S^0, and for an antichain of such m's the result is the wedge.
- (F2) If Q_{>x} has a minimum, then Δ(Q) ≃ Δ(Q ∖ {x}) (the link of x is a cone).

Put A(i,j) = L(i,j) ∖ {w1}.

Claim 1: A(i,j) is contractible for all j ≥ i+2.
- i = 0: W = {w1}, so A = L ∖ W, which is contractible by A.3(b).
- i ≥ 1: in A, w3 has up-set {w2}, so by (F2) A ≃ (L ∖ W) ∪ {w2}. By (F1) this is ≃ Σ Δ(L_{<w2} ∖ {w3}).
  Now L_{<w2} = L(i−1,j), and w3 = D(i−1,j−1,0) is its own "w1". So A(i,j) ≃ Σ A(i−1,j), which is contractible by
  induction (j ≥ (i−1)+3).

Claim 2 (generic step): for j ≥ i+2, L(i,j) = A(i,j) ∪ {w1} with w1 maximal and L_{<w1} = L(i,j−1). By (F1),
**L(i,j) ≃ Σ L(i,j−1).**

Claim 3 (j = i+1, i ≥ 1): W = {D(i,i,0), D(i−1,i+1,0)} (only the second one when i = 1). This is an antichain of
maximal elements, so by A.3(b) and (F1), **L(i,i+1) ≃ Σ L(i,i) ∨ Σ L(i−1,i+1).**

Claim 4 (i = j ≥ 2):
- W = {w1 = D(i−1,i,0), w3 = D(i−1,i−1,0)}, where w3 is present only if i ≥ 3, and its up-set is {w1}.
- By (F2) and (F1), L(i,i) ≃ Σ Δ(L(i−1,i) ∖ {D(i−1,i−1,0)}).
- In L(i−1,i), the element removed is one of the two maximal elements in W (Claim 3). The same argument gives
  Σ L(i−2,i).
- So **L(i,i) ≃ Σ² L(i−2,i).**

Base: L(0,1) = ∅ (Δ = S^{−1}), so L(0,j) ≃ S^{j−2}. Moreover L(1,2) ≃ Σ L(0,2) = S^1.

By strong induction on (i, j), every L(i,j) is a wedge of spheres of dimension i+j−2. For the counts:
- β(L(i,j)) = β(L(i,j−1)) when j ≥ i+2.
- β(L(i,i+1)) = β(L(i−2,i)) + β(L(i−1,i+1)).
- So b(i) := β(L(i,j)), j > i, satisfies b(i) = b(i−1) + b(i−2) with b(0) = b(1) = 1, i.e. b(i) = F_i.
- β(L(i,i)) = F_{i−2}.

With A.1, V̄_{a,2} ≃ ⋁ S^{a−1}, and the number of spheres equals |ν(a,2)| = |χ̃|. ∎

Checks (`verify_b2.py`, all i ≤ j with i+j ≤ 22): the shape of W, the closure property of h, the image minimum,
and the up-sets used in (F2). Separately, `lij.py` computed the homology of L(i,j) for a ≤ 10: top degree only,
β = F_i or F_{i−2}.

## B. b = 3

### B.1 Reduction (PROVED)
Let B ⊂ V̄_{a,3} be the elements in which every block contains blue. B is an upper set. It consists of:
- B2 = {y_l = {(a−l,2),(l,1)} : 0 ≤ l ≤ a}. These are coatoms.
- B3 = {z = {(p,1),(q,1),(r,1)} : p+q+r = a}. These have rank one less.

Put A = V̄ ∖ B (the elements with at least one pure-red block). A is a lower set.

**Step 1: Δ(A) is contractible.** [Lemma used: a closure operator induces a homotopy equivalence (Quillen).]
For x ∈ A, let c(x) merge all blue-containing blocks of x into one block (k,3).
- c(x) ≥ x, c is monotone and c is idempotent.
- c(x) ∈ A: the pure-red block of x survives, so c(x) ≠ 1̂. Also c(x) ≠ 0̂.
- The image is the set of elements of A with a block (k,3). It has the minimum m = {(0,3)} plus red singletons,
  and m ∈ A because a ≥ 1.
So Δ(A) ≃ Δ(c(A)), which is a cone.

**Step 2: the elements of B3.**
- Every x < z ∈ B3 refines a block (p,1) into pieces, and one piece is pure red. So L(z) := (0̂,z) ⊂ A.
- An element above z merges blocks of z, so it lies in B. Hence V̄_{>z} = {y ∈ B2 : y > z}, and z is maximal in
  A ∪ B3.
- B3 is an antichain, because all of its elements have rank a.
- [Lemma used: cone over a subcomplex.] Δ(A ∪ B3) = Δ(A) ∪ ⋃_z (z * Δ(L(z))). Two cones meet only inside Δ(A).
  Since Δ(A) is contractible, collapsing it gives Δ(A ∪ B3) ≃ ⋁_{z∈B3} Σ Δ(L(z)).

**Step 3: the elements of B2.** These are coatoms of V̄, so they form an antichain of maximal elements, and
Δ(V̄) = Δ(A ∪ B3) ∪ ⋃_y (y * Δ(L(y))). Here L(y) = (0̂,y) contains the z < y as maximal elements.

**Step 4: the exact sequence.** Excision gives
- H_k(A ∪ B3, A) ≅ ⊕_z H̃_{k−1}(L(z)), and
- H_k(V̄, A ∪ B3) ≅ ⊕_y H̃_{k−1}(L(y)).
Since Δ(A) is contractible, H̃_k(V̄) = H_k(V̄, A). The triple (V̄, A ∪ B3, A) therefore gives
  … → ⊕_z H̃_{k−1}(L(z)) → H̃_k(V̄) → ⊕_y H̃_{k−1}(L(y)) →∂ ⊕_z H̃_{k−2}(L(z)) → …
For z < y, the (y,z) component of ∂ is (up to sign) the connecting map
H̃_{k−1}(L(y)) → H_{k−1}(L(y), L(y) ∖ z) ≅ H̃_{k−2}(L(z)). The other components are 0.

**Step 5: S versus V.** Everything above also holds in S: A_S = S̄ ∖ B is ≃ A_V by the Quillen fibre lemma, because
for x ∈ A_V every s ≤ x lies in A, so the fibres are exactly the ANS-133 fibres. Each L(u) for u ∈ B ∩ S is
≃ L_V(u) by the same fibre lemma. The u ∈ B ∖ S (two copies of (1,1)) need one more step, since u ∉ S and the lower-interval fibre lemma does not
apply directly:
- Apply Quillen's fibre lemma to the inclusion S ∩ (0̂,u) ↪ (0̂,u). For x < u the fibre is {s ∈ S̄ : s ≤ x}, which is
  contractible by ANS-133 (x ∈ S has the maximum x; x ∉ S is case (i) or (ii)).
- S ∩ (0̂,u) is exactly the ANS-133 fibre F_u, which is contractible by ANS-133 (i) (conical contraction
  Q ↦ Q + (1,1)).
- Hence L_V(u) is contractible.
The inclusion S → V maps the triple (S̄, A_S ∪ B3_S, A_S) to (V̄, A ∪ B3, A), and so gives a ladder of long exact
sequences. On the L(u) terms its maps are isomorphisms, and the V-terms for u ∉ S are 0. Hence ∂ computed in S equals
∂ computed in V. So the lemmas below, including Lemma 3, may be checked in S.

Three lemmas would finish the proof (status in §B.3).
- **Lemma 1.** For z ∈ B3, H̃(L(z)) is concentrated in degree a−2. In V, the z containing two (1,1) blocks have
  contractible L(z) (Step 5), so they contribute nothing.
- **Lemma 2.** For y ∈ B2, H̃(L(y)) is concentrated in degree a−1.
- **Lemma 3.** ∂ : ⊕_y H̃_{a−1}(L(y)) → ⊕_z H̃_{a−2}(L(z)) is onto, over Z.

**Given Lemmas 1 and 2 only (PROVED implication):**
- H̃_k(V̄_{a,3}) = 0 for k ∉ {a−1, a}.
- H̃_a = ker ∂ is free.
- H̃_{a−1} = coker ∂.
- rk H̃_a − rk H̃_{a−1} = Σβ(L(y)) − Σβ(L(z)) = (−1)^a ν(a,3). This equals |ν(a,3)| only once Lemma 3 holds.

**Given also Lemma 3:**
- H̃ is free and concentrated in degree a.
- π_1 = 0 for a ≥ 3. Each Σ Δ(L(z)) is simply connected because L(z) is connected (a−2 ≥ 1), and attaching cones
  along the connected L(y) keeps π_1 = 0 (van Kampen).
- So a ⋁S^a → Δ(V̄) that is an isomorphism on H_a exists (Hurewicz) and is a homotopy equivalence (Whitehead).
  Hence **V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a**.
- a = 2 lies outside the π_1 argument. Here V̄_{2,3} ≅ V̄_{3,2} by colour symmetry, and Theorem A gives
  ⋁_{|ν(3,2)|} S^2 = S^2 ∨ S^2. This is also confirmed by the computation (the RAO for S_{2,3}, §B.3).

**A sufficient local form of Lemma 3 (triangular cover).** Suppose there are y_1, …, y_m ∈ B2 and groups
G_k = (B3 below y_k) ∖ (G_1 ∪ … ∪ G_{k−1}) that cover B3, with
  H̃_{a−2}(L(y_k) ∖ G_k) = 0 for every k.
Then ∂ is onto, by induction on k.
- By the exact sequence of the pair (L(y_k), L(y_k) ∖ G_k), the projection of H̃_{a−1}(L(y_k)) onto
  ⊕_{z∈G_k} H̃_{a−2}(L(z)) is onto iff H̃_{a−2}(L(y_k) ∖ G_k) → H̃_{a−2}(L(y_k)) is injective.
- Given Lemma 2 the target is 0, so this holds iff H̃_{a−2}(L(y_k) ∖ G_k) = 0.
- The other components of ∂ on L(y_k) land in earlier groups.

### B.2 Cases that are already proved
- **l = 0.** L(y_0) ≅ V̄_{a,2}, via x ↦ x minus one (0,1) block. This works because y_0's (0,1) slot receives exactly
  one (0,1) block of x, and the order is preserved and reflected. The B3 elements below y_0 are the z containing a
  (0,1) block, and they correspond to the coatoms C_i. So:
  - Lemma 2 holds for y_0 (this is Theorem A).
  - With G_0 = {z ∋ (0,1)}, L(y_0) ∖ G_0 ≅ P' is contractible (A.1). So the first step of the triangular cover is
    PROVED.
  - Likewise L(z) ≅ L(k_1,k_2) for z = {(k_1,1),(k_2,1),(0,1)}, so Lemma 1 holds for those z (Theorem A).
- **A larger contractible piece (PROVED).** A_1 := A ∪ G_0 ∪ {y_0} is a lower set, and Δ(A_1) is contractible.
  - The inclusion L(y_0) ↪ A ∪ G_0 is a homotopy equivalence. Both sides are pushouts:
    - L(y_0) = (L(y_0) ∖ G_0) ∪ ⋃_{z∈G_0} (z * L(z));
    - A ∪ G_0 = A ∪ ⋃_{z∈G_0} (z * L(z)).
    The cones are the same on both sides, since L(z) ⊂ L(y_0) ∖ G_0 ⊂ A. Both bases are contractible (A.1 and Step 1).
    By the gluing lemma for pushouts along cofibrations, the inclusion is an equivalence.
  - So adding the cone y_0 * L(y_0) to A ∪ G_0 gives a contractible complex.
  - Hence H̃(V̄_{a,3}) = H(V̄, A_1), and only B ∖ (G_0 ∪ {y_0}) remains, i.e. the z with all parts ≥ 1 and the y_l
    with l ≥ 1. This is the homotopy-level form of the first step of the cover.
- **l = a.** L(y_a) ≅ the proper part of [0̂,(a,1)] × {0 < 1}, via (x_1,ε) ↦ x_1 plus (0,2) (ε = 1) or plus two
  (0,1) blocks (ε = 0). By Walker's product formula this is ≃ Σ V̄_{a,1} = S^{a−1}, using ANS-133 §B. So Lemma 2
  holds for y_a with β = 1.

So the b = 3 problem reduces to Lemmas 1–3 for the z without a (0,1) block, the y_l with 1 ≤ l ≤ a−1, and the
remaining cover steps. These are NOT PROVED.

### B.3 Numerical evidence (S-model, integral homology)
Scripts: `b3data.py`, `b3check.py`, `diag3.py`, `tri3s.py`, `tri3q.py`, `flag3.py`.
- **Lemmas 1 and 2 hold for a ≤ 9.** Every L(y) has only H̃_{a−1}, and every L(z) has only H̃_{a−2}, both free.
  The sum Σβ(L(y)) − Σβ(L(z)) equals |ν(a,3)|:

  | a              | 2 | 3 | 4 | 5  | 6  | 7  | 8  | 9  |
  |----------------|---|---|---|----|----|----|----|----|
  | Σβ(L(y))       | 3 | 5 | 8 | 13 | 21 | 33 | 49 | 73 |
  | Σβ(L(z))       | 1 | 2 | 3 | 5  | 8  | 13 | 20 | 31 |
  | difference     | 2 | 3 | 5 | 8  | 13 | 20 | 29 | 42 |

  For a = 9: β(L(y_l)), l = 0..9, is 12, 9, 13, 13, 12, 7, 4, 1, 1, 1. β(L(z)) ranges from 1 (for {3,3,3}) to 8
  (for {4,3,2}).
- **The whole of V̄_{a,3} for a ≤ 9.** Concentration in degree a is known from the ANS-127 table, computed by other
  code: (7,3) H7 = 20, (8,3) H8 = 29, (9,3) H9 = 42, over Q, F_2 and F_3. With the exact sequence, this shows ∂ is
  onto over Q for a ≤ 9. S_{a,3} also has a recursive atom ordering for a ≤ 7, so V̄_{a,3} ≃ ⋁S^a is PROVED by
  computer for a ≤ 7.
- **Torsion inside the pieces.** L(y) ∖ B3 is not torsion-free. Examples: H_2 = Z/2 for y = {(2,2),(2,1)} at a = 4;
  H_4 = Z/3 for y = {(4,2),(2,1)} at a = 6; H_5 = Z/6 for y = {(5,2),(2,1)} at a = 7; H_6 = Z ⊕ Z/2 ⊕ Z/4 for
  y = {(6,2),(2,1)} at a = 8. So ∂ is not onto "y by y". Lemma 3 needs the y's to work together.
- **Triangular covers (B.1) over Z.** An exhaustive search finds one for every a ≤ 8, always of the same shape:
  - y_0 with G = {z ∋ (0,1)} (proved, B.2);
  - then y_1 with G = {z ∋ (1,1)};
  - then one y_l for each remaining z, all of whose parts are ≥ 2.
  **For a = 9 no triangular cover exists over Z** (exhaustive search, `tri3s.py 9`). So the simplest local form of
  Lemma 3 is false over Z.

  **Over Q a triangular cover does exist at a = 9, with the same shape** (`tri3q.py 9`): y_0, then y_1, then y_4
  for {4,3,2}, y_2 for {5,2,2} and y_3 for {3,3,3}. So the integral failure comes from torsion in the pieces
  L(y) ∖ G.

  CONJECTURE: for every a ≥ 2, a rational cover of this shape exists. Together with Lemmas 1 and 2, this would
  give H̃(V̄_{a,3}; Q) concentrated in degree a. The integral statement, and with it the wedge, would still need
  Lemma 3 over Z. It does hold at a = 9 and a = 10 by the integral computation of ANS-151 (Smith normal form,
  NUMERICAL): H_top = Z^42 and Z^60, with H_{top−1} = 0 (all invariant factors are units). So the local cover
  fails at a = 9 while the global ∂ is onto over Z.

### B.4 What breaks when the b = 2 method is run at b = 3
- For b = 2, the set B is an antichain (the coatoms C_i), and each lower interval needs only the flag lemma plus a
  3-element W.
- For b = 3, B has two layers, which is why the boundary map ∂ appears at all.
- The flag lemma still holds in every lower interval L(t) (`flag3.py`: L(t) ∖ W is contractible by the same closure
  h, and W is an upper set). But W is now a "box" of up to 7 elements in L(z), and is larger and less regular in
  L(y). The beat-point recursion of A.4 then needs the homotopy types of L minus a face of the box, not just
  contractibility. For b = 2 these are already asymmetric: L(i,j) ∖ {w1} is contractible, but
  L(i,j) ∖ {w2} ≃ Σ^{j−i} L(i,i) is not (same argument as A.4; this one is not machine-checked).
- Lemma 1 (three blue blocks) looks within reach of this bookkeeping. Lemmas 2 and 3 are the real work.

## C. Files
- The scripts (not part of this repository) were:
  - `model.py` (abstract model of S_{a,2}, checked against multisets for a ≤ 9) and `verify_b2.py` (machine check of
    A.3–A.4 for i+j ≤ 22);
  - `lij.py` (homology of L(i,j)), `rao.py` and `raoV.py` (recursive atom orderings), `cm.py` (integral homology of
    posets and intervals);
  - `s2.py` (S_{a,b} for b = 2, 3);
  - the b = 3 scripts listed in B.3, with outputs `b3data_89.txt` and `tri3q_9.txt`.
- Superseded attempts: `fib*.py` (Björner–Wachs–Welker fibre maps; these fail, but fib2 suggested the closure of
  A.1), `split*.py` (naive coatom splitting; L* is not acyclic), `mij.py`, `order.py`.

### B.5 Exactly what is missing for b = 3 (status 2026-12-12, afternoon)
What remains for b = 3 is the following list, and nothing else. Each item is NOT PROVED.

1. **Homotopy type (or only top-degree concentration of homology) of L(p,q,r) = (0̂, {(p,1),(q,1),(r,1)}) with
   1 ≤ p ≤ q ≤ r** (Lemma 1). The case p = 0 is Theorem A (§B.2).
   - The flag lemma of A.3 applies verbatim (`flag3.py`): L ∖ W is contractible, and W is an upper set. In the
     generic case W is the box {x_d : d ∈ {0,1}^3 ∖ 0}, with x_d ≤ x_{d'} iff d ≥ d'.
   - The beat-point recursion of A.4 then needs the homotopy types of L minus a face of the box. For b = 2 the two
     single-coordinate faces already behave differently (B.4), so this requires a full case analysis over the
     coincidences p = q, q = r, gaps of 1, and the (1,1) restriction. I did not finish it.
   - Numerical: concentrated for a ≤ 9. The Betti numbers obey the pattern of A.4, β(L(p,q,r)) = β(L(p,q,r−1))
     for r ≥ q+2 (all such cases with a ≤ 9), consistent with L(p,q,r) ≃ Σ L(p,q,r−1).
2. **Homotopy type (or concentration) of L(y_l) for 1 ≤ l ≤ a−1** (Lemma 2). The cases l = 0 and l = a are proved
   (§B.2). Here W is larger and irregular (`flag3.py` output), and the lower intervals are not products: β of
   L({(5,2),(2,1)}) is 7, while the product formula gives 4.
3. **Surjectivity of ∂ over Z** (Lemma 3). Over Q it holds for a ≤ 9 through a cover of fixed shape. Over Z it holds
   for a ≤ 8 by my own check, and for a = 9, 10 by ANS-151 (integral Smith form, NUMERICAL). The local
   triangular form fails integrally at a = 9 because of torsion in the pieces L(y) ∖ G.

If items 1 and 2 are proved, then V̄_{a,3} has homology only in degrees a and a−1, with H̃_{a−1} = coker ∂
(§B.1, PROVED implication).

### B.6 Lemma 1: partial progress (afternoon of 2026-12-12)
- **Model.** The abstract model `model3.py` describes L(p,q,r) for all a. Its elements are (sorted triple t, flag f),
  with at most one part equal to 1. The order is: some permutation gives t ≤ u componentwise, and if f = 1, g = 0
  that permutation gives one block a gain of ≥ 2. It agrees with S_{a,3} for a ≤ 7.

- **Generic step: L(p,q,r) ≃ Σ L(p,q,r−1) for r ≥ q+2.**
  - Let c = (p,q,r−1), flagless. By (F1) it suffices that A := L ∖ {c} is contractible.
  - The first part is PROVED, given the product form of W (machine-checked for a ≤ 10). W = W'' × {deficit 0 or 1 in the r-block}, because r ≥ q+2 makes the r-block
    distinguishable near the top. In A, remove the elements (s, r−1) of W in order of increasing deficit:
    - each has up-set {(s, r)} ∪ {(s', r) : s' > s} ∪ {(s', r−1) : s' > s};
    - once the higher ones are gone, that up-set has the minimum (s, r), so (F2) applies.
    - Hence A ≃ K := (L ∖ W) ∪ U, where U = {w ∈ W : the largest part of w is r} ≅ the b = 2 set W for (p,q).
  - **Missing: K is contractible.** This is NUMERICAL: K and L ∖ {c} are acyclic, and W has the product form, for
    every (p,q,r) with r ≥ q+2 and a ≤ 10 (`l3K.py`, 0 failures).
  - Unwinding K by the A.4 trick needs L minus faces of the box, for smaller triples. So the induction hypothesis
    has to be a statement about "L(t) minus a face", with the face chosen depending on which coordinates are
    separated by ≥ 2. I have not closed this induction.

- **After the generic step, Lemma 1 reduces to r ∈ {q, q+1}.** Betti numbers (`l3explore.py`, a ≤ 9):
  - β(L(p,q,q+1)) for (1,2,3), (1,3,4), (2,3,4): 2, 3, 8.
  - β(L(p,q,q)) for (1,2,2), (2,2,2), (1,3,3), (2,3,3), (3,3,3), (1,4,4): 1, 1, 1, 3, 1, 2.
  - There is no single-coatom splitting in these cases: L ∖ c is never acyclic for c of the form (p,q,q) or
    (p,q−1,q+1), etc. So they need the wedge-over-W argument of A.4 Claims 3–4, with a 3-dimensional W.
- Status of Lemma 1 for all a: **NOT PROVED.** It is reduced to (i) the contractibility of K above and (ii) the two
  boundary families r = q and r = q+1.
- **Face-removal table.** `l3M_9.txt` gives, for every triple with a ≤ 9 and every coordinate set T, the total Betti
  number of M(t,T) = L(t) minus the box elements whose deficit is supported in T ("C" means acyclic).
  - M(t,{1,2,3}) = L ∖ W is always acyclic.
  - Otherwise the answer depends on the gap pattern (r − q, q − p ∈ {0, 1, ≥ 2}) and on whether p = 1 (the (1,1)
    restriction). For example, M(t,{3}) is acyclic whenever r ≥ q+2. The only other case with a ≤ 9 is the degenerate (2,2,2).
  - An induction for Lemma 1 has to carry this whole table as its hypothesis. That is the remaining piece of work:
    finite case bookkeeping in the style of A.4, with no new idea visibly needed.

---

*Editorial note (added on publication; not part of the report; lines 1–377 unchanged except lines 3–5, 24, 278 and 314, which were neutralized: a working folder, task numbers and resource settings).* §A (Theorem A, b = 2) was refereed ACCEPT by a separate Claude instance in ANS-152, with three editorial points; the version of the proof with those points applied is `proofs/results_2026-12-12d.md` §1. §B.1 (the reduction of b = 3 to Lemmas 1–3) and §B.2 were refereed ACCEPT in ANS-152 Parts C–E; its editorial point D-1 (the sign of ν(a,3) before Lemma 3 is proved) is applied in the report itself. Lemmas 1–3 are **not proved** for general a. The final verdicts (ANS-152 Part E, for this version) are ACCEPT for §A, §B.1 and §B.2. Following ANS-152 points E-1 and E-2, the statements labelled "PROVED, computer-assisted" or "PROVED by computer" for b = 3 (Summary, lines 35–37; §B.3: recursive atom orderings, integral triangular covers, the a = 9 search) should be read as NUMERICAL: they were **not** re-checked by the referee, and a = 9, 10 rest on ANS-151. Following point E-3, the "PROVED" in §B.6 is conditional on the product form of W, verified only for a ≤ 10; §B.6 was not refereed. ANS-151, cited here, is a data report that was incomplete at publication time and is not part of this repository; its numbers quoted here are numerical and not refereed. No novelty is claimed beyond `proofs/results_2026-12-12d.md` §0. The programs named here are not part of this repository. No human has checked this report.
