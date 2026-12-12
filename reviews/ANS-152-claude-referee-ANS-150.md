# ANS-152 (Claude, separate instance): referee of ANS-150 (homotopy type of V̄_{a,2}, V̄_{a,3}) and priority check

Written 2026-12-12 12:13 JST (from `date`; §A verdict). Constraints: no Lean;
one process at a time, within fixed resource limits. I did not read the code of ANS-150 (verify_b2.py, lij.py) or the data
files of ANS-151. All numbers below come from my own scripts:
- lab.py: builds V_{a,2} from multisets.
- res.cpp: reduced Betti numbers over F_p by a minimal-generator complex. It is reused from ANS-148, where it was
  validated against known values.

## Part A. Priority check (reported 11:31 JST)
Nothing found, within the search below, that answers Krstic's question for (a,2) or (a,3), or proves shellability or a
wedge of spheres for Π_n/S_λ with λ = (a,2).

Searched:
1. OpenAlex, works citing Babson–Hersh (W2167574130): 41 works.
   - From 2024 on, the only relevant one is Krstic (2026-11-29).
2. Zenodo record 24662811.
   - Only version 1.0.0 of 2026-11-29 exists (versions API: total 1, is_last true).
   - It has no cited-by entries.
   - Its text still has "We have no proof" for the (a,2) formula and asks "Is this the case for all λ=(a,2) and (a,3)?".
3. OpenAlex text searches, from 2024 on.
   - "partitions of a multiset": 152 hits. Relevant: Krstic, and Mirzavaziri–Yaqubi arXiv:2611.18194, whose abstract
     treats only the Möbius function for q²∤n.
   - "quotient of the partition lattice": 0 hits.
   - "Young subgroup" + partition lattice + homotopy: 21 hits, only Krstic relevant.
4. arXiv API.
   - abs:"partitions of a multiset": 9 hits, none on topology.
   - "partition lattice" AND "Young subgroup": 0 hits.
5. Older literature, none of which treats this object:
   - Babson–Hersh Thm 5.1 covers hooks (m,1^k) only.
   - Arone–Brantner (arXiv:1801.01491) quotient the topological orbit space, quoted as "|Πn|/Σn1×⋯×Σnk". This is
     not the orbit poset; Krstic also warns that the two differ. The wording of Cor. 8.27 was not retrieved.
   - Hersh (math/0311262), Kozlov, Hultman: quotient complexes Δ(P)/G only.
   - Ziegler: λ = (n) only.
6. GitHub repository search: 0 hits for Krstic or for multiset partition posets.
7. lefttosolve2/open-math-agents issue search.
   - "Babson": open PR #261566 (2026-12-12T01:20Z), "Problem proposal: Is the poset of partitions of the multiset
     {1^a, 2^b} a wedge of top-dimensional spheres for b = 2 and b = 3?". It states "I know of no proof or
     counterexample". Quoted from a web fetch; I did not identify the author.
   - "partition lattice", 24 hits: none relevant.
   - "multiset", 532 hits: about 20 inspected, none relevant.
8. Our public repository: no claim on the homotopy type for (a,2).

Not reached: Google Scholar; the full texts of Hultman and Kozlov.

## Part B. Referee of ANS-150 §A (b = 2): verdict **ACCEPT (with minor editorial points)**

I re-derived every step by hand. The argument is correct. The points below are expository; none affects the result.

**A.1 (closure c and cone attachment): correct.**
- The function c (merge the blue-containing blocks) is well defined on P' = V̄ ∖ {C_i}.
- It is extensive and monotone.
- Its values avoid 1̂: c(x) = 1̂ forces x to consist of one or two blue blocks only, i.e. x = 1̂ or x = C_i.
- The image has the minimum {(0,2), 1, …, 1}, so Δ(P') is contractible. Quillen's closure lemma needs only extensive
  plus monotone.
- The C_i are maximal and pairwise incomparable, and each link is Δ(0̂,C_i). Gluing cones onto a contractible
  subcomplex gives the wedge of suspensions.
- The case a = 2, i = 1 (a single point) is handled correctly.

**Fibre lemma on lower intervals: correct.**
- For t ∈ S and x < t, the fibre {s ∈ S̄ : s ≤ x} is literally the same set as in ANS-133 §A.
- The contraction φ(Q) = Q + z stays below x.
- So the ANS-133 proof applies verbatim to (0̂,t).

**A.2 (model and order): correct.**
- A (2,0) of the smaller element goes either to the (2,0) of the larger one or into a blue block. A blue block gaining
  ≥ 2 reds is needed exactly when f = 1 and f' = 0.
- In the cases f = 0, f' = 1, the needed singletons exist automatically, by counting reds.
- Rank = p + q + f.
- Point 1 (editorial): "the order does not depend on a" should say that the interval below D(p,q,0) in S_{a,2} is
  isomorphic, by deleting the a−p−q extra red singletons, to the interval below the top of S_{p+q,2}.

**A.3 (flag lemma): correct.**
- W is an upper set. A flagged y ≥ x gets its (2,0) from two red singletons of x, so h(x) ≤ y.
- h is extensive and monotone on L ∖ W in all four flag cases.
- The image has the minimum D(0,0,1).
- Explicit W, rederived: total gain 1 gives w1 and w2. Total gain 2 split 1+1 gives w3, unless the swap matching is
  available with gains 2 and 0. The swap is available iff j ≤ i+1, and it gives gains (2,0) exactly when j = i+1.
- Up-set of w3: D(i−1,j−1,1) is not ≤ top, because no matching gives a gain ≥ 2.
- Point 2 (editorial): h(x) is undefined when x has fewer than two red singletons, i.e. when x has rank a−1. W should be
  defined as "flagless x with h(x) undefined or h(x) ∉ L". The text's "D(p,q,1) ∉ L" means this tacitly.
- Point 3 (editorial): the lemma needs j ≥ 2, so that e = D(0,0,1) ∈ L. This is said only inline. The single excluded
  case L(0,1) = ∅ is the base.

**A.4 (recursion): correct.**
- (F1) holds because Δ(Q ∪ M) is Δ(Q) with cones on the Δ(Q_{<m}) attached.
- (F2) holds because the link Δ(Q_{<x}) * Δ(Q_{>x}) is a cone.
- Claim 1: in A = L ∖ {w1}, the up-set of w3 is {w2}. Also (L∖W)_{<w2} = L(i−1,j) ∖ {D(i−1,j−1,0)} = A(i−1,j), and
  j ≥ (i−1)+2 still holds.
- Claim 3: for i = 1, D(1,1,0) ∉ S, so W = {D(0,2,0)}.
- Claim 4: for i = 2, w3 = D(1,1,0) is absent, and L(2,2) ≃ Σ L(1,2) ≃ Σ² L(0,2). For i ≥ 3, removing
  D(i−1,i−1,0) from L(i−1,i) leaves (L'∖W') ∪ {D(i−2,i,0)} ≃ Σ L(i−2,i).
- Dimensions: every step adds 1 to both sides, so every L(i,j) is a wedge of S^{i+j−2}.
- Counts: b(i) = b(i−1) + b(i−2) with b(0) = b(1) = 1, and β(L(i,i)) = F_{i−2}. The induction on i+j is
  well founded.
- Conclusion: V̄_{a,2} is a wedge of S^{a−1}. The number of spheres is |χ̃| = |ν(a,2)|. The sign (−1)^{a−1} of ν(a,2)
  is consistent with this, checked from the strip series for 2 ≤ a ≤ 19.
- The closed count Σ_{i<a/2} F_i + [a even, a ≥ 4] F_{a/2−2} equals |ν(a,2)| from (−1+x²+x³)/((1+x)(1−x²−x⁴)) for
  2 ≤ a ≤ 59 (checked numerically). This identity is not needed for the theorem.

**Independent numerics (lab.py, mod 2 and mod 1000003, a ≤ 12): all pass.**
- T1: the reduced Betti numbers of V̄_{a,2}, computed in V itself, are concentrated in degree a−1 with value |ν(a,2)|:
  1, 2, 3, 4, 5, 7, 9, 12, 15, 20, 25.
- T2: for every C_i, the interval (0̂,C_i) computed in V, not in S, has Betti F_i (i < j), F_{i−2} (i = j) or 0 (a=2,
  (1,1)), in degree i+j−2. This tests A.1, the fibre lemma and A.2–A.4 together.
- T3: in S, for every (i,j) with i+j ≤ 12:
  - W computed from its definition equals the predicted {w1, w2, w3} (minus D(1,1,·));
  - L ∖ W is acyclic;
  - A(i,j) is acyclic for j ≥ i+2;
  - h maps L ∖ W into L ∖ W monotonically;
  - L computed in S and in V have equal Betti numbers.
- T4: Δ(P') is acyclic.

At p = 2 the Betti numbers agree with p = 1000003, so there is no 2-torsion in this range. This is consistent with, but
of course weaker than, the proof.

**Gaps (§A): none of substance.**
1. Editorial: state the isomorphism behind "the order does not depend on a" (A.2).
2. Editorial: define W with "h(x) undefined" included (A.3).
3. Editorial: state j ≥ 2 as a hypothesis of A.3, with L(0,1) as the base.
4. Editorial: (F1) for several m needs them pairwise incomparable and with no m below another. The text says
   "antichain", which suffices; in Claim 3 the antichain is {D(i,i,0), D(i−1,i+1,0)}, which is fine.

Priority status of Theorem A: see Part A. Within this search no earlier proof for λ = (a,2) was found. The open PR #261566
poses the same question and was opened before the proof existed.

## Part C. Referee of ANS-150 §B.1–B.2 (b = 3): verdicts

Added 2026-12-12 12:14 JST (from `date`). Scope: B.1 and B.2, as these stood at that time.

### C.1 B.1, the reduction: **ACCEPT (minor wording)**
**Contraction of A = V̄ ∖ B.**
- B is an upper set, B2 consists of the coatoms {(a−l,2),(l,1)}, and B3 sits one rank lower.
- On A, c (merge all blue-containing blocks) keeps the pure-red block of x, so c(x) ∈ A and c(x) ≠ 1̂.
- c is extensive and monotone, and its image has the minimum {(0,3), 1, …, 1}. So Δ(A) is contractible.
- Every x < z ∈ B3 has at least 4 blocks but only 3 blues, so L(z) ⊂ A.
- The only elements above z are the two-block merges, which lie in B2. So B3 is an antichain of elements maximal in
  A ∪ B3, and Δ(A ∪ B3) ≃ ⋁ Σ L(z).

**Exact sequence.**
- It is the sequence of the triple (V̄, A ∪ B3, A). Since Δ(A) is contractible, H(V̄, A) = H̃(V̄).
- By excision on the cones, H(A ∪ B3, A) = ⊕_z H̃_{*−1}(L(z)) and H(V̄, A ∪ B3) = ⊕_y H̃_{*−1}(L(y)).
- The description of the (y,z) component of ∂ is correct up to sign. The map goes through H(L(y), L(y) ∖ z), and z is
  maximal in L(y) with link L(z).

**Why Lemmas 1–3 give a wedge.**
- Dimensions: dim L(y) = a−1 and dim L(z) = a−2.
- With Lemmas 1 and 2, the sequence collapses to
  0 → H̃_a(V̄) → ⊕_y H̃_{a−1}(L(y)) →∂ ⊕_z H̃_{a−2}(L(z)) → H̃_{a−1}(V̄) → 0.
  All other H̃_k(V̄) vanish.
- Lemma 3 over Z gives H̃_{a−1}(V̄) = 0.
- H̃_a(V̄) is free, being a subgroup of a free group (top homology is free).
- Its rank is Σβ(L(y)) − Σβ(L(z)) = |χ̃| = |ν(a,3)|.

**π_1 claim (a ≥ 3).**
- L(z) is connected: by Lemma 1 it has H̃_0 = 0 when a−2 ≥ 1, and it is nonempty. So Σ L(z) is simply connected, and
  so is the wedge.
- Each L(y) is connected by Lemma 2, so attaching each cone C L(y) kills only the image of π_1(L(y)) (van Kampen), and
  simple connectivity is preserved. The cones meet only inside A ∪ B3, so they can be attached one at a time.
- Hurewicz then gives an (a−1)-connected space with H_a ≅ π_a free. A map from a wedge of S^a realising a basis is a
  homology isomorphism between simply connected CW complexes. By Whitehead it is a homotopy equivalence. Correct.

**Points to fix.**
1. Editorial: the π_1 argument needs a ≥ 3, and the text says so. The case a = 2 should be cited explicitly from the
   computation (RAO of S_{2,3}).
2. Editorial: "the z containing two (1,1) blocks have contractible L(z) by the φ-argument" should be spelled out.
   - Such z ∉ S, so the lower-interval fibre lemma (stated for t ∈ S) does not apply directly.
   - Apply Quillen's fibre lemma to S ∩ (0̂,z) ↪ (0̂,z): its fibres are the F_x with x < z, all contractible
     (ANS-133).
   - And S ∩ (0̂,z) = F_z itself, which is contractible by ANS-133 §A(i), since z ∉ S.
   - Correct, but this is one more step than written.
3. Editorial: the justification of the triangular cover is compressed. The precise statement: by the pair sequence,
   H̃_{a−1}(L(y_k)) → ⊕_{z∈G_k} H̃_{a−2}(L(z)) is onto iff H̃_{a−2}(L(y_k) ∖ G_k) → H̃_{a−2}(L(y_k)) is injective.
   - Given Lemma 2, the target is 0, so this is iff H̃_{a−2}(L(y_k) ∖ G_k) = 0.
   - The block-triangular induction (components of y_k land only in G_1..G_k) is correct.

**Independent numerics (lab3.py, computed in V, not in S; p = 2, 3, 1000003; a ≤ 7).**
- Δ(A) is acyclic.
- Every L(y) has homology only in degree a−1, and every L(z) only in degree a−2.
- Σβ(L(y)) = 3, 5, 8, 13, 21, 33 and Σβ(L(z)) = 1, 2, 3, 5, 8, 13, with differences 2, 3, 5, 8, 13, 20.
- These equal β̃_a(V̄_{a,3}) for a = 2..7, matching the ANS-150 table.

### C.2 B.2, cases already proved: **ACCEPT**
- **l = 0.**
  - The (0,1)-slot of y_0 receives exactly one (0,1) block, so L(y_0) ≅ V̄_{a,2}.
  - The z ∈ B3 below y_0 correspond to the C_i.
  - L(y_0) ∖ G_0 ≅ P', which is contractible by A.1. So the first triangular step holds.
  - L(z) ≅ L(k_1,k_2).
- **l = a.**
  - The slot (0,2) receives either (0,2) or two (0,1) blocks, so [0̂,y_a] ≅ [0̂,(a,1)] × 2.
  - Walker's formula, proper part of P × Q ≃ Σ(P̄ * Q̄), with Q̄ = ∅ gives Σ V̄_{a,1} ≃ S^{a−1}.

### C.3 Summary of verdicts
- **§A (Theorem A, b = 2): ACCEPT.** Three editorial points (Part B).
- **§B.1 (reduction of b = 3 to Lemmas 1–3, including the π_1/Hurewicz–Whitehead step): ACCEPT.** Three editorial
  points (C.1).
- **§B.2 (y_0, y_a): ACCEPT.**
- Lemmas 1–3 for general a remain open, as ANS-150 states.
- The b = 3 case is not proved, and ANS-150 does not claim it.
- The a = 9 "no triangular cover over Z" result and the torsion examples in L(y) ∖ B3 were not re-checked here.

## Part D. Re-referee of the revised §B.1 (Steps 1–5): **ACCEPT** (two editorial points)

Added 2026-12-12 12:15 JST (from `date`).

**Steps 1–4.** Same content as C.1, now written step by step; still correct.
- Ranks are consistent: z ∈ B3 has 3 blocks, so rank a, so B3 is an antichain.

**Step 5 (S versus V).** Correct. Details I checked:
- A is a lower set, so for x ∈ A_V the fibre {s ∈ A_S : s ≤ x} is exactly the ANS-133 fibre F_x.
- B2 ⊂ S, and B3 ∖ S is exactly the z with two (1,1) blocks.
- The inclusion of the S-triple into the V-triple gives a map of long exact sequences. It is an isomorphism on every
  L(u) term with u ∈ S, and the extra V-terms (u ∉ S) are 0. So ∂ computed in S equals ∂ computed in V, and Lemma 3
  may be checked in S. ANS-150 leaves this naturality implicit.
- The direct conical contraction Q ↦ Q + (1,1) on (0̂,u)_V for u ∉ S, re-derived:
  - Q + (1,1) is formed from a red and a blue singleton of Q. These exist because the (1,1)-slots of u receive only
    singletons when Q has no (1,1).
  - It stays below u and is never u.
  - It is monotone in all three cases. In particular, if Q ≤ Q' and neither contains (1,1), the singletons of Q' in a
    (1,1)-slot of u are singletons of Q.
  - It is ≥ the element {(1,1), 1, …, 1}.
  - So L_V(u) is contractible. This answers my earlier point C.1-2.

**Implications.**
- From (1)+(2): H̃_a = ker ∂ is free and H̃_{a−1} = coker ∂. Correct.
- From (1)+(2)+(3): π_1, Hurewicz and Whitehead as in C.1. Correct.
- a = 2 is now covered by colour symmetry, V_{2,3} ≅ V_{3,2}, and Theorem A gives a wedge of S^2. This answers C.1-1.

**Editorial points.**
1. In "Given Lemmas 1 and 2 only", the identity is rk H̃_a − rk H̃_{a−1} = Σβ(L(y)) − Σβ(L(z)) = (−1)^a ν(a,3).
   Writing |ν(a,3)| assumes the sign of ν(a,3), which is known only numerically. It follows only after Lemma 3.
2. The triangular-cover sentence is unchanged, so point C.1-3 still applies. Suggested wording: "the projection is onto
   iff H̃_{a−2}(L(y_k) ∖ G_k) → H̃_{a−2}(L(y_k)) is injective; by Lemma 2 the target is 0, so iff
   H̃_{a−2}(L(y_k) ∖ G_k) = 0."

**Verdicts (final).**
- §A: ACCEPT.
- §B.1 (revised): ACCEPT, with editorial points D-1 and D-2.
- §B.2: ACCEPT.
- Lemmas 1–3 remain open in general.

## Part E. Delta re-referee of the FINAL ANS-150 (the version the verdicts apply to)

Added 2026-12-12 12:21 JST (from `date`).

**Refereed file:** ANS-150 (the published copy differs only by the neutralized lines listed in its editorial note)
- 26414 bytes, 377 lines, modified 2026-12-12 12:20:33 JST.
- sha256 ba40cff1c14ad355221dfef8b59e3debfd8a2b1515c7a229ba4ccb9e33e11696. This matches the hash the author sent when
  freezing the file.
- The verdicts below apply to this version only.
- Part D (above) referred to the intermediate 12:15 version.

### E.1 §A: the edits change nothing mathematical
- A.2 gains the "independence of a" paragraph: deleting the a−(p+q) red singletons is an order isomorphism onto
  S_{p+q,2}. Correct.
  - Minor wording: "exactly that many surplus red singletons" means the singletons sitting in the singleton slots of
    D(p,q,0). Every element below D(p,q,0) has at least that many red singletons, and the order conditions do not
    mention a.
- A.3 now states the hypothesis i ≤ j, j ≥ 2, (i,j) ≠ (1,1), and defines W with "h(x) undefined".
- A.1 and A.4 are unchanged.
- **§A: ACCEPT (final).**

### E.2 §B.1 Steps 1–5 and the implications: ACCEPT (final)
Re-read line by line.
- **Step 1.** c keeps a pure-red block; its image has the minimum {(0,3)}, which lies in A.
- **Step 2.** x < z splits some (p,1), which leaves a pure-red piece, so L(z) ⊂ A. The elements above z lie in B2.
  B3 has constant rank a.
- **Steps 3 and 4.** As in C.1.
- **Step 5.**
  - For u ∈ B ∖ S (two (1,1) blocks), the two-stage argument is correct:
    - Quillen on S ∩ (0̂,u) ↪ (0̂,u), with fibres F_x for x < u, all contractible by ANS-133;
    - then S ∩ (0̂,u) = F_u, which is contractible by ANS-133 (i).
  - The ladder remark is correct. The maps on relative groups are, under excision, the inclusions L_S(z) → L_V(z).
    These are isomorphisms for z ∈ S, and the extra V-summands are 0. So ∂_S = ∂_V.
- **"Given Lemmas 1 and 2 only".** H̃_k = 0 for k ∉ {a−1, a}, H̃_a = ker ∂ is free, H̃_{a−1} = coker ∂, and the
  rank difference is (−1)^a ν(a,3). Its equality with |ν| is now stated as holding only after Lemma 3. Correct.
- **a = 2.** V̄_{2,3} ≅ V̄_{3,2}, and Theorem A gives |ν(3,2)| = 2 spheres S^2. This agrees with β̃_2 = 2 in my
  lab3 run. Correct.
- **Triangular cover.** Now stated as "onto iff injective; by Lemma 2 iff the source is 0". Correct.

### E.3 §B.2: ACCEPT (final), including the new item
The new item "A_1 = A ∪ G_0 ∪ {y_0} is contractible" is correct.
- A_1 is a lower set: the B-elements below y_0 are exactly G_0.
- Δ(L(y_0)) and Δ(A ∪ G_0) are the same cones z * Δ(L(z)), z ∈ G_0, glued onto contractible bases: P' by A.1, and
  A by Step 1. Moreover L(z) ⊂ L(y_0) ∖ G_0 ⊂ A.
- So the inclusion is an equivalence by the gluing lemma. Adding the cone on L(y_0) gives the mapping cone of an
  equivalence, which is contractible.

### E.4 Wording of unproved material (§Summary, §B.3, §B.5, §B.6)
- §B.5: every item is marked NOT PROVED, and the closing implication is the PROVED one from B.1. Fine.
- §B.6: the final status is "NOT PROVED". Fine.
- **E-1 (wording, should be fixed before staging).** Summary, lines 35–37, says "PROVED, computer-assisted, … for
  a = 9 using in addition ANS-151". But §B.3 and §B.5 of the same file call ANS-151 "NUMERICAL" (Smith normal form).
  A conclusion that depends on a NUMERICAL input should not be labelled PROVED. Suggested wording: "a ≤ 8:
  computer-assisted (integral computations of ANS-150, not independently re-run by the referee); a = 9, 10:
  NUMERICAL, via ANS-151."
- **E-2 (wording).** "PROVED by computer" for a ≤ 7 (by a recursive atom ordering, RAO) and "computer-assisted" for
  a ≤ 8 (integral triangular covers) are computer proofs. I have not certified them:
  - my own runs (lab3.py) are mod-p homology for a ≤ 7, computed in V;
  - these agree with every number in the table, but they certify neither integrality nor the RAO;
  - the published text should say these computations are unrefereed.
- **E-3 (wording).** §B.6, line 353: "The first part is PROVED, given the product form of W (machine-checked for
  a ≤ 10)". For general a this is a conditional statement whose hypothesis is only checked numerically. Suggest:
  "PROVED conditional on the product form of W, which is verified only for a ≤ 10". I did not referee the B.6
  removal argument itself; it is outside the PROVED claims.
- Cosmetic: §C (Files) sits between §B.4 and §B.5.

### E.5 Final verdicts (for sha256 ba40cff1…1696)
- §A (Theorem A, b = 2, all a ≥ 2): **ACCEPT**.
- §B.1 (reduction, Steps 1–5, both implications, the a = 2 remark): **ACCEPT**.
- §B.2 (l = 0, A_1 contractible, l = a): **ACCEPT**.
- §Summary: **MINOR**. Points E-1 and E-2 are labels of computer-assisted and NUMERICAL claims for a = 8, 9, 10;
  the mathematics is not affected.
- §B.5–B.6: status notes, correctly marked NOT PROVED, apart from wording point E-3.

---

*Editorial note (added on publication; not part of the report; lines 1–314 unchanged except lines 1, 3–5, 7, 39, 124, 125, 246, 248 and 295, which were neutralized: working folders, task and process names, resource settings, and a priority sentence reworded to the scope of the search). The hash in Part E is that of the refereed file before this neutralization; the published ANS-150 differs from it only in the lines listed in its editorial note.* This report is by Claude, a separate instance from the author of ANS-150, and is **not refereed** itself; it is not a peer review. The literature search of Part A is limited to the sources listed there; Google Scholar and the full texts of Hultman and Kozlov were not reached, and the wording of Arone–Brantner Cor. 8.27 was not retrieved. Its editorial points on ANS-150 §A are applied in `proofs/results_2026-12-12d.md` §1. The programs named here are not part of this repository.
