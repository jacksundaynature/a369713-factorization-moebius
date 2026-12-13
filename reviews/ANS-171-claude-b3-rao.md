> **Editorial note (2026-12-13, revised).** Working note of a Claude session (REQ-171), published as written; this version replaces the earlier one and adds §7 (all a). Referee reports by OpenAI Codex: ANS-174 (a ≤ 30 re-verified with an independent program; augmentation correction to §2.4(4), now incorporated), ANS-175 (all a: NOT ESTABLISHED, gaps listed), ANS-176 (independent re-implementation, all table entries agree, one universal gap left), ANS-181 (that gap closed by an independent exact symbolic computation; verdict PROVED, computer-assisted, under stated trust assumptions; the repairs to Lemma T from ANS-176 §4 are now incorporated in §7.4; §8 lists the consequences for all a and separates what was already known by other routes). No human has checked the author's work or this report; no novelty is claimed and no systematic literature search was made. File links inside the report point to the working folders of the session; the programs are in `scripts/rao-all-a/` (author) and `scripts/rao-all-a-referee/` (referee), the type table in `data/rao_types/`.

# REQ-171 — the open step of the b = 3 case: a fresh look

Author: a Claude instance (fresh eyes; did not continue the Codex route). Date: 2026-12-13.
Nothing here is refereed or peer-reviewed. No novelty is claimed. No human has checked anything here.

Status labels used below:
- **PROVED** — a complete paper proof written here (unrefereed).
- **COMPUTER-ASSISTED** — a finite certificate produced and re-checked by the programs in this folder (unrefereed; the programs are mine and have not been reviewed by anyone else).
- **NUMERICAL** — exact finite computation (e.g. ranks over a prime field), not a certificate of the full statement.
- **REFUTED** / **CONJECTURE** / **OPEN** — as named.

## 0. Summary

1. **Restatement (§1).** In my notation the open claim is: *every lower interval of one explicit infinite graded poset S_∞ is Cohen–Macaulay over ℤ* (equivalently: free homology concentrated in the top degree). The project's condition "A_x ↠ ker B_x" for x = J(k,l) or x = {(a,3)} is the middle-exactness instance of this, under the induction hypothesis. The restatement was checked against brute force (order complexes for a ≤ 6, the order relation for a ≤ 10, all published Betti numbers).
2. **Main finding (§2): S_{a,3} is CL-shellable (it has a recursive atom ordering, RAO) for every a ≤ 30. COMPUTER-ASSISTED.** The RAO was found by a short backtracking search for every 1 ≤ a ≤ 30. Its certificate was then re-verified, for **every a ≤ 30**, by a second program that uses an independent implementation of the order (brute-force grouping of multiset blocks). A third check: the number of falling chains of the induced CL-labelling equals |ν(a,3)| for every a ≤ 30 (1, 2, 3, 5, 8, …, 122193 at a = 30), and the number of falling chains from 0̂ to *every* element x equals the top Betti number of (0̂,x) computed independently (all x, a ≤ 14).
3. **Consequences (§2.4, PROVED from 2 by standard theory).** For every a ≤ 30: V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a; every Q_{k,l} with k + l ≤ 30 and every L(p,q,r) with p + q + r ≤ 30 is a wedge of top-dimensional spheres; hence Lemma 2, Lemma 3 (∂ onto over ℤ) and A_x ↠ ker B_x hold for all these parameters. For the last statement, the flag complex must keep its augmentation at the endpoints where the flag-complement is empty; see the correction in §2.4(4), taken from the independent referee report ANS-174. This covers the a = 14 frontier of ANS-166 ((8,6), (9,5), (10,4), (11,3), (12,2) and V̄_{14,3}).
4. **Why this is a "reason", not just more data.** CL-shellability is a uniform structural property, inherited by every interval, and it produces integral bases (falling chains) in which every residue map is, on the relevant rows, a signed coordinate projection (§2.5, PROVED). This is the kind of triangular structure the earlier rounds looked for in non-adapted bases (the a = 13 failure of the "single-triangle minor" conjecture concerns those bases; in falling-chain bases unit rows exist for structural reasons, although I did not recompute the a = 13 matrix in them).
5. **All a (§7): S_{a,3} admits an RAO, hence is CL-shellable, for every a ≥ 1. Referee verdict ANS-181: PROVED (computer-assisted).**
   - **History.**
     - ANS-175 found the argument NOT ESTABLISHED and named two gaps: the universal bridge for Lemma O and for Lemma T.
     - ANS-176 re-implemented the local computation from the specification of §7.8 alone. Every table entry matched, and Lemma T became complete with four repairs, which are now incorporated in §7.4.
     - ANS-181 closed the remaining universal invariance of p3 and p4 with Codex's own symbolic execution. It used exact Fourier–Motzkin elimination and separately checked nonnegative-combination certificates for every comparison, and covered all 6,354 unbounded non-near-top coarse types. The 5,764 types with a unique realization were settled by ANS-176's concrete check.
   - **Trust assumptions, as stated in ANS-181:**
     - the paper lemmas M, U, B and corrected T, the execution argument, the lifting Theorem 7.2, and the standard implication RAO ⇒ CL-shellable;
     - the correctness of Codex's independent implementations (REQ-176, REQ-181) and of its certificate checker;
     - faithful execution of Python's exact arithmetic.

     My own programs (`gen.py`, `sym.py`, `indep.py`) are **not** needed as trusted components.
   - **Status.** No human has checked any of this. No novelty is claimed.

Side observations (§3): the dual poset (S_{8,3})* has **no** recursive coatom ordering (two independent implementations), so "peeling coatoms from the top" cannot be organized lexicographically for the global interval, while "building from the atoms" works; minimal common upper bounds of two atoms can lie far above them (distance 8 at a = 14), which matters for any hand proof.

## 1. Restatement in my notation

### 1.1 The poset S_∞

An element is x = (B, f):
- B is a multiset of *blue blocks* (r, c) with c ≥ 1 blue elements and r ≥ 0 red elements, Σc = 3. So B has one of three shapes: U(m) = {(m,3)}; J(k,l) = {(k,2),(l,1)}; D(p,q,r) = {(p,1),(q,1),(r,1)} (sorted p ≤ q ≤ r).
- f ∈ {0,1} records one pure red block (2,0) (written with a superscript +).
- Constraints (the support conditions): no block (0,3); at most one block (1,1) (so D(1,1,r) is excluded); (2,0) at most once (built into f).
- The **weight** is w(x) = Σ r + 2f.

Order: x ≤ y iff there is a surjection s from the blue blocks of x onto the blue blocks of y such that for each blue block Y of y the blue counts add up exactly and Σ_{s(X)=Y} r(X) ≤ r(Y); and, if f(x) = 1 > f(y), some Y has r(Y) − Σ_{s(X)=Y} r(X) ≥ 2 (the red pair of x is absorbed there).

Rank: rk(x) = 3 + Σr + f − #(blue blocks). Bottom 0̂ = D(0,0,0).

**Fact (PROVED by inspection).** w is order-preserving, and for every a ≥ 1 the support subposet S_{a,3} ⊂ V_{a,3} of the project (inventory 2026-12-12d §1.1) is isomorphic to S_{≤a} := {x ∈ S_∞ : w(x) ≤ a}, with top U(a) = {(a,3)}. (An element of S_{a,3} is its blue blocks, its possible (2,0), and a − w red singletons; the grouping of blocks of x into blocks of y is exactly the rule above, red singletons going anywhere.) The order does not depend on a; a only truncates. Checked by brute force against the definition of V_{a,3} (all pairs, a ≤ 10; `test2.py`).

### 1.2 The objects of the three lemmas

L(x) := the open interval (0̂, x). Then (project notation):
- L(p,q,r) = L(D(p,q,r)) (Lemma 1, proved by the project);
- Q_{k,l} = L(J(k,l)) (Lemma 2);
- V̄_{a,3} ≃ L(U(a)) (the support-model equivalence, refereed in the project; also for lower intervals).

### 1.3 Top-homology modules and the Whitney complex

For x ∈ S_∞ put K(x) := H̃_{rk(x)−2}(L(x); R) for a ring R (ℤ unless said otherwise), with K(0̂) := R and K(atom) = H̃_{−1}(∅) = R.

**Lemma 1.3 (PROVED; any ring, no Cohen–Macaulay hypothesis).** K(x) = ker( ⊕_{v ⋖ x} K(v) → ⊕_{u < x, rk u = rk x − 2} K(u) ), where the (v,u) component is the residue K(v) → K(u) for u ⋖ v (and 0 otherwise).

*Proof.* (0̂,x) has dimension rk x − 2, so its top homology is the group of top cycles. A top chain is a sum Σ_v γ_v·v over coatoms v with γ_v a top chain of (0̂,v). Its boundary is Σ_v (∂γ_v)·v ± Σ_v γ_v. The first sum vanishes iff each γ_v is a cycle, i.e. γ_v ∈ K(v). Writing γ_v = Σ_{u⋖v} γ_{v,u}·u, where γ_{v,u} is the residue of γ_v at u, the second sum vanishes iff Σ_{v ⋗ u} γ_{v,u} = 0 for every u of rank rk x − 2, which is the kernel condition. ∎

The **Whitney complex below x** is W_j(<x) = ⊕_{u<x, rk u = j} K(u), j = 0, …, rk x − 1, with differential the sum of residues. (In Lemma 1.3, d∘d = 0 holds with no signs, by the kernel condition.) If every proper lower interval of x is Cohen–Macaulay over R, the rank-filtration spectral sequence (ANS-162 §4.1) gives H̃_{j−1}(L(x); R) ≅ H_j(W(<x)) (with the augmentation at j = 0). So:

**Open claim (OC).** For every x ∈ S_∞, the Whitney complex W(<x) over ℤ is exact except at j = rk x − 1 (where its homology is K(x), free). Equivalently, by induction on rank: every lower interval [0̂, x] of S_∞ is Cohen–Macaulay over ℤ.

Lemma 1 of the project is (OC) for x = D(p,q,r) (proved). Lemma 2 is (OC) for x = J(k,l); Lemma 3 plus the wedge is (OC) for x = U(a) (via the refereed exact sequence: given Lemmas 1, 2, Lemma 3 at a ⇔ H̃_{a−1}(V̄_{a,3}) = 0). Flagged elements and U(m) with m < a are lower intervals of the same kind. ANS-162 §6 (unrefereed) cuts W(<x) down, by the flag closure, to the three-term complex F_0 →A_x F_1 →B_x F_2 and proves B_x onto; "A_x ↠ ker B_x" is then exactly the remaining part of (OC) at x.

### 1.4 Brute-force validation of the restatement

| check | range | result |
|---|---|---|
| explicit order of S_∞ vs the multiset-partition definition of V restricted to the support | all pairs, a ≤ 10 | 0 mismatches (`test2.py`) |
| order complex of V̄_{a,3} and of S̄_{a,3}, reduced Betti numbers over F_2, F_3, F_32003 | a ≤ 5 (V), a ≤ 6 (S) | concentrated in degree a, ranks 2, 3, 5, 8, 13 (`test1.py`) |
| K(U(a)) by Lemma 1.3 over F_32003 vs \|ν(a,3)\| of the project table | a ≤ 20 | equal: 1, 2, 3, 5, 8, 13, 20, 29, 42, 60, 85, 125, 181, 258, 380, 552, 792, 1179, 1727, 2492 (`test6.py`) |
| K(J(k,l)) vs the published Q-ranks | k + l ≤ 13 | equal (e.g. a = 11: 20, 15, 24, 27, 29, 17, 12, 7, 4, 1, 1, 1) |
| Whitney complex exact below every element (all lower intervals CM) over F_2, F_3, F_32003 | a ≤ 18 | no failure (`test4.py`), NUMERICAL |
| *all* intervals [x,y] of S_{a,3} Cohen–Macaulay over F_2, F_3, F_32003 (relative Whitney complexes) | a ≤ 16 | no failure (`allint.py`), NUMERICAL |

New Q-ranks (NUMERICAL, over F_32003; by §2 they are the integral ranks), l = 0, …, a:
- a = 14: 41, 33, 55, 70, 83, 92, 57, 37, 17, 12, 7, 4, 1, 1, 1 (global 258)
- a = 15: 54, 41, 75, 91, 119, 127, 116, 57, 37, 17, 12, 7, 4, 1, 1, 1 (global 380)
- a = 16: 67, 54, 95, 126, 155, 195, 175, 116, 57, 37, 17, 12, 7, 4, 1, 1, 1 (global 552)
(a ≤ 20 in the output of `test6.py`.)

Remark on cost: the recursion of Lemma 1.3 needs only one kernel per element (dimensions in the hundreds); S_{20,3} has 1,055 elements, and the full table for a ≤ 20 takes under two minutes over a prime field.

## 2. Main finding: S_{a,3} is CL-shellable for a ≤ 30

### 2.1 Definition used (Björner–Wachs)

A bounded graded poset P admits a recursive atom ordering (RAO) if its length is ≤ 1, or there is an ordering a_1, …, a_t of its atoms such that
- (i) for every j, [a_j, 1̂] admits an RAO in which the atoms of [a_j, 1̂] that cover some a_i with i < j come first;
- (ii) for all i < j, if a_i, a_j < y then there are k < j and z with z covering a_k and a_j and z ≤ y.

Björner–Wachs (Trans. AMS 277, 1983): P admits an RAO iff P is CL-shellable. CL-shellable ⇒ Δ(P̄) is shellable, hence homotopy equivalent to a wedge of spheres of dimension length(P) − 2, the number of spheres being the number of falling chains = |μ_P(0̂,1̂)|; every closed interval of a CL-shellable poset is CL-shellable. (See also M. Wachs, *Poset topology: tools and applications*, 2007.)

### 2.2 Theorem (COMPUTER-ASSISTED, unrefereed)

**For every 1 ≤ a ≤ 30, the bounded poset S_{a,3} = [0̂, U(a)] admits a recursive atom ordering.**

How it was obtained and checked:
- `rao.py` searches with memoised backtracking on rooted states (x, F) (F = the set that must come first). Atoms are tried in a default sorted order; backtracking is needed in about 10% of the states. Found for every a ≤ 30 (`rao_odd.log`, `rao_22_30.log`; a = 30: 36,104 rooted states, 1.3 GB, minutes).
- `rao_export.py` writes the certificate: every rooted state reached, with its atom order (`rao_cert_a.json`).
- `verify_cert.py` re-verifies a certificate **without using the order code of the search**: it builds S_{a,3} from multiset partitions of {1^a, 2^3} restricted to the support conditions, with the order "blocks of x can be grouped into the blocks of y" by brute force (`poset.py`), checks gradedness, that each order is a permutation of the atoms with the required set first, axiom (ii) for every pair in every state of length ≥ 3, closure (every child state is in the certificate), and counts falling chains. **Passed for every 1 ≤ a ≤ 30**, with falling chains = |ν(a,3)| (`verify_cert.log`, `verify_cert_rest.log`, `verify_cert_big.log`, `verify_cert_21_30.log`; a = 30: 14,508 rooted states, 87,399 atom steps, 122,193 falling chains).
- `rao_check.py` (a third checker, sharing the order code of the search but recomputing covers and axioms) passed for every a ≤ 24 and for a = 26, with falling chains = |ν(a,3)|.
- `rao_lower.py`: for a ≤ 14, the number of falling chains from 0̂ to every element x equals dim K(x) computed by Lemma 1.3 (a different program): 0 mismatches over all 462 elements at a = 14.
- Control: the same generic search (`rao_generic.py`) correctly reports **no** RAO for posets known not to be Cohen–Macaulay: S_{4,4}, S_{5,4} (Krstic's torsion / non-top classes) and V_{8,2} (not CM over F_2 by ANS-151); it finds RAOs for V_{6,2}, S_{8,2}, S_{5,3}, S_{7,3}.

Trust base: Python programs in this folder, the support-model equivalence of the project (refereed), and the Björner–Wachs theory. The programs have not been reviewed by anyone else; an independent re-implementation (another model, or a human) is the obvious first referee step.

### 2.3 Status per range

| a | RAO found | independent verifier (`verify_cert.py`) | second checker (`rao_check.py`) |
|---|---|---|---|
| 1–24 | yes | passed (falling chains = \|ν(a,3)\|) | passed |
| 25–30 | yes | passed (falling chains = \|ν(a,3)\|) | 26 passed; others not run |

### 2.4 Consequences (PROVED from Theorem 2.2, the Björner–Wachs theory, the refereed support-model equivalence and, for item 4, the rank-filtration set-up of ANS-162 §6, which was unrefereed until ANS-174 supplied the justification and the endpoint correction)

For every a ≤ 30:
1. V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a (Krstic's question for λ = (a,3), in this range).
2. Every lower interval of S_{a,3} is CL-shellable; in particular Q_{k,l} (k + l ≤ a) is a wedge of S^{k+l−1} (**Lemma 2**), and L(p,q,r) a wedge of S^{p+q+r−2} (Lemma 1, already proved for all a).
3. **Lemma 3**: ∂ is onto over ℤ (it is the map whose cokernel is H̃_{a−1}(V̄_{a,3}) = 0 once Lemmas 1, 2 hold).
4. **A_x ↠ ker B_x, with the augmentation corrected** (correction from the independent referee report ANS-174, "The augmentation gap in line 115"). This item covers x = J(k,l) with k + l ≤ a and x = {(a,3)}.
   - **Setting.** ANS-162 §6.1 (unrefereed) defines W(x) as the flag exceptions in L(x). It cuts the Whitney complex down to F_0 →A_x F_1 →B_x F_2, using the fact that the complement C = L(x) \ W(x) is a contractible lower ideal.
   - **Where the literal statement fails.** C is *empty* when x = U(1) or x = J(1,1), and also for the lower-rank endpoints J(0,0), J(1,0) and J(0,1). For x = U(1) and x = J(1,1), L(x) is a 4-cycle with vertices D(0,0,1), J(0,0) < J(1,0), J(0,1). The unaugmented complex is ℤ² → ℤ² → 0, with A_x = ((1,1),(−1,−1)) and B_x = 0. Its middle homology is ℤ, while H̃_0(L(x)) = 0. So the literal unaugmented assertion is **false** at these two endpoints.
   - **Repair.** When C = ∅, retain the augmentation K(0̂) = ℤ in its degree. For the two endpoints above, the complex becomes ℤ² → ℤ² →(1 1) ℤ, which is exact in the middle.
   - **Corrected statement.** In general, use the augmented relative rank complex of the pair (ΔL(x), ΔC). When all proper lower intervals of x are Cohen–Macaulay, the rank-filtration spectral sequence has one nonzero row, and its middle homology is H_{rk x − 3}(ΔL(x), ΔC; ℤ) ≅ H̃_{rk x − 3}(L(x); ℤ). This is 0 by items 1–2. When C = ∅, the same holds with the augmentation retained.
   - **Coverage.** This argument is the one given in ANS-174. It does not need the separate claim that B_x is onto. It applies verbatim in the all-a setting of §7: the endpoints with C = ∅ are the small fixed elements listed above, for every a.

Proof sketch of 2: [0̂, J(k,l)] is an interval of the CL-shellable poset S_{k+l,3}, hence CL-shellable, hence its proper part is shellable of dimension rk(J(k,l)) − 2 = k + l − 1; shellable complexes are homotopy wedges of top spheres with free top homology; transfer to V by the lower-interval support equivalence. ∎

### 2.5 Falling-chain bases make the residue maps triangular (PROVED, given a CL-labelling)

Fix a CL-labelling of S_{a,3} (e.g. the one induced by the RAO). For x, let Fall(x) be the falling maximal chains of [0̂, x]. Shelling theory gives: evaluation of a top cycle on the chains of Fall(x) is an isomorphism ev_x : K(x) → ℤ^{Fall(x)} (the matrix of the shelling cycles against the homology facets is unitriangular).

**Claim.** Let c ⋖ x. For m ∈ Fall(c) such that m ∪ {x} ∈ Fall(x), the m-row of the residue K(x) → K(c), written in the coordinates ev_x, ev_c, is ±(unit vector at m ∪ {x}).

*Proof.* By Lemma 1.3 the residue keeps the chains through c and deletes c, so ev_c(res v)(m) = ±v(m ∪ {c}), i.e. the coefficient of v on the maximal chain m followed by x. If that chain is falling it is one of the ev_x coordinates. ∎

So in falling-chain bases a residue map is a signed coordinate projection on all rows whose falling chain extends falling through x. In these bases unitriangular minors appear for structural reasons; the a = 13 failure in ANS-166 §4 concerns other bases (recursive kernel bases), and its two-vector repair is consistent with this.

## 3. Ideas tried and their outcome

1. **Equivariant description (S_n, GL, Specht/Lie modules): NOT APPLICABLE as stated.** S_{a,3} is an orbit poset of Π_{a+3} under S_a × S_3, and its lower intervals are *not* quotients of lower intervals of the labelled poset by stabilisers: below J(k,l), a triple D(p,q,r) can have lifts with different parts in the lone block (e.g. D(1,2,3) lies below J(4,3) with 3 in the lone block (1 + 2 ≤ 4) and also with 2 in the lone block (1 + 3 ≤ 4); these two lifts are not related by the stabiliser S_2 of the pair). So Δ(orbit poset) ≠ Δ(poset)/G and the representation-theoretic descriptions do not apply directly. Not pursued further. Heuristic only: the poset of blue shapes Π_b/S_b (3 > 21 > 111) is a chain exactly when b ≤ 3, and b = 4 fails (Krstic's (4,4)); this is consistent with CL-shellability being special to b ≤ 3, but I have no argument.
2. **Uniform atom-ordering rules by move type: REFUTED.** Ordering the atoms of [x, 1̂] by move type (create flag F, add a red R, absorb the flag A, merge M) with ties by block size, with the required set first and no backtracking: all 48 such rules fail already at a = 6 (`greedy_rule.py`). Explicit obstructions (`rule_diag.py`): at x = D(0,0,2)+ the two absorbing atoms D(0,2,2), D(0,0,4) cannot both precede the others (y = J(2,4) violates (ii)); at x = J(0,2)+ with the forced first set {J(1,2)+, J(0,3)+, J(0,4), J(2,2)}, J(1,2)+ before J(0,3)+ fails at y = J(2,4) unless J(2,2) comes earlier.
3. **One global total order inducing the RAO greedily: REFUTED** for 10 natural orders at a = 8 (`global_order.py`).
4. **The found RAO is mostly the default order.** At a = 14, 168 of 1,637 rooted states deviate from "required set first, then sorted". The deviations depend on small gaps between red counts: e.g. at D(2,3,5) with required set {D(2,3,5)+, D(2,3,6), D(2,4,5)} the RAO puts D(2,4,5) (red to the middle block) before D(2,3,6), and at D(2,3,5)+ (gap 2) red-to-middle precedes red-to-largest while at D(2,3,6)+ (gap 3) the opposite holds (`rao_dev.py`).
5. **Local type determines the decisions (NUMERICAL).** Encode a rooted state by the truncations to [−C, C] of all linear forms Σ ε_i r_i (ε_i ∈ {−1,0,1}) of its red counts, the blue shape, the flag, the slack a − w truncated at C, and the types of the atoms with their membership in the required set. With C = 10, the atom order chosen by the search is a function of this type in every state at a ≤ 24 (0 conflicts; with C = 7 one conflict at a = 24, a truncation artefact) (`rao_types2.py`, `ftype.py`). At a = 20 the number of conflicts is 25, 9, 1, 0 for C = 3, 4, 5, 6. The number of types is still growing with a (4,071 types for 4,587 rooted states at a = 20, C = 6), so no saturation is visible yet; this is expected, since saturation needs red counts that differ by more than C in every combination, i.e. a of order 4C or more.
6. **Dual direction: REFUTED for the global interval.** (S_{8,3})* (order reversed) has **no** recursive atom ordering, i.e. [0̂, U(8)] has no recursive *coatom* ordering: exhaustive search, two implementations (`rco.py`, `dual_check.py`); for a ≤ 7 one exists. At a = 9 the only lower intervals of S_{9,3} without a recursive coatom ordering are [0̂, U(8)] and [0̂, U(9)] (`dual_lower.py`); Q_{7,2}, for which ANS-165 found no coatom-wedge decomposition, does have one. So the failure of coatom-wedges in ANS-165 is not explained by this; but any proof that peels coatoms of the *global* interval lexicographically is impossible from a = 8 on, while building from the atoms works. (I do not claim anything about the literature on duals of CL-shellable posets; this needs a check before it is said anywhere.)
7. **Locality of axiom (ii): a warning.** Minimal common upper bounds of two atoms of [x, 1̂] are usually 2–3 ranks above x, but not always: at a = 14, x = D(0,0,6), atoms J(6,0) and D(0,0,7) have the minimal common upper bound J(6,7), 8 ranks above x (the lone block and the merged pair swap roles) (`mub_radius.py`; the maximal distance grows with a: 5, 7, 8 at a = 8, 12, 14). So (ii) cannot be checked in a fixed radius; a hand proof or a finite-type proof must treat such "role swaps" parametrically (they are solutions of linear inequalities in the red counts, so this is still finite in nature).
8. **Filtration / snake lemma on the Codex complexes; unimodular changes of basis.** Not pursued: §2 makes them unnecessary in the computed range, and §2.5 indicates which bases to use if one wants matrices.

## 4. Proved partial results (complete proofs, unrefereed)

- **Lemma 1.3** (top homology as an iterated kernel, over any ring) and the resulting fast exact computation of all K(x).
- **§1.1 Fact**: S_{a,3} = {w ≤ a} in one a-independent poset S_∞; all lower intervals for all a live in S_∞.
- **§2.4**: Theorem 2.2 ⇒ Lemmas 2, 3, A_x ↠ ker B_x and the wedge for a ≤ 30 (given the refereed support-model equivalence).
- **§2.5**: in falling-chain bases the residue maps are signed coordinate projections on the extendable rows.
- **Reduction of the open problem to a cleaner statement**: (OC) for all a ⇐ "S_{a,3} admits an RAO for all a" (Björner–Wachs). The converse is not claimed.

No new statement valid for all a was proved.

## 5. Most promising next step

*Superseded in part by §7: route (A) below has been carried out.*

**Prove CL-shellability of S_{a,3} for all a.** Two routes.

(A) **Finite-type (coinductive) certificate — recommended.** Define the type of a rooted state (x, F) as in §3.5 (truncated linear forms of the red counts, shape, flag, truncated slack, F as a set of atom types). Show (by hand, a short lemma) that for C large enough the type determines: the atoms and their types, the children's types, and the truth of axiom (ii) — the last including the far "role-swap" upper bounds of §3.7, which are minimal solutions of linear systems whose coefficients are again such forms. Then a finite set G of types, each with an atom order, such that the root type is in G, every child type is in G and (ii) holds, is an RAO for every a by induction on the distance to the top (coinduction suffices because the concrete recursion terminates at the top). Steps: (1) implement S_∞ locally (moves, no global enumeration); (2) a type canonicaliser producing small representatives (small integer programs in ≤ 3 variables); (3) the search of §2 run on types, with cycles assumed good and then re-checked; (4) an independent checker of G. Evidence that G exists: §3.5. Unknown: the size of G, and the constant C needed once role swaps are included.

(B) **Explicit CL-labelling, proof by hand.** §3.2–3.4 show the labelling must depend on the root and on gaps ≤ 3 between red counts; the observed default is "flag, then reds to blocks, then absorptions, then merges", with exceptions near equal or adjacent red counts. A labelling of this kind for b = 2 (where Theorem A is already proved) would be a good warm-up and would test the method.

Also useful: an independent re-implementation of `verify_cert.py` from the definitions (another model or a human), to move Theorem 2.2 from "my programs" to "checked".

## 6. Files (all in this folder)

| file | purpose |
|---|---|
| `poset.py`, `homology.py`, `test1.py` | brute-force multiset-partition posets and order-complex homology over F_p |
| `smodel.py`, `test2.py` | explicit model of S_∞ / S_{a,3}; cross-check with the brute-force order |
| `whitney.py`, `test3.py`–`test6.py` | Lemma 1.3 recursion; exactness of Whitney complexes; Q-ranks and global ranks |
| `allint.py` | Cohen–Macaulayness of all intervals over F_p |
| `rao.py`, `rao2.py`, `rao_generic.py` | RAO search (S model; instrumented; generic, with the non-CM controls) |
| `rao_export.py`, `rao_cert_*.json` | certificates |
| `verify_cert.py` | independent certificate verifier (brute-force order) |
| `rao_check.py`, `rao_lower.py` | second checker; falling chains vs Betti numbers for every element |
| `greedy_rule.py`, `rule_diag.py`, `global_order.py`, `rao_dev.py`, `rao_types*.py`, `ftype.py` | rule searches and type analysis (§3.2–3.5) |
| `rco.py`, `dual_check.py`, `dual_lower.py` | recursive coatom orderings (§3.6) |
| `mub_radius.py` | distance of minimal common upper bounds (§3.7) |
| `*.log` | outputs of the long runs |

All runs used `nice -n 15`, single-threaded, under 2 GB of memory. The certificates `rao_cert_*.json` (33 MB in total) can be regenerated by `rao_export.py`.


## 7. All a: a finite-type certificate (COMPUTER-ASSISTED PROOF; ANS-181: PROVED)

### 7.0 Statement and map of the proof

**Status (ANS-181).** **PROVED (computer-assisted)** by the referee, under the trust assumptions listed in ANS-181 (see §0, item 5). The route to this verdict:
- ANS-175: NOT ESTABLISHED, with two universal gaps named;
- the text fixes and the Lemma T rewrite of §7.2–§7.4, and the second implementation of §7.4a;
- ANS-176: an independent re-implementation from §7.8, with every table entry matching and Lemma T completed by four repairs, incorporated in §7.4;
- ANS-181: Codex's independent universal symbolic execution, with certificate replay, for p3 and p4 on all 6,354 unbounded coarse types.

The verdict does not rely on my programs as trusted components. No human has checked this.

**Theorem 7.1 (COMPUTER-ASSISTED; referee verdict PROVED in ANS-181).** *For every a ≥ 1, the bounded poset S_{a,3} = [0̂, U(a)] admits a recursive atom ordering (§2.1). Hence S_{a,3}, and every interval of it, is CL-shellable.*

The consequences in §2.4 follow for every a, by the same derivations. For item 4 this means the augmented version of §2.4(4). Those derivations are under independent review.

The proof splits into parts proved on paper here and finite computations. Every step is listed below.

| step | content | kind | where |
|---|---|---|---|
| Lemma M | covers of S_a = explicit moves; S_a graded by rk | paper proof | §7.1 |
| Lemma U | every common upper bound of two elements lies above an explicit candidate; so axiom (ii) reduces to finitely many checks | paper proof | §7.2 |
| Lemma B | every type is realized in an explicit finite box | paper proof | §7.3 |
| Lemma S | the oracle's answers are true for every realization of the type | paper proof | §7.4 |
| Lemma E | a symbolic run that finishes computes the concrete output for every realization | paper proof (about the program's structure) | §7.4 |
| Lemma O | the signature of a state depends only on its type | Lemma E + **Computation A**, reproduced by the separate implementation `indep.py` (identical on all 12,450 types) | §7.4, §7.4a, §7.6 |
| Lemma T | the child types and the translation of F depend only on the fine type | paper proof by cases; the stored values are produced by **Computation C**, reproduced by `indep.py` (identical on all 39,642 fine types) | §7.4, §7.4a, §7.6 |
| (T0)–(T4) | the type table is a certificate | **Check V** (`phaseV.py`) | §7.5, §7.6 |
| Theorem 7.2 | certificate ⇒ RAO of S_{a,3} for every a | paper proof | §7.5 |

The search that produced the table (`phaseB.py`) is **not** part of the proof.

Three further computations test the trusted code but are not needed for the logic:
- the brute-force cross-checks;
- the end-to-end check E2E (§7.6);
- the self-refutation tests (§7.7).

A re-implementation needs only §7.8, which is written to be read on its own.

### 7.1 Local coordinates, moves, and Lemma M

Notation from §1.1:
- x = (B, f), where B consists of blue blocks (r, c);
- the order ≤ is given by a witness surjection σ, with exact blue counts, red sums ≤, and the flag rule;
- rk x = 3 + Σr + f − |B|;
- w(x) = Σr + 2f;
- S_a = {x : w(x) ≤ a}, with support conditions "no (0,3)" and "at most one (1,1)".

For a target block Y and a witness σ, the **spare** of Y is r(Y) − Σ_{σ(X)=Y} r(X).

**Slots.** The slots of x are its blue blocks in canonical order:
- D: sorted by red count, so r_0 ≤ r_1 ≤ r_2;
- J: the pair block, then the lone block;
- U: the single block.

**Slack.** For x ∈ S_a the slack is s = a − w(x).

**Relative elements and moves.** These are defined exactly in §7.8.2. Informally, an element obtained from x by grouping slots and adding reds is written as blocks (T, e): T is the set of slots it contains and e is the number of added reds. There are four moves:
- R_b: one red is added to block b;
- A_b: the flag becomes two reds of block b;
- F: the flag is created;
- M_{b,b'}: blocks b and b' are merged.

**Lemma M (PROVED).** Let a ≥ 1.
- (1) If x ≤ y, then rk y − rk x ≥ 0, with equality only if x = y.
- (2) Each move z of x satisfies x < z and rk z = rk x + 1.
- (3) If x < y in S_a, then some move z of x lies in S_a and satisfies z ≤ y.

Consequently:
- the covers of x in S_a are exactly the moves of x that lie in S_a;
- every maximal chain of [x, y] has length rk y − rk x, so S_a is graded by rk;
- the length of [x, U(a)] is ℓ(x) = rk U(a) − rk x = s + f + |B| − 1.

*Proof.* (1) Since σ is onto, |B_x| ≥ |B_y|. Summing the red inequalities gives Σr_y ≥ Σr_x, and the flag rule adds 2 more when f_x = 1 > f_y. So

  rk y − rk x = (Σr_y − Σr_x) + (f_y − f_x) + (|B_x| − |B_y|) ≥ 0.

Equality forces σ to be bijective, the flags to be equal, and every spare to be 0. Then y = x.

(2) This is direct from the definitions.

(3) Fix a witness σ for x ≤ y. The proof has four cases.

*Case 1: σ is not injective.* Pick b ≠ b' with σ(b) = σ(b') = j, and let z = M_{b,b'}(x). Then z ≤ y via the induced map: all red sums are unchanged, so the flag rule still holds. The merged block has at least 2 blues, so z cannot gain a (1,1). The only way z can leave S is the block (0,3), which arises only when b and b' are (0,2) and (0,1), with target y_j = (w,3); here w ≥ 1 because y ∈ S, and the spare at j is w.
- If f_x = 1 > f_y and j is the only target with spare ≥ 2, take z = A_b(x) on the (0,2) block. This gives (2,2), and z ≤ y with spare w − 2 ≥ 0 at j.
- Otherwise take z = R_b(x), which gives (1,2). Then z ≤ y: the spare at j becomes w − 1 ≥ 0, and the flag, if it must be absorbed, goes to a different target with spare ≥ 2.

Neither (1,2) nor (2,2) is restricted, so z ∈ S.

*Case 2: σ is bijective and f_x = 0 < f_y.* Take z = F(x). Then z ≤ y via σ, with flag mapped to flag.

*Case 3: σ is bijective and f_x = 1 > f_y.* The flag rule gives a target j with spare ≥ 2. Take z = A_b(x) for b = σ⁻¹(j). Then z ≤ y. A block with ≥ 2 reds is neither (1,1) nor (0,3), so z ∈ S.

*Case 4: σ is bijective, f_x = f_y, and not all spares are 0 (otherwise y = x).* If x has shape D, replace σ by the sorted bijection. It is again a witness: x and y are both sorted and some bijection works, so the sorted matching works too.

Let i be a slot with positive spare and take z = R_i(x). Then z ≤ y. Also z ∈ S unless x_i = (0,1) and another slot k has x_k = (1,1); only shape D has two blue-1 blocks. In that case x_i = 0 < 1 = x_k, so i < k in sorted order, and y_k ≥ y_i ≥ 1. If y_k = 1, then y_i = 1 as well and y has two (1,1) blocks, which is impossible. So y_k ≥ 2, the spare at k is positive, and R_k(x) turns (1,1) into (2,1), giving z ∈ S with z ≤ y.

In all cases z ≤ y gives w(z) ≤ w(y) ≤ a.

For the consequences: if x ⋖ y, then (3) gives a move z with x < z ≤ y, hence z = y. If z is a move, then by (1) and (2) no element lies strictly between x and z. ∎

Computer cross-check of Lemma M: for every x with a ≤ 10, the moves equal the covers of the brute-force order (`test_local.py`, `test_gen.py truth`).

### 7.2 Lemma U: common upper bounds

Let u and v be elements of S_∞. A **candidate for (u, v)** is given by the data listed below, and its element is defined as follows.

Data:
- a target shape Σ ∈ {(3), (2,1), (1,1,1)}, with |Σ| ≤ min(|B_u|, |B_v|);
- onto maps σ_u : B_u → Σ and σ_v : B_v → Σ whose blue counts add up exactly to Σ;
- a target flag f_y ∈ {0,1};
- for u, if f_u = 1, a flag destination δ_u ∈ {"flag"} ∪ Σ, where "flag" is allowed only if f_y = 1; likewise δ_v.

Element:
1. For a target block j, set l_j = max(λ^u_j, λ^v_j), where λ^u_j = Σ_{σ_u(X)=j} r(X) + 2·[δ_u = j], and λ^v_j likewise.
2. The values are the minimal valid vectors ≥ l:
   - for Σ = (3): (max(l_0, 1));
   - for Σ = (2,1): l itself;
   - for Σ = (1,1,1): if two or more coordinates equal 1, then for each choice of one of them to keep, raise the others to 2; otherwise l itself.
3. The candidate is the element with shape Σ, flag f_y and these values. It is kept only if its weight is ≤ a.

**Lemma U (PROVED).**
- (a) Every candidate is an element of S_a with u, v ≤ c.
- (b) If y ∈ S_a and u, v ≤ y, then c ≤ y for some candidate c.

*Proof.* (a) Support: the minimal valid vectors were chosen so that (3) has no 0, and (1,1,1) has at most one entry 1. The weight is ≤ a by the filter.

To see u ≤ c, use σ_u: the red sums are ≤ λ^u_j ≤ c_j. If f_u = 1 > f_y, then δ_u is a block j, and its spare is ≥ λ^u_j − Σ r ≥ 2. If f_u = f_y = 1, the flag maps to the flag. The same argument gives v ≤ c.

(b) Let σ_u and σ_v be witnesses onto the blocks of y, with Σ = shape(y) and f_y as in y. For f_u = 1 > f_y, the flag rule gives a block j with spare ≥ 2; set δ_u = j. If f_u = f_y = 1, set δ_u = "flag". Do the same for v.

Then y's values are ≥ l coordinatewise. In the (3) case, y's single coordinate is ≥ 1, so y ≥ (max(l_0, 1)).

In the (1,1,1) case, let I = {j : l_j = 1} and suppose |I| ≥ 2. Since y is valid, at most one coordinate of y equals 1. Keep an index j ∈ I with y_j = 1 if there is one, and any index of I otherwise. Every other index of I then has y ≥ 2, so raising it to 2 stays below y. (The coordinate where y equals 1 need not lie in I, because l may be 0 there. This is why the retained index is chosen inside I; correction from ANS-175.) So y dominates one of the minimal valid vectors m.

The candidate c with data (Σ, σ_u, σ_v, f_y, δ_u, δ_v) and values m has the shape and flag of y and values ≤ y's. So c ≤ y via the identity grouping between these two elements of equal shape. Moreover w(c) ≤ w(y) ≤ a, so c is kept. The comparabilities u ≤ c and v ≤ c use the selected surjections σ_u and σ_v, as in (a), not an identity grouping (wording made precise after ANS-175). ∎

**Corollary U' (PROVED).** Let (x, F) be a rooted state with atom order a_1, …, a_t, and let F_j = {z : a_j ⋖ z and a_i < z for some i < j}. (The first version of these notes wrote z ⋖ a_j, which reverses the cover. ANS-175 pointed this out with the example x = J(0,0) in S_{1,3}, where the printed F_2 is empty although axiom (ii) holds. The programs always used the correct set: p3 records a_k ≤ z for the covers z *of* a_j.) For i < j, axiom (ii) holds for the pair (i, j) if and only if every candidate c of (a_i, a_j) satisfies z ≤ c for some z ∈ F_j.

*Proof.* "Only if": a candidate is a common upper bound by U(a), so apply (ii) with y = c. Strictness holds because c ≥ a_i, a_j and c ≠ a_i, a_j, since atoms of equal rank are incomparable. "If": given y, take c ≤ y by U(b); then z ≤ c ≤ y. Finally, z ∈ F_j covers a_j and lies above some a_k with k < j. By Lemma M, rk z = rk a_k + 1, so z also covers a_k, which is the form required in axiom (ii). ∎

So the "role swaps" of §3.7, the minimal common upper bounds far above x, need no locality radius: each is one of finitely many candidates, given combinatorially. For the record, the requested table of distances (NUMERICAL, not used in the proof; `roleswap_table.py`, `roleswap_bound.py`) is as follows.

At a = 14, the minimal non-top candidates of atom pairs, by rank distance from x:

| distance | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| number | 6579 | 1538 | 184 | 88 | 36 | 16 | 5 |

Distance ≥ 4 occurs only for x of shape D and target shape J. The extreme cases are:

| atom moves | example x | atoms | candidate | distance |
|---|---|---|---|---|
| (R, M) | D(0,0,6) | D(0,0,7), J(6,0) | J(6,7) | 8 |
| (M, M) | D(0,0,7) | J(0,7), J(7,0) | J(7,7) | 8 |
| (A, M) | D(0,0,6)+ | D(0,0,8), J(6,0)+ | J(6,8) | 8 |
| (R, A) | D(0,4,5)+ | D(0,5,5)+, D(0,4,7) | J(10,4) | 5 |

The bound "distance ≤ max(3, spread(x) + 2)", where spread = max r − min r, holds with 0 violations among all minimal non-top candidates at a = 10, 16 and 20 (3,034, 12,584 and 24,382 cases).

### 7.3 Types and Lemma B

**Parameters.**
- D: p = (r_0, g, h, s) with g = r_1 − r_0 ≥ 0 and h = r_2 − r_1 ≥ 0.
- J: (r_0, r_1, s), with r_0 for the pair block and r_1 for the lone block.
- U: (r_0, s).

**Type (pattern) at level (C_d, C_s).** The type is the triple (k, f, obs):
- k = number of slots;
- f = the flag;
- obs = the list of trunc(φ(p), C), where trunc(v, C) = max(−C, min(C, v)) and the forms φ are:
  - D: r_0, r_0+g, r_0+g+h, g, h, g+h with C = C_d; then s, g−s, h−s, g+h−s with C = C_s (10 forms, in this order);
  - J: r_0, r_1 with C_d; then s with C_s;
  - U: r_0 with C_d; then s with C_s.

**Rooted type.** A rooted type (τ, F) is a type together with a set F of atom descriptors (§7.8.2).

The length ℓ(x) = s + f + k − 1 (Lemma M). Whether ℓ ≤ 2 ("near top") is decided by τ, because C_s ≥ 3.

**Lemma B (PROVED, for 2 ≤ C_d ≤ C_s).** Let x ∈ S_a with a ≥ 1, and let τ be the type of (x, a). Then τ is also the type of some state (x', a') with x' ∈ S_{a'} lying in the box below. The inventory parameter may change: a' = w(x') + s', where s' is the box value of the slack. (A fixed-a reading is false. For example, U(100) in S_{100,3} has type (r_0 ↦ 4, s = 0), whose box representatives have a' ≤ 4; the quantifier was made explicit after ANS-175.) The box is
- D: r_0 ≤ C_d, s ≤ 3C_s + C_d, and g, h ≤ s + C_s;
- J: r_0, r_1 ≤ C_d and s ≤ C_s;
- U: 1 ≤ r_0 ≤ C_d and s ≤ C_s.

*Proof.* J: every value ≥ C can be lowered to C without changing truncations, and every J lies in S. U: the same; r_0 ≥ 1 is kept.

D: each step below lowers one coordinate, keeps the type, and keeps x ∈ S. Membership depends only on which slots equal 1, and slots ≤ C_d − 1 are never changed. Repeat the steps until none applies.

*(r) If r_0 > C_d,* lower r_0 by 1. The forms r_0, r_0+g and r_0+g+h stay ≥ C_d.

*(s) If s > 3C_s + C_d,* set s' = s − 1, and for q ∈ {g, h}:
- if q − s ≥ −C_s, set q' = q − 1. Then q ≥ s − C_s > 2C_s + C_d ≥ C_d + 1, so trunc_{C_d}(q') = C_d, and q' − s' = q − s;
- if q − s ≤ −C_s − 1, set q' = q. Then q' − s' = q − s + 1 ≤ −C_s, still saturated.

Next, g+h−s:
- if both g and h moved, g + h − s ≥ s − 2C_s > C_s + C_d before, and ≥ C_s after;
- if exactly one moved, it is unchanged;
- if neither moved and g + h − s ≤ −C_s − 1, it stays ≤ −C_s;
- if neither moved and g + h − s ≥ −C_s, then g + h ≥ s − C_s > 2C_s + C_d, so one of them, say g, is > C_d. Lower that one by 1 as well. Its own form g − s stays ≤ −C_s (it was ≤ −C_s − 1 and is now unchanged after the shift of s), and g + h − s is unchanged.

Every moved q stays ≥ C_d, so g, h, g+h, r_0+g and r_0+g+h keep their saturated truncation C_d. s' ≥ C_s keeps trunc(s) = C_s.

*(g) If g > s + C_s* (so g > C_d), lower g by 1. Then g − s ≥ C_s, g + h − s ≥ C_s, and g, g + h, r_0 + g, r_0 + g + h ≥ C_d all stay saturated.

*(h)* The same as (g), for h.

When no step applies, the point is in the box. ∎

Enumeration (`types_enum.py`):
- at (4, 6): 12,450 realizable coarse types;
- at (6, 8): 39,642 fine types.

### 7.4 The oracle, symbolic execution, Lemmas S, E, O and T

**Code.** `gen.py` contains one implementation of:
- moves (§7.8.2);
- the order of §1.1, line by line;
- the Lemma-U candidates;
- the support conditions and the weight test.

It works over any number type. Concretely, the numbers are integers. Symbolically (`sym.py`), a number is a linear expression Lin = c·(r_0, …, r_{k−1}, s) + c_0 with integer coefficients, over the slot variables of x.

**The oracle O_τ.** Lin offers +, − and integer multiples. Every comparison (≥, >, ≤, <, ==, !=) is reduced to "L ≥ 0" or "L == 0" and sent to O_τ, which knows only τ. O_τ works in the parameter basis of §7.3:
1. Each pattern form φ_t with truncated value v gives an interval I_t:
   - I_t = [v, v] if |v| < C;
   - I_t = [C, ∞) if v = C;
   - I_t = (−∞, −C] if v = −C.

   The basis coordinates also get [0, ∞).
2. For every way of writing L − c_0 = Σ m_t φ_t with at most 3 terms and m_t ∈ {±1, ±2}, interval arithmetic gives an interval for L. O_τ intersects all of them into [lo, hi].
3. O_τ answers "L ≥ 0" with True if lo ≥ 0 and with False if hi < 0; it answers "L == 0" with True if lo = hi = 0 and with False if lo > 0 or hi < 0.
4. In every other case it raises **Undetermined**, and the whole run fails. A failed run proves nothing; this is the "stop = failure" design.

Two further safeguards: Lin has no truth value (__bool__ raises), and it is not hashable. So a symbolic value cannot steer the program except through the oracle.

**Lemma S (PROVED).** If O_τ answers, the answer is correct at every integer parameter point p with type τ.

*Proof.* At such a p, each φ_t(p) ∈ I_t, and the basis coordinates are ≥ 0. Each identity L − c_0 = Σ m_t φ_t holds identically, so L(p) lies in every interval computed in step 2, hence in [lo, hi]. ∎

**Lemma E (execution; PROVED for programs of the form below).** Let P be a deterministic program with these properties:
- its numerical inputs are the parameters;
- it combines numbers only by +, − and integer multiples;
- it inspects numbers only through comparisons, plus a memo table whose results do not depend on hits;
- its outputs contain no numbers, only descriptors, booleans and truncated integers produced by the oracle.

If the symbolic run of P under O_τ finishes, then for every realization p of τ the concrete run P(p) returns the same output.

*Proof.* By induction on the steps, every symbolic number evaluates at p to the corresponding concrete number, and every comparison takes the same branch (Lemma S). Memoization does not affect results, because the memoized function (the order) is a function of its values. ∎

The truncation of a child form uses the same rule. It returns C only if lo ≥ C, −C only if hi ≤ −C, and v only if lo = hi = v; otherwise Undetermined.

**Signature.** For a state (x, a) the signature is:
- "near top", if ℓ(x) ≤ 2;
- otherwise the tuple (p1, p2, p3, p4):
  - p1: the atom descriptors of x, in move order;
  - p2: for each atom a_j, the descriptors of its covers;
  - p3[k][j][t]: whether a_k ≤ (t-th cover of a_j);
  - p4[(i, j)], for i ≠ j: the set of 0/1 vectors (z ≤ c)_{z cover of a_j}, one for each candidate c of (a_i, a_j).

By Corollary U', p1–p4 determine for every order:
- each F_j;
- whether axiom (ii) holds at x.

**Lemma O.** The signature is a function of the coarse type. Proof: Lemma E applied to `gen.signature`, together with Computation A, which ran all 12,450 types with no Undetermined. By Lemma B these are all types that occur.

#### 7.4a Second implementation (added after ANS-175)

ANS-175 accepted Lemmas S and E as mathematics. Its remaining point for Lemma O and Lemma T is the *bridge*: that the code computes the mathematical moves, order, candidates and signature, that only oracle comparisons steer it, and that the stored files are its outputs. There were two candidate repairs:
- (i) reproduce the symbolic computation with code that shares nothing with `gen.py`/`sym.py`;
- (ii) replace symbolic execution by "all realizations in the box + a paper monotonicity lemma outside the box".

Route (ii) was not chosen. A paper monotonicity lemma for the signature would have to list every comparison made by the order and the candidates, with exact constants. The oracle data show that the level (4, 6) works only because some comparisons are decided jointly by several forms (for example a gap together with the slack), not form by form. Such a lemma would therefore be a hand transcription of the program, with more room for error than the program. Route (i) answers the referee's request directly ("audit or independently reproduce").

**`indep.py`** is written from the definitions in §1.1, §7.1, §7.2 (as corrected), §7.3 and §7.8. It imports none of `gen.py`, `sym.py`, `local.py`, `smodel.py` or `phaseC.py`. It differs from them in design:
- **Numbers.** Class Num, in slot coordinates. Every operation other than +, −, integer multiples and oracle comparisons raises an error: truth value, hash, int(), index(), float().
- **No memoization** of symbolic comparisons.
- **The oracle.** It works in slot coordinates and uses combinations of up to **4** type or nonnegativity forms. sym.py uses 3, in the parameter basis.
- **The order.** It is coded directly as "an onto map, built block by block, with exact blue sums, red capacities and flag absorption".
- **Candidates.** They follow the corrected wording of Lemma U, with the retained index chosen inside I.

Tests of `indep.py` in concrete mode against the brute-force multiset-partition order of `poset.py` (`test_indep.py`, `test_indep.log`). These do not use rank: covers are computed by transitive reduction. For all elements with a = 6, 7, 8:
- moves equal covers;
- the order agrees on all pairs;
- every candidate is a common upper bound;
- every common upper bound lies above a candidate.

There are 0 errors over 896, 1,382 and 2,030 atom pairs. Separately, symbolic and concrete runs agree on 552 random states.

**Result** (`indep_run.py`, `indep_run.log`):
- the symbolic run of `indep.py` at level (4, 6) finished on **all 12,450 coarse types with no undecided comparison**, and its signature equals the stored one (`sigA2/`) for **every** type;
- at level (6, 8) it finished on **all 39,642 fine types with no undecided comparison**, and its transition data (coarse type, atoms, x-relative covers, child coarse types, translations) equal the stored ones (`transC/`) for **every** fine type.

Sensitivity check (`indep_mut.py`, `indep_mut.log`, coarse types 7,000–7,399):
- breaking the flag rule of the order in `indep.py` changes 391 of the 400 signatures;
- dropping the flag-to-block destinations of the candidates changes all 400.

So the comparison is not vacuous. One deliberate change had no effect on that slice: omitting the "raise extra 1s to 2" step of the candidates. Those raised candidates are needed in the proof of Lemma U(b), but they did not change any stored signature there.

**What this establishes, and what it does not.** Two separately coded symbolic executions are each sound by Lemmas S and E, and each produces exactly the stored signatures and transitions. So Lemma O and Lemma T hold for the stored data **unless both implementations contain errors that produce identical outputs on all 52,092 types.** The two programs share an author and the same reading of the definitions. A common misreading of a definition would not be detected by the comparison. It would have to survive the brute-force tests of both programs (a ≤ 10 and a ≤ 8) and Codex's independent concrete implementation (ANS-175 §2–3: 6,000 same-type pairs up to a = 120, 261 full signature comparisons, and the transition checks at all 38,908 representatives). This is still a computer-assisted argument by one author. Whether it closes the gap is for the referee to judge.

**Lemma T.** Fix a fine type ρ at level (C_d+2, C_s+2), and let x be any realization. The following are functions of ρ:
- the coarse type τ of x;
- the atoms of x and their covers;
- for each atom a_j, the coarse type τ'_j of a_j as a state of its own, with its slots re-canonicalized;
- the map translating covers of a_j, from x-relative descriptors to a_j's own descriptors.

**Proof of Lemma T on paper (rewritten after ANS-175; by cases; with the four repairs of ANS-176 §4 incorporated, each re-checked by me).** Write D'_d = C_d + 2 = 6 and D'_s = C_s + 2 = 8 for the fine constants. ρ determines exactly every parent form whose value lies strictly between −6 and 6 (d-forms) or between −8 and 8 (s-forms), and otherwise its sign and the fact that it is beyond.

*Step 1 (τ).* trunc_C ∘ trunc_{C+2} = trunc_C, so τ is read off ρ.

*Step 2 (atoms of x and covers of atoms, x-relative).* These are the kept moves of the base relative element, and the kept moves of each atom's relative element. Every element involved is at most two moves above x, so it carries at most 3 extra reds on one block: R+R gives 2, A+R gives 3, and A+A is impossible with one flag. Keeping or dropping a move needs three kinds of decision:
- (a) Weight: w(z) ≤ a ⇔ (extra reds of z) + 2(f_z − f_x) ≤ s. The left side is an integer in [−2, 4], so this compares s with a constant ≤ 4, which is decided because trunc(s, 8) is exact below 8.
- (b) Support: a blue-1 block is a single slot plus e ≤ 3 extra reds, and "value = 1" compares r_i with a constant ≤ 1. A blue-3 block has value 0 iff all of its slots are 0 and e = 0. Both are decided by the r-forms at level 6.
- (c) Duplicates: two such elements are equal iff the flags agree and the blocks can be matched with equal blue counts and equal values.
  - For x of shape D, the blue count of a block equals the number of its slots. Two blocks with the same blue count have slot sets T and T' of equal size, so their values differ by r(T∖T') − r(T'∖T) + (e − e'). This is the known constant e − e' if T = T'. (The first version said "0", which omits the increments; repair 1 of ANS-176.) Otherwise it is ±(r_p − r_q) + (e − e') with |e − e'| ≤ 3, because two distinct 2-subsets or 1-subsets of three slots differ in one slot each. These are difference forms, decided at level 6.
  - For x of shape J or U, equal blue counts force equal slot sets, so only the constants e are compared.

*Step 3 (the child type τ'_j).* The child is a_j, one move above x.
- **R_i, A_i, F (shape preserved).** The child values are r_i + e_i, with e_i ∈ {0, 1, 2} on one slot, and the child slack is s' = s − δ, with δ = 1 for R, 0 for A and 2 for F. For shape D the child slots are re-sorted. Sorting compares r_q − r_p with a constant of absolute value ≤ 2, which is decided. If the sorting keeps the parent order, every child form is the corresponding parent form plus a constant c:
  - |c| ≤ 2 for the r- and difference forms;
  - for a difference−slack form, (r_q + e_q − r_p − e_p) − (s − δ) = (r_q − r_p − s) + (e_q − e_p) + δ, so c = (e_q − e_p) + δ:
    - for R, e_q − e_p ∈ {−1, 0, 1} and δ = 1, so c ∈ {0, 1, 2};
    - for A, e_q − e_p ∈ {−2, 0, 2} and δ = 0;
    - for F, e_q − e_p = 0 and δ = 2;
  - s' = s − δ, with δ ≤ 2.

  If the sorting changes the parent order, argue **pair by pair**. This is repair 2 of ANS-176. The first version treated a single swap, but one raised slot can overtake both others: D(2,2,3)+ under A_0 becomes D(2,3,4), with parent-slot order (1,2,0). Write ε_i for the added reds.

  Take any two child slots coming from parent slots p before q, with old gap d = r_q − r_p ≥ 0.
  - *Order kept.* The child gap is d + (ε_q − ε_p), an old difference form plus a constant with |c| ≤ 2. The gap-minus-slack is the old gap-minus-slack form plus (ε_q − ε_p) + δ, again with |c| ≤ 2, as in the list above.
  - *Order reversed.* Then ε_p > ε_q, so d ≤ 2 is known exactly, and the new gap is the exact number K = ε_p − ε_q − d ≥ 0. Its gap-minus-slack is K − s' = K + δ − s, and K + δ ≤ 2 for every move:
    - for R, K ≤ 1 and δ = 1;
    - for A, K ≤ 2 and δ = 0;
    - for F, there is no reversal.

    Such a form is decided: s is exact below 8, and s ≥ 8 gives K + δ − s ≤ −6.

  This covers a slot overtaking one or both others, and ties. Every child form is a pair form or an r-form r_i + ε_i, so all of them are covered.

  In all cases trunc_C of a child form is determined by trunc_{C+2} of a parent form, or is an exact number.
- **M on D (child of shape J).** The pair block is r_p + r_q and the lone block is r_m, with s' = s. trunc_{C_d}(r_p + r_q) is C_d if either summand has truncation C_d. Otherwise both summands are known exactly, and the value is min(C_d, r_p + r_q). (The first version said "the exact sum", which is wrong when, for example, 3 + 3 > C_d = 4; repair 3 of ANS-176.)
- **M on J (child of shape U).** The single block is r_0 + r_1, which is the same argument.
- The child flag is read off the move.

*Step 4 (the translation).* The child's own atoms are the kept moves of the child's base relative element. In parent variables, they are relative elements within two moves of x, so they carry at most **3** added reds on a block, for example A_i followed by R_i. (The first version said "constants ≤ 2"; repair 4 of ANS-176. Step 2 already allows 3.) Their values are slot values plus such constants, or merged sums. The decisions needed are of the kinds (a)–(c) of Step 2, now in parent variables, and they are decided for the same reasons. In particular the child's equal-blue blocks again differ by difference forms plus small constants, or by constants alone. The translation matches each x-relative cover of a_j with the unique child-own atom of the same concrete element. Equality of two elements at most two moves above x is decided by Step 2(c). Uniqueness holds because both lists are duplicate-free and describe the same set: the covers of a_j (Lemma M). ∎

**Remark (from ANS-176, checked).** Steps 2(a)–(c) need only offsets ≤ 3 for differences and thresholds ≤ 4 for s. These are already decided at the coarse level (4, 6). Hence p1 and p2 are invariants of the coarse type by this paper argument alone. Only p3 and p4 needed the symbolic verification; ANS-181 supplies an independent verification of those.

The case analysis above is the paper proof. The same statement is also established mechanically, twice:
- `phaseC.py` (code of `gen.py`/`sym.py`);
- `indep_run.py tr` (separate code `indep.py`; §7.4a).

Each runs symbolically under the fine oracle for all 39,642 fine types, with no undecided comparison, and the two outputs are identical. Either mechanical run alone implies the statement for the stored data by Lemma E.

### 7.5 The certificate conditions and the lifting theorem

**Type certificate.** A type certificate is a finite map G : (τ, F) ↦ order, where τ is not near top and order is a sequence of atom descriptors. It must satisfy (T1)–(T4). Below, p1–p4 is the signature of τ, and F_j(order) is the set of cover indices t of a_j such that p3[i][j][t] holds for some i before j.
- **(T1)** order is a permutation of p1, with the elements of F first.
- **(T2)** For every j and every i before j, every vector in p4[(i, j)] has a 1 at some t ∈ F_j(order).
- **(T3)** For every fine type ρ whose coarse type is τ, and every j: let (τ'_j, tr) be the data of Lemma T. Then τ'_j is near top, or (τ'_j, {tr(t) : t ∈ F_j(order)}) ∈ G.
- **(T4)** For every a ≥ 1, the type of (D(0,0,0), a) is near top, or that type with F = ∅ is in G. For a ≥ C_s the type is constant: s = a and g − s = h − s = g + h − s = −a saturate. So checking a = 1, …, 3C_s suffices.

**Theorem 7.2 (lifting; PROVED).** If a type certificate G exists, then S_{a,3} admits an RAO for every a ≥ 1.

*Proof.* Fix a. Call a rooted state (x, F), with x ∈ S_a and F a set of atoms of [x, U(a)], *covered* if ℓ(x) ≤ 2 or (τ(x), desc(F)) ∈ G. We show by induction on ℓ(x) that if (x, F) is covered, then [x, U(a)] has an RAO in which the atoms in F come first.

*ℓ(x) ≤ 1.* There is nothing to show.

*ℓ(x) = 2.* Take any order with F first. For (i): each [a_j, U(a)] has length 1. For (ii): the only y above two distinct atoms is U(a), and z = U(a) covers a_j and a_i.

*ℓ(x) ≥ 3.* Let o = G(τ(x), desc(F)), read through the descriptors. By Lemma O, p1 lists the atoms of x (Lemma M), so o is an order of the atoms with F first (T1).
- (ii): by Lemma O, p3 and p4 describe x itself, so (T2) and Corollary U' give axiom (ii).
- (i): let ρ be the fine type of (x, a). By Lemma T, a_j has type τ'_j(ρ), and F_j has descriptors tr(F_j(o)). By (T3), (a_j, F_j) is covered, and ℓ(a_j) = ℓ(x) − 1. By induction, [a_j, U(a)] has an RAO with F_j first, which is axiom (i).

Finally, (0̂, ∅) is covered by (T4). ∎

**Remark.** G may contain cycles: a saturated type can reproduce itself. This is harmless, because the induction runs on the concrete length ℓ(x), which is finite for each a. This is the precise sense in which "coinduction suffices".

**Remark (augmentation).** Theorem 7.2 concerns RAOs only. When its consequences are transported to "A_x ↠ ker B_x", the endpoints with an empty flag-complement must be treated with the augmentation retained (§2.4(4); ANS-174). These endpoints are U(1), J(1,1) and the lower-rank J(0,0), J(1,0), J(0,1). They are the same fixed small elements for every a.

### 7.6 The computations: what each check guarantees

| step | program | what it checks | what it guarantees in the proof | result (main run) | log |
|---|---|---|---|---|---|
| enumeration | `types_enum.py` | lists all points of the Lemma-B box | the complete list of types (with Lemma B) | 12,450 coarse, 39,642 fine | stdout |
| Computation A | `phaseA.py` → `sigA2/` | symbolic `gen.signature` for every coarse type; stops on Undetermined | Lemma O (with Lemma E) | 0 Undetermined | `phaseA2.log` |
| Computation C | `phaseC.py` → `transC/` | symbolic transitions for every fine type; stops on Undetermined | Lemma T (with Lemma E) | 0 Undetermined | `phaseC.log` |
| reproduction | `indep_run.py` (code `indep.py`, sharing nothing with gen.py/sym.py) | symbolic signatures of all coarse types and transitions of all fine types, compared with the stored files | the bridge for Lemmas O and T, to the extent two separately written programs agreeing can establish it (§7.4a) | identical on 12,450 + 39,642 types; 0 undecided | `indep_run.log` |
| search | `phaseB.py` → `cert_types.pkl` | builds the table (optimistic DFS, then repair) | nothing; the search is untrusted | 142,664 entries | `phaseB.log` |
| Check V | `phaseV.py` | (T0) the type sets equal the enumeration, no Undetermined, and transitions consistent with signatures; (T1)–(T3) for every entry and every child link; (T4) | that G is a type certificate | CERTIFICATE VERIFIED; 1,322,401 child links | `phaseV.log` |
| cross-check of gen.py | `test_gen.py truth`, `test_local.py` | for all x with a ≤ 10: moves = brute-force covers, order = brute-force order, Lemma U(a) and (b) | tests the code behind A and C (not a proof) | 0 errors | `mutation_code.log` (last line) |
| cross-check of sym.py | `test_gen.py sym`, `test_phaseC.py` | symbolic output = concrete output on random states with values up to 120 | tests Lemma E's premise for this code | 1,600 + 276 agree, 0 disagree | — |
| E2E | `type_export.py` + `verify_cert.py` | expands G into a concrete RAO of S_{a,3} and checks it with the brute-force verifier of §2, which shares no code with gen.py or sym.py: gradedness, permutations with F first, axiom (ii) against **all** common upper bounds, closure, falling chains | tests the whole chain against ground truth for a ≤ 32 | all a = 1..32 pass; falling chains = \|ν(a,3)\| | `tcert_verify_1_24.log`, `tcert_verify_25_32.log` |

**Trust base for a > 32.**
- The paper lemmas: M, U, B, S, E and Theorem 7.2.
- That `gen.py` implements moves, order and candidates as defined, and that `phaseC.py` implements the transitions.
- That `phaseV.py` checks (T0)–(T4).
- Python.

The E2E check only reaches the entries used at a ≤ 32: 18,486 of the 142,664 entries are used at a = 32. Box representatives have a up to about 120, so the E2E check covers part of G, not all of it.

### 7.7 Self-refutation tests

**(a) Other truncation level.** The whole pipeline was rerun at coarse level (5, 7) and fine level (7, 9), producing an independent table (`run_variant.sh`, `variant_5_7.log`).
- Types: 23,164 coarse and 63,660 fine, with 0 Undetermined in Computations A and C.
- The search returned 274,479 entries.
- phaseV: **CERTIFICATE VERIFIED**, with 2,490,998 child links checked.
- E2E: passed for a = 1, 5, 10, 15 and 20, with falling chains = |ν(a,3)|.

So the conclusion does not depend on the particular level (4, 6).

**(b) Smaller levels fail as they should.** At (3, 6) and at (4, 5) the oracle raises Undetermined on random states (`test_gen.py`; 33 of 376 and 78 of 376 states). In the "stop = failure" design these levels prove nothing. This matches the type-consistency conflicts seen earlier (§3.5).

**(c) Larger box.**
- `box_check.py` (numpy, D-shapes): a box with s ≤ 6C_s + 3C_d and g, h ≤ s + 3C_s + 2 gives exactly the same type set at (4, 6) and at (6, 8).
- `phaseV.py` with BOX=2 re-enumerates every shape with all bounds doubled, finds the same 12,450 coarse and 39,642 fine types, and re-runs (T0)–(T4): **CERTIFICATE VERIFIED** (`phaseV_box2.log`).

**(d) Mutation tests of the checker.** Corrupted copies of the table (`mutate_table.py`; `mutation_table.log`):

| mutation | phaseV result |
|---|---|
| last atom of one order dropped | fails (T1 permutation) |
| a non-F atom moved before F in one entry | fails (T1 F first) |
| 50 random entries deleted | fails (T3 closure) |
| a root entry deleted | fails (T4) |
| 300 orders replaced by random permutations with F first | fails (T2 axiom (ii)) |
| one order with its non-F part reversed | **passes** |

The last row is not a miss. phaseV checks validity, not identity, and the reversed order happens to satisfy (T1)–(T3) with entries already present, so the mutated table is again a certificate. Its E2E result is given below.

**(e) Mutation tests of the code** (`mutation_code.log`):

| mutation | test | result |
|---|---|---|
| oracle reads saturated values as exact (unsound) | `test_gen.py sym` | 138 of 287 states disagree with concrete |
| flag rule dropped from the order | `test_gen.py truth`, a = 7 | 240 errors |
| flag-to-block destinations dropped from the candidates (Lemma U(b) broken) | `test_gen.py truth`, a = 7 | 1,233 errors |
| none (control) | `test_gen.py truth`, a = 7 | 0 errors |

**(f) Full-pipeline mutation** (`run_mutation.sh`, `mutation_pipeline.log`). The whole pipeline (A, C, search, V) was rerun with the broken candidates of row 3 of (e).
- The search returned 94,264 entries, and **phaseV reported CERTIFICATE VERIFIED**.
- The E2E check **failed with "axiom (ii)" at every a = 8, …, 16**. It passed for a ≤ 7.

This is the expected and important limitation. phaseV checks the table *against* the signatures; it cannot detect an error in the code that computes them. That code is protected only by:
- the definitions and paper lemmas;
- the brute-force cross-checks (which catch this mutation: 1,233 errors at a = 7);
- the E2E check.

So `gen.py` is in the trust base (§7.6). An independent re-implementation of it is the most valuable referee step.

**(g) The "reversed order" table of (d)** passes E2E for a = 1, …, 20. However, the modified entry is not used at any a ≤ 32: E2E uses 5,228 entries at a = 20 and 18,486 at a = 32, out of 142,664. So E2E says nothing about that entry. Instead, I checked the entry directly at its box representative D(1,10,20), a = 36: the reversed order satisfies axiom (ii) against all common upper bounds (brute-force order from `rao.py`), with 0 violations. The mutated table is a valid alternative certificate, as phaseV said.

### 7.8 Specification for re-implementation (self-contained)

This subsection fixes every convention that is needed to read or re-check the certificate without reading my code.

**7.8.1 Elements.**
- An element of S_∞ is x = (B, f).
  - B is a multiset of blue blocks (r, c) with r ≥ 0 reds and c ≥ 1 blues, Σc = 3.
  - f ∈ {0, 1} records one pure red block (2, 0).
- Support conditions: no (0, 3), and at most one (1, 1).
- An element of S_{a,3} is such an x with w(x) = Σr + 2f ≤ a. The remaining a − w(x) reds are singletons.
- Order (§1.1): x ≤ y iff there is an onto map σ from the blocks of x to the blocks of y such that, for each block Y of y:
  - Σ_{σ(X)=Y} c(X) = c(Y), and Σ_{σ(X)=Y} r(X) ≤ r(Y);
  - and, if f_x = 1 and f_y = 0, some Y has r(Y) − Σ_{σ(X)=Y} r(X) ≥ 2.
- JSON encoding: [[[r, c], …], f], with the blocks sorted lexicographically.
- 0̂ = D(0,0,0) = [[[0,1],[0,1],[0,1]], 0] and 1̂ = U(a) = [[[a,3]], 0].

**7.8.2 Slots, relative elements, descriptors.**
- Slots of x, a list of (r_i, c_i):
  - shape D (three blocks): the blocks sorted by (r, c);
  - shape J: [pair block, lone block];
  - shape U: [the block].
- A relative element is (blocks, f). The blocks form a tuple of pairs (T, e), where T is a sorted tuple of slot indices and e ≥ 0, and the tuple is sorted in Python order (lexicographic in T, then e).
  - The base relative element of x is (((0,),0), ((1,),0), …), with f = f_x.
  - The concrete element of (blocks, f) has blocks (Σ_{i∈T} r_i + e, Σ_{i∈T} c_i) and flag f.
- Moves of a relative element (blocks, f) with n blocks are generated in this exact order:
  1. for b = 0, …, n−1: first ["R", b], which replaces block b by (T, e+1); then, if f = 1, ["A", b], which replaces block b by (T, e+2) and sets f to 0;
  2. if f = 0: ["F"], which sets f to 1;
  3. for 0 ≤ b < b' < n in lexicographic order: ["M", b, b'], which replaces blocks b and b' by (sorted(T ∪ T'), e + e').

  After each move the block tuple is re-sorted. A move is **dropped** if its concrete element is not in S_a, or if it equals the concrete element of an earlier kept move. The indices in a descriptor refer to the block tuple *before* the move.
- The **atoms of x** are the kept moves of the base relative element of x, in this order. The descriptor of an atom is its *own-coordinate* descriptor. Covers of an atom are the kept moves of the atom's relative element.

**7.8.3 Types.**
- JSON form: [k, f, obs]. Here k is the number of slots, f the flag, and obs the list of truncated forms in the order of §7.3:
  - D (10 numbers): r_0, r_1, r_2, r_1−r_0, r_2−r_1, r_2−r_0 truncated at C_d, then s, (r_1−r_0)−s, (r_2−r_1)−s, (r_2−r_0)−s truncated at C_s;
  - J: r_0, r_1, s;
  - U: r_0, s.
- trunc(v, C) = max(−C, min(C, v)), and s = a − w(x).
- Near top means s + f + k − 1 ≤ 2.

**7.8.4 The certificate file `cert_types.json.gz`** (gzip-compressed JSON):

```
{"format": "b3-rao-type-certificate-v1", "Cd": 4, "Cs": 6,
 "roots": [type, ...],                       # types of (0̂, a) for small a (informative)
 "entries": [{"type": type, "F": [descriptor, ...], "order": [descriptor, ...]}, ...]}
```

- descriptor ∈ {["R", b], ["A", b], ["F"], ["M", b, b']}, always in the atom's own coordinates (§7.8.2).
- An entry says: for every a and every x ∈ S_a with type(x, a) = type, ℓ(x) ≥ 3, and F the set of atoms with these descriptors, the atoms of [x, U(a)] are to be ordered as `order`. Atoms are identified by descriptor.
- There are no entries for near-top types; any order with F first is used there.
- To use the certificate at a concrete rooted state (x, F):
  1. compute the atoms of x;
  2. map F to descriptors;
  3. look up (type(x, a), F);
  4. read the order back to atoms;
  5. for the child a_j, set F_j = {covers of a_j that are > some earlier atom}, and continue with (a_j, F_j).

**7.8.5 What a re-implementation should check.**
- *Concrete* (any given a): expand from (0̂, ∅) as in 7.8.4 and check the RAO axioms directly. For each state with ℓ ≥ 3 and each i < j: every common upper bound y of a_i and a_j lies above some element of F_j. Also check that every child state is reached, and count falling chains. My concrete expansion uses the format below, which is the format of §2's certificates:

  ```
  {"a": a, "bottom": elt, "top": elt, "states": [{"x": elt, "F": [elt, ...], "order": [elt, ...]}, ...]}
  ```

  These are the files `tcert_a.json`, written by `type_export.py`. Falling chains should be |ν(a,3)|.
- *For all a*: recompute, by any sound method, for every type in the box of Lemma B:
  - the atoms;
  - the covers of the atoms;
  - the relations "a_k ≤ cover";
  - for every ordered atom pair, the down-sets of the candidates restricted to the covers of a_j;
  - for every fine type, the child types and translations.

  Show that these are functions of the (fine) type, for example by symbolic execution as in §7.4 or by an independent argument. Then check (T1)–(T4) of §7.5.

**7.8.6 My intermediate data**, for anyone who wants to reuse it rather than recompute it. Python pickles:
- `types_Cd_Cs.pkl`: maps type → (representative slot values r, slack s).
- `sigA2/*.pkl`: maps coarse type → ("near_top",) or (p1, p2, p3, p4).
  - p1 is a tuple of descriptors; p2[j] is a tuple of descriptors.
  - p3[k][j][t] is a bool.
  - p4 is a tuple indexed by the ordered pairs (i, j), i ≠ j, in row-major order with the diagonal skipped. Each item is a sorted tuple of distinct bool-tuples over the covers of a_j.
  - Descriptors are Python tuples such as ('M', 0, 2).
- `transC/*.pkl`: maps fine type → (coarse type, "near_top" or a tuple, over atoms j, of (descriptor of a_j, tuple of x-relative cover descriptors, child coarse type, translation tuple: cover t ↦ child-own descriptor)).
- `cert_types.pkl`: {"table": {(type, frozenset(F)): order}, "roots", "Cd", "Cs"}.

### 7.9 Files for §7

| file | purpose |
|---|---|
| `cfg.py` | run configuration (level, data tags, box multiplier, mutation switch) |
| `gen.py` | the generic local code: moves, order, candidates, signature |
| `sym.py` | linear expressions, types, the oracle (Lemma S) |
| `types_enum.py`, `box_check.py`, `patterns.py` | Lemma B: type enumeration with representatives; larger-box cross-checks |
| `phaseA.py` → `sigA2/` (84 MB) | Computation A (Lemma O) |
| `phaseC.py` → `transC/` | Computation C (Lemma T) |
| `phaseB.py` → `cert_types.pkl` | search for the table (untrusted) |
| `phaseV.py` | Check V: (T0)–(T4) |
| `export_json.py` → `cert_types.json.gz` | the table in the format of §7.8.4 |
| `type_export.py` → `tcert_a.json` | E2E expansion to concrete certificates (checked by `verify_cert.py`) |
| `test_local.py`, `test_gen.py`, `test_phaseC.py`, `local.py` | cross-checks against brute force and concrete runs |
| `run_variant.sh`, `variant_5_7.log`, `*_57` data | the level (5, 7) rerun |
| `mutate_table.py`, `mutation_table.log`, `mutation_code.log`, `run_mutation.sh`, `mutation_pipeline.log` | mutation tests |
| `roleswap_table.py`, `roleswap_bound.py`, `test_determinacy.py` | far upper bounds (table of §7.2); early determinacy tests |
| `indep.py`, `indep_run.py`, `indep_run.log`, `test_indep.py`, `test_indep.log`, `indep_mut.py`, `indep_mut.log` | the second implementation (§7.4a), its brute-force tests, the full reproduction, and the sensitivity check |
| `NOTES_s7_old.txt` | the earlier, shorter draft of §7 (superseded) |
| `row3_check.py`, `row3_check.log` | §8.3: ANS-119 (16) against the table and the falling-chain counts; sign and growth |

## 8. Consequences of Theorem 7.1 for all a, and what was already known about ν(a,3)

This section separates three things: what the project had already established about the row ν(·,3) before §7, what Theorem 7.1 adds on top of it, and what is only numerical. I checked the "already known" items against the public README and the ANS-119 report of the project (commit 502aee1). I made no literature search beyond that. Nothing here is claimed as new.

### 8.1 Already in the project before §7 (not consequences of the RAO)

- **Closed form (generating function).** ANS-119 (16) gives F_3(x) = Σ_a ν(a,3) x^a in closed form:

  F_3(x) = (−x − x² − x⁴ − 2x⁵ + x⁶ + 6x⁷ + 4x⁸ − 3x¹⁰ − 2x¹¹) / ((1+x)³ (1−x³) (1 + 3x³ − x⁶ − x⁹)).

  This is a paper proof by Codex, refereed by Codex (ANS-167: ACCEPT). It follows from source symmetry, the boundary identity ν(3,a) = m(3,a) and the third-row formula of ANS-093/ANS-102. The table `data/nu_table.csv` (b = 3, a = 3..400) has the source column "b=3 rational GF".
- **Growth rate.** lim |ν(a,3)|^{1/a} = ρ_3^{−1/3} = 1.475807428…, where ρ_3 is the smallest positive root of 1 − 3z − z² + z³ (README; results_2026-12-12g §5). This is the denominator factor 1 + 3x³ − x⁶ − x⁹ with z = −x³. The README's general bound "rate < 3 for every fixed row" covers this row too.
- So a closed formula, a rational generating function and the exact growth rate for ν(a,3) **do not follow from the RAO and are not needed from it**. They were already proved in the project by a different route, the source recurrence.

### 8.2 What Theorem 7.1 adds (PROVED given Theorem 7.1 and the inputs listed in §2.4; computer-assisted through Theorem 7.1)

These are the statements of §2.4, items 1–4, now for **every** a ≥ 1 instead of a ≤ 30. They rely on the Björner–Wachs theory (§2.1), the refereed support-model equivalence and, for item 4, the ANS-162 §6 set-up with the ANS-174 augmentation correction.

1. **Homotopy type.** V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a for every a. This answers Krstic's question for λ = (a,3) affirmatively, under the trust assumptions of ANS-181.
2. **All lower intervals.** Every closed interval of S_{a,3} is CL-shellable. In particular:
   - every Q_{k,l} is a wedge of top-dimensional spheres for **all** k, l, including the region 2 ≤ l < k that the README lists as open;
   - every L(p,q,r) is a wedge of top-dimensional spheres. This is Lemma 1, already proved for all a by two other methods; this is a third, independent route.
3. **Lemma 2 and Lemma 3** hold for all a. Lemma 3 says that ∂ is onto over ℤ; the project had this only for a ≤ 13 by exact computation, and for a ≤ 30 by §2.
4. **A_x ↠ ker B_x** with the augmentation retained where C = ∅, for every a.
5. **Sign rule for the whole row.** Since S_{a,3} has length a + 2 and is CL-shellable, μ(0̂, 1̂) = (−1)^{a+2} · (number of falling chains). Hence

   (−1)^a ν(a,3) = #{falling chains of S_{a,3}} ≥ 0 for every a ≥ 1.

   - So the third row alternates in sign weakly, for all a, with a combinatorial meaning for |ν(a,3)|: the falling maximal chains of the RAO labelling.
   - The equality "falling chains = (−1)^a ν(a,3)" was checked by direct count for a = 1..32 (`tcert_verify_*.log`).
   - I did not find a statement of this sign rule for b = 3 in the README. The README's sign statements concern the Mirzavaziri–Yaqubi conjecture, which fails at (7,6). In principle the rule could also be read off F_3 by an analysis of the coefficients, but I have not done that, and I do not know whether it was done elsewhere.
   - **Strict** positivity (−1)^a ν(a,3) > 0 is **not** a consequence of the RAO: a CL-shellable poset may have no falling chain. It is NUMERICAL only, for 1 ≤ a ≤ 399 (§8.3).
6. **Free integral homology with an explicit basis.** H̃_a(V̄_{a,3}; ℤ) is free of rank |ν(a,3)| for every a. It has a basis indexed by the falling chains, via the standard CL-shelling basis, and this is what makes the residue maps of §2.5 triangular.

### 8.3 Numerical cross-checks (NUMERICAL; `row3_check.py`, `row3_check.log`)

- The power series of F_3 (ANS-119 (16)), expanded to a = 399, agrees with every b = 3 entry of `data/nu_table.csv` for a = 3..399.
- The falling-chain counts of the certificate equal (−1)^a times the series coefficient for a = 1..32.
- (−1)^a ν(a,3) > 0 for all 1 ≤ a ≤ 399. The series gives ν(0,3) = 0, which is outside the range of Theorem 7.1.
- Growth:
  - |ν(a,3)|^{1/a} = 1.476334 at a = 100 and 1.475942 at a = 399;
  - the three-step ratio |ν(a,3)/ν(a−3,3)|^{1/3} equals 1.475807428 to nine digits already at a = 100, which is the known rate;
  - the one-step ratio oscillates with period 3; for example it is 1.5025 at a = 399. This is consistent with the denominator being a polynomial in x³ apart from the (1+x)³ factor.

### 8.4 What I could **not** obtain

- No new closed formula or generating function comes out of the falling-chain description. I did not find a transfer-matrix enumeration of falling chains that would reprove (16) independently. The type table has cycles among abstract types, so a naive count over types is not a finite automaton in a.
- A bijective proof that the falling chains are counted by the coefficients of (16) would be a natural next step. I have not attempted it.
