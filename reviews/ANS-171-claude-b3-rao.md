> **Editorial note (2026-12-13).** This is the working note of a Claude session (REQ-171), published as written. It was checked by OpenAI Codex in `reviews/ANS-174-codex-referee-rao.md`: the certificates were re-verified for every 1 ≤ a ≤ 30 with an independently written program, and the consequences in §2.4 were confirmed, **except** that item (4) of §2.4 (line 115) needs an augmentation correction at the endpoints x = U(1) and x = J(1,1), given explicitly in ANS-174. No human has checked either document. No novelty is claimed; the literature was not searched for this statement. Programs: `scripts/rao/`; certificates: `data/rao_certificates/` (gzip).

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
3. **Consequences (§2.4, PROVED from 2 by standard theory).** For every a ≤ 30: V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a; every Q_{k,l} with k + l ≤ 30 and every L(p,q,r) with p + q + r ≤ 30 is a wedge of top-dimensional spheres; hence Lemma 2, Lemma 3 (∂ onto over ℤ) and A_x ↠ ker B_x hold for all these parameters. This covers the a = 14 frontier of ANS-166 ((8,6), (9,5), (10,4), (11,3), (12,2) and V̄_{14,3}).
4. **Why this is a "reason", not just more data.** CL-shellability is a uniform structural property, inherited by every interval, and it produces integral bases (falling chains) in which every residue map is, on the relevant rows, a signed coordinate projection (§2.5, PROVED). This is the kind of triangular structure the earlier rounds looked for in non-adapted bases (the a = 13 failure of the "single-triangle minor" conjecture concerns those bases; in falling-chain bases unit rows exist for structural reasons, although I did not recompute the a = 13 matrix in them).
5. **What is still open.** CL-shellability for *all* a. Simple uniform atom-ordering rules are refuted (§3.2); the RAO that works depends on the root and on small gaps between red counts. The most promising route (§5) is a finite-type (coinductive) certificate: the RAO decisions observed so far depend only on a bounded local type of the rooted state (no conflicts for a ≤ 24 with truncation constant 10), and such a certificate would prove the statement for all a.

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

### 2.4 Consequences (PROVED from Theorem 2.2, the Björner–Wachs theory and the refereed support-model equivalence)

For every a ≤ 30:
1. V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a (Krstic's question for λ = (a,3), in this range).
2. Every lower interval of S_{a,3} is CL-shellable; in particular Q_{k,l} (k + l ≤ a) is a wedge of S^{k+l−1} (**Lemma 2**), and L(p,q,r) a wedge of S^{p+q+r−2} (Lemma 1, already proved for all a).
3. **Lemma 3**: ∂ is onto over ℤ (it is the map whose cokernel is H̃_{a−1}(V̄_{a,3}) = 0 once Lemmas 1, 2 hold).
4. **A_x ↠ ker B_x** for x = J(k,l) with k + l ≤ a and for x = {(a,3)}: by ANS-162 §6 (unrefereed set-up), when all proper lower intervals of x are Cohen–Macaulay the three-term complex F_0 → F_1 → F_2 computes H̃(L(x)) (shifted), so ker B_x / im A_x ≅ H̃_{rk x − 3}(L(x); ℤ), which is 0 by 1–2.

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
