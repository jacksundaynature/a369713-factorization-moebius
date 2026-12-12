# REFEREE-158 — Referee report on ANS-158 (Codex, round 1: "Partial proofs and a reduction of the remaining boundary map")

**Referee:** a Claude instance (Anthropic), run as an independent session. It is the **same model family as the project lead** (who also writes Claude documents in this project), but it did not take part in writing ANS-158 or the documents that depend on it, and it judged ANS-158 on its own text. The author of ANS-158 is OpenAI Codex, a different model. This report is not peer review, and no human has checked it.

**Inputs read for definitions only:** the repository README; `proofs/results_2026-12-12g.md`; `proofs/results_2026-12-12d.md` §§1, 3 (definitions of V, S, L(i,j), Theorem A, the flag lemma, the b = 3 reduction and the definition of ∂); the passages of ANS-162 that cite ANS-158 (to determine what downstream uses).

**Scope note.** The request mentions "the exceptional case Q_{3,3} ≃ ⋁_4 S^5". **That statement is not in ANS-158**; it is ANS-162 §2.6. ANS-158's exceptional case is **Q_{3,2} ≃ ⋁_3 S^4** (§4). This report covers only ANS-158.

---

## 1. What ANS-158 claims

Notation: V = V_{a,3} is the poset of multiset partitions of {1^a, 2^3} (blocks are vectors (red, blue)), ordered by merging blocks. S ⊂ V is the support subposet (no pure block of size ≥ 3; each of (2,0), (1,1), (0,2) at most once). L(t) = (0̂, t). J(k,l) = {(k,2),(l,1)}, D(p,q,r) = {(p,1),(q,1),(r,1)}, padded with red singletons. Q_{k,l} = L(J(k,l)), a = k + l. Taken as given (and all refereed elsewhere): Theorem A (V̄_{k,2} is a wedge of |ν(k,2)| spheres S^{k−1}, and L(i,j) ≃ wedges of S^{i+j−2} with the stated counts), Lemma 1 for b = 3, the homotopy equivalence of lower intervals in S and V (Lemma 1.1(b) of results 12d), and the exact sequence and simple-connectivity statements of the b = 3 reduction. Under these inputs ANS-158 claims, as PROVED:

(i) H̃_{a−1}(Q_{k,l}; ℤ) is free (§1); (ii) a "size-two block lemma" (§2.2): for a size-two block q made of two singletons, if a top t contains ≥ 2 copies of q then L(t) ≃ \*, and if it contains exactly one copy and its splitting c is > 0̂ then L(t) ∖ {c} ≃ \* and L(t) ≃ ΣL(c); hence (iii) **Q_{k,1} ≃ ΣV̄_{k,2}**, **L(1,p,q) ≃ ΣL(p,q)** for p,q ≠ 1, p + q ≥ 2, triples with two entries 1 are contractible, and Q_{0,l} ≃ S^{l−1}; (iv) **Q_{1,l} ∖ {J(1,l−1)} ≃ \*** and **Q_{2,l} ∖ {J(2,l−1)} ≃ \*** for l ≥ 2, hence **Q_{1,l} ≃ S^l** and **Q_{2,l} ≃ S^{l+1}** for l ≥ 0; (v) **Q_{3,2} ∖ {J(3,1)} ≃ S^4** and **Q_{3,2} ≃ S^4 ∨ S^4 ∨ S^4**; (vi) hence Lemma 2 for l ∈ {0, 1, a−2, a−1, a} and for all a ≤ 5; (vii) in Lemma 3, the source summands y_0, y_1 map **onto** the target summands indexed by triples containing 0 or 1 (∂_{y_0} is an isomorphism onto T_0), so coker ∂ ≅ coker ∂_{≥2} with ∂_{≥2} as in display (1) (sources 2 ≤ l ≤ a − 4, targets 2 ≤ p ≤ q ≤ r); this does not assume Lemma 2; hence Lemma 3 for a ≤ 5; (viii) V̄_{a,3} ≃ ⋁_2 S^2, ⋁_3 S^3, ⋁_5 S^4, ⋁_8 S^5 for a = 2, 3, 4, 5. It explicitly does **not** claim Lemma 2 or 3 in general.

---

## 2. Step-by-step verdicts

### §1 Top-degree freeness — **CORRECT**
dim Δ(Q_{k,l}) = a − 1 (the open interval has length a + 1 in the graded poset V, rank = number of blocks lost), so H̃_{a−1} = ker(C_{a−1} → C_{a−2}) ⊂ ℤ^N is free.

### §2.1 Singleton cancellation — **CORRECT**
A singleton target block receives exactly one source block, which must be the same singleton; cancelling gives x ≤ y ⇔ x + s ≤ y + s, and every x ≤ t + s has the form x' + s. Removing a singleton does not change membership in S, so this holds in S and V.

### §2.2 Size-two block lemma — **CORRECT** (one terse step, closed below)
- *g is order preserving.* I checked the four cases (y has no q; both have q; only x has q — included in the first case; only y has q). The exchange step (swap a source q consumed by a larger target with the two singleton sources forming a target q) is valid because both collections have the same multiset sum. g preserves S and never produces 0̂ from a non-bottom element (it keeps one q).
- *Repeated-block case (2).* g ≤ id is monotone on L(t), so Δ(L(t)) ≃ Δ(g(L(t))), which has maximum g(t) ∈ L(t). Correct (in V; such t are not in S).
- *Single-block case (3).* g(x) = c only for x = c, so g restricts to L(t) ∖ {c}. The text proves monotonicity of h in one sentence ("follow the singleton constituents"). **Closing the step:** for x ≤ y in the image of g (at most one q each): if both contain q, h is the identity; if x has q, y cannot lack it unless x's q is absorbed, and then h(x) = x ≤ y ≤ h(y); if x lacks q and y has it, y's q is formed from two singleton sources of x, so x + q ≤ y; if neither has q, y's two constituent singletons are images of singletons of x, and merging them on both sides gives x + q ≤ y + q. Also h(x) = t only for x = c, and the minimum {q} + singletons differs from t because c > 0̂. Then c is a coatom of t, so attaching the cone on Δ(L(c)) to a contractible complex gives ΣΔ(L(c)). Verified.

### §2.3 Applications (4), (5), (6), repeated 1s — **CORRECT**
- (4): t = J(k,1) has exactly one (1,1) (the other block has two blues); c = {(k,2),(1,0),(0,1)} > 0̂; cancelling the two singletons gives L(c) ≅ V̄_{k,2}. Editorial: "Theorem A proves Lemma 2 for this entire family" needs k ≥ 2; k = 0, 1 are trivial (V̄_{0,2} = ∅, V̄_{1,2} = two points) and agree with my computation.
- (5): for p, q ≠ 1 the (1,1)-block is unique; p + q ≥ 2 is exactly the condition c > 0̂ (p = q = 0 is the only failure). Correct.
- (6): t = J(0,l), q = (0,2), c > 0̂ iff l ≥ 1; V̄_{l,1} ≃ S^{l−2} gives S^{l−1}. Correct.
- Two entries equal to 1: two copies of (1,1), contractible by (2). Correct.

### §3.1 Flag complement — **CORRECT, with two small expository GAPs, both closed**
- The classification of flagless elements of Q_{k,l} as J(i,j) or D(u_1,u_2,u_3) (plus red singletons) is right: the blue blocks below J(k,l) form either {2,1} or {1,1,1}, and red-only blocks in S are (1,0) or one (2,0).
- The membership tests (7) and the "deficit ≤ 2" remark are correct (the two slacks sum to the deficit).
- **GAP (closed): "W is an upper set."** The text treats only the case where the larger element y is flagged. The case y flagless with y + flag ∈ P also needs a line: x has at least as many red singletons as y and x + flag ≤ y + flag, so x ∉ W. This is word-for-word the refereed argument of Theorem A §1.4(a).
- **GAP (closed): scope.** §3.1 is stated for P = Q_{k,l}, but the same "add a red pair" contraction is later applied to other lower intervals: L(2,l) (§3.4), S̄_{l,1} (§3.3), L(2,3) (§4). The argument is generic: it needs only that the red-pair atom lies in the interval. For L(i,j) with j ≥ 2 this is the refereed Theorem A §1.4(b); for S̄_{l,1} with l ≥ 2 the atom {(2,0)} + singletons lies below {(l,1)}.

### §3.2 Exceptional sets and deletions — **CORRECT** (completeness argument sketchy; I re-derived it)
- **Table.** The text's completeness argument is a two-line sketch. **My derivation for all l:** J-elements in W are exactly J(i,j) with k − i ≤ 1, l − j ≤ 1, (i,j) ≠ (k,l), i.e. c, d, e. For k = 1 the double slot can take only the pairs {0,0}, {0,1}; this gives z, v (deficits 0, 1), u (deficit 1), and w = D(0,0,l−1) with slacks (1,1), which escapes W exactly when l = 2 (assigning 0 to the single slot leaves slack 2). For k = 2 the pairs are {0,0}, {0,1}, {0,2} ({1,1} is excluded from S); D(0,0,l) has slack 2 and is not in W; w = D(0,1,l−1) lies in W iff l ≥ 4 (at l = 3, assigning 1 to the single slot gives slack 2; at l = 2 it is excluded from S); v = u at l = 2. This reproduces the table, including the three exceptional rows.
- **Relations (8)** and the deletion order c; e under d; v under z; w under u: correct. Each upper set lies in W (W is an upper set), and after the earlier deletions the remaining upper set has the stated minimum. One fact the text does not display: in the (2,2) case, u (= v) is also **below c**. This is harmless, because c is deleted first. The result R = B ∪ {u, d, z} with u < d, z holds in every case. Confirmed by computation for every case below.

### §3.3 k = 1 — **CORRECT**
- R ∖ {d}: u is an upper beat point under z. The link of z in B ∪ {z} is L(z) ∖ {u, v, w} for l ≥ 3 and L(z) ∖ {u} for l = 2. In S, g is the identity and h merges (1,0) + (0,1). h(x) ∈ {v, w} only for x ∈ {v, w}, since h(w) = v, h(v) = v, and w has no (1,1). So h restricts, and the image minimum {(1,1)} + singletons is not v (l ≥ 3). Contractible.
- The link of d = J(0,l) in R is L(d) ∖ {e, w}. Elements of W below d are exactly e, u, w; c, v, z are not below d. Adding (0,2) is a closure on L(d) ∖ {u, e, w}, since h(x) = e iff x ∈ {e, w}. Then u is re-attached with link L(u) ∖ {w} ≅ S̄_{l,1} ∖ {{(l−1,1),(1,0)}}. This is the flag complement of S̄_{l,1}, whose only exception is {(l−1,1),(1,0)}. Correct.
- l = 2: L(d) ∖ {e} has 5 vertices and 4 comparabilities and is the stated path (computed; the text omits the red singleton in "{(2,0),(0,2),(0,1)}", per its convention).
- (12) → (13) → (14): correct. The bases are Q_{1,0} = two points and Q_{1,1} ≃ ΣV̄_{1,2} = S^1.

### §3.4 k = 2 — **CORRECT**
- L(z) ≅ L(2,l) by cancelling (0,1). The removed vertices u, v, w map to (1,l), (2,l−1), (1,l−1), which I re-derived to be exactly the flag exceptions of L(2,l): {(1,l),(2,l−1),(1,l−1)} for l ≥ 4, {(1,3),(2,2)} for l = 3, and {(1,2)} for l = 2. This agrees with Theorem A §1.4(c) (w1, w2, w3).
- The link of d = J(1,l) in R is L(d) ∖ {e, w} (l ≥ 4) or L(d) ∖ {e} (l = 2, 3); v, c, z are not below d. Cancelling the red singleton gives Q_{1,l} ∖ {J(1,l−1)}, minus D(0,1,l−1) when l ≥ 4. In Q_{1,l} ∖ {J(1,l−1)}, the strict upper set of D(0,1,l−1) is {D(0,1,l)}. The other one-step merges give J(1,l−1) (deleted), D(1,1,l−1) (not in S), or elements not below J(1,l). So it is an upper beat point, as claimed.
- (15), (16): correct. The bases are Q_{2,0} ≅ V̄_{2,2} ≃ S^1 (|ν(2,2)| = 1) and Q_{2,1} ≃ S^2.

### §4 Q_{3,2} — **CORRECT**
- W = {c, d, e, z_1, z_2, u, v} and relations (17): confirmed (computed; the full cover list inside W is exactly e<c, e<d, u<d, u<z_1, u<z_2, v<c, v<z_1).
- B ∪ {u, z_2} ≃ \*: W ∩ L(z_2) = {u}, and §2.2 applies with q = (1,1) and splitting u.
- The link of z_1 is L(z_1) ∖ {v} ≅ L(2,3) ∖ {D(1,3,0)} = (L ∖ W) ∪ {D(2,2,0)} ≃ ΣL(2,2) ≃ S^3. This is Theorem A §1.5 Claim 3 with i = 2, and L(2,2) ≃ S^2.
- R ∖ {d} ≃ S^4. The link of d is L(d) ∖ {e} ≅ Q_{2,2} ∖ {J(2,1)} ≃ \*. So P ∖ {c} ≃ S^4.
- L(c) ≅ Q_{3,1} ≃ ΣV̄_{3,2} ≃ S^3 ∨ S^3. Attaching: Δ(L(c)) is a 3-dimensional complex, so its inclusion into a space ≃ S^4 is null-homotopic (cellular approximation, or π_3(S^4) = 0 on a wedge of 3-spheres). The mapping cone of a null map A → X is X ∨ ΣA, which gives ⋁_3 S^4. Correct.

### §5 Reduction of Lemma 3 — **CORRECT**
- (19): P' = V̄_{k,2} ∖ {C_i} is contractible (Theorem A §1.2). The pair sequence gives H̃_{k−1}(V̄_{k,2}) ≅ ⊕_i H̃_{k−2}(L(C_i)) by coatom residues. The phrase "pure-red-block subposet" is a misnomer for P' (editorial only). The k = 1 and k = 2 edge cases (L(0,1) = ∅ and the contractible C_1 = {(1,1),(1,1)}) are consistent.
- (20): the triples below y_0 are exactly those containing 0, and cancelling (0,1) matches them with the coatoms C_p. Correct.
- (21), (22): direct applications of §2.2 in V. They need y_1 to have exactly one (1,1), and p, q ≠ 1, p + q = a − 1 ≥ 2. Correct for a ≥ 3.
- **(23), the compatibility.** I checked the key fact that the open interval (w, y_1) is exactly {c, z}. The one-step merges of w = {(1,0),(0,1),(p,1),(q,1)} that stay below y_1 are (1,0)+(0,1) → z and (p,1)+(q,1) → c. The others either fail (the single-blue slot of y_1 must receive exactly (1,1), and z has no spare reds) or, when p = 0, reproduce z or c. In top degree, all four maps are chain-level residues σ ↦ Σ_τ σ(τ ∪ {x}) τ, since there are no boundaries. The cycle condition on the face τ ∪ {w} (τ a maximal chain of L(w)) gives σ(τ,w,c) = ±σ(τ,w,z), with a sign that does not depend on σ. So β_z ∂_{y_1,z} = ±ρ_{p,q} α. Correct.
- (24), (25) and the cokernel identification: correct. Note that T_0 and T_1 overlap in the summand D(0,1,a−1), which is harmless for (25). The index range 2 ≤ l ≤ a − 4 is right, because a triple below y_l must contain the entry l exactly (z has no red singletons), and the other two entries are ≥ 2 and sum to a − l. Lemma 3 for a ≤ 5 follows, since the reduced target is empty.
- The claim "does not assume Lemma 2" is correct: everything is in top degree.

### §6 Consequences — **CORRECT** (given the refereed reduction)
For a ≤ 5 every l is covered: l ∈ {0, 1, a−2, a−1, a}, plus l = 2 at a = 5 via Q_{3,2}. With Lemmas 1–3, the refereed reduction gives the wedges. Counts: rank ker ∂ = Σ_l β(Q_{a−l,l}) − Σ_z β(L(z)), which gives 3, 5, 8 for a = 3, 4, 5, and 2 for a = 2 via V_{2,3} ≅ V_{3,2}. This agrees with my computation below. The remarks on a = 0, 1 are peripheral.

### §7 Provenance — no mathematical content
The author discloses that the solution is **not blind**: it saw the task's appendix before attempting, and its script was never run. Nothing in the proofs depends on the script.

---

## 3. Independent computations (NUMERICAL; my own code, independent of the project's programs)

Programs in this folder: `check158.py` (posets V and S built from multisets, with the order as the transitive closure of block merges; reduced Betti numbers of order complexes over GF(2), GF(3) and GF(10007) after beat-point reduction), and `run_checks.py`, `run_structure.py`, `run_boundary.py`. Outputs are in `*.out`. Total run time is under 30 s.

1. **Q_{k,l} for all k + l ≤ 7, in V and in S** (the same answer in both and over all three fields): Q_{0,l} ≃_H S^{l−1}; Q_{1,l} ≃_H S^l; Q_{2,l} ≃_H S^{l+1}; Q_{k,1} has rank 1, 1, 2, 3, 4, 5 in degree k for k = 1..6, equal to β(V̄_{k,2}) = 1, 1, 2, 3, 4, 5 (computed); **Q_{3,2}: H̃_4 of rank 3, nothing else**. (Also Q_{3,3}: rank 4 in degree 5, consistent with ANS-162.)
2. **Punctured intervals** Q_{k,l} ∖ {J(k,l−1)}: acyclic in S and V for k = 1, 1 ≤ l ≤ 6 and k = 2, 1 ≤ l ≤ 5. Q_{3,2} ∖ {J(3,1)} has H̃_4 of rank 1 (≃_H S^4, as in §4). For contrast, Q_{3,3} ∖ {J(3,2)} has H̃_5 of rank 1 (ANS-162's exception).
3. **(5)**: L(1,p,q) has the homology of ΣL(p,q) for 10 pairs with 1 + p + q ≤ 8; L(1,1,r) is acyclic in V for r ≤ 4.
4. **§§3.2–4 structure in S**, for (k,l) ∈ {1} × {2..6} ∪ {2} × {2..6} and for (3,2): the set W equals the table in every case; W is an upper set; the cover relations inside W are exactly (8), plus u<c at (2,2), and exactly (17) for (3,2); every claimed upper beat point is one; R equals the stated set; B, the link of z, the link of d, R ∖ {d} (k ≤ 2) and P ∖ {c} are all acyclic; at (1,2), L(d) ∖ {e} is a 5-vertex tree; for Q_{3,2}, L(z_1) ∖ {v} ≃_H S^3, R ∖ {d} ≃_H S^4, and L(c) ≃_H S^3 ∨ S^3.
5. **§5 at chain level** (top chains in S, residue maps, ranks mod 2, 3 and 10007), for a = 3..7:
   - rank ∂_{y_0} = dim H̃(L(y_0)) = dim T_0 (an isomorphism, as claimed);
   - rank ∂_{y_1} = dim T_1;
   - rank(∂_{y_0} ⊕ ∂_{y_1}) = dim T_{≤1} (= 2, 3, 5, 7, 10);
   - the full ∂ is onto T (dim 2, 3, 5, 8, 13), and the rank of ∂ modulo T_{≤1} equals dim T_{≥2} (0, 0, 0, 1, 3);
   - the ∂_{≥2} sizes 1 × 5 (a = 6) and 3 × 14 (a = 7) agree with ANS-162;
   - rank ker ∂ = 3, 5, 8, 13 = |ν(a,3)| for a = 3..6.
6. **V̄_{a,3}**: H̃ concentrated in degree a with ranks 1, 2, 3, 5, 8 for a = 1..5 (in V for a ≤ 4, in S for a = 5).

**Limits:** the field computations are sanity checks, not proofs. Agreement over GF(2), GF(3) and GF(10007) makes torsion at those primes impossible in the checked groups, but the integral and homotopy statements rest on the hand proofs, which I checked above.

---

## 4. Overall verdict: **ACCEPT WITH (minor, expository) REPAIRS**

I found **no mathematical error**. Every "PROVED" item is correct as stated, under the declared, refereed inputs (Theorem A, Lemma 1, the S/V lower-interval equivalence, and the b = 3 exact sequence and simple connectivity).

Repairs requested (none changes a statement):
1. §3.1: add the second case of "W is an upper set" (y flagless, y + flag ∈ P), and state the flag contraction for a general lower interval containing the red-pair atom, since it is applied to L(2,l), S̄_{l,1} and L(2,3).
2. §3.2: replace the completeness sketch by the explicit case list (§2 above). Mention that at (2,2), u (= v) also lies below c.
3. §2.2: expand the one-line monotonicity proof of h (§2 above).
4. §2.3 and the header: "Theorem A proves Lemma 2 for this entire family" should say k ≥ 2, with k = 0, 1 handled directly.
5. §5.1: "pure-red-block subposet" should read "the complement P' of the coatoms C_i (contractible by Theorem A §1.2)".

**What downstream documents may rely on**, relative to the inputs above. Everything here is refereed once, by this report, which is by the same model family as the project lead.
- Q_{k,1} ≃ ΣV̄_{k,2} (all k ≥ 0); (2), (3) and (5); repeated-1 triples contractible; Q_{0,l} ≃ S^{l−1}.
- **Q_{1,l} ∖ {J(1,l−1)} ≃ \*** and **Q_{2,l} ∖ {J(2,l−1)} ≃ \*** for **l ≥ 2**; Q_{1,l} ≃ S^l and Q_{2,l} ≃ S^{l+1} for l ≥ 0. These are the "k ≤ 2" base cases used in ANS-162 §2.3 (induction from k = 3 with l ≥ k uses k − 1 = 2, l ≥ 3) and in ANS-162 §2.6 (Q_{2,3} ∖ {J(2,2)}).
- **Q_{3,2} ≃ ⋁_3 S^4** and Q_{3,2} ∖ {J(3,1)} ≃ S^4, as used in ANS-162 §2.6.
- The reduction of Lemma 3 to integral surjectivity of ∂_{≥2} (§5; the same as ANS-166 §2.1's p ≤ 1 blocks); Lemmas 2 and 3 for a ≤ 5; V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a for 2 ≤ a ≤ 5.
- Consequently, ANS-167's acceptance of ANS-162 §§2.2–2.6 "relative to" ANS-158 is no longer conditional on an *unrefereed* input, as far as these items are concerned.

**What may not be relied on:** ANS-158 proves no puncture statement for k = 0 or for Q_{k,1} at J(k,0) beyond what (3) gives (the (3) puncture for l = 1 is the same element J(k,0) + red, so that case is in fact covered). It proves nothing about Lemma 2 for 2 ≤ l < k beyond (3,2), nothing about surjectivity of ∂_{≥2}, and nothing about Q_{3,3}.
