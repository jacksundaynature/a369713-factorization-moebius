# Referee report on ANS-325 (aligning the marks), Sections 2–6

Referee: an instance of Anthropic Claude, asked to break the proofs. 2026-12-22. The author's programs and catalogues were not opened.
The referee also wrote the draft proof of (S); nothing here uses (S).

## 1. Verdicts

| Claim | Verdict |
|---|---|
| §2 Four-atom witness theorem, and its consequence for (A) | **CORRECT** |
| §3 Rank-four witness criterion (computer-assisted) | **CORRECT**, given 9.30, 9.32, 9.43; two steps should be written out (2.2) |
| §4 Family theorem for F_k | **CORRECT**; one sentence missing in the last step (2.3) |
| §4.3 Product alignment theorem | **CORRECT** (2.4) |
| §5.1 Four-point extension criterion | **CORRECT**, but possibly empty in rank ≥ 4 (2.5) |
| §5.2 Extension by lower-cover classes | **CORRECT** |
| §6 The 14-element example | **CORRECT**; wording (2.6). "Smallest size in rank four" was not verified |

No claim was found WRONG, and no gap needs a new idea.

## 2. Details and required changes

### 2.1 Witness theorem
*Representation of s.* In the table of Theorem 9.27, (a, δ) = (4; 2,2,2,2,3) occurs only in the row aabc. By Proposition 9.40 the lower interval of s, after removing unmerged blocks, is that of a pair of this row, so s = ⟨d²uv⟩ with d, u, v different.

*Matching of the pairs.* Atoms correspond bijectively to the two-element groups in M (Lemma 2.5: content and sum determine the pair). So equality of atom sets in P is equality of the sets {cc,cx,ce,xe} and {dd,du,dv,uv} of multisets of values. As c, x, e are different and d, u, v are different, each set has one pair with a repeated value; hence d = c. Of the other three pairs exactly one does not contain c: xe on one side, uv on the other. Hence {u,v} = {x,e}. The argument is complete. Coincidences of *sums* (2c = x+e) do no harm, because elements with equal sums but different contents are different.

*Coatoms.* The five coatoms are different: only {cc,xe} and {cx,ce} have content c²xe and two merged values, and equality would need 2c = c+x or 2c = c+e. The incidences (3,3,3,2) are right.

*Transport.* For an isomorphism β, the element β(s) is a witness for β(t). Applying the theorem in the target presentation shows that the mark of β(t) is the atom below exactly two coatoms of β(s), i.e. β(m(t)). The text says this only as "intrinsic"; that is enough.

### 2.2 Rank-four criterion: use of 9.40 and 9.43 when values repeat
This is legitimate.

*9.40.* D consists of families of **multisets of values**, not of labelled blocks. Let x be in [W,y]. By Lemma 2.5 its entries that are values of W are exactly its unmerged blocks, in every representative, with multiplicity. Let N be this multiset, C = W − N, s = x − N. A family has value at most x if and only if it is a sub-refinement of a representative of x, and all representatives of x have content C. So the families over [W,x] are exactly the families over [C,s], and adding N identifies the intervals and the diagrams. (C,s) is sum-free because its groups lie in M, and reduced because no entry of s is a value of W. Repeated values play no role, and the same value may occur in both C and N.

*9.43.* The classification behind it (Theorem 9.30) runs over types that include the multiplicities of the values. C₁ (1³,3³,5) and C₅ (1,3⁵,5) themselves have repeated values.

*Write out the last step.* "Every automorphism lifts" and "there is a local gluing" should be combined as follows. Let z' = β(z). Both lower intervals are isomorphic and not value-injective, so by 9.30 and 9.32 there is a local gluing; it induces an isomorphism κ with a lift to the diagrams (9.25). The automorphism κ⁻¹β of [0̂,z] lifts, because the class is not one of the C_i. So β on [0̂,z] lifts. A lift preserves marks, since a mark is defined by the smaller branch of the diagram over t.

### 2.3 Family F_k
The list of elements and the table of lower covers are complete. V_j (j ≥ 1) has exactly the two representatives cxe+(cc)^j and ccc+xe+(cc)^{j−1}. Splitting the second gives B_{3,j}, H_{j−1} and, for j ≥ 2, V_{j−1}; so H_{j−1} is the only new cover. No other element has two representatives.

*Missing sentence.* The proof compares the **standard** presentation of F_k with an arbitrary P'. For two arbitrary presentations P₁, P₂ take mark-preserving isomorphisms β_i : F_k → P_i and use β₂β₁⁻¹. (This is a mark-preserving isomorphism, because there is only one Δ element.)

### 2.4 Product theorem
It is **not** needed that the presentation of P' (or of P) splits as a product. The proof uses only the following facts.
1. The Δ elements are determined by the poset. Δ is directly indecomposable: rank one times rank two with d middle elements has d+1 atoms and d+1 coatoms, while Δ has 4 and 5. So the Δ elements are the s coordinate copies t_i of V₁.
2. In *any* reduced sum-free presentation the mark of a Δ element is one of its three outer atoms (local normal form). Hence both m(t_i) and n(t_i) = β⁻¹(m'(β t_i)) are outer atoms of t_i.
3. The S₃ of the i-th factor acts on these three atoms as the full symmetric group and fixes all t_j and all outer atoms of t_j, j ≠ i.

Choose g_i with g_i m(t_i) = n(t_i). Then βg₁⋯g_s preserves all marks. The sentence "choose the required column permutation" should say that m(t_i) need not be the column B₃, since the presentation of P is also arbitrary.

### 2.5 Extension criteria
*5.1.* The equivalence is right. In all pairs of rank 4 and 5 that I generated (25,443 transpositions of outer atoms), the criterion was never satisfied. It holds for P = Δ. I have no proof that it is empty in rank ≥ 4, but the text should not suggest that it is a useful source of corrections.

*5.2.* Right. The isomorphism below rank r is a bijection on rank r−1, so the condition for all L also covers all sets L' in P'. The bound 2 is Theorem 3.5 and needs rank ≥ 2, as stated.

### 2.6 The 14-element example
All statements about P₁₄ were confirmed. In §6 "unshielded" can only mean "without a Ξ witness". In the sense of §8 the mark of P₁₄ is protected: its top has rank four and is not one of C₁–C₅, so §3 applies. Please say this, otherwise §6 and §8 seem to conflict. The size statement depends on the author's catalogue and should be labelled so.

## 3. Recomputed with my own programs
Files `ref325.py`, `ref325_ex.py`, `ref325_range.py`, `ref325_cor.py`. Intervals are built from the definition (integer multisets between W and y, covers = merging two entries), without families or catalogues.

| Object | Elements by rank | Aut | Orbit of the mark (stabilizer of t) |
|---|---|---|---|
| F₀ | 1,4,5,1 (11) | 6 | 3 |
| F₁ | 1,4,6,5,1 (17) | 6 | 3 |
| F₂ | 1,4,6,6,5,1 (23) | 6 | 3 |
| F₃ | 1,4,6,6,6,5,1 (29) | 6 | 3 |
| P₁₄ | 1,4,5,3,1 (14) | 2 | 1 |
| F₀×F₀ | 121 elements | 72 | 3 and 3 |
| F₀×F₁ | 187 elements | 36 | 3 and 3 |
| C₁,…,C₅ | 22, 32, 28, 20, 17 elements | 6, 4, 2, 2, 6 | 3, 2, 2, 2, 3 |

- For k ≤ 3 the names A, H, B, V and the whole cover table agree element by element. A transposition of columns moves 2(k+2) elements.
- For P₁₄ the unique realization {333,135}, the lower covers of the three elements of rank three, and the automorphism of order two (it moves 6 elements) agree.
- *Bounded ranges.* All reduced sum-free pairs of rank 4 and 5 with W = c³xe plus 1, 2 or 3 further values, all values at most 14, 12, 8 respectively, that contain a Δ element: 8,411 pairs, 8,481 Δ elements. There was no violation of: Ξ witness ⇔ c²xe ∈ M; the mark is the atom below two coatoms of the witness; protection by §2 and by §3 under all 22,623 automorphisms and under 24,235 isomorphisms between different presentations; the criterion 5.1; at most two elements with the same lower covers. Automorphisms moved a mark 5,778 times, always at an element protected by neither criterion. Every isomorphic pair of presentations that was compared had a mark-preserving isomorphism.

## 4. Not checked
- Theorems 9.27, 9.30, Propositions 9.32, 9.43 and Theorem 3.5 were used as published.
- All of §7 (counts from the regenerated rank-five catalogue) and the size minimality of 14 in rank four.
- F_k by computation for k > 3 (the proof covers all k).
- The ranges in Section 3 are bounded. Comparisons between presentations were sampled, not made for all pairs.

## 5. An observation toward (A) (new; not refereed)
**Corollary (of §3).** Let t be a Δ element that §3 does not protect. Then no element above t enlarges the blocks 2c and 3c of t. Consequently 2c and 3c are entries of y, and
[t, 1̂] ≅ [W − c³xe, y − {2c,3c}].

*Proof.* Let w > t merge the entry 2c or 3c of t with other entries of t. Merging it with just one of them gives a cover z ≤ w of t. The reduced pair of [0̂,z] has |W_z| = 6 if that entry is an unmerged block, and |W_z| = 5 if 2c and 3c are merged together. All of C₁,…,C₅ have |W| = 7, and |W| is constant on a class (Proposition 9.32). So z is not exceptional and §3 protects t, a contradiction. ∎

So every rank-four element above an unprotected t is t plus one new pair, and it lies in one of C₁–C₅. In the ranges above, 1,516 Δ elements were unprotected by §3, all in accordance with the corollary. This suggests an induction for (A) that removes c³xe and {2c,3c}. What remains is to control the other realizations of y, in which c, x, e are distributed differently (as in C₂, C₃, C₄).
