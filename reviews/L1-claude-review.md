Date: 2026-12-23 12:07 JST.

# Referee report on Lemma L1 (`PARENT/L1.md`, version corrected after rank6-enum)

Referee: Claude (DIAGTHEORY agent). Not checked by a human. Theorems 9.63 (BL) and 9.64 (coordinates) are used as reviewed.

**Verdict: Lemma L1 is CORRECT, and so are its Corollary and the "side-pair rigidity" theorem.** The step marked "to be written out" is proved below. The hypothesis "side" is not needed in L1 for an admissible S.

## 1. The proof of L1

| Step | Verdict | Check |
|---|---|---|
| (1) z = q(S − {xe}) = E(h, 1̂) | CORRECT | Content W − {x, e} and sums y − {2c} on both sides: {ccc} ⊎ R₀ has content W − {x, e} and sums {3c} ⊎ y₀. Lemma 2.5. |
| (2) β(z) = E′(h′, 1̂) | CORRECT | β_Δ fixes ⟨ccc⟩, and β₀ maps the top of P₀ to the top of P₀′. The content is W′ − {X, E}. |
| (3) S′ has the member XE, and γ(S − {xe}) = S′ − {XE} | CORRECT | See Section 2. |
| (4) the contradiction | CORRECT | See Section 3. |

## 2. Step (3)

γ maps lower covers of S to lower covers of S′. A lower cover arises by splitting one member ([P5, Lemma 3.1]):
- a member of size ≥ 4 into two groups: the content is unchanged;
- one value removed from a member of size ≥ 3: the content loses one entry;
- a pair deleted: the content loses two entries.

The content of a family is determined by its value (Lemma 2.5). So C(γ(S − {xe})) = W′ − {X, E}, while C(S′) = W′. The loss is two entries, so a pair was deleted, and it is the pair XE. Since W′ is a multiset, "two entries" is counted with multiplicity, and no other case exists. CORRECT.

## 3. Step (4)

*Copies of xe.* Since x ≠ e, the largest number of disjoint copies of xe packing into a family is Σ_K min(K_x, K_e) over its members K. This is additive over members. So S − {xe} admits exactly k − 1 copies if S admits k.

*The missing step.* **Claim.** γ({xe}^j) = {CX}^j for 1 ≤ j ≤ k.

*Proof.* For j = 1: γ{xe} represents β(m) = ⟨CX⟩, and the pair CX is the only representative. Let j ≥ 2. The only lower cover of {xe}^j is {xe}^{j−1}, so by induction the only lower cover of g = γ({xe}^j) is {CX}^{j−1}. This is also the only lower cover of {CX}^j.
- If g is not simple, then g = {CX}^j by [P5, Lemma 3.2].
- Let g = ⟨T⟩. It has rank j ≥ 2, so |T| ≥ 3. Removing any value of T gives a simple lower cover. So {CX}^{j−1} is simple, j = 2, and T − v = CX for every value v in T. So T has size 3, and T = CXw where removing w, C or X gives CX each time. Removing C gives Xw = CX, so w = C. Removing X gives Cw = CX, so w = X. This contradicts C ≠ X. ∎

In particular uuu, CCX and CXX are excluded: uuu has the lower cover ⟨uu⟩, and CCX and CXX have two lower covers.

*End of (4).* The member XE does not contain C (X ≠ C and E ≠ C), so S′ and S′ − {XE} admit the same number of copies of CX. {CX}^k = γ({xe}^k) ⪯ S′, hence {CX}^k ⪯ S′ − {XE} = γ(S − {xe}). γ is an order isomorphism on ↓S, and both {xe}^k and S − {xe} lie in ↓S. So {xe}^k ⪯ S − {xe}, a contradiction. CORRECT.

*Remark.* "Side" is not used. An admissible realization that has the member xe is automatically side: A_t does not pack because the mark of t is moved. If B_t packed, then cc and cxe would be classes and xe would be a residual pair, against (U3).

## 4. The Corollary: ANS-341, Lemmas 2.1 and 2.2: CORRECT

Let R be side and let A_s = {ddd, uv} ⪯ R with s unprotected. Its groups are classes of R. Put R* = R − A_s + {dd, duv}.
- *R\* is side.* If A_t packs into R*, then ccc and xe are classes of R*. Neither dd nor duv is of this form, so they are classes of R, a contradiction. If B_t packs into R*, then cc and cxe are classes of R*, and at least one is new, since R is side. If cxe = duv, then s has the same three values as t, so the same centre, and A_s = A_t ⪯ R, a contradiction. If cc = dd and cxe is old, then ccc and cxe are classes of R, and A_t ⪯ R, a contradiction.
- *A class G ⊇ xe stays.* G ≠ ddd since x ≠ e. If G = uv, then uv = xe and 2d = 2c, so A_s = A_t.
- *Termination.* The number of classes ddd drops by one.
- *Extra remark.* Every pair with two different values that packs into R also packs into R*: it does not pack into ddd, and uv ⊂ duv.

## 5. Side-pair rigidity

**(a), using ANS-342, Lemma 1: CORRECT.** Let R be side with a class G = xe ⊎ U, U ≠ ∅. By (U2) for t, 2c ∈ y, so R has a class J with sum 2c, and J ≠ G. R* = R − G − J + {xe} + {J ⊎ U} is a realization.
- *A_t does not pack into R\*.* Otherwise ccc is a class of R*. If it is a class of R, then A_t ⪯ R because xe ⊂ G. If ccc = J ⊎ U, then J = cc, U = c, G = cxe, and B_t ⪯ R.
- *B_t does not pack into R\*.* Otherwise cc and cxe are classes of R*. |J ⊎ U| ≥ 3, so cc is a class of R. If cxe is one too, B_t ⪯ R. If cxe = J ⊎ U, then J ⊂ cxe has sum 2c, so J = xe, U = c, G = cxe, and B_t ⪯ R again.

So R* is side with the class xe. Then Section 4 and L1 apply.

**(b): CORRECT.** Let β(b) = m′(βt), b ≠ m(t), and let the pair of b pack into a side realization R. By the extra remark in Section 4, we may take R admissible. Its lift R′ is side: representatives of βt below R′ pull back to representatives of t below R. The pair XE of β(b) packs into R′. By (a) for β⁻¹ and βt, β⁻¹(m′(βt)) = m(t). But it is b, a contradiction.

## 6. Computation (`r5all/l1chk.py`, all unprotected t)

| | rank 5 | rank 6 |
|---|---|---|
| unprotected t | 235 | 18,729 |
| xe is a class of some realization beside t | 24 | 4,751 |
| of these, the orbit of the mark is one point | 24 | 4,751 |
| xe packs into a realization beside t but is a class of none | 0 | 0 |
| nonmark atoms in the orbit of the mark | 202 | 6,275 |
| of these, the pair packs into a realization beside t | 0 | 0 |

The third line agrees with ANS-342, Lemma 1, the last with (b). The orbits agree with my own search (`obsS.py`). These are statements about automorphisms; for isomorphisms between different presentations the proof is what counts.

`L1.md` says that a larger class G ⊋ xe never occurs in rank five. The complete list has 21 elements t with such a class (for example cxe in the 69-element example), but always together with a realization that has the class xe. Its count of 48 pairs is right (24 elements, two atoms each). The sentence should say: xe never packs into a side realization unless it is a class of some side realization.

## 7. Consequences

- **The theorem on square-free arms (ANS-339, Theorem 4.1) is a special case.** Its realization S = {cxe, xe, cU, cV} is side and has the class xe. The arms may have repeated values, and one-element arms are allowed, as long as S is side, that is, cc does not pack into S − {cxe}. The long proof with the normal-form lemma is not needed.
- The 69-element example and the 432-element example of ANS-341 are covered too: {357, 37, 45, 56} and {cxe, xe} ⊎ F ⊎ J have the class xe.
