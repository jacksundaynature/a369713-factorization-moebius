Date: 2026-12-23 13:06 JST.

# Condition (K): reduction to the equal case

Claude (DIAGTHEORY agent), independent of REQ-347 / ANS-347 (not read). NOT REFEREED. Not in Lean; not checked by a human.
Uses: Lemma 2.5; Lemma 1.1 of the paper; (U1)–(U3); Theorems 9.63, 9.64 (branch lifting, uniqueness of principal lifts on common families, coordinates); Theorem 9.68 (a), (b) of version 24 and its Lemma 3 step (2) (γ({p}^j) = {p′}^j for distinct-entry pairs); ANS-345 Lemma 2.1, 6.1, the witness normalization, and Lemma 6 of `branch.md`.

## 1. Setting

β: P → P′ moves the mark of the unprotected element t with core c³xe. Name the target core C³XE so that β(m) = ⟨CX⟩. Then β(b) = ⟨XE⟩ for b = β⁻¹(m′(βt)). Let κ = E(km, 1̂). As an element of P it is the coatom obtained from y by splitting the block 3c into c and 2c:
- κ: content W − c, sums {2c, 2c} ⊎ y₀;
- βκ = E′(k′ ∨ ⟨CX⟩, 1̂): content W′ − E, sums {2C, C + X} ⊎ y₀′.

The representatives of κ are the families R − cK + K, where R is a realization and cK is a class of R of sum 3c that contains c. (K) says that for such R the realization R is not beside t.

## 2. Theorem A

**Lemma A1.** No residual realization of (W₀′, y₀′) has a member of sum C + X. Equivalently, C + X ∉ y₀′.

*Proof.* Let G be such a member of the residual realization F₀′. G has at least two elements, since the presentation is reduced. The family Q = {CC, CX} ⊎ (F₀′ − G + EG) has content W′ and sums {2C, C + X, 3C} ⊎ (y₀′ − {C + X}) = y′, so it is a realization.
- It has no class CCC: residual groups do not contain CCC (ANS-345 Lemma 2.1 for βt, which is unprotected), and EG ≠ CCC.
- It has the classes CC and CXE only if EG = CXE: a residual group cannot contain XE (Lemma 2.1 and (U3)).

*Case G ≠ CX.* Q is beside βt and has the class CX. For β⁻¹, which moves the mark of βt, the atom b(β⁻¹) is β(m) = ⟨CX⟩. This contradicts Theorem 9.68(b) for β⁻¹.

*Case G = CX.* The family g = {CC, CX} ⊎ F₀′ admits two disjoint copies of CX. Make F₀′ admissible for β⁻¹ by replacing moved small branches. A pair CX = uv of such a branch becomes dCX, so two copies of CX remain. Then B′ ⊎ F₀′ is admissible ([`branch.md`], Lemma 6). Lift it by β⁻¹. The image of B′ is the large representative B_t, so the image of B′ ⊎ F₀′ is a realization B_t ⊎ R₀. Since β⁻¹⟨CX⟩ = m, the lift maps {CX, CX} to {xe, xe} (Theorem 9.68, Lemma 3, step (2), with the roles of the presentations exchanged). So {xe, xe} packs into B_t ⊎ R₀. But a residual group containing x and e would contain the subgroup xe of sum 2c, so it would be the residual pair xe (Lemma 2.1), against (U3). So only the class cxe contains xe, a contradiction. ∎

**Theorem A.** Every representative of βκ has exactly one member of sum C + X. Hence it is covered by exactly one realization of P′.

*Proof.* The sums are {2C, C + X} ⊎ y₀′, and C + X ∉ y₀′ by A1, while 2C ≠ C + X. A realization R′ that covers a representative g′ has the content W′ = C(g′) + E. So it arises by attaching E to one member M. The new sum multiset is y′ only if s(M) + E = 3C, that is, s(M) = C + X. ∎

**Corollary B.** Let f be a representative of κ that packs into a realization beside t. Let f̂ be its normalization (ANS-345, Section 5). Then all members of f̂ of sum 2c are the same group.

*Proof.*
- f̂ is admissible and still represents κ, so its sums are {2c, 2c} ⊎ y₀, and it has at least two members of sum 2c.
- f̂ packs into a realization beside t. So it has no member cc (ANS-345 6.1) and no packing of xe (Theorem 9.68(a)).
- For every member J of sum 2c, the family S_J = f̂ − J + cJ has content W and sums y, so it is a realization.
- S_J is admissible. A moved small branch A_s = {ddd, uv} that packs into S_J has its two groups as members of S_J. cJ is neither a pure cube (J ≠ cc) nor a pair, so these members lie in f̂, against admissibility.
- If J₁ ≠ J₂ are two such groups, then S_{J₁} ≠ S_{J₂}. Their lifts agree on ↓f̂ (uniqueness of principal lifts). They give two different realizations of P′ that cover the representative γf̂ of βκ, against Theorem A. ∎

**Consequences.**
1. (K) holds unless some realization R beside t, with a class cK of sum 3c, gives a normalized witness f̂ whose sum-2c members are all equal. Call this the *equal case*.
2. The 700-element interval of ANS-345, Section 8: f = {J, K} ⊎ H with J = (51, 69) and K = (40, 40, 40). There is no moved small branch, since t is the only Δ element. J ≠ K, so no isomorphism moves the mark. This was left open there.
3. A sanity check: the canonical representative {cc, xe} ⊎ F₀ also has two different groups of sum 2c. But one of its two realizations, A_t ⊎ F₀, is not admissible, so Corollary B does not apply to it, as it should not.

## 3. The equal case

**Computation** (`r5all/kcount.py`, `r5all/kcount2.py`; complete lists).

| | rank 5 | rank 6 |
|---|---|---|
| configurations (R beside t, class cK) not settled by earlier criteria* | 27 | 5,515 |
| of these, with all sum-2c groups of f equal (equal case) | 1 | 63 |
| equal case, also without the criterion "both cx and ce pack beside t" | 0 | 5 |
| unprotected t with only equal-case configurations and no criterion | 0 | 5 |

\* Earlier criteria: xe packs beside t (9.68(a)), ccc packs beside t (ANS-345 Theorem 4.3), another unprotected core with the same centre (ANS-345 Lemma 4.1). The criterion "both cx and ce pack beside t" settles every b by 9.68(b).

The five remaining t (rank 6; 195 to 271 elements) all have the shape R = {cuw, uw, (pair of o), ...}. In it:
- K = uw is a pair with u + w = 2c;
- the class uw occurs once besides cuw;
- the pair of the third outer atom o is a class of R.

Their mark orbits are one point (automorphisms only). Example: W = (8, 11², 12³, 13², 14², 16), y = (22, 24, 26, 28, 36), c = 12, x = 8, e = 16, R = {8 14, 11 12 13, 11 13, 12 14, 12 16}.

**Partial argument for K = uw (not complete).**
- γ{cuw} is a triple with three different values, because ⟨cuw⟩ has three atoms below it.
- So β⟨uw⟩ is a distinct-entry pair v₁v₂.
- By ANS-342 Lemma 2 (doubled pair; not re-refereed by me), v₁v₂ is a class of R′.
- If K′ = v₁v₂, then two members of γf would have the sum C + X, against Theorem A.
- If K′ ⊋ v₁v₂, then EK′ contains a group E v₁ v₂ z, whose principal ideal has at least 11 elements. In ↓R, the corresponding upper cover of {cuw} would be {cuw, p}, with at most 10 elements.

This last step needs cuw to be the only class of R that contains c, u, w. I have not removed that assumption. So the equal case is open even for pairs.
