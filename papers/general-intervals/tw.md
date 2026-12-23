# Appendix to Theorems 9.76–9.84: the repeated member, and what holds without (K)

2026-12-23. This file belongs to version 25 of [`paper.md`](paper.md) ([P6]). It contains the proof of Lemma 9.81 and the proofs for Proposition 9.86. Written by an AI system (Anthropic Claude) after reports of OpenAI Codex ([A19] = [`ANS-345`](../../reviews/ANS-345-codex-remaining-witnesses.md), [A20] = [`ANS-347`](../../reviews/ANS-347-codex-central-coatom.md)). The text was reviewed by Codex ([`ANS-348`](../../reviews/ANS-348-codex-confirm-v25.md): accepted with listed corrections, which are made here); Section 1 was also reviewed independently by a second Claude instance ([report](../../reviews/ANS-347-lemma41-claude-review.md): correct). Not in Lean; no human has checked it. [P5] is [`../intervals/paper.md`](../intervals/paper.md).

## 1. Proof of Lemma 9.81

**Setting.** We work with formal families: finite multisets of groups, where a group is a multiset of at least two values. In [P5] a group is a monomial of degree at least two, a value is a colour, and "J is contained in G" is "J divides G". ↓R is the set of families that pack into R. Two members are *adjacent* if they have a common part with at least two elements. *Components* are taken with respect to adjacency. The *u-degree* of a group is the multiplicity of u in it.

**Lemma 9.81.** Let R = {J, cJ} ⊎ H with c ∉ J, |J| ≥ 2 and J not a square aa. Put f = {J, J} ⊎ H. Let γ: ↓R → ↓R′ be an order isomorphism. Then there are a group Q and a value v ∉ Q such that Q and vQ are members of R′ and γf = R′ − {vQ} ⊎ {Q}. In particular Q occurs at least twice in γf.

### 1.1 The normal form

By [P5, Definition 1.0′], N(R) arises in two stages.

- Stage 1: every member T₀ = u^k v^ε (k ∈ {3, 4}, ε ∈ {0, 1}, v ≠ u) such that every other member has u-degree at most 1 is replaced by u² and u^{k−1}v^ε, all such members at the same time.
- Stage 2: every member u²v (v ≠ u) that is adjacent to no other member is replaced by u² and uv.

We call the members that are replaced *split* and the others *unsplit*. The new members are *created*. By [P5, Proposition 5.5] the splits can be done one after the other in any order within each stage. The condition for one member is not affected by the other splits.

Each split gives an order isomorphism. Let the family be {T₀} ⊎ G, and let {T₀} be replaced by Y.

- Stage 1. The only possible common part with at least two elements of T₀ and a member of G is s = uv ([P5, proof of Theorem 5.2]). By [P5, Lemma 5.1] the isomorphism is
  Φ(z) = Φ₀(z₁) + z₂ + n·{s}.
  Here z₁ consists of the members of z that are contained in T₀ and in no member of G, z₂ of those contained in a member of G and not in T₀, and n is the number of members s of z. (If there is no common part, then n = 0.) When the common atom s exists, choose Φ₀: ↓{T₀} → ↓Y to be s-equivariant in both directions, as in the proof of [P5, Theorem 5.2]; [P5, Lemma 5.1] then gives the displayed extension. When there is no common atom, use the product extension.
- Stage 2. {T₀} is a component, and Φ is the product of an isomorphism ↓{T₀} → ↓Y and the identity.

Let ν_R: ↓R → ↓N(R) be the composition of these isomorphisms.

### 1.2 Splits do not change J and cJ, and they respect the replacement of cJ by J

**(a) If J and cJ are members of a family, neither of them is split.**

*Stage 1.* If J = u^k v^ε with k ≥ 3, the member cJ has u-degree at least 2. If cJ = u^k v^ε with k ≥ 3, then u ≠ c, because c occurs only once in cJ. So J has u-degree at least 2. In both cases the other member prevents the split.
*Stage 2.* J and cJ are adjacent, since J is a common part.

**(b) ν_R(f) = N(R) − {cJ} ⊎ {J}.**

Consider one split of T₀ in a family {T₀} ⊎ G. By (a), J and cJ are members of G. Put f₁ = {T₀} ⊎ (G − {cJ} ⊎ {J}). In the formula of 1.1, z = f₁ has z₁ = {T₀}: in Stage 1, T₀ has u-degree at least three whereas every member of G has u-degree at most one; in Stage 2, T₀ is isolated. Thus T₀ is not contained in a member of G. Every other member of f₁ is contained in a member of G. So it belongs to z₂ or is a copy of s. In both cases it is not changed. Hence
Φ(f₁) = Φ₀({T₀}) + (G − {cJ} ⊎ {J}) = Y ⊎ G − {cJ} ⊎ {J}.
This includes the case J = s. In Stage 2 the same holds, because Φ is a product. The new family again has the members J and cJ, so induction over the splits gives (b).

*Remark.* (b) is a statement about the isomorphism ν_R. It is not a statement about N(f). The family N(f) can be different: a member of H that is adjacent to cJ through a pair containing c can be isolated in f.

### 1.3 The isomorphism between the normal forms

Φ = ν_{R′} γ ν_R^{−1} is an isomorphism ↓N(R) → ↓N(R′). By [P5, Theorem 1.2], Φ = Ψ∘α. Here Ψ is induced by a gluing ψ: Ψ applies ψ to each member, and ψ maps the multiset N(R) onto N(R′). α is a product of automorphisms of ↓K for components K of N(R) of nine kinds, and it is the identity on the other components. The nine kinds are

u⁵; {u³, u²}; {u³, u³}; {u⁴, u²}; {u²v, u²}; {u²v, uv}; {u²v, uv²}; {u²v, u²w}; {u²v, u²v}.

**(c) The component K₁ of N(R) that contains J and cJ is not of these kinds.** A component of one of the nine kinds has at most two members. So K₁ would be {J, cJ}, with members of n and n + 1 elements. This leaves n = 2 and three kinds.
- {u³, u²}: then cJ = u³ and J = u² contains c = u.
- {u²v, u²}: then J = u² is a square.
- {u²v, uv}: then J = uv and c = u ∈ J.

All three are excluded.

**(d) α fixes ν_R(f).** By (b), ν_R(f) and N(R) differ only in K₁, where α is the identity by (c). On every component of the nine kinds, ν_R(f) consists of the whole component. This is the greatest element of ↓K, and α fixes it.

Put T = ψ(cJ) and Q = ψ(J). By (b) and (d),

Φ(ν_R f) = N(R′) − {T} ⊎ {Q}. (1)

**(e) T = vQ with v ∉ Q, and Q is not a square.** Let B be a maximal member of N(R) that contains cJ. Then B has at least three elements. It is not of the form u²v: otherwise B = cJ, but if |J| = 2, then J = ab with a ≠ b and cJ has three different values. By [P5, Proposition 3.7], ψ is induced on the parts of B by a bijection λ of values. So Q = λ(J), T = λ(c)λ(J), and v = λ(c) ∉ λ(J). Q is a square only if J is one.

Both Q and T are members of N(R′).

### 1.4 Q and T are not created by the normalization of R′

**(f) Every occurrence of Q or T in N(R′) is an unsplit member of R′.**

*Case |J| ≥ 3.* Then |Q| ≥ 3 and |T| ≥ 4. Stage 2 creates only pairs.

Suppose that an occurrence of T is created. A created member with at least four elements is u³w, from T₀ = u⁴w. So T = u³w. The value v occurs once in T, so v = w and Q = u³. If the member Q is unsplit, it is another member of R′ with u-degree 3, and T₀ is not split. If Q = u³ is created, it comes from a member u⁴ of R′, which is different from T₀ = u⁴w and has u-degree 4. So again T₀ is not split. This is a contradiction, so T is unsplit.

Suppose that an occurrence of Q is created, from T₁ = u^k w^ε. Then Q = u^{k−1}w^ε has u-degree at least 2, because |Q| ≥ 3 and ε ≤ 1. So T, which contains Q, has u-degree at least 2. T is an unsplit member of R′, hence different from T₁, and prevents the split of T₁. This is a contradiction.

*Case |J| = 2.* Then Q = ab with a ≠ b, and T = abv has three different values. The created members with three elements are u³ and u²w. So T is unsplit. Stage 1 creates only pairs u². So a created Q comes from Stage 2, from an isolated member u²w with uw = Q. But T is a member of the family at that stage and contains uw, so u²w is adjacent to T. This is a contradiction.

**(g) End of the proof.** By (f), Q and T = vQ are members of R′ and are not split. Put f* = R′ − {T} ⊎ {Q}. The computation in 1.2 (b) used only that the two members are not split and that Q is contained in T. So ν_{R′}(f*) = N(R′) − {T} ⊎ {Q}. By (1) this is Φ(ν_R f) = ν_{R′}(γf). Hence γf = f*. Since Q is a member of R′ different from T, it occurs at least twice in f*. ∎

### 1.5 The excluded case

For J = aa and c = b, let R = {aa, aab} and R′ = {aaab}. Then R = N(R′), and the split of aaab is an isomorphism ↓R′ → ↓R. Its inverse maps f = {aa, aa} to {aaa}, which has one member. The proof fails in 1.3 (c): {u²v, u²} is one of the nine kinds. It also fails in 1.4: here T = aab is created from aaab.

## 2. Proofs for Proposition 9.86

The notation is that of the paper, Theorems 9.76–9.84: β moves the mark ⟨xe⟩ of t, β(m) = ⟨CX⟩, m′(βt) = ⟨XE⟩, b = β⁻¹(m′(βt)). (F1)–(F3) are the facts stated there. Only Lemma 9.76, Theorems 9.77 and 9.79 and the results up to 9.68 are used.

**(1) If q(f) = E(m, z), then xe is a member of f.** Let F₀ be a residual representative of z and F₀ ⪯ R₀ with a residual realization R₀. In A_t ⊎ R₀ replace {xe} ⊎ F₀ by f, where {xe} is the class xe of A_t. Both families have the same content and sums, so the result R* is a realization. The class ccc is not changed. Suppose that xe is a class of R*. It is not an unchanged class, because xe is not a residual group. A changed class contains a member of f. This has at least two elements, so it is xe itself, and xe is a member of f. If xe is not a class of R*, then R* is beside t by (F3), and it has the class ccc. This contradicts Theorem 9.79. ∎

**(2) No representative of E(m, z) or E(b, z) packs into a realization beside t.** For m this follows from (1) and Theorem 9.68 (a). For b, let f ⪯ S with S beside t and q(f) = E(b, z). As in the proof of Theorem 9.83 (2), we may assume that f is β-admissible. Its lift represents E′(⟨XE⟩, β₀z). By (1) for β⁻¹, XE is a member of the lift. So the pair of b packs into f and into S, against Theorem 9.68 (b). ∎

**(3) Witnesses on the two sides.** Let f be β-admissible with the lift γ, q(f) = E(d, z) with d ∈ L_m ∪ L_b, and f ⪯ S with S beside t. Let p be the pair xe if d ∈ L_m, and the pair of b if d ∈ L_b. By Theorem 9.68, p does not pack into S. So it does not pack into f.

Suppose that γf packs into a realization that is not beside βt. By (F1) this realization is A_{βt} ⊎ R₀′ or B_{βt} ⊎ R₀′. So γf = a′ ⊎ f₀′ with a core part a′, which represents some d₁ ≤ βt, and a residual part f₀′. Hence q′(γf) = E′(d₁, z₁) for some z₁. By Theorem 9.64 it is also E′(βd, β₀z). Theorem 9.77 for β⁻¹ and βt says that d₁ and βd lie in the same of the three sets for βt. Let p′ be the pair of the atom β⟨p⟩. Then d₁ is ⟨p′⟩ or k′ ∨ ⟨p′⟩. The only representatives of these elements are {p′} and {CC, p′}. So p′ packs into a′ and into γf. Applying γ⁻¹, we see that p packs into f, a contradiction. ∎

**(4) Localization.** Let q(f) = E(k ∨ m, z) and f ⪯ S with S beside t. As in the proof of Theorem 9.83 (2), replace f and S by f̂ ⪯ Ŝ with f̂ β-admissible, Ŝ beside t and q(f̂) = q(f). By Theorem 9.68 (a), xe does not pack into f̂. As in the proof of Theorem 9.83 (1), there is a representative g of u = E(t, z) that arises from f̂ by attaching c to a member K with σ(K) = 2c. The pair xe does not pack into g. So g is a realization of the presentation of [0̂, u] beside t.

g is β-admissible. Suppose that A_s with s moved packs into g. By (F1) its groups are members of g, a cube and a pair. Not both are members of f̂, so one of them is cK. It has at least three elements, so cK = ccc and K = cc. Then f̂ − {cc} represents E(m, z) and packs into Ŝ, against (2). ∎

**The equivalence of (K) and (TW′).** Read both as statements about all reduced sum-free intervals.

*(K) implies (TW′).* This is the proof of Theorem 9.83.

*(TW′) implies (K).* Suppose that β moves the mark of t and that a realization R beside t has a class cK with σ(K) = 2c. K has at least two elements, because 2c ∉ W. Then R − {cK} ⊎ {K} has the content W − c and the sums {2c, 2c} ⊎ y₀. So it represents E(k ∨ m, 1̂), and it packs into R. This contradicts (N). ∎

## 3. Computations

These are checks and are not used in the proofs.

| R = {J, cJ} ⊎ H | families below R | target | isomorphisms | with the conclusion of Lemma 9.81 |
|---|---|---|---|---|
| Example 9.87 (b), J = {31, 40, 49}, c = 60 | 992 | R itself (the first 50 found) | 50 | 50 |
| the same | 992 | a relabelled family | 144 | 144 |
| five realizations of rank six with J a pair of two values | 72 each | R itself | 12 each | 12 each |
| one of these | 72 | two other families | 12, 12 | 12, 12 |
| J = aab | – | a relabelled family | 2 | 2 |
| control: J = aa, R = {aa, aab} | 7 | {aaab} | 2 | 0 |

Programs: `lem41.py`, `lem41b.py` (Claude), in [`../../scripts/general-intervals/v25/`](../../scripts/general-intervals/v25/README.md). An independent program of Codex treated 39 families ([A20, 9.3]).
