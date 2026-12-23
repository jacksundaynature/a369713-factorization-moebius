Date: 2026-12-23 13:12 JST.

# Referee report on ANS-347 (frozen copy `frozen347/ANS-347-codex-central-coatom.md`)

Referee: Claude (DIAGTHEORY agent). Not checked by a human. My own attempt at (K) (`condK.md`) was written down before I read ANS-347 (`notes.md`, 13:06 JST).

**Verdict: CORRECT.** Every step checked is correct relative to the cited results. I found no gap and no counterexample. Four places should be written out more fully in a paper version (E1–E4 below); none of them changes a statement or needs a new idea.

The conclusion, Conjecture 9.39 in every rank, rests on these earlier results, and inherits their computer-assisted parts:
- Theorems 9.49, 9.51 and Proposition 9.60;
- branch lifting (Theorem 9.63, finite base table) and coordinates (9.64);
- Theorem 9.68 of version 24 (outer pairs beside t, via L1; reviewed in `review_L1.md`);
- the classification of lower intervals in [P5] (Theorem 1.2, Proposition 3.7, Theorem 5.2, Lemma 5.3, Proposition 5.5; hand + finite computation, partly in Lean).

## 1. Sections 2–3 (requested item 1, 2)

| Step | Verdict | Check |
|---|---|---|
| Lemma 2.1 | CORRECT | As in ANS-345 (`review344_345.md`). |
| Lemma 2.2 | CORRECT | As in ANS-345 Lemma 4.1. |
| Lemma 2.3 | CORRECT | As in ANS-345 Theorem 4.3. Normalization cannot remove ccc, since a moved foreign core with centre c contradicts Lemma 2.2. |
| Lemma 3.1 (no residual CU) | CORRECT | E′(0̂, ⟨CU⟩) and E′(⟨CU⟩, 0̂) are both W′ with C and U merged, so they are equal. Equivariance for β⁻¹ maps them to E(0̂, z) = E(m, 0̂). So the residual atom z is represented by xe, against (U3). This is shorter than my case G = CX in `condK.md` (Lemma A1), which used the copies lemma and a lift. |
| Lemma 3.2 (no residual output C + U) | CORRECT | Exchanging the subgroup CU of CUV with L (both of sum C + U) gives a realization T with the class CU. |
| — T is beside t′ | CORRECT | A′ would need a class CCC: residual groups contain no CCC (Lemma 2.1 for t′, which is unprotected because its mark is moved by β⁻¹), and VL ≠ CCC. B′ would need a class CUV: VL = CUV forces L = CU (Lemma 3.1), and a residual CUV contains the residual pair UV of sum 2C, against (U3) and Lemma 2.1 in P′. The literal-member property is used for the unprotected t′ in P′, as it should be. |
| — direction of 9.68(b) | CORRECT | β⁻¹ moves the mark of t′ = βt, and b(β⁻¹) = (β⁻¹)⁻¹(m(t)) = β(m) = ⟨CU⟩. 9.68(b) for β⁻¹ forbids the pair CU in a realization beside t′. |
| Corollary 3.3 | CORRECT | S(f′) = {2C, C + U} ⊎ y₀′ and C + U ∉ y₀′, with U ≠ C. A completion has the content difference {V}, so it attaches V to one member M. The sums force s(M) = C + U. So there is exactly one such member and at most one completion. |

This is the same as my Theorem A in `condK.md`, found independently.

## 2. Theorem 5.1, Case 1 (item 3): CORRECT

- **The setting.** The normalization keeps cK, since cK is neither a pure cube nor a pair. J ≠ xe by 9.68(a). J ≠ cc: the transfer gives a realization with the class ccc and no xe (H has no xe; K ≠ xe, since otherwise cK = cxe), which is beside t, against Lemma 2.3. (5.1) holds by sum-freeness.
- **f is admissible**, because f ⪯ R_K and packing is transitive.
- **R_J is beside t.** A_t would need a class xe, and xe does not pack into f or into cJ. B_t would need the classes cc and cxe. cJ ≠ cxe because J ≠ xe, so both would be classes of R_K, which is beside t.
- **R_J is admissible.** The groups of a moved A_s are literal members, cJ is neither a pure cube nor a pair, and f is admissible.
- **The lifts.** Principal lifts agree on common families, so γ_{R_J}(f) = γ_{R_K}(f). The images are different realizations by uniqueness of the inverse lifts. This contradicts Corollary 3.3.

This is the same as my Corollary B in `condK.md`.

## 3. Case 2 and Lemma 4.1 (item 4): CORRECT, with E1 and E2

I checked Lemma 4.1 against Definition 1.0′, Theorem 1.2, Proposition 3.7, Theorem 5.2 (with Lemma 5.1) and Lemma 5.3 of [P5].

**(i) The designated members are not normalized in R.**
- R1 needs a member u^k v^ε (k ∈ {3, 4}) such that every other member has u-degree ≤ 1. For u ≠ c, J and cJ have the same u-degree, so either of them blocks R1 on the other.
- cJ = c·u^k is blocked by J; J = u^k, u^k v is blocked by cJ. cJ is never a power of c, since c ∉ J.
- R2 (isolated u²v) does not apply, because J and cJ are adjacent. cJ = u²c would need J = u², which is excluded.

CORRECT.

**(ii) (4.2): E1.** The statement should be about the canonical isomorphism ν_R: ↓R → ↓N(R) applied to f. It is not about N(f), which can differ: a member of H that is adjacent to cJ only through c may be isolated in f. With this reading it is correct.
- An R1 step on a member T₀ of H acts by the formula of Lemma 5.1, Φ(z) = Φ₀(z^X) + z^R + m⟨s⟩. The part of f that divides only T₀ is ⟨T₀⟩ itself. J and cJ lie in the rest, because a common divisor of T₀ and J would have to be s, and then J = s ∈ z^R or among the copies of s.
- An isolated-u²v step is a product decomposition and acts on its own component only.
- Hence ν_R(f) = N(R) − cJ + J.

**(iii) The component is not exceptional.** The nine kinds have at most two members.
- For n = |J| ≥ 3, the sizes n and n + 1 occur in none of them.
- For n = 2, J = ab, and cJ = abc has three different letters. The candidates are ⟨u²v, uv⟩ (cJ = u²v would need c = u ∈ J), ⟨u³, u²⟩ and ⟨u²v, u²⟩ (J = u², excluded).

CORRECT.

**(iv) Theorem 1.2.** ν′γν⁻¹ = Ψ∘α. Outside the designated component, ν_R(f) agrees with N(R). So on every exceptional component its part is the top, which α fixes, and α is the identity on the designated component. So α fixes ν_R(f). Ψ acts member by member, so Ψ(ν_R f) = N(R′) − ψ(cJ) + ψ(J). CORRECT.

**(v) T = vQ.** Take a maximal block B ⊇ cJ. It has degree ≥ 3, and its shape is not (2, 1): degree 3 would mean B = cJ = cab, which has three different letters. By Proposition 3.7, ψ on V_B is induced by a colour bijection σ. So T = σ(c)σ(J) with σ(c) ∉ σ(J). For cJ of shape (3, 1) (J = u³), E₄ allows colour bijections only, so the conclusion still holds. CORRECT.

**(vi) Reverse normalization: E2.** R1 creates u² and u^{k−1}v^ε; R2 creates pairs.
- *n ≥ 3.* A created group of size ≥ 4 is u³v (from u⁴v), and then Q = T minus one letter contains u². If Q is an original member, it blocks the R1 step on T₀. If Q is created from another member T₁, it contains some w², so T ⊇ Q has w-degree ≥ 2, and so does T₀ ⊇ T, which blocks the step on T₁. The case "Q created, T original" is the same. The blocking condition is evaluated on the original family (Definition 1.0′ applies R1 simultaneously), so the order of steps does not matter.
- *n = 2.* A distinct-letter triple is never created. A distinct pair Q can only come from an isolated u²v, and that is blocked because u²v and T share uv.

Hence ν′⁻¹(N(R′) − T + Q) = R′ − T + Q, by the formulas used in (ii). CORRECT. E2: the report says this in one sentence. A paper version should spell out the three cases above.

**(vii) Case 2.** The content difference {V} (equivariance) gives v = V, and the sums give s(Q) = C + U. R′ contains Q as a member different from T, so γf contains Q twice, against Corollary 3.3. CORRECT.

**The pure-square exclusion is necessary.** My computation confirms the negative control (below).

## 4. Section 6 (item 5): CORRECT, with E3

**6.1, d = km.** The prescribed-representative property (Lemma 1.1) gives g ≻ f with q(g) = E(t, z). The content difference {c} and the sum change 2c → 3c give g = f − K + cK with s(K) = 2c. g has no xe, so in the presentation of u = E(t, z) it is a realization beside t.

**E3:** the report asserts without proof that t stays unprotected and that the restricted isomorphism moves the mark. Both are true:
- (U1)–(U3) pass to the reduced presentation of [0̂, u]. Its groups and its representatives of t are among those of P, and its residual pairs merged alongside t are among those of P. Proposition 9.60 is an equivalence, so t is unprotected there.
- β restricts to an isomorphism [0̂, u] → [0̂, βu]. The mark is the pair xe in both presentations, and β(m) is still ⟨CU⟩.
- Since Theorem 5.1 is proved for every presentation, (K) applies to [0̂, u].

**6.1, d = m.** E(km, z) covers E(m, z). A prescribed extension has the content difference {c, c} and one new sum 2c, so it adds a new member cc, which creates no packing of xe. This reduces the case to km. CORRECT.

**6.2.** As ANS-345 Theorem 5.2, now for both b and kb. The witness is normalized, lifted, and (6.1) is applied for β⁻¹. The atom UV pulls back to b, against 9.68(b). CORRECT.

**6.3.** As ANS-345 Lemma 3.1 and Theorem 3.2. CORRECT.

## 5. Section 7 (item 6): CORRECT, with E4

- **Well defined.** τ is well defined by (M): the same content and sum change on each of L_m, L_b, L_0 (Proposition 9.71(1) of version 24).
- **Order preservation.** For a cover u ≺ u′ with an active endpoint, the representatives f ⪯ g of one of the endpoints pack into a realization R that is not beside t, by (N). By (U1), (U2) and the literal-member property, R = A_t ⊎ R₀ or B_t ⊎ R₀ with a residual realization R₀. Composing the packings f → g → R splits f and g into core parts below the core representative and residual parts below R₀. This gives u = E(d, z) ≤ E(d′, z′) = u′ with d ≤ d′, z ≤ z′. Since τ is an involution, preserving covers makes it an automorphism. This is the argument of Proposition 9.71(2)–(3) of version 24.
- **E4:** say explicitly that the packing of f into R is chosen as the composite of f ⪯ g and g ⪯ R, so that the two splittings are compatible.
- **T′.** Same as Theorem 9.66 (reviewed in ANS-343):
  - A moved s = E(d, z) with d of rank 2 has six content entries instead of five.
  - With d an outer atom, z must be a residual triple. A triple d′d′u′ or d′u′v′ gives the wrong sums, so z is the cube d′³. Then s and τs would have outer pairs of t with the same sum 2d′, while the three outer-pair sums of t are different.
  - For atoms below a fixed s: τ fixes s and preserves the order, so a moved atom a ≤ s gives τa ≤ s. The two outer atoms below s force {c, x, e} to be the values of s, and the midpoint gives s = t.
- **Assembly.** It is that of Theorem 9.67: γ = βτ corrects the mark at t and changes no other mark, followed by Theorem 9.49.

## 6. Computation (`r5all/lem41.py`, `r5all/lem41b.py`)

**Section 9.2 example, reproduced from integer definitions.** 3 realizations, as listed: A_t ⊎ F₀, B_t ⊎ F₀, {J, cJ} ⊎ H. 1,950 families, 1,868 elements.

**Lemma 4.1 on formal down-sets.** The down-set, covers by [P5] Lemma 3.1, complete isomorphism search by refinement and backtracking.

| R = {J, cJ} ⊎ H | |↓R| | target R′ | isomorphisms | conclusion of Lemma 4.1 |
|---|---|---|---|---|
| Section 9.2, J = (31, 40, 49), c = 60 | 992 | R (automorphisms, first 50) | 50 | 50 |
| Section 9.2 | 992 | relabelled with the pairs as squares | 144 | 144 |
| the five rank-6 equal-case t of `condK.md` (J = uw) | 72 each | R | 12 each | 12 each |
| t of 195 elements | 72 | two other families | 12, 12 | 12, 12 |
| J = aab (5, 5, 7), c = 6 | – | relabelled | 2 | 2 |
| control: J = aa, c = b, R = {aa, aab} | 7 | {aaab} | 2 | **0** (image {aaa}) |

The control fails exactly as the report says. In the five rank-six intervals I could not settle in `condK.md`, Case 2 applies: J = uw has distinct letters, c ∉ J, and J is not a square.

## 7. Comparison with my attempt

- `condK.md` Theorem A and Corollary B are ANS-347 Lemma 3.2, Corollary 3.3 and Theorem 5.1 Case 1. They were found independently and in the same form.
- I did not find Case 2. My partial argument for J = uw needed an unproved assumption. Lemma 4.1, through the normal forms of [P5], is the missing step, and it is correct.

## 8. Points to write out (no change of statements)

- E1: (4.2) is about ν_R(f), not N(f).
- E2: the three cases of reverse normalization.
- E3: the restriction to [0̂, u] (unprotectedness by Proposition 9.60; the mark).
- E4: compatible packings in Section 7.
- In a paper version, list the computer-assisted dependencies of Conjecture 9.39 (Section 0 above) next to the statement.
