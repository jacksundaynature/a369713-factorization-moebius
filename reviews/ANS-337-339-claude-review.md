Date: 2026-12-23 11:38 JST.

# Short referee report: ANS-337 (Sections 3, 7), ANS-338 (Section 3), ANS-339 (Sections 3.1–3.3, 4), ANS-340 (Section 2.1)

Referee: Claude (DIAGTHEORY agent). Sources: `reviews/ANS-337-codex-twist.md`, `ANS-338-codex-twist-letters.md`, `ANS-339-codex-tw-attack.md`; [P5] = `papers/intervals/paper.md` (Definitions 1.0, 1.0′, Theorem 1.2, Proposition 3.7, Lemmas 5.3, 6.11), [P6] = `papers/general-intervals/paper.md`. BL and the coordinate identity are used as reviewed in `review335.md`. Only the sections named in the title were refereed. Not checked by a human.

**Result.** Every refereed step is CORRECT. There is no GAP and nothing is WRONG. Three dependencies should be named, and the proof of ANS-339, Section 4 can be shortened (Section 5 below). (TW) itself is not proved in these reports, and they say so.

## 1. ANS-337, Section 3 (T′): CORRECT

Statement: if τ_σ is well defined and an automorphism, and σ(m) ≠ m, then τ_σ is the identity on [0̂, s] for every Δ element s ≠ t.

| Step | Verdict | Reason checked |
|---|---|---|
| s ∉ im E, or s = E(d, z) with σd = d | CORRECT | One coordinate with σd = d is enough, because τ_σ is assumed well defined. |
| d a moved coatom | CORRECT | Content 4 + 2 = 6, but a Δ element has content of size 5. Ranks add under E, so z has rank 1. |
| d an outer atom p, z of rank 2 | CORRECT | z is one triple G (content 3) or two pairs (content 4). Content 5 forces G. |
| {p, G} represents a Δ element ⇒ G = u³ and σ(p) = 2u | CORRECT | The representatives are {u³, vw} and {u², uvw}, and p has two different values. |
| Same for the image {p′, G}, p′ ≠ p | CORRECT | The image of s has a lower interval of type Δ, since τ_σ is an automorphism. The three outer sums 2c, c+x, c+e are different, so σ(p) = σ(p′) = 2u is impossible. |
| No atom below s moves | CORRECT | A moved atom r ≤ s and its image are two different outer atoms below s, so c, x, e all occur in the content of s. That content has exactly three different values. If x were the centre, 2x = c+e and 2c = x+e would give x = c. So the content is c³xe and s = t. |
| Rank two | CORRECT | The five coatoms of Δ lie above the atom sets {k}, {m,a,b}, {k,m}, {k,a}, {k,b}, all different. |

*Dependency to name.* The passage "lower interval of type Δ ⇒ core u³vw with v+w = 2u" is the classification in rank three (Theorem 9.27 with Proposition 9.40 of [P6]). BL is not used.

An atom r can have several coordinates, for example ⟨cx⟩ = E(cx, 0) = E(0, cx) when cx is a residual group. Then well-definedness forces σ to fix it, which is consistent with the argument.

## 2. ANS-337, Section 7 ((TW) ⇒ (A)): CORRECT

With b = β⁻¹(m′(βt)) and γ = βτ_σ:
- τ_σ(t) = t, since t = E(1̂, 0) and σ fixes the top of Δ. So γ(m(t)) = β(b) = m′(βt) = m′(γt).
- For s ≠ t, T′ gives γ(s) = β(s) and γ(m(s)) = β(m(s)), so the mark equation at s is unchanged, whether it holds or not.
- The number of failing equations drops by exactly one. γ is again an isomorphism P → P′, so (TW) applies to it. The process ends.
- b is an outer atom of t: β respects the unique coatom of [0̂, t] with one atom below it, hence the atom k = ⟨cc⟩.
- Protected elements never need a correction (Theorem 9.51), and T′ covers them.

(TW) must be assumed for every isomorphism between the two presentations, not only for one. The text does assume this. The converse "(A) ⇒ (TW)" is not claimed and I did not examine it.

## 3. ANS-338, Section 3: CORRECT

𝒳 = {(2,1), (3), (4), (3,1), (4,1), (5)}.

**Lemma 3.1.**
- *R is normal and has none of the nine components.* Rule (1) of the normal form acts on shapes (3), (4), (3,1), (4,1), and rule (2) on shape (2,1). Each of the nine components has a member of shape (2,1), (3), (4) or (5). All of these lie in 𝒳.
- *Theorem 1.2 of [P5] applied to ↓R ≅ ↓R′ ≅ ↓N(R′).* Both ends are normal, and the automorphism factor is the identity. So the composite is a gluing. Gluings preserve degrees, and shapes in degree ≥ 3. A pair can go to a pair of the other kind (u² ↔ vw), and this is allowed.
- *What a non-trivial normalization leaves behind.* u³ gives u², u². u³v gives u², u²v, and this u²v stays because it is adjacent to u². u⁴ gives u², u³. u⁴v gives u², u³v. An isolated u²v gives u², uv. In every case there is a member of shape in 𝒳 or there are two pairs. So R′ = N(R′).
- The last sentence is right: the source has no block of shape (2,1), so all local maps in degree ≥ 3 come from colour bijections (Proposition 3.7).

**Lemma 3.2.** The gluing R → N(R′) is a bijection of groups, so g ≠ h excludes the splitting u³ → u², u². Only one splitting u²v → u², uv remains, and it uses both pairs. The normalization isomorphism sends ⟨u²v⟩ to {u², uv}, so γ({g, h}) = ⟨u²v⟩ is simple, against (4). CORRECT.

*Remark.* The hypothesis "R is a realization" is not needed. Both lemmas are statements about the packing poset U.

## 4. ANS-339

**3.1 (output exchange): CORRECT.** Content is preserved, and E + C + X = 3C. A literal member CX gives C+X ∈ y′. It is not 2C, since X ≠ C. It is not 3C, since X = 2C would make the value X the sum of the group CC, against sum-freeness. So it is the sum of a class J of R₀′.

**3.2 (equal-cardinality lemma): CORRECT.** Different pair members exclude u³ → u², u², and shapes outside 𝒳 exclude the other splittings of rule (1). Each splitting of an isolated u²v raises the size of the content by one. Gluings preserve that size. So |C(F)| = |C(G)| forces G = N(G), and Theorem 1.2 of [P5] applies to γ itself.

**3.3 (criterion): CORRECT.** H′ is safe, so it is β⁻¹-admissible and BL applies. |C(H)| = |W| = |W′| = |C(H′)|. The inverse lift sends CC to cc (the atom k is intrinsic) and CX to xe (since β(m) = ⟨CX⟩). A gluing sends members to members, so cc and xe are two members of H, and 2c occurs twice in y.

**4.1–4.2 (two long arms): CORRECT.** 2c occurs once in y. All arms have size ≥ 2 and R_B has the single pair cc, S the single pair xe, so Lemma 3.1 applies to both. EJ has degree ≥ 4 and at most one doubled value, so its shape is not in 𝒳.

**4.3 (one short arm): CORRECT.** The point to check is that cc and xu cannot be merged by the lift. The text uses additivity on the large branch (ANS-335, 3.5). A direct reason is given in Section 5, step 2. PQ and RS are not core pairs, since xu and cu are not below t. V′ is the same in (7) and (8) by uniqueness of lifts, and V′ is a non-unit group because |V| ≥ 2.

**4.4 (four matchings): CORRECT.** I redid the case analysis by hand and by a separate symbolic program (`r5all/ex339.py`). It ran through all choices of the position of X, of D and of the matching of sums. After removing C = X, v ∈ {C, X, E}, and PQ or RS a core pair, exactly the cases A, B, C, D remain (A and B appear twice, once for each choice of the endpoint equal to X).

**4.5 (cases A, B): CORRECT.** T ∉ V′, so ETV′ has degree ≥ 4 and at most one doubled value. The pairs CC, CX, PQ are different.

**4.6 (cases C, D, generic): CORRECT.** In case C, p = E gives v = X, and q = E gives RS = CE. In case D the roles of p and q are exchanged. XV′ has different values because T = X ∉ V′.

**4.7 (isolated aab): CORRECT.** Checked in detail:
- A ∉ {C, X, E}: 2A = C+X excludes C and X; A = E is excluded in 4.6. A ∉ V′ because the class DV′ = AV′ of S′ has different values. So no other member of H′ contains AA or EA, and EAA is isolated.
- N(H′) = {CC, CX, AA, EA, XV′} has four different pairs, one larger member with different values, and |W| + 1 entries.
- The composite ↓N(H′) → ↓H′ → ↓H → ↓N(H) is a gluing. The normalization isomorphisms used here fix atoms. So the known atoms are carried as in (14), with AA ↦ xu because AA = PQ represents β⟨xu⟩.
- |C(N(H))| = |W| + 1 = |C(H)| + 1, and only splittings of isolated aab are possible. So exactly one occurs.
- The two pairs aa, ab of a splitting contain an equal-entry pair and share a value. No two of cc, xe, xu do. So the splitting uses the fourth pair and exactly one of these three.
- The values in (15): σ(V) = 2c is excluded by (U2), since {V, cxe, xu, ecc} would be a realization in which e is attached to the class cc of a representative of t. The other exclusions use sum-freeness and disjointness as stated.
- *aab uses cc:* z ∈ {e} ∪ V, and 2c + z = e + σ(V). z = e gives σ(V) = 2c. z ∈ V gives σ(V − z) = x. Both are excluded.
- *aab uses xe:* xxe and xu need three copies of x. For xee the remaining class is cV, with sum α = σ(xu), and α occurs once in y.

**4.8: CORRECT** as an application. I recomputed the realizations: three for the 1,999-element source, five for the target with 2·95 = 100 + 90, among them {100·100, 90·100, 110·95·95, 90·17·23·29·36}. Both pairs are sum-free. I did not recompute the interval sizes, and I did not repeat the searches of Section 2 of ANS-339.

*Dependencies to name for the theorem.* BL in both directions, so everything on which BL depends (`review335.md`, Section 6), and Theorem 1.2 of [P5] (hand proof with a finite computation, also in Lean).

## 4a. ANS-340, Section 2.1 (admissibility under the output transfer): CORRECT

F = H ⊎ {cxe, J} with σ(J) = c + x, and F̃ = H ⊎ {cx, eJ}.
- *F̃ ∈ D and q(F̃) = q(F).* Content is unchanged and {3c, c+x} = {σ(cx), σ(eJ)}. A family with a value in P packs into a realization.
- *A_s ⪯ F ⇒ A_s ⪯ F̃* (s unprotected). The groups ddd and uv of A_s are two members of F (literal-member property). Neither is cxe, which has three different values. If one of them is the selected J, it is contained in eJ. The other is unchanged, so the two groups go to different members of F̃.
- *A_s ⪯ F̃ ⇒ A_s ⪯ F.* The groups are two members of F̃. eJ = ddd would need J = ee, so 2e = c + x, and with x + e = 2c this gives e = c. cx is not a cube. So ddd lies in H. The pair uv is not eJ, which has at least three entries. It lies in H or is the new member cx, which is contained in the member cxe of F.
- *Remark.* In the last case A_s would pack into F without being literal, against the literal-member property. So this case does not occur, and A_s has its two members in H in F̃. The proof is correct as it stands.
- *(3).* Moved marks belong to unprotected elements (Theorem 9.51), so F is β-admissible if and only if F̃ is.

The lemma needs x + e = 2c and x ≠ e, but not that the element with core c³xe is unprotected. The orientation with x and e exchanged is the same.

What it does not give, as ANS-340 and ANS-341 say: that a member J with sum c + x exists. In the proof of Theorem 9.69 of `v24.md` this comes from the literal member CX of the lifted S′, and the families there are safe, so the lemma is not needed for it.

**Correction to `TWIST.md`.** Its line "Hence (TW) ⇔ (M) and (9) for every β" is proved in one direction only: (M) and (9) for (m b) imply that the exchange twist is an automorphism. I agree with ANS-341, Section 1.3, on this and on the transport of (9): BL transports admissible branches only. In `v24.md`, (TW′) is stated as sufficient.

## 5. A shorter proof of ANS-339, Theorem 4.1

The table of matchings is not needed, and the two cases of arm lengths can be treated together. I propose this form for paper 6. It is written out in `v24.md`, Theorem 9.69.

1. *One lemma instead of three.* Let F have different pair members and no member of shape in 𝒳, and let γ: ↓F → ↓G be an isomorphism. Then there is a gluing ψ of F such that G arises from ψ(F) by merging j couples of pairs {u², uv} into u²v. ⟨ψ(g)⟩ = γ⟨g⟩ for atoms g, and |C(G)| = |C(F)| − j. If j = 0, then γ is induced by ψ. This contains Lemmas 3.1 and 3.2 of ANS-339 as well as the count in 4.7.
2. For R_B, j = 1 could only merge CC with ψ(xu), giving the class CCw next to the class CXE. This attaches w to a class of a representative of βt, against (U2) for βt. So j = 0 and |W′| = |W|, which gives j = 0 for S.
3. S′ has the class CX, so some class J of R_B′ has sum C+X and the exchange is available at once. If EJ has size ≥ 4 or three different values, the criterion 3.3 finishes the proof.
4. Only J = ψ(xu) = PQ with P = Q or E ∈ {P, Q} remains. Since P+Q = C+X cancels, the comparison of contents and sums is a few lines and leaves P = Q = A, which is 4.7.

## 6. Independent computations

- `r5all/twist_chk.py`, written from the definition of the interval (multisets and merges), with the orbit of the mark found by a complete search for automorphisms. No family theory and no catalogue orbit is used; the list of the 235 triples (W, y, t) comes from the catalogue. Rank five, all 235 unprotected t: the twist targets equal the orbit in every case (437 yes, 268 no), as in ANS-337. The strong form of T′ holds at the single pair (mark-moving twist, other Δ element) that occurs.
- The same program on the named examples: 77 elements (both cores), 69 elements: only the identity target. 39 elements: {⟨xe⟩, ⟨cx⟩}. 42 elements: {⟨xe⟩, ⟨ce⟩}. The 58-element example of ANS-337, 4.5: {⟨xe⟩, ⟨ce⟩}. The sizes of im E agree with ANS-337.
- `r5all/ex339.py`: see 4.4 and 4.8 above.
- `r5all/obsS.py`, by the same method, orbits computed by the program: all 18,729 unprotected t of rank six. T: 25,004 yes, 31,183 no, no exception. T′ in the strong form: 93 cases, no exception. Observation S: ranks five and six, 470 and 37,458 pairs, no exception (both conditions hold in 202 and 6,275 pairs).
- Not recomputed: the letter-lemma samples of ANS-338 and ANS-339, and the searches of ANS-339, Section 2.
- `r5all/sqfree_ex.py`: 16 random members of the family of ANS-339, Theorem 4.1 in ranks six and seven (two of them with further realizations): the orbit of the mark is {⟨xe⟩} in every case, as the theorem requires. One member each was also constructed for five choices of (|U|, |V|) in ranks eight to eleven (conditions checked only).
- ANS-341 (not refereed here) corrects the number of unprotected points in the collection of ANS-339, Section 2.4 from 421 to 413. This does not affect the sections refereed above.
