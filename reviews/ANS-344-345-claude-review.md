Date: 2026-12-23 12:52 JST.

# Referee report on ANS-344, Sections 4–5, and ANS-345 (all sections)

Referee: Claude (DIAGTHEORY agent). Not checked by a human. Used as established: Lemma 2.5, Lemma 1.1 of the paper ([z] ≤ y ⇔ z ∈ D, prescribed representatives), Proposition 9.60 (U1–U3), Theorems 9.63, 9.64 (branch lifting, coordinates), Theorem 9.68 of version 24 (outer pairs beside t; side-pair rigidity, reviewed in `review_L1.md`), ANS-341 Lemma 2.1 (replacing A_s by B_s keeps side status).

**Verdict: CORRECT, both reports.** I found no gap and no counterexample. Six points (P1–P6 below) should be written out in a paper version; none of them changes a statement. If these results are correct, (TW′) is equivalent to (K) (ANS-345, Section 7), and (K) is open.

## A. ANS-344, Sections 4–5

| Location | Verdict | Check |
|---|---|---|
| 4.1 construction | CORRECT | q(g) = E(v, z) and q(L) = E(t, z) by content and sums; c, c, c are unused in E(m, z). g, L ∈ D because their values lie in [W, y] (P1). f ≺ g ≺ L: attaching c, then adding the pair cc. |
| 4.1, J = cc | CORRECT | γ{ccc} = {CCC} (the only representative of E′(h′, 0̂) = βE(h, 0̂)). It packs into g′ but not into f′, and attaching E ≠ C does not create a C. |
| 4.1, J = ab, centre of s | CORRECT | q{cc, cab} is an element s of type Δ (a + b = 2c; sum-freeness excludes further coincidences in c³ab). Its cube coatom is h, so βs has cube coatom βh = ⟨CCC⟩ and centre C. Its triple coatom is intrinsic (three atoms below it), so γ{cab} = {CUV}. The triple is created by attaching E, so it is CXE. A Δ element is determined by its core, so βs = βt and J = xe. |
| 4.2 | CORRECT | 2c ∉ W (reduced), so 2c is a member sum of f. Admissibility of L: a moved A_s needs a literal cube member. The only possible cube is ccc when J = cc, and then no distinct-entry pair of sum 2c is a member. |
| 4.3 Boolean argument | CORRECT | ↓f is Boolean for distinct pairs. The principal ideal of a member is an interval of it, so it is Boolean. Ideal sizes: aaa: 3 (a chain), abc: 5, aabb: 9; groups of size ≥ 4 contain one of them. s(J′) = 2C follows from the sum multisets. In Case 1, the Δ representative {CC, CUV} pulls back to a Δ element with cube coatom h, hence a triple containing c; L has none. In Case 2, C ∉ J′ by sum-freeness, and the ideal of aabC has 11 elements: ∅, aa, ab, aC, bC, aab, aaC, abC, {aa, bC}, {ab, aC}, aabC. A rank-three family below L has at most 10 (P2). |
| 4.4 | CORRECT | The pair partitions of c²xe are {cc, xe} and {cx, ce}, and only the first has sums 2c, 2c. The km case uses all four non-c occurrences. Pair families are automatically admissible. |
| 5.1 | CORRECT | D_a ⊆ ccc for a ∈ {0, k, h}, so the class xe of A_t is untouched. The inserted xe gives a second packing of xe. A core realization admits one xe by (U3). (Superseded by ANS-345 Lemma 3.1.) |
| 5.2, 5.3 | CORRECT | 5.3: the right-hand representative is a pair family without xe, so 4.2 applies. |
| 5.4 | CORRECT as a list; settled by ANS-345 | |

## B. ANS-345

| Location | Verdict | Check |
|---|---|---|
| Lemma 2.1 (frozen subgroups) | CORRECT | The exchange gives classes cc ⊎ U, cxe (or cc, cxe ⊎ U), and (U2) forces U = ∅. A singleton J of sum 2c or 3c is impossible because 2c, 3c ∈ y and the presentation is reduced. The consequences (no residual group contains ccc or xe; a residual cc is a class) follow. This contains my Lemma A (`mfibres.md`, class J ⊎ c). |
| Lemma 3.1, a ≠ h | CORRECT | The inserted xe is matched to cc or to a residual group of sum 2c, which is a whole class (Lemma 2.1). So xe becomes a class. A class ccc of the result would have to be an inserted cc plus a leftover c. That is impossible in a residual class (Lemma 2.1), and the selected part of cxe leaves x, e or nothing; the unselected cc stays. No ccc means no A_t. A B_t realization would make the class xe residual, against (U3). |
| Lemma 3.1, a = h | CORRECT | The class xe of A_t is untouched. The inserted xe is a residual class of sum 2c. |
| Theorem 3.2 | CORRECT | The same as my Corollary 2 (`mfibres.md`). |
| Lemma 4.1 | CORRECT | E_t(m_t, 1̂) = E_s(m_s, 1̂) (content W − ccc, sums y − {3c}). The content of βu is intrinsic, and its deficit is C³ or C²η. Two moved marks with the same η and centre have the same core. |
| Lemma 4.2 | CORRECT | {ccc}^j has the single lower cover {ccc}^{j−1} ⊎ {cc} and the single atom ⟨cc⟩. Among families of powers of C, only CC^j and CCC^j have one lower cover. The image contains γ{ccc} = {CCC}. ν_c is preserved in both directions. |
| Theorem 4.3 | CORRECT | Exposure: a class xe beside the class ccc ⊎ U would violate (U2), so the original has none, and J ⊎ U has ≥ 3 entries. "A class ccc and no class xe ⇒ side" uses (U2) with xe ⊂ cxe. Elimination never removes ccc, by Lemma 4.1 (both t and s would be moved). The covers g ≺ a ≺ S add CC as a new pair, then attach V ≠ C. Neither changes ν_C, while ν_c(S) = ν_c(g) + 1. |
| Theorem 5.1 | CORRECT | The substitution keeps ccc. A class can become exactly xe only as an inserted member xe (inserted members have ≥ 2 entries), and f has none. This is the case "R* is a core realization" that I left open in `mfibres.md`, Section 4: substituting inside A_t ⊎ R₀ keeps the cube. |
| Witness normalization | CORRECT | The groups of a moved A_s that packs into f are members of f and classes of S (literal-member property for s). The replacement keeps f ⪯ S, the value of f, and the side status of S. |
| Theorem 5.2 | CORRECT | β⁻¹ moves the mark of βt. γ⁻¹{XE} is the pair of b. |
| 6.1 | CORRECT | |
| 6.2 duality | CORRECT | See P3. |
| 6.3 localization | CORRECT | E(t, z) covers E(km, z). A family R ≻ f with the content difference c attaches c to a member K with s(K) = 2c. R has no packing of xe, so neither A_t nor B_t packs into it. cK ≠ ccc because K ≠ cc (6.1). The member J and formula (1) follow by sum-freeness. See P4. |
| 6.4 | CORRECT | Content ≤ 2·rank. Equality forces J, K to be pairs and the rest of the content c, c, x, e to be split into two pairs. |
| 7: (K) ⇔ (TW′) | CORRECT | ⇒: a class cL of sum 3c beside t gives the witness f = R − cK + K of E(km, 1̂) (K is a group, since 2c ∉ W). ⇐: (M) by 3.2; m, b by 5.1, 5.2; km by 6.3 in [0̂, u]; kb by 6.2. See P5. |
| 8 (700 elements) | CORRECT (recomputed) | See C. |

## Points to write out (no change of statements)

- **P1** (ANS-344 4.1, "fit"): g, L ∈ D because [g] = E(v, z) and [L] = E(t, z) lie in [W, y]. Lemma 1.1: [z] ≤ y ⇔ z packs into a realization.
- **P2** (ANS-344 4.3): the bound |↓{G₁, G₂}| ≤ |↓G₁| · |↓G₂| holds because the union map from ↓G₁ × ↓G₂ onto ↓{G₁, G₂} is surjective. The ideal need not be a product (for example, {abc, ab} has 9 elements, not 10).
- **P3** (ANS-345 6.2): say that the core part a′ of the decomposition represents d′. By (M), d′ is an active label, and every representative of an active core state contains its pair (unique representatives {XE}, {CC, XE} and their analogues).
- **P4** (ANS-345 6.3): the restriction to [0̂, u] needs two facts. (i) t is unprotected in the reduced presentation of u: (U1)–(U3) pass to lower intervals, because the groups and representatives there are among those of P. (ii) β restricts to an isomorphism [0̂, u] → [0̂, βu] that still moves the mark of t.
- **P5** (Section 7): "(K) ⇒ (TW′)" uses (K) for the interval [0̂, u], not for P. So (K) must be read as a statement about all intervals, as the report says ("universal statement"). The kb case also needs the normalization of the lifted witness for β⁻¹ in the target; it works as in 5.2.
- **P6** (Lemma 3.1, a = h): the inserted xe is matched to a member of G, since ccc has the sum 3c.

## C. Computation (`r5all/chk345.py`, `r5all/ex700.py`; complete lists of ranks 5 and 6)

| | rank 5 | rank 6 |
|---|---|---|
| unprotected t / with a mark moved by an automorphism | 235 / 157 | 18,729 / 5,566 |
| moved t with another unprotected core of the same centre (Lemma 4.1) | 0 | 0 |
| moved t with ccc packing beside t (Theorem 4.3) | 0 | 0 |
| moved t with a class of sum 3c containing c beside t ((K)) | 0 | 0 |
| families over E(m, z) without a member xe, moved t (Theorem 5.1) | 0 of 624 | 0 of 47,767 |
| side intersections with the active coordinates, moved t ((N)) | 0 | 0 |

Unmoved t do have all three configurations: 22 / 4,024, 24 / 4,613 and 40 / 6,689. So the conditions are not empty.

700-element example: 4 realizations (2 side), 750 families, 700 elements, 352 coordinates with 352 values (E injective). The side intersection with im E is E(0̂, 0̂), E(0̂, rank 1), E(km, 1̂), E(t, 1̂), as stated. My own complete automorphism search gives a mark orbit of one point.

## D. Comparison with `mfibres.md`

- My Theorem 1 is ANS-345 Lemma 3.1. Both use the same substitution, found independently. ANS-345 is shorter: Lemma 2.1 makes the inserted xe a class at once, which replaces my seven-case analysis and Lemma B. My Lemma A is the case J ⊎ c of Lemma 2.1.
- My remaining case for (N) is closed by ANS-345 Theorem 5.1 for m and Theorem 5.2 for b: substitute inside A_t ⊎ R₀ and use cube rigidity. For km and kb it is reduced to (K).
- My constructed examples of types (m, k), (m, kn), (m, n), (km, kn), (km, v), (km, n), (km, h), in ranks 7–15, give additional numerical support for Lemma 3.1.
