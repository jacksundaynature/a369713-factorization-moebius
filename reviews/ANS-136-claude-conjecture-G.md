# ANS-136 (Claude): review of ANS-133 / ANS-127 addendum, and Conjecture G

Started 2026-12-11 21:07 JST, written 21:44 JST (both read from `date`). Files: working folder, not published
(sposet.py, top2.cpp, wposet.py copy, top75.txt). No Lean, git or public repository touched.

## A1. Review of ANS-133

### §A: S_bar ≃ V_bar (Quillen fibre lemma). Verdict: ACCEPT (minor write-up gaps only)

- **Direction of the lemma.** Wachs Thm 5.2.1 needs f^{-1}(Q_{≤y}) contractible for every y. For the inclusion
  S_bar → V_bar this fibre is F_y = {s ∈ S_bar : s ≤ y}.
  - If y ∈ S_bar, then y is the maximum of F_y, so F_y is a cone.
  - If y ∉ S, the conical contraction below is used.
  - So the direction matches.
- **Meaning of Q+z.** I read Q+z as: merge two singletons of the types making up z into one block z. As a multiset this is unique, so the
  definition does not depend on which pair is merged. ANS-133 should say this explicitly; this is the only write-up gap.
- **Q+z exists and stays in the fibre (case i: x has two blocks equal to z, with |z| = 2).**
  - Suppose z ∉ Q and Q ≤ x. Then both z-blocks of x are refined in Q into singletons, so the merge is possible inside one of those blocks.
  - Hence Q+z ≤ x.
  - Q+z contains z exactly once and creates no pure block of size ≥ 3, so Q+z ∈ S. Since x ∉ S, Q+z ≠ x.
  - Q+z ≤ x < 1̂ and Q+z ≠ 0̂, so Q+z lies in S_bar.
- **Q+z exists and stays in the fibre (case ii: x has a pure block (s,0) with s ≥ 3, and z = (2,0)).**
  - If z ∉ Q, then Q ∈ S forces the (s,0)-block of x to be refined into singletons. Since s ≥ 3, two of them can be merged.
  - The rest of the argument is the same as in case i.
  - The case (0,s) is symmetric, with z = (0,2).
- **φ preserves order.** Let Q ≤ Q'.
  - Both contain z: φ is the identity on both, nothing to check.
  - z ∈ Q, z ∉ Q': φ(Q) = Q ≤ Q' ≤ Q'+z.
  - z ∉ Q, z ∈ Q': the z-block of Q' is refined in Q into two singletons. Merging them gives Q+z ≤ Q'.
  - Neither contains z: the singletons of Q' merged in Q'+z are also singletons of Q, so Q+z ≤ Q'+z.
- **Contraction.** Q ≤ φ(Q) ≥ e_z, where e_z is the atom {z} plus singletons. e_z lies in S_bar and e_z ≤ x. This is the standard conical
  contraction (Quillen's homotopy property), so F_x is contractible.
- **Well-definedness of the choice of z.** The fibre lemma treats each fibre separately, so it is enough to fix one z for each x. No
  compatibility between different x is needed. When x falls under both cases, or has several repeated atoms, any choice works. The hypothesis
  "no repeated atom" in case ii is not needed.
- **Numerical cross-check (independent code: sposet.py builds the S core, top2.cpp computes the top two Betti numbers).** The values agree
  with the hm values for V_bar in beta_table.csv, including the mod-2 difference (2-torsion) at (4,4).

  | (a,b) | S_bar (mod 1000003) | S_bar (mod 2) | V_bar (hm) |
  |---|---|---|---|
  | (4,4) | H5 = 8, H4 = 0 | H5 = 9, H4 = 1 | same |
  | (5,4) | H6 = 14, H5 = 1 | same | same |
  | (6,5) | H8 = 42 | — | same |

### §B: b = 1. Verdict: ACCEPT

- **Elements of S_bar_{a,1}.**
  - C_i = {(i,1)} plus singletons, for 1 ≤ i ≤ a−1.
  - D_i = {(i,1),(2,0)} plus singletons, for 0 ≤ i ≤ a−2.
  - No other elements: there is at most one (2,0), there is no pure block of size ≥ 3, and only one block contains the 2.
- **Ranks.** rk C_i = i and rk D_i = i+1.
- **Relations.** C_i < C_j iff i < j; D_i < D_j iff i < j; C_i < D_j iff i ≤ j; D_i < C_j iff i+2 ≤ j. All of these were checked directly.
- **Ordinal sum.** Every element of level k = {C_k, D_{k−1}} lies below every element of level k+1: C_k < D_k and D_{k−1} < C_{k+1}.
  Within a level the two elements are incomparable.
- **Conclusion.** Δ is the join of a−1 copies of S^0, which is the boundary of a cross-polytope, ≅ S^{a−2}.
  - This gives μ = (−1)^a, consistent with ν(2,1) = 1, ν(3,1) = −1, ν(4,1) = 1.
  - With §A: V_bar_{a,1} ≃ S^{a−2} for a ≥ 2. PROVED (paper proof, single reading).

## A2. ANS-127 addendum, recomputed independently

- **Method.** top2.cpp (new for this request):
  - builds the S core (S_bar ≃ V_bar by §A; it is smaller than V_bar);
  - collapses free top faces, then collapses codim-1/codim-2 pairs;
  - finishes with exact sparse elimination mod p.
  - It does not reuse topk or top1.
- **(7,5): not finished.** The top-dimension rank alone hit the 20-minute time limit and was stopped.
  - Size: 7,439,540 top chains; after collapses, 7,393,836 remain.
  - So β_9 = 71 and β_8 = 40 for (7,5) are **not** confirmed.
  - (6,6) is larger and was not attempted.
- **What was confirmed.** Only the smaller entries listed in the §A table. They agree with beta_table.csv.
- **Weaknesses of the addendum.**
  1. top1 rank is probabilistic: a random integer projection with K = cols+40. A deficient projection can only make the rank too small,
     which makes β_d too large. No certificate is kept.
  2. The β_{d−1} values for (8,5), (7,6) and (10,4) come from χ. They assume all lower homology vanishes, which is exactly the open
     Conjecture G, so they are not independent evidence.
  3. For (6,6), the claim that degrees below 7 vanish rests only on a single run (one that needed large memory).
  4. Mod 2 and rational values differ for (6,6) (74/78 against 71/75) and for (8,4). This points to 2-torsion; there is no integral
     computation.

## B. Conjecture G

- **Literature (primary source read: Babson–Hersh, arXiv:math/0311265).**
  - Theorem 5.1: for hook-shaped λ, the poset Π_n/S_λ is collapsible or a wedge of spheres in the top dimension. This covers
    b = 1 (consistent with §B) and the whole one-colour poset P_n, i.e. λ = (n).
  - Their Question 1.1 asks whether this holds for every λ.
  - The project's (4,4) (2-torsion) and (5,4) (rational H5 = 1) values, already in ANS-110 and now independently confirmed, answer
    Question 1.1 negatively for λ = (4,4) and (5,4).
  - Example 5.1 (Ziegler): a disconnected rank-3 interval of P_19, so P_19 is not Cohen–Macaulay.
  - A quick search found no published negative answer for multiset posets. Donau, arXiv:1202.4368, treats Δ(Π̄_p)/C_p, which is a
    different object. I make no priority claim.
- **One-colour case.** W(λ) = [λ,(n)] is an upper interval of P_n. Babson–Hersh treat only the full interval [1^n,(n)], so they do not
  cover it.
  - Independent recheck (top2): W(3,3,2,2,2,1,1,1) has H4 = 1 and H5 = 89, and W(6,5,3,2,2,1) has H2 = 2 and H3 = 62. Both agree with
    ANS-132.
  - Both have homology in degree |v|−4, which Conjecture G allows. No proof was obtained.
  - Babson–Hersh's lexicographic Morse function could be a route for W(λ). Their "type two" critical cells (two ways of refining the
    same blocks, as in Ziegler's example) are exactly where hook-shape fails.
- **(M2) complex C_m.** Not built: the d^1 differentials were not computed in this session.
  - Only E^1 dimensions exist (ANS-132 fibre data). For (4,3), Σ_m dim C_m over m = 2..6 is 54, 571, 2046, 3309, 2495.
  - At (5,2), off-diagonal terms appear: H̃_{m−3}(Z_u) has dimension 1 at |u| = 5 and 2 at |u| = 6. So C_m alone is not the whole E^1
    page, and exactness of C_m would not suffice without handling these terms. This is a structural caveat for (M2).
- **Coatom Mayer–Vietoris.** Not attempted.
- **Status.** Conjecture G remains a CONJECTURE. Nothing new in B is PROVED.

### Wording check of Babson–Hersh (added 2026-12-11, 21:50 JST)

**Source.** arXiv:math/0311265 (v1 PDF). Page numbers are those of the PDF's running heads.

**Text extraction.** The PDF text was extracted with a local zlib FlateDecode stream parser (a local Python script).
The extraction loses symbols: "Π", "λ" and "Δ" come out blank. In the quotes below, symbols are restored in [brackets].

**Quotes.**
- **Abstract, p.1:** "the poset [Π_n/S_λ] of partitions of a set {1^{λ1},…,k^{λk}} with repetition is homotopy equivalent to a wedge
  of spheres of top dimension when [λ] is a hook-shaped partition; it is likely that the proof may be extended to a larger class of [λ]
  and perhaps to all [λ], despite a result of Ziegler which shows that [Π_n/S_λ] is not always Cohen-Macaulay".
- **Question 1.1, p.6:** "Is the poset of partitions of a multiset always homotopy equivalent to a wedge of spheres of top dimension?
  Does our proof for [λ] of hook-shape extend to all [λ], i.e. is it true that the puzzle in Section 5.8 has no solutions?"
- **§5 opening, p.12:** "the poset [Δ(Π_n/S_λ)] of partitions of a multiset ordered by refinement is either collapsible or homotopy
  equivalent to a wedge of spheres of dimension n − 3".
- **Definition, p.12:** "[S_λ] acts on {1,…,n} … This naturally gives rise to an order-preserving [S_λ]-action on the set partitions
  … Thus, it makes sense to consider the quotient poset [Π_n/S_λ], i.e. the poset of partitions of a set with repetition
  {1^{λ1},…,k^{λk}} (which we call a multiset)".
- **p.13:** "We raise the question of whether all posets [Π_n/S_λ] are nonetheless either collapsible or homotopy equivalent to a wedge
  of spheres of top dimension, and give an affirmative answer for [λ] of hook shape."
- **Theorem 5.1, p.14:** "If [λ] is a partition of hook-shape then the poset [Π_n/S_λ] of partitions of the multiset
  {1^{λ1},…,k^{λk}} ordered by refinement is either collapsible or has the homotopy type of a wedge of spheres concentrated in top
  dimension."

**Reading.** The object is the quotient (orbit) poset, i.e. the poset of multiset partitions. It is not the quotient complex
Δ(Π̄_n)/S_λ. The topology is that of its order complex, of dimension n−3, so of the proper part.
- Figure 4 (p.13) supports this: Π_4/S_2×S_1×S_1 is drawn with a 1-dimensional order complex.
- So BH's Π_n/S_λ with λ = (a,b) is our V_{a,b}, and the complex is Δ(V̄_{a,b}).
- The question as stated (twice: p.6 and p.13) is "of top dimension". The p.13 form adds "either collapsible or".

**Does (4,4) or (5,4) answer Question 1.1 negatively?**
- **(4,4).** Here H̃_4(Δ(V̄_{4,4});Z) has 2-torsion: H4 is 0 mod 1000003 but 1 mod 2.
  - A wedge of spheres of any dimensions has free homology, and a collapsible complex has none. So V_{4,4} would be a counterexample
    under either reading, with or without "of top dimension".
- **(5,4).** Rationally H̃_5 = 1 and H̃_6 = 14, with top dimension n−3 = 6.
  - This contradicts "wedge of spheres of top dimension" and "collapsible".
  - It does not by itself exclude a wedge of spheres of mixed dimensions. So (5,4) is a counterexample to Question 1.1 as worded, but
    not to a weaker "any wedge" reading.
- **Status: NUMERICAL, not a proof.** Both are machine computations: hm on V̄, ANS-110, and now top2 on the S core (two codes in
  total). There is no integral certificate.
  - The 2-torsion is inferred from the mod-2 and mod-p ranks via universal coefficients.

**Later literature (searched 21:46–21:50 JST).**
- **Arone–Brantner, arXiv:1801.01491** (abstract read). Studies "strict Young quotients of |Π_n|", the quotient spaces of the partition
  complex. This is a different object from the orbit poset.
- **Donau, arXiv:1202.4368 and arXiv:1204.2693** (abstracts read). Treats the quotient complex Δ(Π̄_n)/G, also a different object.
- **Hersh's arXiv listing** (arXiv API, au:Hersh). I found no later paper on the homotopy type of multiset partition posets.
- **Not seen in a primary source:**
  - "The refinement complex of the poset of partitions of a multiset" by Hersh–Kleinberg, cited "in preparation". A search engine
    reported this citation; I did not confirm it in the PDF.
  - Hersh–Kleinberg, Contemp. Math. 479.
  - Kozlov's book.

**Conclusion.** Within this search I found no published answer to Question 1.1 for orbit posets. I make no priority claim.

---

*Editorial note (added on publication; not part of the report, lines 1–158 unchanged).* **Correction to §B: Conjecture G is false for upper intervals** (numerically refuted in ANS-139, not refereed): W_bar(v) for v = {(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)} (in V_{10,5}) has H~_3 = 30 in dimension 5, and the one-colour W_bar(8,7,4,3,3,2,2,1) has H~_3 = 6 in dimension 5. The two upper intervals rechecked in §B are consistent with Conjecture G but do not test it at these sizes. Concentration for the full V_bar_{a,b} is not refuted and holds for all intervals with a+b ≤ 10 (ANS-139). Separately, the low dimensions of (6,6) mentioned in A2 item 3 were later recomputed in a second, separate run (ANS-127, recheck), with the same result.

*Editorial note (2026-12-12; added on publication, not part of the report).* **Correction on priority (lines 86–90 and 158).** Question 1.1 had already been answered in the negative by A. Krstic (preprint, Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811): Theorem 1(a),(b) there treat λ = (4,4) (an element of order 2 in H~_4) and λ = (5,4) (a direct summand Z in H~_5), with integral certificates. The conclusion "no published answer" of this report came from an insufficient search; the (4,4) and (5,4) values of the project are later, independently made confirmations, not new results. See ANS-143 (not refereed) and `proofs/results_2026-12-12a.md`.
