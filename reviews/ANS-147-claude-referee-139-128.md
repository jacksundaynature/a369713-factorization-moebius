ANS-147 — Referee report on the proof parts of ANS-139 (coatom induction) and ANS-128 (signed cancellation)

Written 2026-12-12 02:23 JST (from `date`; work started 2026-12-12 00:35).
No Lean, git or public repository was touched.

**Independence.**
- ANS-139 was written by another Claude instance. I re-derived each proof before comparing, and recomputed with my own code:
  - `ivl.py` builds intervals from the definition by merging, tests ≤ by exact packing, and computes integral homology
    with the unit-pivot/Smith routine of `compute/multiset_partition_homology.py`;
  - nothing from the ANS-139 code was imported.
- **ANS-128 is my own report.** This part is therefore *not* an independent referee. I re-derived each
  proof line by line and recomputed every number from the definition with new code (`a128.py`); a second referee is
  advisable.

## Verdict table
| Claim | Verdict | Basis |
|---|---|---|
| 139 §3a two-colour interval (x,y), x = {(3,0),(2,0)²,(1,1)²,(1,0),(0,2),(0,1)}, y = {(4,0),(3,1),(2,2),(1,2)}: open interval ≅ S² ⊔ S² | ACCEPT | Hand proof re-derived (pair lists complete, exactly two pairings, no common pair). `ivl.py`: 28 elements, 2 components of 14, f-vector (28,72,48), H̃_0 = Z, H̃_2 = Z²; each component has H̃ = H̃_2 = Z (integral). |
| 139 §3a one-colour (8,7,4,3,3,2,2,1) < (10,9,6,5) ≅ S² ⊔ S² | ACCEPT | Pairings {8+2,7+2,3+3,4+1} and {7+3,8+1,3+2,4+2} re-derived. Same computer output as above. |
| 139 §3a step "(x,y) ≅ two disjoint copies of B̄_4" | ACCEPT, with a GAP in the written text | The written argument shows injectivity (28 = 2×14) but not explicitly the absence of order relations between the two families. It follows: if z₁ ≤ z₂, the chain x ≤ z₁ ≤ z₂ ≤ y induces one pairing that represents both, and by injectivity this is each one's only representation. The computer check (2 components) confirms it. Suggest adding that sentence. |
| 139 Lemma 1 (adding one rank; exact sequence) | ACCEPT | Pair (P_{≤k+1}, P_{≤k}): the quotient is ∨_x Σ Δ((0̂,x)), because cones over same-rank x meet only in P_{≤k}. |
| 139 Proposition 2 (G ⇔ all (S_k)) | ACCEPT | Both directions re-derived. Converse: if (S_k) is the first failure, the class in H̃_{k−2}(P_{≤k+1}) survives every later step, since the later intervals have dimension ≥ k and so H̃_{k−2} = 0 there. The text's "apply the same sequence" is terse but correct. |
| 139 Lemma 3 (depth ≥ dim preserved by rank selection) | ACCEPT | Star/link sequence with rank-r vertices pairwise non-adjacent; links of rank selections are rank selections of links. |
| 139 §2 "depth ≥ dim ⇔ all intervals top two and no chained pair" | ACCEPT (over a field) | Links are joins of the gap intervals of a chain; Künneth over a field. Each single interval is itself a link (fill the rest of the chain). Minor: "Δ(V̄_{a,b}) has depth ≥ dim for a+b ≤ 10" should say "over GF(2), GF(3), GF(1000003)". |
| 139 §4 link criterion via Smith 1990 / Reisner on the skeleton; three-chain example | ACCEPT | Standard. The example (three disjoint 3-chains, H̃_0 = k²) is correct. |
| 139 §3b μ(v,1̂) = −1092 (one colour), −1279 (two colours) | ACCEPT | Recomputed twice: by the Möbius recursion and by Hall's chain count (`upcount.py`). f-vectors: one colour (609, 23729, 201318, 604996, 734252, 308545); two colours (1041, 38511, 302676, 856276, 992792, 403000). |
| 139 §3b β₅ = 1260, β₄ = 11, β₃ = 30 (two colours); β₅ = 1262, β₄ = 176, β₃ = 6 (one colour) | NOT RECOMPUTED | My integral (and streaming GF(p)) elimination of d₅ (403,000 × 992,792) did not finish within the limits (see Process). The logical step "β₅ = 1260 and μ = −1279 ⇒ β₃ − β₂ + β₁ − β₀ ≥ 19" is correct. It needs only an upper bound β₅(Q) ≤ 1260, which a mod-p kernel dimension would supply. That input remains supplied only by the author's two codes. |
| 128 L1 w((2,1)^m) = 1 | ACCEPT | Proof re-derived from ANS-120 (19)–(20): the only core block fitting (2,1) is (2,1). For m−k ≥ 2 the fitting family is {∅,(2,0),(1,1),{both}}, so c = 0; for m−k = 1, c = −1. Numerically m = 1..5 all equal 1 (definition table, mass ≤ 15). |
| 128 L2 (cone ⇒ c = 0) | ACCEPT | Pair S ↔ S△{z}; c = −χ̃ of the fitting family. |
| 128 L2 illustration "P = {(10,1),(1,10)}, Q = {(9,1)}: … c ≠ 0" | **WRONG** | ANS-128 line 34–35. The fitting family is {∅,(1,1),(0,2),{(1,1),(0,2)}}, a cone with apex (1,1), so c = 0 (by hand and `a128.py`). The intended point (c ≠ 0 is not a local property of σ(P) − σ(Q)) needs a different example. Lemma L2 itself is unaffected. |
| 128 L3 "(P1) ⇒ target" | ACCEPT (conditional on the cited H-bound of ANS-098/125) | ‖F_p‖_Γ ≤ Σ_{q,h} N(p,q,h)Γ^{−h}‖G_q‖_Γ ≤ (1−3/Γ)^{−b}B^b. |
| 128 L3 "equivalent to the target" (line 53; summary line 8) | **GAP (overstatement)** | The converse proved on lines 57–59 needs the target **for all upper intervals with b tags**, not for ν. Line 59 says so, but the lemma heading and the summary claim plain equivalence. Correct wording: "(P1) ⇒ target; the upper-interval target ⇒ (P1) with constant (1+1/Γ)B". The constant 2(1+1/Γ)B in the text is valid but loose. |
| 128 §3 complements of x = {(a,0),(0,1)^b} are exactly {(1,λ_i)} | ACCEPT | Hand proof re-derived for both bound conditions. Checked from the definition for (3,2), (4,2), (3,3), (5,2). |
| 128 §3 Björner–Walker identity fails: (3,2) ν = 2, sum = 1; (4,2) −3 vs −1 | ACCEPT | Recomputed from the definition (also (5,2): 4 vs 1; (3,3) happens to agree, −3 = −3). (5,4) 13 vs 7 not rechecked. |
| 128 §1.1 numerical values | ACCEPT (rechecked in range) | w((2,2)^m) = −1,0,1; w((3,1)^m) = −1,1,−1; w((3,2)^m) = 2,3,−1; w((3,3)^m) = −3,−8; w((2,1)^m+(3,1)) = −1..−4; w((2,1)^m+(4,1)) = 1..4; w((2,1)^m+(3,3)) = −3 (m = 0..2). All within mass ≤ 15. The 822/194,216 count was not rechecked. |
| 128 §1.2, §4 | not proof claims | §1.2 is an argument about circularity; §4 is labelled HEURISTIC. |

## Required corrections
1. ANS-128 line 34–35: delete or replace the example "P={(10,1),(1,10)}, Q={(9,1)} … c != 0" (c = 0 there).
2. ANS-128 L3 heading (line 53) and summary (line 8): replace "equivalent" by the one-directional statement plus
   the conditional converse.
3. ANS-139 §3a: add one sentence on why no order relation crosses the two families (above); §2: qualify the depth
   statement by the fields used.
4. ANS-139 §3b remains supported by the author's computations for β; μ is now independently confirmed.

## Process
- Some computations did not complete within the resource limits and were stopped; none of them produced a
  result: the full integral homology of the one-colour upper interval (`upper.py`), and the top Betti number
  and rank computations for the two-colour interval (`topbeta.py`, `rankd.py`).
- Later runs used an in-process guard.
- Each run was one at a time.


Files: `ivl.py`, `upcount.py`, `beat.py` (beat-point core: 1041 → 1032 and 609 → 598, no useful reduction),
`topbeta.py`, `rankd.py`, `a128.py`, `upper.py`.

---

*Editorial note (added on publication; not part of the report; lines 1–55 unchanged except lines 3, 7, 9, 10, 11 and 46–52, which were neutralized: a working folder, task numbers, and the resource history of runs that did not finish).* This report is **not refereed**. Its part on ANS-128 is a re-verification by the author of ANS-128, not an independent referee report. The corrections it requires are recorded as editorial notes on the published ANS-128 and ANS-139. See `proofs/results_2026-12-12c.md`.
