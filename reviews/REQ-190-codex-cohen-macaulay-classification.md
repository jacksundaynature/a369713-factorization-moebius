# REQ-190: Classify the Cohen–Macaulay multiset partition posets V_λ

Answer file: `ANS-190-codex-cohen-macaulay-classification.md`. Work folder: `research/codex/REQ-190` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~15 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read first (all in `research/reviews/`): `ANS-183-…` (a part equal to 1 ⇒ Δ(V̄_λ) is a wedge of top spheres; upper
intervals; (4,4,1) is a wedge of spheres but NOT Cohen–Macaulay), `ANS-185-…` (clean shapes, conjecture K′, minimal
obstructions propagate to links ⇒ shapes containing them are not CM), `ANS-187-…` (referee, corrections), `ANS-188-…`
(minimal non-clean shapes are exactly (4,4), (4,2,2), (2,2,2,2); unrefereed). Programs to reuse:
`research/codex/REQ-183`, `REQ-/`, `REQ-187`, `REQ-188`. Krstic's data:
`research/claude/REQ-145/fetched/` (krstic.tex, anc/homology/betti.json).

## Setting
V_λ = poset of multiset partitions of the multiset with multiplicities λ (= Π_n / S_λ, the factorization poset of an
integer with exponent vector λ), ordered by refinement; n = |λ|. "CM" = Cohen–Macaulay over Z (every open interval,
including the whole proper part, has homology only in its top dimension); also consider homotopy-CM and CM over Q
and over F_p.

## Target
The global classification of clean shapes (K′) is stuck on the negative side, but Cohen–Macaulayness is a LOCAL
property, and the known obstructions propagate through links. So a complete theorem may be within reach:

  CONJECTURE CM: V_λ is Cohen–Macaulay (over Z) iff λ does not dominate, coordinatewise after sorting and padding
  (i.e. λ ≥ μ as shapes, in the sense used in ANS-185 for "contains"), any of (4,4), (4,2,2), (2,2,2,2).
  Equivalently the CM shapes are: (a,3,1^k)-type? (a,2,1^k)? (3,3,3,1^k)? hooks (a,1^k)? — DETERMINE the exact list;
  the statement above is a guess and the role of parts equal to 1 must be worked out (note (4,4,1) is not CM).

Tasks:
1. Describe all intervals of V_λ exactly: lower intervals [0̂,π] are products of smaller V's; upper intervals [π,1̂]
   are V of the "block-type" shape (identical blocks become one colour); general intervals are products of upper
   intervals of lower factors. Hence reduce CM-ness of V_λ to cleanness of a explicit family F(λ) of shapes.
   Prove this reduction carefully (it should make "not CM" monotone under containment, and identify which
   containment order is the right one — block-type shapes of partitions of λ, not just coordinatewise ≤).
2. Negative side: PROVE that every shape outside the conjectured list is not CM (find a bad interval).
3. Positive side: PROVE that every shape on the list is CM: all shapes in F(λ) clean. Use ANS-183 (a part equal to 1
   ⇒ wedge of top spheres, including all upper intervals), ANS-185 ((a,2), (a,3), three-part shapes ≤ (3,3,3)),
   and check whether F(λ) stays inside the known-clean families. If an EL/CL-labelling or shelling exists for the
   list, give it (Babson–Hersh treat hooks; do not copy, cite).
4. Also settle rational CM and CM over F_p for each p if they differ (torsion obstructions are 2-torsion at
   (4,2,2), (2,2,2,2); (4,4)?). Is there a shape that is CM over Q but not over Z?
5. Verify the final list against exact computation for all λ with n ≤ 9 (10 if feasible): every interval.

## Answer
English Markdown; summary table first; the final theorem stated in full with its exact list. Label PROVED /
COMPUTER-ASSISTED (what is checked, range) / CONJECTURE. Literature check (arXiv, journals; NOT MathOverflow): is
the CM classification of Π_n/S_λ or of factorization posets already known (Babson–Hersh, Hersh, Kozlov, Ziegler
"On the poset of partitions of an integer", Krstic 2026)? Say exactly what you searched. No novelty claim beyond
"not found in the sources searched". State that you are an AI system and that no human has checked the answer.
