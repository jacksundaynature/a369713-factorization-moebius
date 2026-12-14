# REQ-200: Complete the sign-alternation classification — appending colours of multiplicity 2

Answer file: `ANS-200-codex-sign-alternation-double-colours.md`. Work folder: `research/codex/REQ-200` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read first (in `research/reviews/`): `ANS-197-codex-moebius-sign-alternation.md` (all; especially §5, the reductions
(20), (21)) with referee `ANS-199-…` (accepted); `ANS-194-…` with referee `ANS-195-…` (all-twos shapes are CM over
Z[1/2]: bipartite-switch description of grouping ambiguities, the two quotient comparisons, transfer);
`ANS-190-…`/`ANS-193-…` (Lemma 1, Lemma 2). Programs you may reuse: `research/codex/REQ-197`, `REQ-199`, `REQ-194`.

## Target
(A) = (−1)^{r(u,v)} μ(u,v) ≥ 0 on every interval of V_λ; (B) = the same for lower intervals [0̂,v].
By ANS-197 §5 the minimal obstructions for (A) are exactly
(20), (12,2), (5,5), (8,2,2), (7,3,2), (6,3,3), (3,3,3,3), (5,4,4,2) IF AND ONLY IF the families
(7,2^m), (6,4,2^m), (5,4,3,2^m), (4,4,4,2^m) satisfy (A) for all m; and those for (B) are the six of F_B iff
(7,2^m), (6,4,2^m), (5,4,4,2^m) satisfy (B) for all m. Checked only for very small m.

Settle these: prove them, or find a new obstruction (then recompute the minimal obstruction set and redo the
reduction until it closes).

## Ideas
1. Computation first, cleverly. Möbius values need no homology. Use (a) the Z[1/2]/rational structure: for a shape
   (κ,2^m) with fixed core κ, intervals are governed by vector configurations with few "large" coordinates; (b) the
   generating-function / transfer technique for μ(0̂,v) of lower intervals (for (B): the "support-poset theorem"
   accepted in ANS-181 and used in ANS-197 — extend it); (c) symmetric-function or species-type formulas: V_(κ,2^m)
   is the quotient poset of V_(κ,1^{2m}) by (C_2)^m, and for Möbius functions of orbit posets there are Burnside-type
   formulas when chain lifts are unique up to the group (find the exact correction; ANS-194's bipartite switches
   describe the non-unique lifts). Push m as far as possible for each family and look for a failing interval.
2. A "double-colour lemma" for (A): under what hypothesis on λ does A(λ) ⇒ A(λ,2)? It is FALSE in general
   ((12) is fine, (12,2) is not; (8,2) fine, (8,2,2) not; (5,4,4) fine, (5,4,4,2) not), so find the precise
   mechanism of those three failures (which interval, which grouping ambiguity) and a hypothesis that excludes it —
   e.g. a bound on the multiplicities of repeated block vectors that can occur — then prove that adding a further
   (2) to (7,2^m) etc. creates no new type of interval beyond those in (7,2^{m0}) for an explicit m0 (a
   stabilisation statement: every interval of V_(κ,2^m) is, up to products/suspensions with intervals already
   classified, an interval of V_(κ,2^{m0},1^j)). A stabilisation theorem of this kind would turn the infinite
   families into finite checks; then do the finite checks.
3. Use ANS-194: intervals in which the large colours of κ are "frozen" are all-twos intervals (alternating). Induct
   on how the κ-part interacts.

## Deliverables
Final classification theorems for (A) and for (B) with no remaining family (best), or a strictly smaller explicit
remaining gap, with every finite input reproducible. English Markdown, summary table first. Label PROVED /
COMPUTER-ASSISTED (range) / CONJECTURE. No novelty claim beyond "not found in the sources searched". State that you
are an AI system and that no human has checked the answer.
