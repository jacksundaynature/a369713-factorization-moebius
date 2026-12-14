# REQ-197: For which shapes does the Möbius function of V_λ alternate in sign on every interval?

Answer file: `ANS-197-codex-moebius-sign-alternation.md`. Work folder: `research/codex/REQ-197` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read first (in `research/reviews/`): `ANS-190-…` + referee `ANS-193-…` (CM classification; Lemma 1; Lemma 2 and its
suspension formula (10) for intervals with a simple colour; interval structure (1)–(3)), `ANS-191-…` §Q4 (Möbius
signs first fail at mass 10; Whitney signs fail at (7,6)). Background in
`research/public/a369713-factorization-moebius/README.md` (grep: two-colour Möbius values ν(a,b), sign results —
do not re-derive). Programs you may reuse: `research/codex/REQ-190`, `REQ-191`, `REQ-193`.

## Setting
V_λ = multiset partitions of shape λ under refinement (factorization poset). Say λ is
 (A) *interval-alternating* if (−1)^{r(u,v)} μ(u,v) ≥ 0 for all u ≤ v in V_λ;
 (B) *bottom-alternating* if (−1)^{r(0̂,v)} μ(0̂,v) ≥ 0 for all v;
 (C) *top-alternating* if (−1)^{r(u,1̂)} μ(u,1̂) ≥ 0 for all u;
 (D) strict versions (μ(u,v) ≠ 0 as well).
CM implies (A). Ziegler (1986) showed (A) fails for integer partitions (one colour) for large n.

## Target
Classify the shapes satisfying each of (A), (B), (C), (D) — exactly, as was done for CM:
1. Heredity: by Lemma 1 of ANS-190, (A) and (B) pass to coordinatewise smaller shapes. PROVE the effect of adding a
   simple colour on (A), (B), (C) (formula (10) of ANS-190 gives μ(u,v) = −Σ_{a∈A} μ(a,v) on pointed intervals; so
   (A) should be preserved in both directions — check carefully; same for (C)? for (B) what happens?).
2. Compute the minimal obstructions for (A), (B), (C) exactly: exhaustive Möbius computation of all intervals for
   all core shapes (no parts equal to 1) up to the largest feasible mass (n ≤ 12 at least; one colour up to n ≈ 30
   and two colours (a,b) as far as feasible, since Möbius values need only the poset, not homology). Use symmetry
   and memoisation by interval type. List every minimal obstruction found with its witness interval and μ value.
3. Decide whether the list of minimal obstructions is finite and complete: each core shape either contains an
   obstruction or lies below one of finitely many maximal good shapes (as for CM), OR there are infinite good
   families (e.g. is (a,2) interval-alternating for all a? (2^m)? — (8,2) is non-CM only through 2-torsion, which
   Möbius does not see; (2^m) is CM over Q by ANS-194 (unrefereed), so (2^m,1^k) would be good for all m,k).
   State the classification theorem for (A) with exactly what is PROVED and what is COMPUTER-ASSISTED; if the
   rational-CM classification (shapes containing none of (15), (9,2), (5,4), (5,2,2), (4,3,2), (3,2,2,2)) does not
   coincide with (A), exhibit shapes that are (A) but not rationally CM, and find the true boundary.
4. One colour separately: the exact set of n for which integer partitions under refinement satisfy (A), (B), (C);
   compare with the literature (Ziegler's example; any later exact threshold).

## Answer
English Markdown; summary table first. Label PROVED / COMPUTER-ASSISTED (range) / CONJECTURE / KNOWN (reference).
Literature check required (not MathOverflow). No novelty claim beyond "not found in the sources searched". State
that you are an AI system and that no human has checked the answer.
