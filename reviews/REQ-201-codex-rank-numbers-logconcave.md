# REQ-201: Rank numbers W_k(λ) — audit ANS-191 and prove log-concavity for three or more colours

Answer file: `ANS-201-codex-rank-numbers-logconcave.md`. Work folder: `research/codex/REQ-201` (write only there; write
your own programs — do not reuse those in `research/codex/REQ-191`).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

Read `research/reviews/ANS-191-codex-rank-numbers-unimodality.md` in full (unrefereed).

## Part 1 — referee (short)
Verify independently: recurrences (2), (3)/(4); generating functions (5), (6); formula (1) for
W_{n−1}² − W_{n−2}W_n and the resulting failure families (a), a ≥ 4, and (a,b), a,b ≥ 4; the proof that (2,1^j) is
log-concave (formula (7) and the inequality); the asymptotic statements for fixed transverse shape; the
characteristic-polynomial formulas of Q4; the Sperner computations for mass ≤ 8 (recompute maximum antichains).
Recompute W_k for all shapes with n ≤ 30 and confirm the list of log-concavity failures. Verdict per claim:
ESTABLISHED / CORRECTION / GAP / WRONG.

## Part 2 — new mathematics
Conjecture LC: W_•(λ) is log-concave iff λ is not (a), a ≥ 4, nor (a,b), a,b ≥ 4. Conjecture U: always unimodal.
Prove as much as possible:
 a. Simple colours: from W_k(λ,1) = Σ_{α ≤ λ} W_{k−1}(α), is there a log-concavity-preserving structure? (Sums of
    log-concave sequences are not log-concave in general; find the right stronger property — e.g. the two-variable
    array W_k(α) being "synchronised"/TP2 along the containment order, or ratio monotonicity W_k(α)/W_{k−1}(α)
    increasing in α — test it on data first, then prove.) Goal: LC for all (λ,1) with λ arbitrary, or at least for
    (a,1^j) all a, j ≥ 1 and (a,b,1).
 b. Many colours: for λ with d colours, W_k(λ) = number of orbits… use the "block-count by distinct vectors"
    refinement or an injection proof of W_{k−1}W_{k+1} ≤ W_k² (explicit injection on pairs of multiset partitions,
    in the style of the Stirling-number injections of Sagan), valid when d ≥ 3.
 c. All-twos (2^m) and (2^m,1^j): closed formulas (via matchings/graph enumeration: blocks ↔ multigraph-like
    structures) and LC.
 d. Unimodality for two colours (a,b) with b fixed (b = 1, 2, 3) and all a, using (5) and the known results on
    p(n,k); state exactly what is known about unimodality of p(n,k) in k (Szekeres; the 2026 preprint mentioned in
    ANS-191 — cite, do not rely on it without saying so).
Test every proposed lemma on exact data before proving. Report failures of natural-looking lemmas.

English Markdown, summary table first. Label PROVED / COMPUTER-ASSISTED (range) / CONJECTURE / KNOWN (reference).
No novelty claim beyond "not found in the sources searched". State that you are an AI system and that no human has
checked the answer.
