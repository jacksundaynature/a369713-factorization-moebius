# REQ-212: Adversarial referee check of two unreviewed reports (ANS-200, ANS-201)

Answer file: `research/reviews/ANS-212-codex-referee-200-201.md`. Work folder: `research/codex/REQ-212` (write only
there). No Lean. Do not use `pgrep`; if `nice` is refused run without it; under 4 GB. Do not fetch MathOverflow or
Stack Exchange pages. Quality over speed.

Referee, as a hostile expert, the claims of
- `research/reviews/ANS-200-…md` (Möbius sign alternation: extension to ≤ 5 repeated colours / mass ≤ 14), request
  `REQ-200-…md`, earlier reviewed base `ANS-197-…` + `ANS-199-…`;
- the NEW claims of `research/reviews/ANS-201-…md` (log-concavity of rank numbers for shapes (3,1^j) and (4,1^j),
  and anything else beyond the reviewed `ANS-191-…`), request `REQ-201-…md`.
Their scripts/data are in `research/codex/REQ-200`, `research/codex/REQ-201` (read-only for you).

For every claimed theorem/proposition: verdict CORRECT / CORRECT BUT INCOMPLETELY WRITTEN / GAP / WRONG, with the
exact step. Re-derive proofs yourself; write your OWN independent program (not importing theirs) to recompute every
finite claim that is feasible, and say exactly which were recomputed and which were not. Try to find
counterexamples just outside the claimed ranges. State what is proof, what is exact computation, what is conjecture.
Summary table first; English Markdown; say that you are an AI system and no human checked the report.
