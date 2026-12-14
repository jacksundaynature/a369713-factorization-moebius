# REQ-203: Referee report on ANS-202 (lattice, semimodularity, rank-2/3 interval types, characteristic polynomial)

Answer file: `ANS-203-codex-referee-202.md`. Work folder: `research/codex/REQ-203` (write only there; do NOT read or
reuse programs in `research/codex/REQ-202` — write independent ones; you may read its DATA catalogue of rank-three
interval types only to compare with yours at the end).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Keep each run under ~20 minutes and under 4 GB.
Do not fetch MathOverflow or Stack Exchange pages.

You are an adversarial referee. Read `research/reviews/ANS-202-codex-lattice-properties.md` in full.

For EVERY row of its summary table: check the proof line by line, and recompute the classification independently
for all shapes of mass ≤ 9 (≤ 10 where cheap; further for one and two colours), comparing your exhaustive result
with the claimed exact list. In particular:
- P1 lattice: (1^n), (2), (3), (4), (2,1), (2,2) — verify each positive case and each minimal non-lattice shape
  ((5)? (3,1)? (2,1,1)? (3,2)? (2,2,1)? (2,2,2)?) with explicit witnesses.
- P2: the four semimodularity classifications (global vs every-interval, upper vs lower), atomistic, coatomistic,
  complemented ((2^m,1^j) for all m, j — check the proof, test m + j ≤ 5).
- P3: exactly six rank-two interval types (at most 6 middle elements — find where 6 occurs, prove the bound);
  the claimed 1,421 rank-three interval types: audit the "proved finite reduction" (why finitely many, what bound on
  the configuration), then recompute the catalogue independently (count isomorphism types of rank-three intervals
  over the reduced finite family) and compare the number and the multiset of (number of atoms, number of coatoms,
  number of covering pairs, μ); "the only disconnected rank-three proper part is C_6 ⊔ C_6, μ = −1"; "all rank-three
  intervals connected iff λ avoids (19), (9,2), (5,5), (5,2,2), (3,2,2,2)" — verify witnesses and minimality, and
  consistency with ANS-190 (rational-CM obstructions (15), (9,2), (5,4), (5,2,2), (4,3,2), (3,2,2,2)).
- P4: χ_λ splits over Z iff λ ∈ {(n), (1^n), (2,1), (2,2)} — check the proof of the negative side for ALL other
  shapes (what invariant is used?), and recompute for mass ≤ 12.
- P5: rank symmetry / self-duality exactly for |λ| ≤ 3.

Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTION / GAP / WRONG (counterexample). English Markdown,
summary table first. State that you are an AI system and that no human has checked the report.
