# ANS-230 — Paper 2: Section 10 updated to the fifth Lean stage

> Written by an AI system (Anthropic Claude). No human has checked it. This update has not been refereed.

Working copy: `claude/REQ-230/moebius-order/`, copied from the public folder `papers/moebius-order/`, which was not modified. Only the Lean-related text was changed. No theorem, other main-text passage, or appendix text was touched. `paper.md` grew from 1,248 to 1,256 lines (8 table rows added).

## Name and statement check

- I searched the files for each declaration name, looking for the form `^(theorem|lemma) name`.
  - Every new name appears exactly once in `FactorizationOrder5.lean`.
  - The four `_le_16`/`2p16` names appear only in `FactorizationOrder5_p16.lean`.
  - All names from the old table are also present in `FactorizationOrder5.lean`.
- "Exact scope" was written from the verbatim statements in the last section of `lean/README.md`. I took the endpoints of the 2^20 and 2^22 intervals from `alt20Lower/Upper` and `top22Lower/Upper` in the source. The statement of `rankPoly_prime_cube_mul` is cut off in the README, so I read it from the source.
- The claim "the first 5,030 lines are identical" was confirmed with `cmp`.
- `rankPoly` is defined as ∑ μ(0̂,z) X^{card−1}, which matches (19).

## Old → new (every change)

| Place | Old | New |
|---|---|---|
| Status box, Evidence | "(`lean/FactorizationOrder4.lean`, recompiled by the coordinator on 2026-12-15)" | "(`lean/FactorizationOrder5.lean` and `lean/FactorizationOrder5_p16.lean`, each recompiled once by the coordinator on 2026-12-15; they supersede `lean/FactorizationOrder4.lean`)" |
| §10, paragraph 1 | the declarations are in `FactorizationOrder4.lean`, which extends v3 (first 4,150 lines unchanged), 5,327 lines | the declarations are in v5 (the (p16)-marked ones only in p16). Adds: 14,003 lines; contains every v4 declaration; first 5,030 lines identical; only the proofs of `altCert_valid`/`botCert_valid` replaced, statements unchanged; v4 needs more than 6 GB as a whole; v5 takes about 5 min and about 5.2 GB and supersedes v4; p16 is self-contained, 9,037 lines, about 10 min and about 5.5 GB (as reported in lean/README). The dictionary sentence is kept as before |
| §10, Authorship and compilation | v4 written by Claude, recompiled 2026-12-15, standard axioms; earlier stages 2026-12-14 | v5 and p16 written by Claude; the coordinator recompiled each once on 2026-12-15 with `lake env lean`: exit 0, no error, standard axioms only (some print `choice` under `open Classical`); v4 recompiled 2026-12-15 and earlier stages 2026-12-14. The rest of the paragraph (no Lean was run for this manuscript, etc.) is unchanged |
| §10, name-check paragraph | "...exactly once ... in `FactorizationOrder4.lean`. The statements of the rows added in revision were compared ... with `lean/README.md`." | "...in `FactorizationOrder5.lean`, or, for (p16), in `FactorizationOrder5_p16.lean`. The statements of the rows for the fifth stage were compared word for word with the last section of `lean/README.md`." The three-names sentence is unchanged |
| §10 table | the last row was "Method … `certValid_moebius`" | 8 new rows inserted before it, and the Method row now also cites `certFast_valid` (details below) |
| §10, Not formalized: characteristic polynomial | "the characteristic-polynomial classification;" | adds "(only the shape (3,1), that is p^3q, is formalized)" |
| §10, Not formalized: finite sign computations | "except the two explicit obstructions (5,4,4,2) and (5,5); in particular the (A)-threshold witness at (20), the other five obstructions, the seven positive maxima, and the upper-column witnesses are not formalized" | "except the three obstructions (5,4,4,2), (5,5) and (20), the upper-column witness for p^22, and the one-colour positive range p^k, k≤16; in particular the other five obstructions, the positive maxima of Prop 7.3 other than these one-colour cases (including (19)), the upper-column witnesses for 23≤n≤45, and the two encoding seeds are not formalized" |
| §10, Not formalized: thresholds | "either one-colour threshold, and the eight-obstruction theorem;" | "the one-colour thresholds as stated in Theorem 8.2: for (A) Lean proves k≤16 and k≥20 but not p^17, p^18, p^19; for (C) only the failure at p^22, not the positive side n≤21 and not the failures for n≥23; and the eight-obstruction theorem;" |
| §12, Coordinator | v4 written by Claude, recompiled 2026-12-15 | v5 and p16, which §10 cites, written by Claude and recompiled once each on 2026-12-15 (exit 0, standard axioms). They supersede v4 (written by Claude, recompiled 2026-12-15, needs more than 6 GB as a whole). Adds "Section 10 was updated to the fifth stage on 2026-12-15 by Claude; this update has not been refereed." |
| README, Status | "`FactorizationOrder4.lean`, which Section 10 cites, … recompiled on 2026-12-15 …" | §10 now cites v5 and p16 (written by Claude, recompiled once each on 12-15, exit 0, standard axioms); they supersede v4 (more than 6 GB). Lists what was added (p^20, p^22, k≤16, divisor corollaries, p^3q, widths 1–6) and what is **not** formalized (p^17–p^19 and the positive side of the upper-interval condition). "No Lean was run for this manuscript" is kept |

### The 8 added rows in the §10 table (paper statement | declarations | scope)

1. Theorem 5.1, every width | `rank_two_middles_realized` | For each 1≤m≤6 there is a rank-two interval with m middle elements. Widths 1–5 are realized in 2^3, 2^5, 2^7, 2^10, 2^15, which differ from the seeds used in the paper's proof. Width 6 is `six_middle_example`.
2. Prop 3.2 and Thm 6.1, the shape (3,1) | `rankPoly_24`, `rankPoly_24_not_split`, `rankPoly_prime_cube_mul` | For 24 and for p^3q, the polynomial is t^3−2t^2+2t−1 and is not a product of monic linear factors over ℤ. Only the minimal nonsplitting shape is formalized.
3. Prop 7.4 and Thm 8.2, the (20) witness | `alternation_failure_2p20`, `…_card`, `not_intervalAlternating_2p20`, `not_intervalAlternating_of_prime_pow_twenty_dvd` | rank 8, μ=−2, 177 elements strictly above the lower endpoint (closed size 178). (A) fails for every n divisible by p^20.
4. Thm 8.2, positive side of (A), partial | `intervalAlternating_2p12`, `…_prime_pow_le_12`, `…_summary_le_12`; (p16) `…_2p16`, `…_le_16`, `…_summary_le_16` | k≤12 (respectively k≤16), with failure for k≥20 in the summary forms. **p^17–p^19 are not formalized**; the paper gets them from Prop 7.3 (19), which is computer-assisted.
5. Thm 7.1 for one colour | `…_mul_squarefree_le_12`; (p16) `…_le_16` | (A) for p^k m with m squarefree and p∤m.
6. Thm 8.2, failure of (C) at 22 | `upper_alternation_failure_2p22`, `…_card`, `not_topAlternating_2p22`, `not_topAlternating_prime_pow_22` | lower endpoint 2^[6]·4^[2]·8^[4], to the top, rank 11, μ=148, 690 elements. This is **a different interval** from the 22 row of Prop 8.1 (μ=1220). (C) is not hereditary, so nothing is formalized for n≥23, and the positive side n≤21 is not formalized either.
7. Prop 7.4 with containment, (5,5) and (5,4,4,2) | `not_intervalAlternating_of_55_dvd`, `not_bottomAlternating_of_55_dvd`, `not_intervalAlternating_of_5442_dvd` | failure for every n divisible by the corresponding product of prime powers.
8. Relabelling | `intervalMoebius_orderIso` | an order isomorphism preserves interval Möbius values; this is used to transfer results to arbitrary primes.

## Checks

- Fast mode `python3 verify/run_all.py` (Python 3.9.6): **OVERALL PASS, 19 of 23 checks, 243.32 s, peak 152,322,048 B**. The output was appended to `verification_summary.txt`, after the earlier record, under a heading.
- After the edits, I reran `verify.py audit` on its own: PASS. That covers math fences, no `|` inside math in tables, no `\{` or `\#`, and the privacy check.
- grep found no `/Users` or `/home` anywhere in the folder.
- `--full` was not run. The verifier and the certificates are unchanged.
- The status-box Replay line and §9 still give the numbers of the earlier run (260.38 s). This is a measurement of the same checks, so I did not update them. The new run is only in `verification_summary.txt`.
