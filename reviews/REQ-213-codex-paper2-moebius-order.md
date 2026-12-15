# REQ-213: Write paper 2 — order structure and Möbius sign alternation of multiset-partition posets

Work folder: `research/codex/REQ-213` (write only there). Short answer file:
`research/reviews/ANS-213-codex-paper2-moebius-order.md`. Main deliverable: `research/codex/REQ-213/paper.md`.
No Lean runs. Do not use `pgrep`; if `nice` is refused run without it; under 4 GB. Do not fetch MathOverflow or
Stack Exchange pages. Quality over speed.

You are the author of the second paper of a series. Paper 1 (read it first for conventions, format, tone and the
provenance style; reuse its notation exactly and cite it as [P1] instead of re-proving its lemmas) is
`research/public/a369713-factorization-moebius/papers/cm-classification/` (paper.md, README.md, verify/).
The original instructions for paper 1 are in `research/reviews/REQ-207-…md` and the referee's requirements in
`ANS-209-…md`, `ANS-211-…md`: follow the same standards from the start (```math fences, no `|` inside table math,
status box at the top, author line exactly "Produced by AI systems (OpenAI Codex as author and referee, Anthropic
Claude as coordinator); see Section 'Provenance and reliability'", date 2026-12-15, no local paths or names).

## Scope: ONLY results whose classification is closed and that were already refereed
Sources in `research/reviews/` (drafts; may contain errors or mismatched conventions — list every mismatch you find
in `inconsistencies.md`):
- `ANS-202` + referee `ANS-203`: lattice ⟺ (1^n),(2),(3),(4),(2,1),(2,2); rank-two intervals (6 types), rank-three
  intervals (1,421 types), the disconnected rank-three interval (two hexagons); characteristic polynomial factors
  ⟺ (n),(1^n),(2,1),(2,2); semimodularity statements if any.
- `ANS-197` + referee `ANS-199`: Möbius sign alternation in the three senses (A) all intervals, (B) lower
  intervals, (C) upper intervals; one colour: (A) n ≤ 19, (B) all n, (C) n ≤ 21; the eight minimal obstructions
  for (A) with at most four repeated colours.
- `ANS-200` (NOT yet refereed; a referee run REQ-212 is in progress): you may include its extension only in a
  clearly separated section titled "Unrefereed extension", which the coordinator can delete without breaking
  anything else. Nothing outside that section may depend on it.
- Lean: `research/public/a369713-factorization-moebius/lean/FactorizationOrder3.lean` and `lean/README.md` —
  machine-checked: squarefree case ≃o partition lattice, lattice classification (`hasAllJoins_iff_latticeNumber`,
  `hasAllMeets_iff_latticeNumber`), `followsMoebius_eq_intervalMoebius`, simple-prime Möbius recurrence and
  alternation theorems, rank-two Möbius. Give a table paper statement ↔ Lean declaration ↔ exact scope, and say
  plainly what is NOT formalized. The coordinator recompiled that file on 2026-12-14 (exit 0, standard axioms only).
- Prior work: section "Prior work" of the repository README, the literature sections of the sources, paper 1 §1.1
  (Ziegler 1986 full text NOT obtained — he studied Möbius alternation for integer partitions, so the one-colour
  thresholds here may well be in his paper: say so prominently; Mirzavaziri–Yaqubi for simple-prime Möbius values;
  Krstic; Hersh–Kleinberg; Babson–Hersh). No novelty claim stronger than "not found in what we could access".

## Required
1. `paper.md`: complete proofs readable without the reports; every finite input as an explicit Proposition with a
   certificate; open problems (the unrestricted classification of (A) is OPEN — say exactly what is known);
   limitations; provenance section (AI-produced, no human verification).
2. `certificates/` + `verify/verify.py` (ONE plain dependency-free Python 3 file, readable, written from scratch,
   recomputing every finite claim the paper uses or checking a certificate for it; target < 10 minutes, < 4 GB) +
   `verify/run_all.py` printing one PASS/FAIL line per check and OVERALL. Total folder size < 15 MB.
3. If a source claim cannot be proved or re-verified, weaken the theorem and say so; never paper over a gap.
4. Run everything; record output in `verification_summary.txt`. Grep the folder for local paths/names before
   finishing.

## Answer (≤ 50 lines)
Theorem list as finally stated; what changed relative to the sources; verifier summary; line count and SHA-256 of
paper.md; open issues for the referee. State that you are an AI system.
