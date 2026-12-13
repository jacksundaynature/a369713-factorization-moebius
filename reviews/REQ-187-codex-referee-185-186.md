# REQ-187: adversarial referee of ANS-185 and ANS-186

Answer file: `ANS-187-codex-referee-185-186.md`. Work folder: `research/codex/REQ-187` (write only there).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Runs under ~15 minutes each, under 6 GB.
Do not fetch MathOverflow or Stack Exchange pages. Do NOT read or reuse the programs in the work folders of
REQ-185 and REQ-186 (under `research/codex/`). Background: `research/reviews/ANS-183-…` and `ANS-184-…`.

Referee as a hostile reader; you are a different run from the authors. Assume each PROVED claim has an error.

## Claims
From `research/reviews/ANS-185-codex-clean-shapes-classification.md`:
A1 (§1) the corrected conjecture K′ and the one-colour exception. A2 (§2) the four three-colour shapes (2,2,2),
(3,2,2), (3,3,2), (3,3,3) are wedges of 16, 31, 72, 190 top spheres (check simple connectivity is actually
justified). A3 (§4.1–4.2) the coatom-attachment criterion. A4 (§5) every (a,4), a ≥ 4, is non-clean, and has
non-top rational homology for a ≥ 5: check the logic "wrong sign of ν ⇒ non-top rational homology", the a = 18
certificate, and above all what §5.3–5.4 take from our repository: the fourth-row identity F_4 = P_4/Q_4 is recorded
in `research/public/a369713-factorization-moebius/README.md` (grep "Fourth-row identity") as certificate-dependent —
say exactly which inputs are proved, which are computer-assisted, and whether the sign statement for a ≥ 19 is
unconditional. A5 (§6) bad links propagate (non-Cohen–Macaulayness of every shape containing a minimal obstruction).
From `research/reviews/ANS-186-codex-doubling-simple-colour.md`:
B1 (§1) the three objects and the failure at μ = (3). B2 (§2) the action formula and character of the involution on
the critical-chain basis. B3 (§3) transfer and the exact correction complex. B4 (§4.2–4.5) double detachment, the
homotopy type of the deletion (21), and the long exact sequence (24). B5 (§4.6) specialization to (a,2).

## What to do
1. Line-by-line check of each proof; for each claim give ESTABLISHED / ESTABLISHED WITH CORRECTIONS / NOT
   ESTABLISHED with the gap or a counterexample; repair repairable gaps in full.
2. Independent programs from scratch: exact integral homology (plain boundary matrices, Smith form) for the four
   three-colour shapes if feasible, for (a,4) with a ≤ 8 at least, and tests of (24) (ranks and torsion on both
   sides, connecting map) on at least 15 inputs including (4,2,2), (2,2,2,2), (2,2,2), (a,2) for a ≤ 7 and inputs
   with additive coincidences.
3. Literature, short: are A4 (non-top homology for all (a,4)) or B4 in print? (Babson–Hersh, Hersh–Kleinberg,
   Krstic, Donau, Kozlov, Hultman.)

## Answer
English Markdown; verdict table first. Label PROVED / COMPUTER-ASSISTED (what is checked, range) / NUMERICAL.
No novelty claim beyond "not found in the sources listed". State that you are an AI system and that no human has
checked the answer.
