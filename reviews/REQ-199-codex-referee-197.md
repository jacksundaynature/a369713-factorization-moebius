# REQ-199: Referee report on ANS-197 (sign alternation of the Möbius function of V_λ)

Answer file: `ANS-199-codex-referee-197.md`. Work folder: `research/codex/REQ-199` (write only there; do NOT read or
reuse programs in `research/codex/REQ-197` — write independent ones).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs may run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

You are an adversarial referee. Read `research/reviews/ANS-197-codex-moebius-sign-alternation.md` in full, with its
inputs `ANS-190-…`, `ANS-193-…`, and (as an explicitly flagged dependency) `ANS-194-…` with referee `ANS-195-…`.

Check and try to break every PROVED claim, and independently recompute the finite inputs:
1. Simple colours: (A) and (B) preserved in both directions, strict versions; formula (4) for μ(0̂,v) with a marked
   block; (C⁺) always holds with a simple colour (formula (6); compare with Mirzavaziri–Yaqubi arXiv:2611.18194).
   Test (2), (4), (6) exhaustively on V_(2,2,1), V_(3,2,1), V_(4,1), V_(3,3,1), V_(2,2,1,1), V_(5,1,1).
2. One colour: "(A) holds exactly for n ≤ 19, (B) for every n, (C) exactly for n ≤ 21". Recompute all interval
   Möbius values for n ≤ 22 (further if feasible); give the first failing interval for (A) at n = 20 and for (C) at
   n = 22 explicitly. Check the PROOF that (B) holds for all n and that failures persist for all larger n (heredity
   for (A) by Lemma 1; for (C) what argument is used, since (C) is said not to be hereditary?). Compare with
   Ziegler 1986 (Möbius function does not alternate in sign; non-CM for n ≥ 19): is the threshold 20 for (A)
   consistent with the classical example?
3. The lists F_A (eight shapes) and F_B (six shapes) for at most four repeated colours: recompute minimal
   obstructions over all core shapes of mass ≤ 12 (13 if feasible) and two-colour cores of mass ≤ 20; verify each
   witness interval and μ value; verify minimality; check the finiteness argument for the unrestricted minimal
   obstruction sets and the stated reduction to the remaining infinite families.
4. Strict (A), (B): hold exactly when the core is empty or (2) — check proof.
5. (C) for two colours, 2 ≤ b ≤ 7: recheck the table against the two-colour Möbius generating functions in
   `research/public/a369713-factorization-moebius/README.md`.
6. "Each of the six minimal rational-CM obstructions satisfies (A)": recompute.

Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTION / GAP / WRONG (counterexample). English Markdown,
summary table first. State that you are an AI system and that no human has checked the report.
