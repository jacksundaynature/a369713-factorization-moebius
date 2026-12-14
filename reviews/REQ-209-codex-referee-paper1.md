# REQ-209: Adversarial referee report on paper 1 (CM and shellability classification)

Answer file: `research/reviews/ANS-209-codex-referee-paper1.md`. Work folder: `research/codex/REQ-209` (write only
there). No Lean. Do not use `pgrep`; if `nice` is refused run without it; keep runs under ~30 minutes and 4 GB.
Do not fetch MathOverflow or Stack Exchange pages. Take as much time as needed.

You are the referee for a journal with high standards. Read ONLY the manuscript
`research/codex/REQ-207/paper.md` and its supplied `certificates/`, `verify/` (do NOT read the reports in
`research/reviews/` or `inconsistencies.md` until you have finished your own check of each proof; you may consult
them at the end only to report discrepancies). The paper must stand on its own.

Report on:
A. Correctness, proof by proof (Lemma 4.1 containment; Lemmas 4.2–4.3 and Proposition 4.4 detachment on arbitrary
   intervals, fixed-block case, homotopy version, low ranks and empty complexes; §5 in full — the grouping/bipartite
   switch lemma, Lemma 5.4 (quotient-space fibre argument), Lemma 5.5 (equivariant cancellation, links), the
   induction, the annihilator bound 2^m; §6.1 RAO preservation, §6.2 shellability preservation, heredity to
   intervals; every case analysis completing Theorems A, B, C). For each: CORRECT / CORRECT BUT INCOMPLETELY WRITTEN
   (say what must be added) / GAP / WRONG. Re-derive; test doubtful statements by small computations.
B. Statements of the finite Propositions vs. what the supplied verifier actually checks: is each "computer-assisted"
   Proposition fully covered by a supplied, checkable certificate? Where the paper's claim is stronger than what
   `verify/verify.py` (and the supplementary checkers) establish, say so precisely (e.g. homotopy-CM needs simple
   connectivity; "every odd characteristic" needs integral, not mod-1009, information; non-existence of RAO/RCO).
   Run the verifiers.
C. Overclaiming and honesty: every sentence about novelty, prior work, "independent", "proved". In particular
   §1.1 says a criterion in Babson–Hersh (their Proposition 5.1, hook Möbius vanishing) is contradicted by (4,1):
   CHECK THIS against the accessible text of Babson–Hersh (arXiv math/0311265) — exact statement, conventions
   (which poset: quotient complex vs orbit poset; which Möbius function), and whether the alleged contradiction is
   real. If it is not clearly real, the sentence must go. Check every other description of a cited source the same
   way; mark each reference "verified against accessible text" / "could not verify".
D. Self-containedness and exposition: undefined notation, forward references, statements used before proved,
   numbering errors, inconsistent conventions, places where a combinatorialist would be lost; whether the length
   is justified; what to cut.
E. Rendering: GitHub Markdown math pitfalls (underscores/asterisks inside `$…$` being eaten, `\tag` usage, `|` inside
   table cells with math, `\\` in inline math, unsupported macros, lines starting with `$$` inside lists, etc.).
   List concrete line numbers.
F. A prioritized list of REQUIRED changes (numbered, each actionable) and of optional improvements, and a
   recommendation: publish as is / minor revision / major revision / reject, with reasons.

English Markdown, summary table first. State that you are an AI system, that you are another run of the same model
family as the author, and that no human has checked the report.
