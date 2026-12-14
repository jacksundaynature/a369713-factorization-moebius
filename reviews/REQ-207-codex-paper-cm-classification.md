# REQ-207: Write paper 1 — "Cohen–Macaulay and shellable posets of multiset partitions: a complete classification"

Work folder: `research/codex/REQ-207` (write only there). Answer file (short report):
`research/reviews/ANS-207-codex-paper-cm-classification.md`. Main deliverable: `research/codex/REQ-207/paper.md`.
No Lean runs (another job is using Lean). Do not use `pgrep`; if `nice` is refused run without it; keep runs under
4 GB. Do not fetch MathOverflow or Stack Exchange pages. Take as much time as you need: quality over speed.

## What this is
The coordinator will publish a self-contained research paper on GitHub (Markdown with LaTeX math, which GitHub
renders; no LaTeX toolchain is installed, so do NOT produce .tex). It consolidates results that currently live in
scattered reports. A reader — a working combinatorialist — must be able to check every proof from the paper alone,
without opening the reports. You are the author. A separate adversarial referee will read the result.

## Sources (all in `research/reviews/`; treat them as drafts that may contain errors or mismatched conventions)
- `ANS-190-…` + referee `ANS-193-…`: CM classification over Z / F_2 / homotopy; Lemma 1 (containment ⇒ lower
  interval), Lemma 2 (simple colour preserves CM), interval description, five obstruction intervals, positive
  maxima (14), (7,3), (3,3,3).
- `ANS-194-…` + referee `ANS-195-…` (with its correction): Z[1/2]-CM for all (2^m,1^k); rational / odd-characteristic
  classification.
- `ANS-196-…` + referee `ANS-198-…`: shellability ⟺ CM; CL-shellability; RAO preserved by simple colours;
  (3,3,3) shellable but not CL in either direction; one colour n = 11..14.
- `ANS-183-…` + `ANS-184-…`: pointed (simple-colour) intervals, detachment, wedge of spheres — needed for Lemma 2.
- `ANS-202-…` + `ANS-203-…`: covers = merges; rank-two / rank-three interval types; the two-hexagon interval;
  connectivity of rank-three intervals (use only what the paper needs).
- Lean: `research/public/a369713-factorization-moebius/lean/FactorizationOrder2.lean` and `lean/README.md`
  (machine-checked: covers = elementary merges; gradedness; `containmentOrderIso` = Lemma 1 in number language;
  its compatibility with the interval Möbius function; rank-two intervals have 1..6 middle elements).
- Prior work as described in `research/public/a369713-factorization-moebius/README.md` (section "Prior work") and in
  the literature sections of ANS-190, ANS-193, ANS-196. Krstic's manuscript and data:
  `research/claude/REQ-145/fetched/`.

## Required content of `paper.md`
0. Title; an author line reading exactly "Produced by AI systems (OpenAI Codex as author and referee, Anthropic
   Claude as coordinator); see Section 'Provenance and reliability'"; date 2026-12-14; abstract (≤ 200 words).
1. Introduction: the poset V_λ (= Π_n/S_λ, = factorization poset of an integer), what was known (cite precisely,
   with what each source proves and does NOT prove), statement of the main theorems, and an honest novelty
   paragraph: "we did not find these classifications in the literature we could access; we could NOT obtain the
   full text of Ziegler (1986) and therefore cannot exclude that the one-colour threshold n ≤ 14 is stated there;
   secondary sources (Hibi 1987; Babson–Hersh; Hersh–Kleinberg) quote only non-CM for n ≥ 19 and shellability for
   n ≤ 10". No stronger claim anywhere in the paper.
2. Preliminaries, with ONE consistent set of conventions (order direction, rank, "core", containment ⪯, reduced
   homology conventions for empty complexes, definitions of CM over a ring, homotopy-CM, shellable, CL-shellable,
   recursive atom ordering). Add a table "notation in this paper vs. notation in the reports".
3. Structure of intervals (the correct description; state explicitly the two tempting false statements — lower
   intervals are products; upper intervals depend only on block multiplicities — with the counterexamples).
4. Main Theorem A (Z, F_2, homotopy-CM): full statement and complete proof: Lemma 1, Lemma 2 (complete proof of the
   detachment/closure argument on arbitrary intervals, including the fixed-block case and the homotopy version),
   the finite inputs stated as explicit, checkable Propositions (each obstruction interval with its f-vector,
   boundary ranks, Smith factors; each positive maximum with interval counts and what exactly was certified,
   including the simple-connectivity certificates), and the case analysis.
5. Main Theorem B (Q and odd characteristic): complete proof of the Z[1/2] theorem for (2^m,1^k) (bipartite
   switches, the two quotient comparisons, transfer, induction) with the referee's correction incorporated, the six
   obstructions, the positive maxima, the case analysis.
6. Main Theorem C (shellability and CL-shellability): complete proofs of the simple-colour preservation of RAO and
   of shellability, heredity, the finite certificates as Propositions, the (3,3,3) phenomenon, one colour
   n ≤ 14.
7. Corollaries and remarks: the one-colour case spelled out; a table of all shapes with n ≤ 10 and their status
   (CM over Z / over Q / shellable / CL); whole proper part a wedge of spheres but poset not CM ((8,2), (4,4,1)).
8. Computational certificates: for every finite input, what the certificate is, how large, how it was produced,
   how it was independently re-checked (author run vs referee run), and where it lives. Refer to files as
   `certificates/<name>` and `verify/<script>` relative to the paper folder (the coordinator will populate these
   from a parallel job, REQ-208, which builds a small standalone verifier); list in an appendix table exactly which
   certificate each Proposition depends on, so the coordinator can match them.
9. Machine-checked part (Lean): exactly which statements of the paper are formalized (give the Lean names and the
   correspondence number-language ↔ shape-language), and a clear statement that the topological theorems are NOT
   formalized.
10. Open problems (precise): the global classification K′ (clean shapes), EL-shellability, dual CL with simple
    colours, anything the sources leave open.
11. Provenance and reliability (mandatory, prominent, plain): all mathematics, proofs, programs and referee reports
    were produced by AI systems; no human has verified any proof or computation; the "referee" was another run of
    the same model family and is not independent in the usual sense; list the two errors made by the coordinator's
    original conjectures and how they were caught; list every correction made by referees; say what a human
    reader should check first (the three or four most delicate steps, named).
12. References (full bibliographic data; mark each as "full text read", "abstract / secondary source only").

## Process requirements
- BEFORE writing, make `research/codex/REQ-207/inconsistencies.md`: every place where two sources disagree in
  convention or statement, every step a source asserts without proof, every finite input whose two computations
  (author/referee) are not literally the same quantity. Resolve each in the paper, or flag it in Section 11.
- Re-derive every proof rather than transcribing; if a step does not go through, do not paper over it: fix it, or
  weaken the theorem and say so in the report. You may run small computations to settle doubts.
- No sentence may claim more than is proved. Finite inputs are "computer-assisted" and must be labelled so in the
  statement of each theorem that depends on them.
- Length: as long as needed for completeness (expect 25–50 pages equivalent). Number theorems, equations and
  sections; use GitHub-compatible math (`$…$`, `$$…$$`; avoid macros GitHub's MathJax lacks; no `\tag` inside
  aligned environments that GitHub mis-renders — prefer simple `$$ … \tag{n} $$`).
- No local absolute paths, user names or e-mail addresses anywhere.

## Report (answer file, ≤ 60 lines)
What the paper proves (theorem list), every place where you had to change/repair/weaken a source statement, the
contents of `inconsistencies.md` in brief, what remains delicate. State that you are an AI system.
