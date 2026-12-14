# REQ-210: Revise paper 1 according to the referee report ANS-209

Work folder: `research/codex/REQ-210` (write only there). Answer file:
`research/reviews/ANS-210-codex-paper1-revision.md`. No Lean. Do not use `pgrep`; if `nice` is refused run without it;
keep runs under 4 GB. Do not fetch MathOverflow or Stack Exchange pages. Quality over speed.

You are the author. Copy the whole folder `research/codex/REQ-207/` (paper.md, certificates/, verify/, manifests,
shape_table.md, …) into `research/codex/REQ-210/` and revise there. Read the referee report
`research/reviews/ANS-209-codex-referee-paper1.md` in full (sections A–F).

## Do
1. Implement ALL eight required changes of section F, and every item marked "CORRECT BUT INCOMPLETELY WRITTEN" in
   sections A–B (add the missing argument in full; do not merely assert). Implement the optional improvements too
   unless one is harmful; in particular: make `verify/verify.py` assert the complete homology dictionaries if this
   keeps it small and readable (it may grow moderately beyond 400 lines; keep it one plain dependency-free file),
   and add ONE top-level script `verify/run_all.sh` (or `run_all.py`) that runs the core verifier and every
   supplementary checker and prints a single consolidated PASS/FAIL summary with timings.
2. Babson–Hersh (required change 4): keep it factual and modest. State exactly which accessible version was
   consulted (arXiv identifier and version if known), quote the criterion as you read it, give the short explicit
   incidence computation of μ at (4,1), and say: "under our reading of the statement the two disagree; we may be
   misreading a convention; the qualitative theorem of that paper is not affected". Nothing stronger.
3. [K26] Krstic (required change 8): the manuscript and data were read from a local copy of the Zenodo record
   (DOI 10.5281/zenodo.24662811); say exactly that ("we read the source files of the Zenodo record; the referee
   run could not retrieve it"), keep attributions to what was read, and do not attribute anything not read.
4. Move internal history that a reader does not need (report numbers, byte counts, alternative audits) out of the
   main text into a short `SUPPLEMENT.md` in the same folder; the paper must read as a paper. Keep Section
   "Provenance and reliability" in the paper, updated: it must now say that the manuscript received one adversarial
   AI referee report (same model family; recommendation "minor revision"; all required changes listed with how each
   was addressed), and still say plainly that no human has verified anything.
5. Rendering: fix every table row containing `|` inside math (use `\mid` / `\vert`), check every `$…$` containing
   `_` or `*` that Markdown could eat (GitHub is mostly safe inside `$…$`, but `$a_i$ … $b_j$` with `*` can break:
   prefer `\ast`), `\tag` placement, and displays inside lists. Add a short line at the top: "Rendering note: this
   file uses GitHub-flavoured Markdown with MathJax."
6. Add at the very top, right under the author line, a three-line plain-language status box:
   what is claimed; what is machine-checked (Lean) vs computer-assisted vs paper proof; "no human verification".
7. Re-run every verifier after your changes and record the outputs in `verification_summary.txt`.
8. No local absolute paths, user names or e-mail addresses anywhere in the folder (grep before finishing).

## Do not
Do not weaken or strengthen Theorems A, B, C unless a required change forces it (then say so loudly). Do not add
novelty claims. Do not delete the open problems or the limitations.

## Answer (≤ 60 lines)
A response-to-referee table: each required change and each "incompletely written" item → what was done → where
(section/line). Any theorem statement that changed. Verifier summary (PASS/FAIL, time). Final line counts and SHA-256
of paper.md. State that you are an AI system.
