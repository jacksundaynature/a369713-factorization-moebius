# Order structure and Möbius sign alternation

Read [paper.md](paper.md). It is GitHub-flavoured Markdown with MathJax, and displays use `math` fences.

## Status: read this first

- **Everything here was produced by AI systems. No human has verified any proof or computation.**
- OpenAI Codex wrote the first version of the manuscript, the verifier and the certificates.
- Anthropic Claude (model Opus 5.5) wrote one adversarial referee report on that version and recommended minor revision. Claude belongs to a model family different from Codex.
- Claude then made this revision. A second-round AI review of the changes (Claude, the same model family as the reviser) recommended acceptance after trivial edits; no human has reviewed it. The coordinator applied that review's six listed replacements and nothing else.
- The coordinator, also Claude, recompiled the Lean files. Section 10 now cites the fifth stage, `FactorizationOrder5.lean` and the self-contained `FactorizationOrder5_p16.lean`, written by Claude; the coordinator recompiled each once on 2026-12-15 (exit code 0, standard axioms only). They supersede `FactorizationOrder4.lean`, which needs more than 6 GB of memory to compile as a whole. The fifth stage adds the one-colour failures at p^20 (all intervals) and p^22 (upper intervals), all-interval alternation for p^k with k ≤ 16, the divisor corollaries of the (5,5) and (5,4,4,2) obstructions, the characteristic polynomial of p^3 q, and rank-two intervals of every width one to six. It does **not** formalize p^17 to p^19 or the positive side of the upper-interval condition. No Lean was run for this manuscript.
- **Novelty is not established.** We have not obtained Ziegler's full text (JCTA 42, 1986). The mass-nineteen two-hexagon example and the one-colour connectivity threshold are very probably his. The one-colour (A) threshold nineteen/twenty is at risk of being there too. A public author-hosted scan exists, and a human should read it.
- The coordinator ran the full verifier (`python3 verify/run_all.py --full`) once on 2026-12-15 on this folder as it was then (with the first appendix, before Appendix B): 23 of 23 checks PASS, 2,300.3 seconds, peak memory 2,617,212,928 bytes (output in `verification_summary_full.txt`).
- Rendering was checked at source level only.
- **Appendix (added 2026-12-15).** The paper now ends with an appendix on the classification of (A) beyond four repeated colours. The original extension report is by OpenAI Codex, and it was refereed by a separate Codex run; the reduction results for the four infinite families are by Claude and were refereed by Claude; one note on failed approaches is unrefereed. The appendix was written by Claude and was refereed once by an AI (Claude, the same model family as its writer), which recommended acceptance after trivial edits; those edits were applied by the coordinator. This is not independent or human review. No result of the main text depends on it. Its large computer audits were recomputed by the AI referee but are **not** replayed by the bundled verifier.
- **Appendix B (added 2026-12-24, version 2).** It concerns the size of the Möbius numbers for two colours. The results are from two reports by OpenAI Codex, each refereed once by Claude. Claude wrote the appendix and its program; a separate run of Codex refereed the text once and asked for one change of wording, which was made. This is not independent or human review. Nothing in it is in Lean. “The appendix” in the other items of this file means the first one.

## What is claimed

- Complete classifications of latticehood and of integral splitting of the characteristic polynomial.
- Global and total diamond classifications.
- Six rank-two and exactly 1,421 rank-three interval types.
- The disconnected rank-three classification.
- The one-colour (A)/(B)/(C) thresholds.
- Eight minimal (A) obstructions for at most four repeated colours.
- Appendix: the same eight obstructions for at most five repeated colours or core mass at most 14 (computer-assisted; the large audits are not replayed here), a Möbius fibre-sum identity, finitely many normal-form templates, an exact Burnside correction, and reductions of the remaining four families (7,2^m), (6,4,2^m), (5,4,3,2^m), (4,4,4,2^m).
- Appendix B: for two colours, taking absolute values term by term in the recurrence of ANS-120, and iterating, gives no exponential bound for the Möbius number; the absolute mass L of the inverse coefficients satisfies L(a,b) ≤ M(a,b) ≤ L(2a+b,a+2b), where M is the absolute mass of the upper Möbius column; log L ≤ (4/9) n log n + O(n) with n = a+b. Whether the Möbius numbers are exponentially bounded remains open.

Unrestricted (A) remains open.

## Main change in the revision

The referee found a written gap in the rank-three reduction (paper, Section 5.1). The revision makes three changes there:

- It replaces the gap by full proofs: Lemma 5.2A (interval presentation), the expanded Lemma 5.2, and Lemma 5.2B (signature transfer).
- It adds the missing comparison of a pair with its complementary triple in profile (3,2), and reruns the closure test and the census. The signatures rose from 406 to 659 and the configurations from 37,773 to 57,309. The type count is unchanged at 1,421.
- It adds bounded computer tests of the reduction (`rank3_reduction`). These are evidence, not proof.

The response to every required change is tabulated in Section 12 of the paper.

## Reproducing the finite checks

```sh
python3 verify/run_all.py          # fast mode (default)
python3 verify/run_all.py --full   # every check
```

| Mode | What it runs | What it does NOT run |
|---|---|---|
| fast (default) | Every finite premise of the paper except the three largest positive maxima, plus the bounded rank-three tests at the smaller range and the five appendix checks `extension_*` | `positive_6_4_2_2`, `positive_5_4_3_2`, `positive_4_4_4_2`, `rank3_reduction_full` |
| `--full` | Every check | nothing |

Fast mode lists the omitted checks as NOT RUN. It never counts them as passed. Fast mode therefore does **not** verify Proposition 7.3 for (6,4,2,2), (5,4,3,2) and (4,4,4,2), on which Theorem 7.5 depends.

**Recorded runs (Python 3.9.6, 2026-12-15, by the reviser).**

- Fast mode: 14 of 18 checks ran, all PASS, in 232 seconds. Peak memory was 0.15 GB. The output is in `verification_summary.txt`.
- Full mode was **not** run as one command. Its estimated time, about 37 minutes, was over the budget.
- After the appendix was added (Python 3.9.6, 2026-12-15, by the appendix author): fast mode ran 19 of 23 checks, all PASS, in 260.38 seconds, peak 152,371,200 bytes; the output was appended to `verification_summary.txt`. Full mode has not been rerun since then; the coordinator's full run above covers the 18 checks that existed before the appendix.
- The four full-only checks were each run individually and all PASS: `positive_6_4_2_2` (341 s), `positive_5_4_3_2` (886 s, 2.11 GB), `positive_4_4_4_2` (338 s, 2.61 GB) and `rank3_reduction_full` (398 s). The output is in `verification_full_only_individual.txt`.

The checks for Appendix B are separate and are not run by `run_all.py`:

```sh
python3 verify/verify_absolute.py
```

The expected output is `verify/verify_absolute.out`; its last line is `ALL OK`.

Python 3.10 or later is faster, because it has `int.bit_count`. Python 3.9 uses a slower fallback. Only the standard library is used, and the core verifier is the single file `verify/verify.py`. Fast mode writes `verification_summary.txt`; full mode writes `verification_summary_full.txt`.

## Files

- `paper.md`: the paper.
- `certificates/`: exact endpoints, the appendix inputs and expected results (`extension.json`), expected counts, equality-pattern representatives (`patterns5.json` was regenerated in revision), and the rank-three catalogue. `certificate_manifest.json` records sizes and SHA-256 values.
- `verify/`: the verifier and the runner; `verify_absolute.py` and its output, for Appendix B.
- `inconsistencies.md`: the reconciliation with the source reports, and the changes made in revision (items 24–28).
