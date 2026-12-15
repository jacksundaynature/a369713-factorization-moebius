# Rank numbers of multiset-partition posets

Read [paper.md](paper.md). It is GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

## Status: read this first

- **Everything here was produced by AI systems. No human has verified any proof or computation.**
- **Part of the paper was later machine-checked in Lean** (paper Section 12, added afterwards; refereed once by an AI of the same model family, which read the Lean sources without compiling them): Propositions 2.3 and 4.2, Lemma 3.1, Theorem 4.1, Theorem 2.4 in convolution form, five of the certified kernels ((2), (3), (4), (5), (2,2)), $W_1W_3\le W_2^2$, Theorem 6.2 and Theorem 7.1. Everything else, in particular all other certified kernels, Theorems 6.3 and 6.4, Theorem 8.1 beyond its statements at $k=n-1$, and Proposition 2.2, is **not** in Lean.
- The results come from seven internal reports: research reports by OpenAI Codex (ANS-191, ANS-201) and Anthropic Claude (ANS-218, ANS-222), and referee reports by Codex (ANS-212, a separate run) and Claude (ANS-220, ANS-224, same model family as the Claude author). Every source result was refereed once by an AI. The referees found no false theorem; they did find one false conjecture (ANS-212), an unsound implementation of a bound and an unproved negative claim (ANS-224), and these corrections are carried into the paper (Section 15 of the paper, `inconsistencies.md`).
- The consolidated manuscript and the verifier were written by Anthropic Claude. **The manuscript was refereed once (ANS-227), by Anthropic Claude, the same model family as the author: MINOR REVISION, no statement found wrong.** This is version 2. Theorem 8.1(b), new in this manuscript, was checked only by that referee.

| Required change (ANS-227) | Response in version 2 |
|---|---|
| M1 certificate normalization $L^2$, range of $I$ | Section 5.1 |
| M2 engine uses the majorant (6.5) at $M$ (the value at $M$ would be unsound) | Section 6.4, verifier docstring |
| M3 $k=n-1$ is proved; exceptions at $n-1$, $n-3$ are infinite families | Abstract, status block |
| M4 "138 cores" are 138 shapes; converse made computer-assisted | Proposition 3.2(b), Sections 13.1, 14, verifier |
| M5 [G10] = Griffiths–Mező, on the rows $(a,1^j)$: full text read, formulas only, no log-concavity; [S20] article number | Sections 1.2, 5.2, references; verifier checks its recurrence |
| M6 Theorem 8.1(b): $r\ge1$, "upper half" defined | Section 8 |
| M7 companion links | relative to the published layout `papers/rank-numbers/` |

Details: Section 15.1 of the paper.
- **Novelty is not established.** Bounded web searches found no prior log-concavity or unimodality theorem for these rows, but several related papers were read only at abstract level (Wang–Yeh on LC-positivity, Sprittulla on unordered factorizations with $k$ parts). The rows $(a,1^j)$ and formulas for them are known from Griffiths–Mező (2010), whose full text was read: it states no log-concavity result. The unrefereed preprint arXiv:2610.14084 (unimodality of $p(n,k)$ for every $n$) was not audited and is not used.

## What is claimed

Let $W_k(\lambda)$ be the number of partitions of the multiset $\lambda$ into $k$ blocks.

| Statement | Kind of evidence |
|---|---|
| Kernel identity $W_k(\beta,1^j)=\sum_r S(j,r)K_\beta(k,r)$ | proof |
| A kernel condition (WY) implies preservation of log-concavity with interval support; interval support and exclusion of index 0 are necessary | proof (one computed converse, labelled) |
| $K_{(\beta,1)}=K_\beta K_{(1)}$; fails for repeated colours | proof |
| (WY) for every core of mass at most 22 and every $(a)$, $a\le120$; hence $W_\bullet(\lambda)$ is log-concave whenever $\lambda$ has a simple colour and its core has mass at most 22 or is $(a)$, $a\le120$ | computer-assisted, recomputed by the verifier ($(a)$ with $81\le a\le120$ in full mode only) |
| $W_2^2\ge W_1W_3$ for every shape; formula for the last interior determinant | proof |
| Log-concavity at $k=3,4,5,6$ and $k=n-2,n-3$ for every shape, with complete exception lists | computer-assisted, recomputed |
| Log-concavity at a fixed $k$ once the number of colours is at least an explicit $d_0(k)$ | proof (no computer) |
| Failures of log-concavity: one colour $n\ge4$; $(a,b)$ with $a,b\ge4$; exact upper-half positions for one colour; complete one-colour list for $n\le2000$ | proof / computer-assisted, recomputed |
| Unimodality of every row; the log-concavity classification; kernel preservation for every core | **conjectures**, with computational evidence |

## Three kinds of evidence

1. **Proof**: a complete argument in the paper. The verifier only performs sanity checks of the identities involved.
2. **Computer-assisted, recomputed**: a proof whose finite part the bundled verifier recomputes from scratch, in exact arithmetic, without importing any source program. Section 13.1 of the paper lists each check and its mode. Files in `certificates/` are expected values only; they are compared, never trusted.
3. **Computation only**: searches from the source reports quoted as evidence and never used as premises. They are **not** recomputed here (mass-40 scan, two-colour scans beyond $a,b\le100$ including a floating-point scan to 200, family scans; Section 13.3 of the paper).

## Reproducing

```sh
python3 verify/run_all.py          # fast mode (default), under ten minutes
python3 verify/run_all.py --full   # every check, larger ranges
python3 verify/verify.py <check> [--full]   # one check
```

Python 3 standard library only; peak memory well below 4 GB.

| Mode | Runs | Does not run |
|---|---|---|
| fast | every check; `rows` to mass 22, `twocolour` to $a,b\le50$, `wy_onecolour` to $a\le80$ | the larger ranges below |
| `--full` | every check; `rows` to mass 30, `twocolour` to 100, `wy_onecolour` to $a\le120$ | nothing |

Fast mode therefore does **not** verify Theorem 5.1 for the one-colour cores $(a)$ with $81\le a\le120$; that part needs `--full`. The summary line of each check records its mode.

Recorded runs (this machine, Python 3.9.6): see `verification_summary.txt` (fast) and `verification_summary_full.txt` (full), and Section 13.4 of the paper.

## Files

- `paper.md`: the paper.
- `verify/verify.py`: the verifier (one file); `verify/run_all.py`: the runner.
- `certificates/`: expected values (`expected.json`), prefix-count records of the source computations (`wy_records.json`), hashes of the source coefficient tables (`top_hashes.json`); `certificate_manifest.json` records sizes and SHA-256.
- `inconsistencies.md`: reconciliation with the source reports.
- `verification_summary.txt`, `verification_summary_full.txt`: recorded runs.

## After the second-round review

The changes of version 2 were re-reviewed once by an AI (Anthropic Claude, the same model family as the author; `../../reviews/ANS-229-claude-rereview-paper3.md`), which recommended acceptance after eight listed trivial replacements. The coordinator applied exactly those replacements (three in `paper.md` plus one optional rendering fix, one comment in `verify/verify.py`, three in `inconsistencies.md`) and nothing else, then ran the fast verifier on this exact folder on 2026-12-15: 10 of 10 checks PASS, 351 seconds. No human has reviewed anything here.

The coordinator also ran the full verifier (`python3 verify/run_all.py --full`) on this exact folder on 2026-12-15: 10 of 10 checks PASS, 1,171 seconds, peak memory 124,747,776 bytes (output in `verification_summary_full.txt`).

## Lean (added after the paper was written)

Two Lean 4 files of this repository machine-check part of the paper: `../../lean/RankNumbers4.lean` (3,835 lines; it contains `RankNumbers.lean`, `RankNumbers2.lean` and `RankNumbers3.lean` unchanged as its first lines) and `../../lean/RankNumbersMany.lean` (844 lines, self-contained). Both were written by an AI system (Anthropic Claude) and recompiled once by the coordinator on 2026-12-15 (exit code 0, only the standard axioms `propext`, `Classical.choice`, `Quot.sound`). No human has read them. Their statements are reproduced verbatim in `../../lean/README.md`.

- **In Lean:**
  - Proposition 2.3.
  - Theorem 2.4, with the kernel in Dirichlet-convolution form. The binomial form is proved only for prime powers and for $p^2q^2$.
  - The positivity part of Lemma 2.5.
  - Lemma 3.1, for $\mathbb N$-valued sequences.
  - Theorem 4.1, by a different, direct proof, with its $\mathrm{KP}$ consequences.
  - Proposition 4.2.
  - Log-concavity of the Stirling rows.
  - The kernels (2), (3), (4), (5) and (2,2), with their row corollaries.
  - $W_1W_3\le W_2^2$.
  - Lemma 6.3a, Theorem 6.2 and the exact exception list at $k=n-1$; the $W_{n-2}$ formula by a different proof; the hypotheses (paper Section 12) also cover $n=2$.
  - Theorem 7.1 (`manyColours`), by direct counting without Proposition 2.2.
  - The failure at $p^4$.
- **Not in Lean:**
  - Propositions 2.1, 2.2 and 3.2.
  - The degree part, and part 3 as stated, of Lemma 2.5.
  - All other certified kernels (mass at most 22, and $(a)$ for $6\le a\le120$).
  - Theorems 6.3 and 6.4 and Corollary 6.5.
  - Strictness in Theorem 6.1.
  - Theorem 8.1, beyond the failures at $k=n-1$.
  - The bounds (6.3)–(6.5), and unimodality in Corollary 5.2.
  - Section 10.
  - All conjectures.

The full correspondence table, with the declaration names, the exact scope of each, and how each differs from the paper, is Section 12 of the paper. While formalizing, no statement of the paper was found to be false or ambiguous, within the formalized scope. Section 12 was refereed once by an AI of the same model family, which read the Lean sources without compiling them (ANS-232).

Section 12 (Lean) was added on 2026-12-15 (ANS-231) and refereed once (ANS-232); the coordinator applied the 15 replacements of ANS-232 and updated the review-status sentences. The fast verifier was run by the author on the revised text before those replacements (10/10 PASS, 349.8 s); the replacements touch prose only.

Added later on 2026-12-15, not yet in the table of Section 12: `../../lean/RankNumbersEnds.lean` machine-checks strictness in Theorem 6.1, the eight exceptions of Theorem 6.4, and the one-colour case of Theorem 6.3(2).
