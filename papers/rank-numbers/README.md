# Rank numbers of multiset-partition posets

Read [paper.md](paper.md). It is GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

## Status: read this first

- **Everything here was produced by AI systems. No human has verified any proof or computation.**
- **Nothing has been checked in Lean** or any other proof assistant.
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

**Lean (added after the paper was written).** `../../lean/RankNumbers.lean` now machine-checks the definitions and a few basic statements used here (Stirling and partition cases, Proposition 2.3, a Dirichlet-convolution form of Theorem 2.4, the failure at p^4, and W_1W_3 ≤ W_2²). The paper's text still says that nothing is formalized; none of its log-concavity theorems is.

`../../lean/RankNumbers2.lean` (same day) further machine-checks Lemma 3.1 (log-concavity part; the interval-support part with the band condition as a hypothesis) and the cases β = (2), (3), (4) of the certified preservation, i.e. log-concavity of (2,1^j), (3,1^j) and (4,1^j), j ≥ 1. Everything else in the paper remains unformalized.

`../../lean/RankNumbers3.lean` (same day) adds the positivity part of Lemma 2.5, Theorem 4.1 (by a different, direct proof) with its KP consequences, interval support, and the kernel (2,2). Not in Lean: Proposition 4.2, the degree statement of Lemma 2.5, all other kernels, Sections on the ends of the row and on many colours.

`../../lean/RankNumbers4.lean` (same day) adds Proposition 4.2, Theorem 6.2 with the exact exception list at the top end (by a different proof of the W_{n−2} formula), and the kernel (5). Theorem 7.1 is transcribed there as a definition only, without proof. While formalizing, no statement of the paper was found to be false or ambiguous; this covers only the statements listed in `../../lean/README.md`.

`../../lean/RankNumbersMany.lean` (same day, later) proves Theorem 7.1 in Lean (`manyColours`), by a direct counting argument in place of (6.3); this supersedes the sentence above that it is transcribed without proof.
