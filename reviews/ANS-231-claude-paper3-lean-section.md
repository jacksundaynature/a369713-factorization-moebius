# ANS-231: paper 3 (rank numbers): Lean section added

**Provenance.** Written by Anthropic Claude. No human has checked this. The Lean files were not compiled by me; the coordinator's single recompilation (2026-12-15, exit code 0, standard axioms only) is quoted. The new section has not been refereed.

Working copy: `claude/REQ-231/rank-numbers/`, copied from `public/a369713-factorization-moebius/papers/rank-numbers/`. The public folder was not changed (`git status` on it is clean). No theorem, proof or number of the paper was changed.

## 1. Old → new

| Place | Old | New |
|---|---|---|
| Status block, "Evidence" (line 8) | "**Nothing in this paper has been checked in Lean.**" | "**Part of the paper was later machine-checked in Lean** (Section 12, added afterwards and not refereed): Propositions 2.3 and 4.2, Lemma 3.1, Theorem 4.1, the kernel identity in convolution form, the cases (2),(3),(4),(5),(2,2) of Theorem 5.1 and Corollary 5.2, $W_1W_3\le W_2^2$, Theorem 6.2 and Theorem 7.1. The computer-assisted theorems beyond these cases (all other certified cores, Theorems 6.3 and 6.4) and Theorem 8.1 are **not** in Lean." |
| Abstract, last sentence | "… we record precisely why the available methods stop." | The same, plus: "Some of these statements were afterwards machine-checked in Lean (Section 12), among them the preservation lemma, the composition theorem, the end formula at $k=n-1$, the many-colour theorem and five of the certified kernels; the other certified kernels and the inequalities at $k=3,\ldots,6$ and $k=n-2,n-3$ were not." |
| §1 "Labels" | ends "*Conjecture* is unproved." | adds: "Independently of these labels, Section 12 lists which statements were later machine-checked in Lean and with what scope; a label is not changed by that." |
| §12 | "## 12. Lean" and "**No statement of this paper has been checked in Lean or any other proof assistant.** No Lean process was run …" | "## 12. Machine-checked statements (Lean)". It contains:<br>• the provenance, marked "added after the paper, not refereed, no human has read the files";<br>• a translation paragraph from integers to shapes ($\Omega$ = mass, $\omega$ = colours, `rankKernel` as a Dirichlet convolution, `SeqLogConcave` over $\mathbb N$-valued sequences);<br>• a 12-row table: paper statement → Lean declarations → exact scope and differences;<br>• a "Not formalized" paragraph;<br>• the sentence "no statement of the paper was found to be false or ambiguous, within the formalized scope", and nothing more. |
| §14, before "Note on counts" | — | "*Lean.* Section 12 lists the statements of this table that were later machine-checked in Lean; the column "Kind" refers to the evidence in this paper and is unchanged." |
| §15, first paragraph | "… No human has verified any proof or computation." | adds: "The Lean files of Section 12 were also written by an AI system (Anthropic Claude) after the paper, and were recompiled once by the coordinator; no human has read them, and Section 12 itself has not been refereed." |
| README, Status, bullet 2 | "**Nothing has been checked in Lean** or any other proof assistant." | "**Part of the paper was later machine-checked in Lean** (paper Section 12, added afterwards and not refereed): … Everything else, in particular all other certified kernels, Theorems 6.3, 6.4 and 8.1, and Proposition 2.2, is **not** in Lean." |
| README, end | four paragraphs "**Lean (added after the paper was written).**" … "RankNumbersMany.lean …" plus a superseding sentence | one section "## Lean (added after the paper was written)": the files, the recompilation and "no human", an "In Lean" list and a "Not in Lean" list, a pointer to paper §12, and the sentence "no statement found false or ambiguous, within the formalized scope; Section 12 has not been refereed yet". |

### The table of §12, with scopes

| Paper | Lean (all in `RankNumbers4.lean` except the last-but-one row) | Scope and difference |
|---|---|---|
| Prop. 2.3 | `rankNumber_simple_prime_divisors` (also `rankNumber_mul_prime`, `rankNumber_mul_prime_squarefree`) | as in the paper |
| Thm 2.4 | `rankNumber_kernel_identity` | convolution form of the kernel; binomial form only for $p^e$ (`rankKernel_prime_pow`) and $p^2q^2$ (`rankKernel_prime_sq_mul_prime_sq`) |
| Lemma 2.5 | `rankKernel_pos_iff` | positivity / band only; the degree statement and the exact support of part 3 are not formalized |
| Lemma 3.1 | `kernelApply_logConcave`, `kernelApply_intervalSupport`, `kernelPreserves_of_wy` | $\mathbb N$-valued sequences; interval support of the output via a band hypothesis, or for `rankKernel` via `kernelPreserves_of_wy` |
| Thm 4.1 | `rankKernel_prime_mul`, `kernelOne_wy`, `kernelPreserves_prime_mul`, `kernelPreserves_mul_squarefree`, `kernelPreserves_squarefree` | different proof (divisor sums) |
| Prop. 4.2 | `rankKernel_two_two_column_one`, `rankKernel_two_two_ne_comp` | as in the paper |
| Stirling rows | `rankNumber_squarefree`, `stirlingSecond_row` | proved in the file |
| Kernels (2),(3),(4),(5),(2,2) | the `_wy`, `kernelPreserves_*` and `*_logConcave_intervalSupport` declarations | rows of $(2,1^j)$, $(3,1^j)$, $(2,2,1^j)$ for $j\ge0$; $(4,1^j)$, $(5,1^j)$ for $j\ge1$; only 5 of 1,294 kernels |
| Thm 6.1, inequality | `rankNumber_logConcave_two` | no strictness, no $W_2,W_3$ formulas |
| Thm 6.2 and $k=n-1$ exceptions | `rankNumber_top`, `rankNumber_top_sub_one`, `rankNumber_top_sub_two`, `rankNumber_top_lc_defect`, `rankNumber_top_logConcave_iff`, `rankNumber_top_strict` | different proof of the $W_{n-2}$ formula; hypothesis $\Omega\ge2$ (paper: $n\ge3$) |
| Thm 7.1 | `manyColours : ManyColoursStatement` (`RankNumbersMany.lean`) | without Prop. 2.2; direct counting replaces (6.3); in `RankNumbers4.lean` the statement is a definition only |
| Thm 8.1(a), $n=4$ | `rankNumber_prime_pow_four`, `rankNumber_prime_pow_four_not_logConcave` | only this instance (the general $k=n-1$ failures follow from `rankNumber_top_logConcave_iff`) |

**Not formalized** (stated in §12):
- Propositions 2.1, 2.2 and 3.2.
- The degree part, and part 3, of Lemma 2.5.
- All other cores of Theorem 5.1 and Corollary 5.2 (mass ≤ 22, and $(a)$ for $6\le a\le120$), and the certificate method.
- Theorems 6.3 and 6.4 and Corollary 6.5.
- Strictness in Theorem 6.1.
- Theorem 8.1, beyond the instance above and the $k=n-1$ failures.
- Section 10.
- All conjectures.

## 2. Checks

- **Declaration names.** Every name in the table was grepped as `^(theorem|def) <name>`: each occurs exactly once in `RankNumbers4.lean`, and `manyColours` occurs in `RankNumbersMany.lean`. No `sorry`, `admit` or `axiom` occurs in either file. The statements were compared with the five sections of `lean/README.md` from "RankNumbers.lean" on, including hypotheses: `N.primeFactors.card` is the number of colours in `manyColours`; `M ≠ 1` is required for $p^4$ and $p^5$ but not for $p^2$, $p^3$ and $p^2q^2$; the top-end theorems assume `2 ≤ N.primeFactorsList.length`.
- **Fast verifier** on the working copy (2026-12-15 20:57 JST): **OVERALL PASS, 10 of 10 checks, 349.8 s, peak 129.6 MB**. The audit check passed (manifest, size 232 KB, privacy, Markdown rules). `verification_summary.txt` was rewritten by this run. The status block's "Replay" line still quotes the earlier fast run (346 s), unchanged on purpose because no number was to change; the two runs agree.
- **Local paths and personal names:** the grep found 0 hits in the working copy. Three temporary files were made in the session scratchpad during editing and deleted afterwards. `pgrep` and `ps` were not used.
- **Lines:** `paper.md` 600 → 623, `README.md` 88 → 107.
