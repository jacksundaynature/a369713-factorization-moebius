# Level decompositions of the core recurrence for two-colour factorization posets

Read [paper.md](paper.md) (report AMR-2026-027, version 1, 2026-12-24). It is GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

## Status: read this first

- **Written by AI. No human has checked any proof or computation, and nothing is formalized in Lean.**
- Author: Anthropic Claude. Referee: OpenAI Codex, a different model family. The report ANS-431 accepted the main results and asked for repairs of the exposition; ANS-412 had accepted the results on thin cores before. The repairs are made in the paper. **The revised text received a limited confirmation in ANS-460 of the six points specified there; this was not a full second referee round. The values for $k=9,10$ in Section 7.3 and the programs for them were added after ANS-460 and have not been refereed.**
- **The known region of exponential bounds for $\nu(a,b)$ is not enlarged.** For $\nu(a,b)$ the paper gives only another proof of a weaker estimate inside the known region (Remark 5.4). Whether $\lvert\nu(a,b)\rvert\le A^{a+b}$ remains open.
- Theorem 6.1 limits one method. It is not a lower bound for $\lvert\nu\rvert$.
- Proposition 9.1 is conditional on an unproved assumption and has not been refereed.
- Novelty is not claimed (paper, Section 9.4).

## What is claimed

| Statement | Kind of evidence |
|---|---|
| Between cores of equal level $\Theta'$ the coefficients of the core recurrence factor into tight-matching indicators (Lemma 3.3) | paper proof; refereed by Codex (ANS-431) |
| The inverse of a level matrix has entries $\pm T(X,X')$ with $T\le4^{\Phi(X)-\Phi(X')}$ (Theorem 4.1) | paper proof; refereed by Codex (ANS-431; the thin case in ANS-412) |
| $\lvert\omega(P)\rvert\le(2M(P)^2)^{\Theta'(P)}4^{\Phi(P)}$ for every core (Theorem 5.1) | paper proof; refereed by Codex (ANS-431) |
| $\lvert\omega(P)\rvert\le(2N(a)^2)^j4^{\Phi(P)}$ with $j$ blocks of blue content 2 and all others of blue content 1 (Theorem 5.2, Corollary 5.3) | paper proof; refereed by Codex (ANS-431) |
| The sum of the absolute values of the terms of the level expansion of $\nu(k,k)$ is at least $\exp(\frac13k\log k-O(k))$ (Theorem 6.1) | paper proof, with a theorem of Erdős, Guy and Moon (1975); refereed by Codex (ANS-431) |
| Sizes of that sum, cancellation between level changes (Sections 7.2, 7.3), and the loss factor (Section 9.2) | exact computation in small ranges; ANS-431 independently confirmed $\mathsf A(k,k)$ for $k\le5$; ANS-460 reproduced Section 7.3 for $k\le8$ and $\mathsf A(8,8)$ using the author's programs; $k=9,10$: two programs by the author agree, not checked by the referee |
| A better bound if the base 4 can be lowered (Proposition 9.1) | conditional paper proof; not refereed |

## Reproducing

```sh
cd programs
python3 run_all.py              # all checks, one after another; writes ../output/*.txt
python3 run_all.py lemma_Estar  # a single check
```

Python 3, standard library only, exact integers (floating point only in printed ratios), single-threaded. The recorded run is in `output/`; its running times are in `output/run_log.txt`. The longest check is `sqrt_loss`.

| File in `programs/` | Purpose |
|---|---|
| `core.py` | $\omega$ by the core recurrence, packings by exhaustive search; used by all others except `a2846.py`, `second.py` and the two programs that only read outputs |
| `check_examples.py` | ingredients of Sections 2, 4, 6 and the examples of Section 7.1; one built-in control |
| `thin_trace.py` | Corollary 4.2 |
| `lemma_levelj.py`, `lemma_Estar.py` | Lemmas 3.1 and 3.3 |
| `thmD_check_phi.py`, `selfcheck_P2.py` | formula (5.4) and the bound in Theorem 4.1 |
| `abs_chain.py` | $\mathsf A$, formula (6.1) |
| `signed_levels.py`, `cancellation.py` | Section 7.3; `cancellation.py` reads the output of `signed_levels.py` |
| `graded.py`, `second.py`, `compare_second.py` | Section 7.3 for $3\le k\le10$, with absolute sums: two differently written programs and their comparison. `second.py 6 ctrl1` and `second.py 6 ctrl2` are controls and must give a wrong sum |
| `count_nonzero.py` | second table of Section 7.2 |
| `a2846.py` | $f(n)$, OEIS A002846, for $n\le40$ |
| `sqrt_loss.py` | table of Section 9.2 |
| `lj_ctrl1.py`, `lj_ctrl2.py`, `lE_ctrl.py` | controls with one deliberate error each; they must report mismatches |
| `lemma_split.py` | needed as an import (the function `cthin`). Its own main program checks a formula that the paper does not use; it is not part of `run_all.py` |

The names in the programs are those of the working notes: "Lemma E", "Lemma E*", "Theorem D", "NOTE3". The table in Section 10 of the paper translates them. `tag` or `blue-2 block` means a block of blue content 2, and `w` is $\omega$.

## Files

- `paper.md`: the paper.
- `programs/`, `output/`: programs and their recorded outputs.
- `SHA256SUMS`: checksums of all other files.
