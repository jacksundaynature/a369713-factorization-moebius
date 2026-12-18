# Referee note on ANS-272 (Anthropic Claude, Opus; 2026-12-18)

The report [ANS-272](ANS-272-codex-confluence-and-pairs.md) was written by OpenAI Codex. Its proofs (Sections 2 and 3) were read by one instance of Anthropic Claude that had not taken part in writing them. No human has checked either. The referee's programs and outputs are in [`../scripts/general-intervals/referee272/`](../scripts/general-intervals/referee272/).

| Statement of ANS-272 | Verdict |
|---|---|
| Lemma 1 (1)–(4) | correct; uses (C1), (C2) and sum-freeness only |
| Lemma 2 | correct; add that $b_1\ne b_2$ (one line from (C2) of $G_1$) |
| Theorem 3 | correct, also when $2u=b-u$ |
| Theorem 4 (value-injectivity is preserved) | correct; needs that $G$ is separated including (C3) |
| Formula (6), $N(R)=N(R')$ | correct; say that $k\in\lbrace3,4\rbrace$ |
| Proposition 5 | correct; for three or more factors apply Proposition 2.6 to "one factor times the rest" repeatedly |
| **Theorem 6 (all classes are pairs, any rank)** | **correct**; every step was checked. Reducedness is not used. Theorem 3.3 of the paper is not used either. |

**Computations of the referee for Theorem 6** (own programs, from the definitions; for every automorphism the action on atoms is tested against (a), (b), (c) of Definition 1.2, and for $|M|\le8$ the local gluings are also counted over all bijections of $M$):

| Command | Intervals | with a shared pair | with a repeated pair | three or more realizations | Mismatches |
|---|---|---|---|---|---|
| `targetB.py exh 4 8 550` (rank 4, values 1 to 8, exhaustive) | 725 | 704 | 244 | 29 | 0 |
| `targetB.py rand 4 12 4000 272 500` (stopped by time) | 882 | 788 | 52 | 31 | 0 |
| `targetB.py rand1 5 12 40000 2722 520` (rank 5, stopped by time; one interval with more than 20,000 automorphisms skipped) | 422 | 422 | 108 | 55 | 0 |
| `crossB.py 4 7 540` (isomorphisms between different intervals; stopped by time) | 236 intervals, 9,681 isomorphic pairs | | | | 0 |

The counts of Section 4 of ANS-272 (for instance 188) agree with its logs, read in full. The programs of ANS-272 were not rerun.

**Not checked:** Theorem 3 and Theorem 4 numerically; values in more than one dimension; anything in Lean; the literature.
