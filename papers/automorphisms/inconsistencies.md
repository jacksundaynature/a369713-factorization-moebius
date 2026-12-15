# Reconciliation with the source reports

This file records every error, gap or discrepancy between the source reports (ANS-242 to ANS-248 in `../../reviews/`) and the paper, including those found while rewriting. Written by Anthropic Claude together with the paper; not refereed. No human has checked it.

## A. Errors in the sources found by referees (already corrected in the sources by the coordinator; built into the paper)

| # | Source | What was wrong | Found by | In the paper |
|---|---|---|---|---|
| A1 | ANS-246, Lemma 2(a) | Existence of an admissible split of $\alpha$ was asserted without exception, with the false reason "$s(\alpha)=1$ implies $\lvert\alpha\rvert=2$". Counterexample $\alpha=(3)$, $\beta=(2)$. | ANS-248 (Codex). ANS-247 (Claude) had marked it correct; the source verification tested the bound only for admissible splits. | Lemma 6.3(a) states the exception; Theorem 6.4 avoids it ($s(2e_i)=1<7$). `check_D` part (4) tests existence directly. |
| A2 | ANS-244, Lemma U | The intersection statement was stated for $N\ge2$; for $\lambda=(1,1)$ the coatom $c'_j$ is undefined. | ANS-248 | Lemma 3.1(c) assumes $N\ge3$. |
| A3 | ANS-244, Theorem R | Stated with H1, H2 for all shapes of mass $N-1$, which was not available where it was applied in one colour ($N-1\ge10$); the proof uses only the local hypotheses. | ANS-243 (Claude) | Theorem 4.2 is stated with the local hypotheses. |
| A4 | ANS-244 §3 | Corank-one count wrong at $a=n/2$. | ANS-243 | Not used (the paper compares at corank two and uses coatom counts only for three small pairs, recomputed). |
| A5 | ANS-244 §5 | Table claimed (C′) where only (C) followed. | ANS-243 | Not applicable. |
| A6 | ANS-244 §3 | A provisional remark claimed overlaps only arise from repeated parts (false: $n=10,a=3$, $\lbrace1,2,3,4\rbrace$). | ANS-248 | Not used; the paper's proof of Section 5.1 never relies on it. |
| A7 | ANS-246 §3 (reference paragraph) | "No rank-vector match between a non-singleton coatom interval and $V_\nu$" is false in one colour: $(7;2,5)$, $(7;3,4)$, $(8;3,5)$ match. | ANS-248 | Section 6.3 restricts to at least two colours; the one-colour matches are among Table 5.1. |
| A8 | ANS-246 §5 | "max $D=3$ for every shape" should be "the maximum over the range is 3" ($V_{(6)}$ has max 1); "mass $\le8$, 1,332 intervals" should be "masses 4–8". | ANS-248 | Section 6.1 and `check_D` (which covers 1,340 intervals, masses 2–8). |
| A9 | ANS-245, Theorem B heading | Did not say "computer-assisted". | ANS-248 | Theorem 5.2 heading. |

## B. Found while writing this paper

| # | Where | Finding | Resolution |
|---|---|---|---|
| B1 | ANS-245 / ANS-246, (C′) for one colour | Theorem B compares $[\hat0,\lbrace a,n-a\rbrace]$ only with $V_{(n-1)}$, but (C′) requires non-isomorphism with every $V_\mu$, $\lvert\mu\rvert=n-1$. The needed step (an interval of $V_{(n)}$ has one atom, and $V_\mu$ with one atom and mass $\ge3$ is one-colour) is in ANS-244 §3 but is not invoked where ANS-246 concludes (C′). Not an error of substance, but a missing link. | Proposition 2.4 and the first paragraph of Section 5 make it explicit. |
| B2 | ANS-245, Fact 0 | $p_3(m)=\lfloor(m^2+6)/12\rfloor$ was cited as classical and checked numerically to $m\le600$; ANS-248 gave a summation proof. | Fact 5.1 now has a short complete proof ($p_3(m)-p_3(m-6)=m-3$). |
| B3 | ANS-246, Lemma 2(a) exception | The exceptional pair $\alpha=3e_i,\beta=2e_i$ forces $\lambda=\alpha+\beta=5e_i$: it occurs only in $V_{(5)}$. | Stated in Lemma 6.3(a); confirmed by `check_D` (mass $\le12$: exactly one orientation without an admissible split). |
| B4 | ANS-246, Corollary (C′) | The argument for the residual pairs with $\max D\ge4$ (separated by Lemma 1 = Lemma 6.2) was left implicit. | Written out in the proof of Corollary 6.6. |
| B5 | ANS-242, Theorem 1.1(b) | The group $(\mathbb Z/2)^2$ for $(5)$ was inferred from "two independent swaps". | `check_base` enumerates all four automorphisms and checks that all non-identity ones are involutions. |
| B6 | Six one-colour pairs | The source (ANS-244/245) settled $(7,2),(7,3),(8,3),(9,4),(10,3),(12,5)$ by an exhaustive isomorphism search. | Replaced by the hand-checkable certificates of ANS-248, which the author of this paper recounted by hand (all six rows of Table 5.1) and which the verifier recomputes from the Hasse diagram. No discrepancy with ANS-248. |

No statement of the sources was found false while rewriting beyond A1–A9. No count differs: the verifier reproduces 29 base shapes with the five exceptions, the nine one-colour pairs, 778 / 704 / 74 / 25 with the same mass distribution, 1,340 $D$-intervals, 3,811 singleton-free elements for Lemma 3.2 at mass $\le8$, and the hand counts of ANS-248 for $V_{(6)}$, $V_{(4,4)}$, $V_{(2,2,2)}$.

## C. Not replayed

Quoted as computation only, never used as premises: the mass-9 and mass-10 automorphism computations of ANS-242 (two methods; 39 of 42 shapes of mass 10); rank-vector separation for masses 7–14 (ANS-242, ANS-243 to 11); the one-colour checks of ANS-244/245/243 beyond the ranges of `check_onecolour` ($n\le100$, $150$, $46$, $600$); Lemma 2 bounds at masses 11–12 (ANS-246); the referee's brute-force (C′) check at mass 10 (ANS-247).

## D. Open points

- The consolidated manuscript was refereed twice by AI referees ([ANS-249], same model family as the author; [ANS-250], a different AI system), and their edits were applied (2026-12-16 06:21 JST). No human has checked it.
- Priority: Ziegler (1986) not read; see paper Section 1.3.
- The 25 multicolour residual intervals are separated only by computed rank vectors; no uniform argument is known (paper Section 10, problem 1).
