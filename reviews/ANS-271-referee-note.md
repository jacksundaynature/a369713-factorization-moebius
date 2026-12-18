# Referee note on ANS-271 (Anthropic Claude, Opus; 2026-12-18)

The report [ANS-271](ANS-271-codex-attack-conjecture-7-1.md) was written by OpenAI Codex. Its proofs (Sections 2 and 3) were read by one instance of Anthropic Claude that had not taken part in writing them. No human has checked either. This note summarizes the referee's verdicts; the referee's programs and their outputs are in [`../scripts/general-intervals/referee271/`](../scripts/general-intervals/referee271/).

| Statement of ANS-271 | Verdict |
|---|---|
| Proposition 1 | one gap, repaired below |
| Corollary 1.1 | correct |
| Theorem 2 | correct; two steps are stated too briefly (below) |
| Proposition 3 | correct |
| Theorem 4 | correct |
| Theorem 5 | correct |
| The 11-element example of Section 2 | correct |

**The gap in Proposition 1.** The sentence "By (C1), this class is $G$" needs that $b=\sigma(G)$ occurs exactly once in $y$; otherwise the merged class could be another class with sum $b$. This holds: let $H\ne G$ be a class with sum $b$ in a realization of $y$. If $|H|=1$ then $b\in W$, against sum-freeness because $G\in M$. If $|H|\ge2$ then $H\in M$ is not contained in $G$ (same sum, $H\ne G$), so $H$ is not of type $G$ and has the same sum as $G$, against (C2). The same argument shows that $y$ contains neither $2u$ nor $b-u$.

**Theorem 2.** (i) The step "by cancellation" that makes $W_C$ and $y_C$ independent of the realization uses sum-freeness. (ii) For $D=D_1\times D_2$ one should say that no group of $M_1$ lies in a class of $M_2$ (disjointness and closure under subgroups), and that the realizations of $(W_C,y_C)$ are exactly $R_C$. Both are true.

**Computations of the referee** (own programs, from the definitions):
- `check_examples.py`: the intervals $K_k$ of Theorem 4 for $k=0,\dots,3$ and three choices of $(a,b,c)$: sizes 11, 17, 23, 29, two realizations, 6 automorphisms, 2 local gluings ($k\le2$). The example of Theorem 5: ranks 1, 6, 6, 1, 72 automorphisms, 72 local gluings. The example of Section 2: 11 elements, 4 automorphisms, 2 of them preserving simple elements.
- `c3check.py 5 8 4`: values 1 to 5, at most 8 blocks, $|y|\le4$: 8,683 cases with (C1) and (C2), all with (C3). `c3check.py 5 10 6`: 73,077 cases, all with (C3).
- `thm5check.py 14`: 770 intervals of the kind of Theorem 5 with at least two realizations; the number of automorphisms equals the number of local gluings in all of them.

**Not checked:** Theorem 2 and Proposition 3 numerically; the searches of Section 4 of ANS-271 (the coordinator compared their counts with the logs); anything in Lean; the literature.
