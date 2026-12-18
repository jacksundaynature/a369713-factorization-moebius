# Referee note on ANS-273 (Anthropic Claude, Opus; 2026-12-18)

The report [ANS-273](ANS-273-codex-beyond-pairs.md) was written by OpenAI Codex. Its Sections 1–3 were read by one instance of Anthropic Claude that had not taken part in writing them, and the examples and the classification were recomputed with the referee's own programs ([`../scripts/general-intervals/referee273/`](../scripts/general-intervals/referee273/)). No human has checked either.

**Verdict.** No statement was found wrong. Lemma 1, Theorems 2 and 3, Corollary 4, Proposition 5, Theorem 6, Sections 2.1 and 2.2: correct, with four small additions:
- Proposition 5: (P2) is shown only as injectivity; surjectivity follows from (P1) as in the proof of Proposition 2.6.
- Section 3.3 and Theorem 6: "simple-preserving" must mean that the isomorphism and its inverse both map simple elements to simple elements.
- Corollary 4: the hypothesis is needed on both sides.
- Section 2.2: the reason given for the list of covers is not sufficient; the correct reason is that lower covers are obtained by splitting a group of a representative, and every element other than the bottom, the top and $z$ has exactly one representative. The count (63 covers) was confirmed by computation.
- A defect in the program `crosscheck.py` of ANS-273 (`separated_triple` overlooks a second class $u^3$ in (C1)) does not affect any reported count.

The case analysis of Theorem 3 is complete: rank three allows only three pairs, or one pair and one triple; reduced and sum-free excludes classes with one element.

**Computations.**
- `witness29.py`: $W=\lbrace1,2,3,4,4,6,6\rbrace$, $y=\lbrace5,7,14\rbrace$: sum-free, reduced, two realizations, $|M|=10$, 29 elements, ranks 1, 8, 12, 7, 1, 63 covers, 72 automorphisms (orders of elements 1:1, 2:21, 3:8, 4:18, 6:24), 8 of them preserving simple elements, 8 local gluings (also by direct search over $\psi$).
- `enum5.py`: all five-block sum-free reduced intervals of rank three with two realizations: values 1 to 8: 34/53/36/10/20 of types A/B/C/D/E; values 1 to 12: 451/287/206/26/53; $\mathbb N^2$ with coordinates at most 2: 34/35/14/5/10; at most 3: 1137/486/221/18/39. In every range the triples (automorphisms, simple-preserving, local gluings) are (8,8,8), (2,2,2), (2,2,2), (6,6,2), (4,2,2), the isomorphism classes are A, B∪C, D, E, and there is a local gluing between any two isomorphic intervals. No mismatch.
- `general.py`: the counts of Sections 4.2 and 4.4 of ANS-273 were reproduced.

**Not checked:** the numbers of terminal isomorphism types in Section 4.3 of ANS-273; the group structure of the simple-preserving automorphisms of the 29-element example (only its order); six or more blocks and rank at least four in general; the literature.
