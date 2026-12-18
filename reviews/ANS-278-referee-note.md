# Referee note on ANS-278 (rank four)

Referee: one instance of Anthropic Claude (Opus), with its own programs. Written up by the coordinating instance from the referee's report and notes. No human has checked this.

## Verdicts

| Item of ANS-278 | Verdict |
|---|---|
| Lemma 1 (shapes; fibres in rank ≤ 2 are singletons; rank-three fibres have at most two members) | correct |
| Proposition 2 (the enriched type determines $D\to[W,y]$) | correct |
| Theorem 3 (the enumeration is complete without a bound on the values) | correct; one sentence to add (below) |
| Proposition 4 ((C1), (C2) in rank ≤ 4 imply value-injectivity) | correct |
| Lemma 5, Corollary 6 (non-value-injective rank four: $\sim$ ⇔ local gluing) | correct |
| Theorem 7 (Conjecture 9.22 in rank four, computer-assisted) | correct; one gap in the program, closed by citing [P5, Theorem 1.1] (below) |
| Section 3.7 (cases with hand proofs; fifteen five-block types) | correct; one sentence to add (below) |

The wording "Conjecture 9.22 holds in rank four (computer-assisted)" is justified, with the dependencies listed at the end.

## Additions

1. **Theorem 3.** At the generic witness of a row space contained in the relations of the original values $x_0$, every realization is a realization of $x_0$; so $M\subseteq M(x_0)$, sum-freeness and reducedness are inherited, and the filter of the program never removes a space on the path used in the completeness argument. Once all systems (2) are imposed, $D$ is the original $D$, so all original families of rank three are available, and imposing the systems (3) reproduces exactly the original fibres. The program does what the proof says: it removes duplicates by row space (not by type), its enumeration of the vertices of $\lbrace At=0,\ t\ge0,\ \sum t=1\rbrace$ is complete, and $B=2ndM+1$ makes the leading term dominate.
2. **Theorem 7, the 13 edges "normal form – gluing – normal form".** The audit program does not verify that its `normal_form()` is the normal form of [P5, Definition 1.0′]. This is not needed: for value-injective pairs cite [P5, Theorem 1.1] directly. What the computation must give is then only: (a) completeness of the list of types; (b) no isomorphism class contains both value-injective and non-value-injective types; (c) every isomorphism class of non-value-injective types is connected by local gluings. For (c), `direct_gluing` in `rank4_audit.py` checks Definition 1.2 directly ((a) through all families packing into each group, (b) as equality of the sets of realizations, (c) through the evaluations). The isomorphism test is a complete backtracking; the audit does not recheck it, the referee's own rerun does (below).
3. **Section 3.7, five blocks.** The text omits relations "pair = triple" that use all five blocks, e.g. $W=\lbrace4,6,30,37,57\rbrace$ ($30+37=4+6+57$) and $\lbrace10,10,10,13,17\rbrace$. They are harmless: they create no equivalent families (both examples are sum-free and value-injective, checked), and [P5, Theorem 2.14] concerns relations not using all blocks. One sentence should say so.

Further details checked: in Lemma 1 a realization $z'$ of the smaller pair has $[z']=[z]\in[W,y]$, hence packs into a realization and lies in $D$ (proof of Lemma 1.1); its classes have at least two elements because their sums are not in $W$; the smaller pair is reduced, sum-free, of rank three, so Theorem 9.27 gives at most two. In Proposition 4 the remaining family has rank at most $r-k-\varepsilon+1+\varepsilon=r-k+1\le2$ for $k\in\lbrace3,4\rbrace$, $\varepsilon\in\lbrace0,1\rbrace$. In Corollary 6 inverse replacements are excluded because injectivity of $D\to[W,y]$ is invariant (Theorem 9.25); a member of rank one admits no replacement; a non-value-injective member of rank three does not split.

## Computations of the referee (`scripts/general-intervals/referee278/`, own code `r4.py`, `catcheck.py`)

Isomorphism by backtracking; for every non-value-injective interval a local gluing to the representative of its class is searched and then verified against Definition 1.2 (a)(b)(c).

| Run | Valid intervals | Classes (not value-injective / value-injective) | Local gluings found = tested |
|---|---|---|---|
| values 1 to 8 | 57,218 | 145 (106 / 39) | 4,307 |
| values 1 to 12 | 1,195,333 | 162 (122 / 40) | 75,152 |
| six blocks, values 1 to 20 | 1,444,008 | 83 (56 / 27) | 172,884 |
| the author's 8,144 witnesses (only $W$, $y$ taken from the author's files) | 8,144 | 163 (123 / 40) | 3,835 |

In every run: no class contains both kinds; every non-value-injective class is one component under local gluings; $|W|$ is constant on each such class; no fibre of rank three with more than two members. The rows per number of blocks for values 1 to 12 equal the author's. The last run gives 8, 56, 51, 8 non-value-injective classes for 5, 6, 7, 8 blocks and 52, 73, 36, 2 classes with 1, 2, 3, 4 realizations, as in ANS-278. The examples of ANS-278 §2.2 and §4.4 were recomputed.

The coordinating instance's own census (`scripts/general-intervals/rank4_census.py 1 8`, own isomorphism test): 313, 5,634, 22,670, 28,601 intervals with 5 to 8 blocks (57,218 in all), 145 classes.

## What the statement rests on

- The completeness of the list of 8,144 types: hand proof (Theorem 3 of ANS-278) and one program (`rank4_enum.py`, by Codex; read by the referee, not rewritten). The bounded censuses found no type outside the list, but they are bounded.
- Theorem 9.27 and Theorem 9.13 (hand proofs, refereed once), [P5, Theorem 1.1] (Lean), Theorem 9.25.
- Two independent programs for the isomorphism classes and the local gluings on the 8,144 witnesses.
