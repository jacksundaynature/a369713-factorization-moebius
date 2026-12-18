# Referee note on ANS-277 (Section 3: rank at most three)

Referee: one instance of Anthropic Claude (Opus), working without the author's programs. Written up by the coordinating instance from the referee's report. No human has checked this.

## Verdicts

| Item | Verdict |
|---|---|
| Lemma 1 (rank ≤ 3: proper elements have one representative; representatives of the top are the realizations) | correct |
| Lemma 2 (six blocks, rank three: at most two realizations, no common pair, two copies of $B_3$ glued at bottom and top) | correct, one wording gap (below) |
| Theorem 3 (1, 3, 15 isomorphism classes in ranks 1, 2, 3; isomorphism = $\sim$) | correct, given Theorem 9.13 and [P5, Theorem 1.1]; two small gaps (below) |
| Proposition 4 (the realization type determines the interval; the enumeration needs no bound on the values) | correct (the implementation was not audited) |
| Corollary 3.1 and the remark on lists | correct |

Not checked by the referee: the decorated-graph claim of Section 3.4 and the implementation with 281 types.

## Additions that should be written in

1. **Lemma 2, scalarization.** The linear functional must keep inequalities too. Take a functional with positive coefficients that is nonzero on the finitely many nonzero differences of sums of sub-multisets of $W$. Then different values stay different, different target sums stay different, and the realizations do not change.
2. **Theorem 3, move (iv).** The normal form $N(x)$ must be read as a reduced sum-free pair: take the colours to be different basis vectors; the pair is value-injective with the single realization $N(x)$.
3. **Theorem 3, use of Theorem 9.13.** It applies when both sides are five-block intervals with two realizations. That both sides are of this kind follows from the exhaustive table together with the fact that the 15 signatures are different; this should be said.
4. **Proposition 4, base argument.** The base $B$ must exceed $C+1$, where $C$ bounds the coefficients (here $C\le6$).
5. **Lists.** In the combined pair every class sum has support in one coordinate block, hence (by nonnegativity) so has the class; this gives (P1) and the product. Sum-freeness and reducedness carry over member by member.

## Details checked

- Lemma 1: two different perfect matchings of four occurrences can be labelled $\lbrace ab,cd\rbrace$, $\lbrace ac,bd\rbrace$; then $a+b=a+c$ or $a+b=b+d$, so $b=c$ or $a=d$ and the two families coincide. The entries of the top are not in $W$ (reduced and sum-free), so its representatives are exactly the realizations.
- Lemma 2: mapping a realization to its pair through the smallest value $a$ is injective (no common pair), and a pair through $a$ is determined by its sum, so there are at most three realizations; with three, $\max y\le a+f\le\min y$, a contradiction. Two different pairs with equal sums have no common value. The case $\lbrace P,P,Q\rbrace$, also when $Q$ shares a value with $P$ and for $\lbrace P,P,P\rbrace$, is covered because fewer than two entries are free.
- Theorem 3: every row of the table (number of atoms, lower-cover numbers of the coatoms) was recomputed by hand. The class sizes (4), (3,2), (2,2,2) are forced by $|W|=4,5,6$ with $|y|=|W|-3$. In the three-pair case $M$ consists of six different pairs, so (a) of Definition 1.2 is containment only, (b) holds by the choice of the bijection, and for (c) the only pair of different equivalent families is the pair of realizations (Lemma 1).

## Computations of the referee (`scripts/general-intervals/referee277/`)

| Command | Range | Intervals of rank 1 / 2 / 3 | Classes | Rank-three intervals with two realizations |
|---|---|---|---|---|
| `python3 -I census.py scalar 10` | values 1 to 10, at most 6 blocks | 55 / 1,485 / 25,029 | 1 / 3 / 15 | 582 |
| `python3 -I census.py vec2 2` | $\mathbb N^2$, coordinates at most 2 | 36 / 687 / 8,860 | 1 / 3 / 15 | 114 |

In both runs: $|D|=|[W,y]|+\rho-1$ without exception; at most two realizations; the 15 signatures are those of the table. `gluing.py` searched Definition 1.2 (a)(b)(c) by brute force and found a local gluing to the representative of the class for all 577 and all 109 intervals with two realizations that are not themselves representatives (5 classes; types B and C together).

The coordinating instance's own census (`scripts/general-intervals/rank3_census.py 8`, values 1 to 8): 36 / 642 / 7,141 intervals, 193 with two realizations, 1 / 3 / 15 classes, with the same table.

## What the statement rests on

Theorem 9.13 of the paper (hand proof, refereed once) and [P5, Theorem 1.1] (Lean). The statement in the paper should say "for single pairs, and for lists of members of positive rank, of total rank at most three".
