# Referee note on ANS-281 (partial results on Conjecture 9.39)

Referee: one instance of Anthropic Claude (Opus), asked to try to break the proofs, with its own programs. Written up by the coordinating instance from the referee's report and notes. No human has checked this.

## Verdicts

| Item of ANS-281 | Verdict |
|---|---|
| Lemma 1, Corollaries 2, 3 (lower intervals; in rank five every interval isomorphism preserves the sizes of the proper fibres) | correct; Corollary 3 is computer-assisted through Theorem 9.30 and [P5, Theorem 1.1] |
| Lemma 4 (a family is determined by its value and its lower covers in $D$) | correct |
| Theorem 5 (a lift is unique), Theorem 6 (gluing of local lifts; criterion at the top) | correct |
| Corollary 7 | wording gap: singleton proper fibres must be assumed on both sides |
| Theorem 8 (flag simplicial sources), Corollary 9 (two Boolean branches) | correct within the stated class |
| Theorem 10, Corollary 11 (lifting in rank ≤ 4 and marks) | correct, computer-assisted (table over the 163 representatives of [A8]) |
| Proposition 12, Theorem 13 (one-entry top) | correct |
| Examples 2.1, 2.3 | correct (Möbius numbers $-2$, $-2$ recomputed) |
| Example 2.5 (abstract near-counterexample) | correct and labelled honestly as not realized; the two sizes are listed in the reverse order |

Details. Lemma 4: with unit vectors the formal evaluation of a family determines the family and the universal interval is sum-free; $D$ is a down-set with the restricted packing order, so lower covers in $D$ are the universal ones; families with at least two groups are non-simple in the sense of Theorem 3.3; the cases of no group and one group are treated separately; $q(f)=q(g)$ fixes the number of groups (Lemma 2.5). Theorem 13: all coatom lower pairs have at most six blocks, the exceptional classes $C_1$–$C_5$ have seven, no class mixes value-injective and other pairs (Theorem 9.30), and $|W|$ is constant on a class (Proposition 9.32); the case "other top non-simple" does not occur for six blocks.

## An addition by the referee (sketch; not checked by anyone else)

Neither diagram of Example 2.5 is realized by a reduced sum-free pair when $r\ge5$ (the first for no $r$). Sketch: if the branch of $R$ is $B_r$, every class of $R$ is a pair or a triple $aab$, with disjoint sets of sub-pairs. For such $R$ the sum of the atoms below $R$ is $W+X(R)$, where $X(R)$ is the multiset of the doubled letters of the triples. Reducedness fixes the numbers $t$ of pairs and $s$ of triples ($t+2s=r$). For the first diagram ($r+1$ realizations) the missing atoms satisfy $p_i=K-X_i$ with $|K|=s+2$; each realization needs $s$ different pairs $xx$ inside $K$, so $s\le2$, and then $K$ has at most 4 sub-multisets with two elements, fewer than $r+1$. The same count gives $r\le4$ for the second diagram.

## Computations of the referee (`scripts/general-intervals/referee281/`)

Standard library; the diagram builder of the tenth referee and new lifting code.

- The six classes $\Delta$, $C_1$–$C_5$: rank numbers, $|D|$, $\rho$, $|\mathrm{Aut}\,P|=6,6,4,2,2,6$, number of automorphisms that lift $=2,2,2,1,1,2$, indices $3,3,2,2,2,3$, as in the table of ANS-281; exactly one lift over the identity in each.
- Rank three, values 1 to 12: 71,319 pairs in 15 classes; only $\Delta$ has index greater than one (3). Rank four, values 1 to 9: 137,522 pairs in 153 of the 163 classes; indices 1 (148 classes), 2 (3 classes), 3 (2 classes); the five exceptional classes are $C_1$–$C_5$, all with seven blocks. "Lifts if and only if the marks are preserved": no disagreement on 30,882 automorphisms in rank three and 44,530 in rank four (at most 20 members per class in rank four).
- Uniqueness of lifts: one lift over the identity for each of the 1,383 + 10,292 pairs that are not value-injective.
- Rank five, values 1 to 6: 33,423 pairs in 802 classes. Sizes of proper fibres are preserved by all isomorphisms tested (all automorphisms of the representatives and one isomorphism per member; 678 classes with a proper multiple fibre; 0 violations). No automorphism with a lift on the proper part but none on the whole diagram (1,975 automorphisms of representatives).

## Scope words for the paper

"Computer-assisted" for everything that uses Theorem 9.30 (preservation of fibre sizes in rank five, the lifting table in rank four, the one-entry top in rank five). Hand proofs for: lower intervals, uniqueness of lifts, gluing of local lifts, flag sources.
