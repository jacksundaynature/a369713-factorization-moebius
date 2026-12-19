# Note on an independent re-enumeration of the enriched types of rank four (Theorem 9.30, item 3)

Author of the re-enumeration: one instance of Anthropic Claude (Opus). It was asked to check the completeness proof of ANS-278 (Lemma 1, Proposition 2, Theorem 3) and to enumerate the enriched types with programs of its own, without reading `rank4_enum.py` of Codex or its logs before its own numbers were fixed. It read the output files of Codex (the witnesses $(W,y)$) only for the comparison; since no disagreement appeared, it never read the source. Written up by the coordinating instance from the report, the notes and the output files. No human has checked this.

## Verdict

The completeness proof is correct, and the list is confirmed: **8,144 enriched types, 3,958 of them not value-injective, equal as a set to the list of Codex; 163 isomorphism classes of intervals, 123 of them not value-injective.**

## The proof

- (a) *Vectors to scalars.* The differences of sums of sub-multisets of $W$ are finitely many; a positive linear functional that does not vanish on the non-zero ones keeps all equalities and inequalities of sums (colours, realizations, $M$, sum-freeness, the equivalence of families). Correct.
- (b) *Imposing the equalities of all realizations and of all pairs of equivalent families of rank three.* The row space $S$ that is imposed consists of equalities valid at the original point; at a generic point of its kernel only the equalities in $S$ hold, so the realizations and the equivalences of rank three are exactly the original ones. The search must try, at every node, every partition that is not yet a realization with every matching of its classes to $y$; with this, every feasible row space is reached from the empty one.
- (c) *A generic integer point.* The cone $0<x_1<\dots<x_d$ is open, so its intersection with the kernel is relatively open; sum-freeness is a condition $\sigma(g)\ne w$, which holds generically unless the equality lies in $S$ (and then it fails in all descendants, so the branch may be cut); reducedness follows from sum-freeness and from all classes having at least two elements. Correct.

*A remark on the meaning of the number.* The 8,144 types are types with the colours ordered by their scalar values; a permutation of the colours gives a different type in this count, and a pair with vector values may correspond to different ordered types for different functionals. The classification is up to local gluing, so the conclusion of Theorem 9.30 is not affected. The number of types up to permutation of colours was not computed.

## The numbers (from the program outputs in `../scripts/general-intervals/referee282/out/`)

| $\lvert W\rvert$ | types | not value-injective | Codex |
|---|---|---|---|
| 5 | 40 | 24 | 40 / 24 |
| 6 | 727 | 391 | 727 / 391 |
| 7 | 3,837 | 2,213 | 3,837 / 2,213 |
| 8 | 3,540 | 1,330 | 3,540 / 1,330 |
| all | 8,144 | 3,958 | 8,144 / 3,958 |

- By shapes (types / not value-injective): $(5)$ 40 / 24; $(4,2)$ only 330 / 122; $(3,3)$ only 221 / 93; both $(4,2)$ and $(3,3)$ 176 / 176; $(3,2,2)$ 3,837 / 2,213; $(2,2,2,2)$ 3,540 / 1,330.
- By number of realizations: $\lvert W\rvert=5$: 40 with one; $\lvert W\rvert=6$: 352, 357, 18 with one, two, three; $\lvert W\rvert=7$: 1,624, 1,807, 397, 9 with one to four; $\lvert W\rvert=8$: 2,210, 1,224, 106 with one to three.
- *Comparison of the lists* (`compare.py`, `out/compare.txt`): the type of each of the 8,144 witnesses of Codex was computed by the brute-force type function of the re-enumeration. The 8,144 types are pairwise different and the set equals the set of the re-enumeration (0 only in one list, in both directions).
- *Isomorphism classes* (`iso.py`, `out/iso.txt`): 163 classes, 123 not value-injective, none mixing the two kinds; by $\lvert W\rvert$: 15, 83, 64, 13; by number of realizations: 52, 73, 36, 2; no class with two different numbers of realizations.
- *A check that does not use the search* (`bounded.py 14`, `out/bounded-14.txt`): all $W$ with values 1 to 14 and 5 to 8 blocks and all $y$: 3,968,912 sum-free pairs (3,836; 157,163; 1,262,943; 2,544,970), in which 40, 724, 3,791 and 3,532 types occur; none outside the list.

## How independent it is

The outline is the one the proof prescribes (start from one realization and enlarge the row space), so it is the same as that of Codex. The implementation is different in every part: a depth-first search for each pair (shape, first realization); row spaces by an integer row reduction written for this purpose; feasibility by an exact simplex method (rationals, Bland's rule), with every call compared against Fourier–Motzkin elimination (223, 3,029, 34,694 and 7,724 calls for 5 to 8 blocks, all equal; `check_lp.py`), where Codex enumerates vertices of polyhedra; witnesses from an interior point plus a random integer combination of the kernel, with genericity verified on all difference vectors, where Codex uses a base-$B$ argument; and the type is computed from the integers of the witness by brute force (all partitions, all families and fibres), not from the row space. The statements of ANS-278, Lemma 1 (fibres of rank at most two are singletons; of rank three have at most two elements, of shapes $(3,2)$ or $(2,2,2)$) were asserted at every node and for every type: no violation.

Two errors of the re-enumeration's own programs were found and corrected before the numbers above: the reduced costs in the simplex method (the first run did not terminate), and the lower covers in `iso.py` (taken from one representative of the upper element only; this gave 434 classes).

## Not checked

- The number of types up to permutation of the colours.
- The second half of item 4 of Theorem 9.30 (classes that are not value-injective are connected by local gluings): only isomorphism classes were counted here; that statement rests on the computations of Codex and of the eighth referee.
- The isomorphism test is the re-enumeration's own (colour refinement with individualization and full backtracking; every accepted bijection verified on all covers); it was not compared with an external library.

The coordinating instance read the output files and found the numbers above in them; it did not rerun the programs.
