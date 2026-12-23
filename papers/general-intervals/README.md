# General intervals of the factorization posets: a sufficient condition, one block against several, and a conjecture

Read [paper.md](paper.md) (version 25, 2026-12-23), with the appendices [lifting.md](lifting.md), [branch.md](branch.md), [squarefree.md](squarefree.md) and [tw.md](tw.md). GitHub-flavoured Markdown with MathJax. This is the sixth paper of the series; it continues [Paper 5](../intervals/paper.md).

## Status: read this first

- **Written by AI (Anthropic Claude). No human has checked any proof, computation or formalization.**
- **Not peer reviewed.** One AI referee of a different model family (OpenAI Codex) read version 1 ([ANS-269](../../reviews/ANS-269-codex-referee-general-intervals.md), [ANS-270](../../reviews/ANS-270-codex-check-finite-part.md)). Section 9 (version 6) was found by Codex ([ANS-271](../../reviews/ANS-271-codex-attack-conjecture-7-1.md)) and refereed by Claude ([note](../../reviews/ANS-271-referee-note.md)).
- **Novelty is not established**; the literature was not searched beyond the searches reported in Paper 5.
- **Conjecture 7.1 is false as stated** ("only if"; Example 9.20, version 12). The corrected statement, Conjecture 9.22, holds in rank at most three (Theorem 9.27, version 14) and in rank four by a computer-assisted proof (Theorem 9.30, version 15), and **is false in rank five** (Theorem 9.33, version 16). Replacement: Conjecture 9.39 (the interval determines the diagram D -> [W,y]; version 17). **It is true in every rank (Theorem 9.84, version 25).** The proof was refereed by AI only, is not in Lean, and depends on computer-assisted results, in particular the classification in rank four; the paper lists them after Theorem 9.84. In ranks five, six and seven there are earlier computer-assisted proofs (Theorems 9.45, 9.54, 9.61). Which local moves connect all presentations is open (Question 9.35).

## Ledger: what supports each statement

Levels: **Lean** (statement and proof checked by Lean 4 with Mathlib, standard axioms only, no `sorry`; files in [`../../lean/general-intervals/`](../../lean/general-intervals/README.md)), **computation** (a published program, exhaustive in the stated range), **AI-reviewed** (read by a referee model of a different family), **hand** (a proof in the text only), **conjecture**. "Human checked" applies to nothing in this paper.

| Statement | Content | Lean | Computation | AI-reviewed | Remark |
|---|---|---|---|---|---|
| Lemma 1.1 | the interval in terms of families of groups | `br_mem`, `br_surj`, `br_le` | | yes | |
| Theorem 2.3 | a local gluing gives an isomorphism | `local_gluing` | | yes | |
| Lemma 2.5 | sum-free: content and sums are determined | inside `GenCov.lean` | | yes | |
| Proposition 2.6 | product criterion | `prod_iso_card`, `prod_iso` | | no (changed after the review) | Lean assumes that 0 is not an entry of y |
| Remark 2.7 | a sufficient condition for (P2); it is not necessary | | example: `examples.py` | no | hand |
| Lemmas 3.1, 3.2 | simple lower covers | inside `GenLC.lean`, `GenSame.lean` | | yes | |
| Theorem 3.3 | non-simple elements are determined by their lower covers | `lc_ne`, `lc_ne_nat` | checked by the referee on 64,885 intervals | yes | |
| Corollary 3.4 | an isomorphism is determined on simple elements | | | yes | hand |
| Theorem 3.5 | pairs with the same lower covers | `same_lc`, `same_lc_nat` | checked by the referee (2,089 pairs) | yes | |
| Theorem 4.1 | one group against several: only the five known shapes | **no** | `one_vs_many.py` (all relation types, n = 4, 5, 6); reproduced by the referee's own program | yes | hand + finite computation |
| Corollary 4.2 | | no | | yes | follows from Theorem 4.1 |
| Theorem 5.2 | replacing a separated group | `separated` | `r2_local.py`; checked by the referee (8,105 cases) | yes | |
| Examples 6.1, 6.2 | 87 and 11 elements | | `examples.py`; reproduced by the referee | yes | |
| Conjecture 7.1, "if" | | follows from the Lean results and [P5, Proposition 5.5] | | yes (with the earlier product condition) | hand |
| Proposition 9.1, Corollary 9.2 | (C3) follows from (C1), (C2) when y has few entries | no | referee: 73,077 cases | yes (Claude refereeing Codex; one gap repaired) | hand |
| Example 9.8 | (C3) does not follow from (C1), (C2); Theorem 5.2 fails without (C3) | | `c3_counterexample.py` (found by one AI instance, recomputed by another with its own program) | no | 14 blocks; 900 against 1,797 elements |
| Theorem 9.3, Proposition 9.4 | splitting is canonical; steps 1–3 terminate | no | | yes | hand |
| Theorem 9.5 | an infinite family with automorphism group S3 | no | referee: k up to 3 | yes | hand |
| Theorem 9.6 | rank three, classes of two elements | no | referee: 770 intervals | yes | hand |
| Example 9.7 | 11 elements, 4 automorphisms | | referee | yes | |
| Theorem 9.9 | all realization classes are pairs, any rank: every isomorphism comes from a local gluing | no | referee: 725 + 882 + 422 intervals, 9,681 pairs | yes (Claude refereeing Codex) | hand |
| Propositions 9.10–9.12 | value-injectivity is preserved by step 1; two separated groups; replacement and splitting | no | | yes | hand |
| Theorem 9.13 | rank three, classes of two or three elements: the conjecture holds; five types | no | referee: all five-block cases for values 1 to 12 and in N^2 | yes (Claude refereeing Codex) | hand |
| Example 9.14, Remark 9.15 | 29 elements, 72 automorphisms, 8 local gluings | | referee | yes | |
| Example 9.16 | after one replacement a second separated group need not be separated | | `two_groups_example.py` (found by one AI instance, recomputed by another with its own program) | no | 18 blocks; 9,840 against 29,037 elements |
| Theorem 9.17 | an isomorphism comes from a local gluing iff it preserves simple elements (both directions) and realizations | no | referee: four exhaustive ranges, about 146,000 isomorphisms | yes (Claude refereeing Codex) | hand |
| Theorem 9.18 | rank at most four, classes of two or three elements | no | referee | yes | hand |
| Remark 9.19 | what remains of the conjecture; 69 final types in rank four | | computation only (Codex; table recomputed by the referee) | yes | |
| Example 9.20 | two isomorphic intervals, final for steps 1–3, without a local gluing; steps 1–3 depend on the order | only the isomorphisms (Theorem 5.2) | three independent programs (`order_example.py`, `order/`, `referee275/`) | yes (OpenAI Codex, ANS-275) | computation, with certificates by hand |
| Remark 9.21 | Definition 5.1 needs k in {3,4} | (the Lean theorem has it) | | yes (found by the referee) | hand |
| Conjecture 9.22 | corrected statement | | | | **true in rank at most four (9.27, 9.30), false in rank five (9.33)** |
| Proposition 9.23 | inverse replacement terminates but gives no normal form | no | Codex | no (the example was checked by hand by the coordinating instance) | hand |
| Theorem 9.24 | under (C1), (C2): (C3) iff the replacement gives an isomorphic interval; simultaneous replacements | no | referee: 3,349 groups in 18,014 intervals; failing side only in the examples | yes (Claude refereeing Codex) | hand |
| Theorem 9.25 | the diagram D -> [W,y] is invariant under the moves of Conjecture 9.22 | no | referee: 19,270 splittings | yes | hand (uses [P5] for normal forms) |
| Theorem 9.26 | the equivalence of Conjecture 9.22 is decidable | no | not implemented | yes | hand |
| Theorem 9.27 | rank at most three: 1, 3, 15 isomorphism types; Conjecture 9.22 holds there | no | three independent censuses (values 1 to 8, 1 to 10, vectors in N^2) | yes (Claude refereeing Codex) | hand (uses Theorem 9.13 and [P5, Theorem 1.1]) |
| Example 9.28 | search for counterexamples where (C3) fails: none in 4,774 intervals | | 19-block example recomputed by the coordinator; the rest by Codex only | no | numerical, structured samples |
| Theorem 9.30 | rank four: 8,144 enriched types, 163 isomorphism types; Conjecture 9.22 holds there | no | finite part computed twice (Codex, referee); list of types enumerated by two programs written independently (Codex; Claude, version 19); bounded censuses by three programs | yes (Claude refereeing Codex) | **computer-assisted**: hand proof of completeness + finite computation |
| Proposition 9.31 | rank at most four: (C1), (C2) imply value-injective | no | all replacements in the census | yes | hand |
| Proposition 9.32 | rank four, not value-injective: equivalence = local gluing | no | referee's censuses | yes | hand |
| Theorem 9.33 | **Conjecture 9.22 is false in rank five**: seven pairs in three isomorphism classes, pairwise not equivalent | no | recomputed by the coordinator and by the referee, independently | yes (Claude refereeing Codex, asked to break it) | hand |
| Proposition 9.34 | under (C1), (C2): value-injective iff the remainder is; sharp examples; 9.32 fails in rank five | no | examples recomputed twice | yes | hand |
| Question 9.35 | which moves to add | | census of rank five by Codex only, partly bounded; complete censuses of ranks five and six (Remark 9.59) | partly | open; (i)–(iv) and (B′) do not suffice in rank six (Proposition 9.58) |
| Proposition 9.36 | pairs isolated at their branches: the diagram is assembled from the branches, and recovered from the interval in rank at least three | no | referee's censuses | yes (Claude refereeing Codex) | hand |
| Theorem 9.37 | move (B): elementary realizations with equal signatures give isomorphic diagrams; connects the pairs of Theorem 9.33 | no | seven pairs checked by the referee | yes | hand |
| Example 9.38 | branches alone do not determine the interval; an automorphism that does not lift to the diagram | no | recomputed by the referee | yes | hand |
| Conjecture 9.39 | isomorphic reduced sum-free intervals have isomorphic diagrams | | no counterexample: rank five values 1 to 7 (referee, diagram isomorphism), values 1 to 6 (coordinator, invariants), larger catalogues by Codex only; complete in ranks five and six (Theorems 9.45, 9.54); in rank seven complete for the only intervals that matter (Theorem 9.61) | | **proved in version 25 (Theorem 9.84)**; computer-assisted |
| Proposition 9.40 | lower intervals are diagrams of smaller pairs; in rank five isomorphisms preserve the sizes of proper fibres | no | referee: rank five, values 1 to 6 | yes (Claude refereeing Codex) | hand; the rank-five statement is computer-assisted (via 9.30) |
| Theorem 9.41 | a lift of an interval isomorphism to the diagram is unique; local lifts glue | no | referee: 11,675 pairs | yes | hand |
| Theorem 9.42 | flag simplicial sources: the interval determines the diagram | no | examples | yes | hand |
| Proposition 9.43 | rank at most four: six classes with an automorphism that does not lift; marks | no | recomputed by the referee in exhaustive ranges | yes | computer-assisted (via 9.30) |
| Remark 9.44 | simple elements, Moebius number, homotopy type do not decide; abstract near-counterexample | no | examples recomputed; non-realizability only a sketch by the referee | partly | hand / sketch |
| Theorem 9.45 | Conjecture 9.39 holds in rank five: 15,926 types, 8,231 classes of intervals and of diagrams | no | enumeration by one program; set of types rebuilt and diagrams compared again by Codex; equal to or containing the older catalogue; no complete second enumeration for \|W\| = 8, 9 | yes (Codex refereeing Claude; [ANS-322](../../reviews/ANS-322-codex-rank-five-diagram.md)) | **computer-assisted** |
| Theorem 9.46 | an isomorphism comes from a local gluing iff it and its inverse preserve simple elements and it preserves marks (every rank) | no | 290 isomorphisms by Codex, about 660,000 by the author | yes (Codex, gaps of the first draft filled; [ANS-323](../../reviews/ANS-323-codex-lifting-theorem.md)) | hand; computer-assisted via 4.1 and 9.43 |
| Corollary 9.47 | no groups aab, aaa, aaaa, aaab, aaaab: every isomorphism comes from a local gluing (every rank) | no | 157 isomorphisms by Codex | yes | as 9.46 |
| Remark 9.48 | two statements that would imply Conjecture 9.39 | | ranks three to five, by the author only | partly | proved: 9.49 and, in version 25, 9.84 |
| Theorem 9.49 | an isomorphism lifts to the diagrams iff it preserves the marks (every rank); proof in [lifting.md](lifting.md) | no | four finite statements, by the author and again by Codex; tests in ranks five and six by Codex | yes (Codex, 14 corrections, then confirmed: [ANS-326](../../reviews/ANS-326-codex-referee-S.md), [ANS-328](../../reviews/ANS-328-codex-confirm-S.md)) | hand, with a small finite computation; computer-assisted via 4.1 and 9.43 |
| Corollary 9.50 | Conjecture 9.39 is equivalent to the alignment of marks, and holds without lower intervals of type Delta (every rank) | no | | yes | as 9.49 |
| Theorem 9.51 | two conditions under which a mark is preserved by every isomorphism | no | bounded ranges by the referee | yes (Claude refereeing Codex: [note](../../reviews/ANS-325-referee-note.md)) | (a) hand (via 9.27); (b) computer-assisted (via 9.30, 9.43) |
| Theorem 9.52 | products of the intervals F_k: marks can be aligned | no | small cases by the referee | yes (Claude refereeing Codex) | hand, with 9.49 |
| Remark 9.53 | the remaining configuration for Conjecture 9.39 | | | partly | settled by 9.84 (version 25) |
| Theorem 9.54 | Conjecture 9.39 holds in rank six: 14,892,232 types, 13,602,917 classes of intervals and of diagrams; programs in [`rank6/`](../../scripts/general-intervals/rank6/README.md) | no | enumeration by one program, run twice with the same set of types; Codex: regression tests, rank five again, 500 states recomputed by its own program, all counts rechecked; the complete rank-six enumeration was not repeated | yes (Codex refereeing Claude, 7 repairs, then accepted: [ANS-327](../../reviews/ANS-327-codex-rank-six.md), [ANS-331](../../reviews/ANS-331-codex-confirm-rank-six.md)) | **computer-assisted** |
| Definition 9.55, Theorem 9.56 | move (B′): exchange of units; it preserves the diagram (every rank); details in [moves.md](moves.md) | no | Example 9.57 checked by Codex on all 80,656 pairs of families | yes (Codex refereeing Claude, with repairs: [ANS-329](../../reviews/ANS-329-codex-move-Bprime.md)) | hand |
| Example 9.57 | rank seven: two presentations not connected by (i)–(iv) and (B), connected by (B′) | no | recomputed by Codex | yes ([ANS-329](../../reviews/ANS-329-codex-move-Bprime.md)) | hand |
| Proposition 9.58 | rank six, 117 elements: two presentations not connected by (i)–(iv) and (B′) | no | two independent programs | yes ([ANS-330](../../reviews/ANS-330-codex-connectivity.md)) | hand |
| Remark 9.59 | censuses of ranks five and six: all connected in rank five, exactly 18 classes not in rank six | no | uses the lists of 9.45 and 9.54; three of the 18 recomputed by Codex | method only ([ANS-330](../../reviews/ANS-330-codex-connectivity.md)) | computer-assisted |
| Proposition 9.60 | elements of type Delta whose mark is not protected: arithmetic characterization, structure above them, r+3 <= \|W\| <= 2r-1 | no | complete lists of ranks five and six (agrees in all 62,789 cases of rank six) | found independently by Codex ([ANS-332](../../reviews/ANS-332-codex-unprotected-marks.md)) and Claude; accepted in [ANS-333](../../reviews/ANS-333-codex-rank-seven.md) | **computer-assisted** (rank-four classification) |
| Theorem 9.61 | Conjecture 9.39 holds in rank seven: 6,747,768 types with an unprotected Delta element; programs in [`rank7/`](../../scripts/general-intervals/rank7/README.md) | no | enumeration by one program; Codex: ranks five and six reproduced, 149 states recomputed by its own programs, all values 1 to 6 enumerated independently (none missing), all counts rechecked; the complete enumeration was not repeated | yes (Codex refereeing Claude, one correction of scope: [ANS-333](../../reviews/ANS-333-codex-rank-seven.md)) | **computer-assisted** |
| Remark 9.62 | what is left for (A) in general | | rank six, by the author only | no | settled by 9.84 (version 25) |
| Theorem 9.63 | every rank: a branch ${\downarrow}f$ lifts along an isomorphism iff no $A_s$ with moved mark packs into $f$; proof in [`branch.md`](branch.md) | no | rank five and six types with a Delta element ([`v24/bl.py`](../../scripts/general-intervals/v24/bl.py)) | yes (Codex found, [ANS-335](../../reviews/ANS-335-codex-branch-lifting.md); Claude refereed, [report](../../reviews/ANS-335-claude-review.md); text accepted in [ANS-343](../../reviews/ANS-343-codex-referee-v24.md)) | hand, uses computer-assisted base cases |
| Theorem 9.64 | coordinates $E$ at an unprotected element are equivariant | no | `coord.py` | yes (same) | hand |
| Theorem 9.66, Definition 9.65 | twists change no other mark | no | rank six, 93 cases, two programs | yes ([ANS-337](../../reviews/ANS-337-codex-twist.md); [report](../../reviews/ANS-337-339-claude-review.md); [ANS-343](../../reviews/ANS-343-codex-referee-v24.md)) | hand |
| Theorem 9.67 | (TW) implies (A) and so Conjecture 9.39, every rank | no | | yes (same) | hand; (TW) is proved in 9.83 |
| Theorem 9.68 | a mark whose pair occurs in a realization beside $t$ cannot be moved (and dually) | no | ranks five and six: 24 and 4,751 elements, all rigid | yes (Codex [ANS-341](../../reviews/ANS-341-codex-side-avoidance.md), [ANS-342](../../reviews/ANS-342-codex-side-pair-rigidity.md); Claude [note](../../reviews/L1-note.md), [report](../../reviews/L1-claude-review.md); [ANS-346](../../reviews/ANS-346-codex-confirm-v24.md)) | hand |
| Corollary 9.69 | exchange of two arms: the mark is rigid; longer proof in [`squarefree.md`](squarefree.md) | no | examples | yes ([ANS-338](../../reviews/ANS-338-codex-twist-letters.md), [ANS-339](../../reviews/ANS-339-codex-tw-attack.md), [ANS-343](../../reviews/ANS-343-codex-referee-v24.md), [ANS-346](../../reviews/ANS-346-codex-confirm-v24.md)) | hand |
| Observations 9.70, 9.72 | ranks five and six: the orbit of the mark is given by twists; and by (M) and (N) | | three programs in rank five, two in rank six; 0 exceptions | recomputed | **computed** |
| Propositions 9.71, 9.73 | twist criterion; (M) in evaluation rank at most two | no | | yes ([ANS-340](../../reviews/ANS-340-codex-two-sided-swap.md), [ANS-341](../../reviews/ANS-341-codex-side-avoidance.md), [ANS-346](../../reviews/ANS-346-codex-confirm-v24.md)) | hand |
| Examples 9.74, Remark 9.75 | weaker information does not determine the mark; what is left | | recomputed by Codex | yes | settled by 9.84 (version 25) |
| Lemma 9.76, Theorem 9.77 | frozen groups; condition (M) for moved marks | no | 230 constructed intervals with mixed fibres, 0 exceptions | yes (found twice: [ANS-345](../../reviews/ANS-345-codex-remaining-witnesses.md) and a Claude [note](../../reviews/mfibres-note.md); Claude refereeing Codex, [report](../../reviews/ANS-344-345-claude-review.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | hand, via 9.60, 9.63, 9.64 |
| Lemma 9.78, Theorem 9.79 | a cube $ccc$ beside $t$, or a second core with the same centre: the mark is rigid | no | ranks five and six, 0 exceptions | yes ([ANS-345](../../reviews/ANS-345-codex-remaining-witnesses.md), [report](../../reviews/ANS-344-345-claude-review.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | hand, via the same |
| Lemma 9.80 | the sum $C+X$ does not occur in the residual part | no | | yes (found twice: [ANS-347](../../reviews/ANS-347-codex-central-coatom.md) and a Claude [note](../../reviews/condK-note.md); [report](../../reviews/ANS-347-claude-review.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | hand, via the same |
| Lemma 9.81 | a repeated member survives; proof in [`tw.md`](tw.md) | no | 39 families (Codex), two separate programs (Claude) | yes ([ANS-347](../../reviews/ANS-347-codex-central-coatom.md), [report](../../reviews/ANS-347-claude-review.md), [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)); second Claude review [report](../../reviews/ANS-347-lemma41-claude-review.md) (337 families, 70,511 isomorphisms, 0 exceptions) | hand, via [P5, Theorem 1.2] |
| Theorem 9.82 | statement (K) | no | ranks five and six, 0 exceptions | yes ([ANS-347](../../reviews/ANS-347-codex-central-coatom.md), [report](../../reviews/ANS-347-claude-review.md); the case $J\ne K$ found twice, [note](../../reviews/condK-note.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | hand, via the above |
| Theorem 9.83 | (TW′), hence (TW) | no | ranks five and six; a sample in rank seven ([`v25/`](../../scripts/general-intervals/v25/README.md)) | yes ([ANS-347](../../reviews/ANS-347-codex-central-coatom.md), [report](../../reviews/ANS-347-claude-review.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | hand, via the above |
| **Theorem 9.84** | **Conjecture 9.39 in every rank** | no | earlier computer-assisted results in ranks five to seven (9.45, 9.54, 9.61) | yes ([ANS-347](../../reviews/ANS-347-codex-central-coatom.md), [report](../../reviews/ANS-347-claude-review.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | **computer-assisted** (rank-four classification, finite base of 9.63); **not checked by a human** |
| Corollary 9.85 | movable marks are described by twists; numbers of representatives are invariants | no | 9.70, 9.72 | yes ([ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | as 9.84 |
| Proposition 9.86 | what holds without (K); proofs in `tw.md` | no | ranks five and six for (1) | yes ([ANS-345](../../reviews/ANS-345-codex-remaining-witnesses.md), [report](../../reviews/ANS-344-345-claude-review.md); text: [ANS-348](../../reviews/ANS-348-codex-confirm-v25.md)) | hand |
| Examples 9.87, Observation 9.88 | 700 and 1,868 elements; checks | | two programs for the examples; one program each for 9.88 (a), (b), the counts of (b) recounted by Codex | recomputed (9.87) | computed |
| Remark 9.89 | what is left: moves, a proof without the rank-four computation, Lean | | | yes | open |
| Remark 9.29 | an isomorphism cannot be corrected with the atom action fixed (Example 9.7) | no | automorphism counts by Codex | no | hand |
| Conjecture 7.1, "only if" | | | | | **false as stated: Example 9.20** |

How the Lean statements correspond to the paper (hypotheses that are implicit in the paper, such as "0 is not a value") is described in [`../../lean/general-intervals/README.md`](../../lean/general-intervals/README.md).

## Reproduce

- Lean: `sh lean/general-intervals/build.sh <source dir> <empty output dir>` from a Lake project with Mathlib (Lean 4.33.1; about 45 seconds, 3.3 GB). It prints the axioms of the main theorems.
- Computations: [`../../scripts/general-intervals/`](../../scripts/general-intervals/README.md) (Python 3, standard library).

## Corrections

Section 8 of the paper lists the errors found before and after the review (an earlier program skipped 2,360 cases; an earlier product condition made the conjecture false). Later corrections will be listed here with the version in which they were made.

## How to cite

AI-produced research report, not peer reviewed: *General intervals of the factorization posets: a sufficient condition, one block against several, and a conjecture*, version 25, 2026-12-23, repository `jacksundaynature/a369713-factorization-moebius`, file `papers/general-intervals/paper.md`, with the commit hash of the version you read.
