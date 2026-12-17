# Intervals in the factorization posets: products, gluing, and the classification of isomorphic lower intervals

Read [paper.md](paper.md) (version 12, 2026-12-18). It is GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences. This is the fifth paper of the series; it continues Section 3 of [the Cohen–Macaulay paper](../cm-classification/paper.md) (structure of intervals, the two false simplifications) and uses the automorphism theorem and shape reconstruction of [the automorphism paper](../automorphisms/paper.md).

## Status: read this first

- **Written by AI (Anthropic Claude). The source reports were refereed by AI (Anthropic Claude and, for the final classification report, OpenAI Codex). No human has checked any proof, computation or formalization.** The text of this paper had one AI referee report (`../../reviews/ANS-268-claude-referee-paper5.md`, the same model family as the author), whose replacements are applied.
- **Main theorem (Theorem 1.1).** Two lower intervals $[\hat0,x]$, $[\hat0,y]$ of multiset-partition posets are isomorphic if and only if the normal forms $N(x)$, $N(y)$ are related by a *gluing* (a bijection of the non-unit monomials below the blocks that is an isomorphism of the single-block posets on every maximal block and maps blocks to blocks). $N$ splits blocks $u^kv^\varepsilon$ ($k=3,4$, $\varepsilon\le1$) as $u^2,u^{k-1}v^\varepsilon$ when no other block contains $u^2$, and isolated blocks $u^2v$ as $u^2,uv$. Theorem 1.2: every isomorphism between normal forms is a gluing composed with automorphisms of nine kinds of components with at most two blocks (one of them, $\langle u^5\rangle$, is a single block).
- **What is in Lean** (`../../lean/Intervals.lean`, `IntervalRigidity.lean`, `IntervalGluing.lean`; standard axioms only; recompilations recorded in `../../lean/README.md`, not rerun here): the non-unit model, the product criterion for lower intervals, the freeness criterion for upper intervals, an interval that is no lower interval, Lemma LC and rigidity, Theorem I and its converse, Theorem G, rules I₃, R3, R3G, R2, and the counterexample showing that four local rules do not suffice. Added after the refereeing: the normal form (`ClassificationNormal.lean`), Theorem C with the complete partner lists (`ClassificationC.lean`, `ClassificationCconv.lean`), and Theorem A, i.e. Theorem 6.5 with Lemmas 6.2–6.4 (`ClassificationA.lean`), Propositions 6.6 and 6.7 (`ClassificationB.lean`), Propositions 6.8, 6.9 and Theorem 6.10 (`ClassificationLocal2.lean`, `ClassificationLocal3.lean`, `ClassificationThmB.lean`), Lemma 6.11 (`ClassificationS.lean`), and Corollaries 4.3 and 6.12 (`ClassificationCor.lean`; the last clause of 6.12, about colour bijections, is not included).
- **The main theorem (Theorem 1.1) is in Lean**: `lower_intervals_iso_iff` in `../../lean/ClassificationTheorem.lean`, with no hypothesis left and standard axioms only (added after the refereeing; `../../lean/build_classification.sh` compiles these 14 modules and the 6 modules `Decomp`, `LocalIso`, `Strong`, `Strong2`, `Upper`, `Upper2` in about 7 minutes with 5 GB). It does not use the finite computations below. Theorem 1.2 (structure of the isomorphisms) is `theorem12'` in `ClassificationStrong2.lean`.
- **Added in version 2:** Theorem 2.7 (an upper interval is isomorphic to some partition poset only if the element is free; in Lean, `../../lean/ClassificationUpper2.lean`) , Proposition 2.8 (in Lean, `../../lean/ClassificationUpperR.lean`) and Theorem 2.9 (for pairwise distinct blocks the relations between sums of blocks determine the upper interval and are determined by it; in Lean, `../../lean/ClassificationDistinct.lean`). 
- **Added in version 3, improved in versions 4 to 8:** Theorem 2.10 (the same for repeated blocks, if there are at least four different ones, which is best possible; in Lean, `../../lean/ClassificationMulti.lean`).
- **Added in version 9:** Theorem 2.11 (three different blocks are enough, apart from three families with four blocks; in Lean, `../../lean/ClassificationMulti3.lean`) and Corollary 2.12 (for at least three different blocks there is only one pair of kinds of partitions for which the equivalence fails; in Lean, `../../lean/ClassificationMultiExc.lean`). Theorem 2.13 (with at least six blocks there is no condition and no exception; in Lean, `../../lean/ClassificationMulti6.lean`) and Theorem 2.14 (the complete classification of upper intervals; since version 10 completely in Lean, `upper_iso_iff_all` in `../../lean/ClassificationUpperAll.lean`).
- **Added in version 11:** Corollary 2.15 (the classification for factorizations of integers, in terms of equations between products of factors; in Lean, `../../lean/ClassificationUpperNat.lean`) and Theorem 2.16 (automorphism groups of upper intervals; in Lean, `../../lean/ClassificationUpperAut6.lean`, with a computed list for at most five blocks). For Theorems 2.9 and 2.10 three web searches, and for the classification (Theorem 2.14) three more, found no prior statement (Section 1.4); none was made separately for Theorem 2.7 and Proposition 2.8.
- **What is not in Lean:** a few smaller statements (table in Section 1.3), the counts of Section 7.3 and numerical examples. The proofs in the text are by hand; some use **exhaustive finite computations** (Table 6.1 of the paper), which the Lean proofs do not need.
- **Finite computations** are replayed by `python3 verify/run_all.py` (standard library only; about 30 s, peak about 150 MB; `verification_summary.txt`). The verifier is adapted from the OpenAI Codex referee's program (ANS-267); the Claude referee (ANS-266) reproduced the same finite inputs with independent code. These are AI-written programs.
- **Novelty is not established.** Two web searches and those of the source reports found no prior statement; we did not obtain Ziegler (1986) and did not reread Hersh–Kleinberg (2009) for this question.
- **Corrections.** `inconsistencies.md` lists the errors and gaps found by the referees and the formalization (all corrected in the sources) and three small gaps found while writing (part C; conclusions unchanged).

## Files

| File | Content |
|---|---|
| `paper.md` | The paper |
| `inconsistencies.md` | Reconciliation with the source reports |
| `verify/common.py` | Model, posets, isomorphism search, partner enumeration, normal form, gluing search |
| `verify/check_mass8.py` | All 1,011 multisets of non-unit degree $\le8$: classes, $N$, Theorem 1.1, base of Theorem C, product criteria, Table 7.2 |
| `verify/check_C6.py` | Degree 6 of Theorem C |
| `verify/check_R2.py` | Basic isomorphisms of R2, product rule, local isomorphisms (Proposition 3.7) |
| `verify/check_local.py` | Lemma 6.4, Propositions 6.8, 6.9, Lemma 6.13, Lemma 6.11 (finite part), atom-graph cross-check |
| `verify/check_examples.py` | Proposition 2.6, Proposition 7.1, Example 6.1, Corollary 4.3, Example 7.2 |
| `verify/check_audit.py` | Folder hygiene (no local paths or e-mail addresses, docstrings, size) |
| `verify/run_all.py` | Runs everything and writes `verification_summary.txt` |
| `verification_summary.txt` | Output of the last run |

## Sources

Reports ANS-257, ANS-259, ANS-261, ANS-263, ANS-265 (Anthropic Claude) and referee reports ANS-258, ANS-260, ANS-262, ANS-264, ANS-266 (Anthropic Claude, same model family as the author) and ANS-267 (OpenAI Codex), in `../../reviews/`.
