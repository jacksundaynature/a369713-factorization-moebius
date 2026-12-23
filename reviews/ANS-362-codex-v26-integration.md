# REQ-362: Version-26 integration review

**Verdict: CORRECT for the requested mathematical changes. GAP in publication cleanup: several newly bundled records and archived programs retain internal working paths. No WRONG mathematical claim was found.**

Line numbers below refer to the frozen `stage26` files. **PROVED** means justified by written arguments relative to the cited inputs; it does not imply that every cited input is free of finite computation.

## 1. `branch.md`, Section 2, and the C₅ citation

### Rank-at-most-four argument — CORRECT, PROVED

The rewritten argument at `branch.md:43–58` covers all cases without invoking the rank-four census.

- With no Δ element, the mark condition is vacuous, and [H], Proposition 1.1 and Theorem 4.1 give a lift.
- With a Δ element outside the six exceptional classes, the rank is four. [H], Theorem 3.1 preserves marks, and Theorem 4.1 gives a lift.
- For the six exceptional classes, [H], Proposition 2.9 and the rank-three results give diagram isomorphisms from both presentations to the standard model, preserving their actual marks.

The conjugation at line 45 has the correct direction:
\[
\alpha=\kappa'\beta\kappa^{-1}.
\]
If \(K,K'\) are the corresponding diagram isomorphisms and \(\gamma_\alpha\) is a principal lift in the model, then
\[
(K')^{-1}\gamma_\alpha K
\]
is a principal lift for \(\beta\). Conversely, conjugating a principal lift for \(\beta\) gives one for \(\alpha\). Because \(K,K'\) preserve marks and packing, admissibility is transported as well.

Thus the table applies to arbitrary presentations, rather than only to the displayed numerical representatives. The parenthetical reference to Proposition 9.43 at line 43 identifies the exceptional classes; its census is not a premise.

### Citation in (E3) — CORRECT, PROVED

At `branch.md:158`, [H], Lemma 2.10 supplies precisely the statement needed: in C₅, the unique rank-three element having one atom below it is
\[
q(\{ccc,cc\}).
\]

Proposition 9.60 identifies the corresponding C₅ cover on the target side. Consequently its distinguished rank-three element is \(q'(\{ppp,pp\})\). This cannot equal \(q'(\langle p^4\rangle)\): their representatives have two and one merged groups, respectively. Lemma 2.5 distinguishes them.

No finite C₅ check remains necessary here.

## 2. New proofs and status labels in `paper.md`

### Theorem 9.51(b) — CORRECT, PROVED

The proof at `paper.md:603` correctly:

1. obtains the equivalence in condition (b) from [H], Proposition 5.1;
2. restricts the isomorphism to the rank-four lower intervals using Proposition 9.40;
3. applies [H], Theorem 3.1 and Corollary 3.2 to preserve their marks.

The marks in these lower presentations are the original marks. The argument does not use Theorem 9.30 or Proposition 9.32, and introduces no circular dependence on Theorem 9.84.

### Proposition 9.60 — CORRECT, PROVED

The replacement proof at `paper.md:635` faithfully summarizes [H]:

- unprotectedness is (U1) together with the exceptional-class condition on all covers;
- [H], Proposition 2.7 identifies this with (U1)–(U3);
- Lemmas 2.1–2.3, Corollary 2.4 and Lemma 2.6 describe residual-pair covers and exclude attachments;
- Section 2.6(b) supplies frozen outputs and the residual interval.

For completeness, putting \(r_0=r-3\) and \(n_0=|W_0|\), reducedness gives
\[
r_0+1\le n_0\le2r_0.
\]
Adding the five core entries yields
\[
r+3\le |W|\le2r-1.
\]
Thus the stated bound is retained by the hand argument.

### Status audit

| Result | Verdict |
|---|---|
| Theorem 4.1, lines 160, 180 | **CORRECT.** The alternative hand proof for \(n=4,5,6\) is explicitly attributed to [H]; the older computation is retained as such. |
| Theorem 9.30, line 461 | **CORRECT.** Still computer-assisted; correctly excluded from the proof of 9.84. |
| Proposition 9.43, lines 549–560 | **CORRECT.** The hand lifting criterion and exceptional-model table are separated from the computer-assisted count of 163 classes. |
| Theorem 9.46, line 581 | **CORRECT qualification.** The text expressly leaves its rank-four dependency audit unresolved and does not assert a newly established entirely hand proof. |
| Theorem 9.49, line 593 | **CORRECT.** The base and four finite statements are replaced by the identified results of [H]. |
| Theorem 9.51(b), line 603 | **CORRECT.** The census dependency is removed by the new proof. |
| Proposition 9.60, lines 633–635 | **CORRECT.** The hand label is justified as above. |
| Theorem 9.63, lines 649–655 | **CORRECT.** The base now uses [H], including the standard-model transport checked in Section 1 above. |
| Theorem 9.84, lines 909, 917–948 | **CORRECT.** Independence from the rank-four census is distinguished from retained [P5] finite computations. |
| Remark 9.89, line 1007 | **CORRECT.** Both remaining computational inputs and the lack of a Lean formalization are stated accurately. |

**No newly asserted “hand” status among these results still requires the rank-four census.** The explicit small-map computations inherited from [P5] remain dependencies and are disclosed.

## 3. `paper.md`, results 9.90–9.96

**CORRECT: faithful summary of `propertyL.md`.**

| Passage | Correspondence and scope |
|---|---|
| Definition 9.90, lines 1016–1018 | Matches property L and the generalized reducedness convention in the appendix. |
| Theorem 9.91, line 1020 | Matches appendix Theorem 1.1, including reducedness, the whole-class condition and multiplicity one. |
| Theorem 9.92(1), lines 1022–1026 | Uses all equal-sum cross-member pairs in the definition of \(V\), as required. The model preserves families, realizations and equivalence. |
| Theorem 9.92(2), line 1026 | Correctly labelled computer-assisted. |
| Theorem 9.93, lines 1028–1030 | Matches appendix Theorem 5.1 for arbitrary pairs with L. Omitting reducedness is justified by the reduction at `propertyL.md:171`. The computational label is retained. |
| Example 9.94, lines 1032–1034 | Correctly excludes a **local gluing** to a sum-free pair and expressly leaves a sum-free presentation of the abstract interval unresolved. |
| Proposition 9.95, lines 1036–1038 | Correctly summarizes both counterexamples in every rank and the repaired minimality statement. |
| Remark 9.96, line 1040 | Correctly distinguishes sufficiency from necessity or maximality, preserves the rank-five open question and does not extend the sum-free censuses. |

The explanation at line 1030 correctly identifies the additional finite computation: the rank-four model theorem, specifically its three-entry-top case.

## 4. [P5] dependency rows and Lean names

**CORRECT.**

The rows at `paper.md:935–944` agree with [P5], Section 1.3, particularly its lines 90, 100, 105–127.

I also located all **26 concrete Lean declaration names**, expanding `partner_*` to the five named partner declarations. No cited declaration was missing.

The qualifications are appropriate:

- normalization declarations prove the relevant interval isomorphisms;
- Lemma 5.1’s explicit construction remains a hand input;
- existence statements and the complete explicit small-map data are distinguished;
- the cover lemma’s form in \(\mathcal U\) remains a hand transfer;
- [P5]’s Lean results are not presented as a formalization of their applications in paper 6.

The dependency tables in `paper.md:919–944` and `handrank4.md:747–772` are identical.

This was a source and declaration audit; I did not run Lean or replay the [P5] verifier.

## 5. Transfer of rewritten `branch.md`, Section 2, to property L

**CORRECT, with its existing computer-assisted dependency.**

The statement at `propertyL.md:263` remains valid after the rewrite.

Corollary 4.2 passes to sum-free models with the same letters, families, packing, fibres and marks. Transport an isomorphism between the original L intervals to their models and apply rewritten [B], Section 2 there. Transporting back preserves:

- which marks move;
- whether \(A_s\) packs into a family;
- admissibility;
- existence of a principal lift.

In particular, the new appeal to [H], Proposition 2.9 causes no problem: it is applied to the sum-free models. No assertion that arbitrary numerical equalities survive modelling is needed for this step.

## 6. `stage26_display.diff`

**CORRECT: no mathematical statement or proof argument is changed.**

I independently compared the staged hand-rank-four and property-L appendices with their confirmed frozen versions. Their differences are exactly included in the supplied display diff. The moves supplement agrees with `moves26_v2.md` after normalization of its opening heading.

The changes consist of publication formatting, links, historical wording and the two identified non-display updates:

1. **C₅ location:** `handrank4.md:281,743` correctly changes the reference to `branch.md`, Section **8**, where (E3) occurs.
2. **[P5] status information:** `handrank4.md:767–776` accurately expands the dependency rows and their Lean qualifications, as checked in Section 4 above.

## 7. References and publication cleanup

### References and numbering — CORRECT within the checks performed

Accounting for the destinations specified in `FILES.md`, I checked **392 relative Markdown file-link targets** across the 107 publication files. None was missing.

I also found:

- no duplicate primary result number in Section 9;
- all primary numbers 9.90–9.96 present;
- no undefined footnote reference in the six principal mathematical texts;
- no absolute `/Users/` or `/home/` path in the staged Markdown, Python or C++ files.

The mathematical references examined above point to the intended statements.

### Internal working paths — GAP, repairable publication issue

The referee listed internal working paths that remained in several bundled records and archived programs (a table of their locations is omitted here because it quotes those private paths). All were replaced by links to published files or by neutral descriptions before publication; no statement or proof was changed.

One additional wording repair is advisable at `handrank4.md:774`: copy `paper.md:948`’s narrower phrase, **“Theorem 9.30, and the number of classes in Proposition 9.43”**, to avoid suggesting that the qualitative lifting criterion is unused.

## 8. Independent numerical corroboration and limits

**NUMERICAL — six explicit standard presentations only.**

I wrote a fresh program from the partition, refinement and packing definitions, without importing the staged programs. It reproduced:

| Model | \(|D|\) | \(|P|\) | Automorphisms | Moving the mark | Admissible families per moving automorphism | Successful principal lifts |
|---|---:|---:|---:|---:|---:|---:|
| Δ | 12 | 11 | 6 | 4 | 11 | 68 |
| C₁ | 24 | 22 | 6 | 4 | 22 | 136 |
| C₂ | 36 | 32 | 4 | 2 | 34 | 140 |
| C₃ | 32 | 28 | 2 | 1 | 30 | 62 |
| C₄ | 22 | 20 | 2 | 1 | 20 | 42 |
| C₅ | 19 | 17 | 6 | 4 | 17 | 106 |

For all **582 pairs of an automorphism and a family**, a principal lift existed exactly when the family was admissible, and was unique when it existed. The program also confirmed the C₅ statement used in (E3) and the two diamond examples of Proposition 9.95.

These checks corroborate the model calculations; the arbitrary-presentation conclusions rest on the written transport arguments. No census, Lean compilation, network search or novelty assessment was performed. No new conjecture is proposed.

**The mathematical integration is accepted. The required remaining repairs concern publication paths and provenance wording, not the new theorem statements or proofs.**