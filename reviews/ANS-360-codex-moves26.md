**Confirmation referee report for REQ-360**

**Verdict:** The mathematical results of Sections 25–26 are **CORRECT**, and Section 29 correctly incorporates the repairs from ANS-356. The existing **[refereed]** labels are justified. Independent computation also confirms Example 29.6, including \(c_{\mathrm{full}}\) for all sixteen isomorphisms.

One survey sentence in Section 30 needs a scope correction. There is also a useful clarification concerning the meaning of \((N^*)\) in Example 29.5.

All line references below refer to the frozen `moves26.md`. **PROVED** means a mathematical argument using the cited prior results; **NUMERICAL** means exact finite computation over the stated range; **CONJECTURAL** means unproved.

**1. Sections 25–26: confirmation of the reorganized proofs**

| Item | Lines | Verdict | Earlier justification |
|---|---:|---|---|
| Definitions 25.1–25.3 | 28–57 | **CORRECT** | Definitions 2.1–2.3 and 6.1 of the text reviewed in ANS-354 |
| Lemma 25.4 | 59–61 | **CORRECT — PROVED** | Lemma 6.3 |
| Lemma 25.5 | 63–82 | **CORRECT — PROVED** | Lemma 6.4, including the original branch lemma |
| Proposition 25.6 and Theorem 25.7 | 84–92 | **CORRECT — PROVED** | Proposition 3.3 and Theorem 3.4, extended by Theorem 6.5 |
| Lemma 26.1, Theorem 26.2 and Corollary 26.3 | 98–112 | **CORRECT — PROVED** | Lemma 4.1, Theorem 4.2 and Corollary 4.3, with the extension in Theorem 6.5 |
| Lemma 26.4 and Corollary 26.5 | 114–124 | **CORRECT — PROVED** | ANS-352’s necessity repair and Proposition 6.6 |
| Remark 26.7 | 128 | **CORRECT — PROVED** | ANS-352, Section 5.2, and ANS-354’s verification of Remark 6.7 |

The correspondence table in Section 31, lines 290–303, is accurate. Proving \((N^*)\) first and recovering \((N)\) as a special case loses no argument.

The important points have all survived the rewrite:

- **Decoding:** Condition (B) prevents the two occurrences of an expansion pattern from having different sources. Each pattern therefore identifies one expanded source, and decoding patterns have disjoint occurrence supports.
- **Branch isomorphisms:** Condition (A) remains applicable after earlier expansion steps because every newly introduced member is a subgroup of its original source. For T3b, the proof retains both the rewriting of the internal cube and compatibility with adding the shared pair \(uv\).
- **Simultaneous expansion:** Conditions (N2) and (N3) identify exactly which original members must change. The sequential operators therefore compose to the non-iterated map \(e_X\).
- **Global consistency:** The branch inverses are restrictions of the single decoding map \(c_{X'}\). Consequently the branch maps agree on intersections.
- **Canonical necessity:** The proof retains the nontrivial argument establishing canonical (N2), and the automatic canonical (N3) argument using the seven-element ideal versus the five- or six-element alternatives.

The implication from (N1) to (A) and (B), at line 49, is also correct. Thus \((N)\) is indeed the stated special case.

**2. Section 29: application of ANS-356**

| Item | Lines | Verdict |
|---|---:|---|
| Proposition 29.1, T4a extension | 250–252 | **CORRECT — PROVED**, including the supplement |
| Obstruction to adding \(u^4v\) in the same form | 254 | **CORRECT — PROVED** |
| Definition 29.2 | 256–260 | **CORRECT** |
| Theorem 29.3 and its proof | 262–264 | **CORRECT — PROVED** |
| Remark 29.4 | 266–268 | **CORRECT — PROVED counterexample** |
| Example 29.5 | 270–272 | **CORRECT**, with the convention clarified below |

**Proposition 29.1.** The T4a argument includes everything required by ANS-356:

1. The two five-element principal ideals differ only in their top element.
2. Condition (A) separates the rewritten component from the remaining realization classes.
3. The expansion determines \(u^4\) uniquely.
4. Neither \(u^2\) nor \(u^3\) belongs to the expansion set below this realization class.
5. The canonical-set proof explicitly excludes a T4a image of a T3b class by comparing principal-ideal cardinalities:
   \[
   |\downarrow\langle u^3v\rangle|=7,\qquad
   |\downarrow\langle t^4\rangle|=5.
   \]

The previously omitted case is therefore repaired.

**Definition 29.2 and Theorem 29.3.** The quantifier in \(c_{\mathrm{full}}\) is correct: it covers **all pairs of non-realizations** in the rewritten diagram, in both directions.

The proof correctly separates order from equivalence. Steps 1–3 of Theorem 19.3 establish the order isomorphism \(\Phi\) and realization matching. They do not require cancellation of transported equivalence. Condition \(c_{\mathrm{full}}\) then handles every pair of non-realizations. The remaining equivalence class consists exactly of the realizations.

Consequently
\[
\alpha=c_{X'}\Phi e_X
\]
is a diagram isomorphism. Mark preservation follows from the cited Theorem 9.49. The two specializations at line 260 are valid, including the deduction of \(c_{\mathrm{full}}\) for an original \((B')\) move.

**Remark 29.4.** The counterexample is transcribed correctly. The exchange of \(p\) and \(r\) preserves the required endpoint tests but destroys the displayed non-realization equivalence. After decoding, the two images evaluate to
\[
\{27,33,74,93\}
\quad\text{and}\quad
\{27,60,66,74\},
\]
respectively. They are unequal. The strengthened condition excludes precisely this failure.

**Example 29.5.** The displayed map and its exclusions from single \((N^*)\) and \((B')\) moves are correct. A fresh replay confirms the 60 families and 55 equivalence classes on each side, including all \(60^2\) order comparisons and all \(60^2\) equivalence comparisons for the displayed map.

The last sentence,
> “Another isomorphism between the same two diagrams is a single move \((N^*)\),”

uses the **T4a extension** introduced in Section 29. Independently enumerating all eight diagram isomorphisms gives:

| Interpretation | Number that are \((N^*)\) |
|---|---:|
| Definition 25.3 with only T2, T3a and T3b | 0 |
| With T4a allowed | 4 |

This is consistent with the local convention, but I recommend adding **“with T4a allowed”** to that sentence.

**3. Example 29.6: independent verification**

**CORRECT — NUMERICAL.** I reconstructed the integer presentations from the displayed data and independently enumerated their realizations, families, covers, evaluation fibres and all diagram isomorphisms.

| Quantity | Source | Target |
|---|---:|---:|
| Realizations | 3 | 3 |
| Groups | 28 | 26 |
| Families | 2,604 | 2,604 |
| Interval elements | 2,556 | 2,556 |
| Units | 7 | 7 |

There are exactly **16 diagram isomorphisms**.

For every one, I constructed witnessing expansion sets, a core bijection and the local unit isomorphism, and checked:

- admissibility* of both expansion sets;
- both unit conditions;
- condition (a), including repeated groups;
- realization matching;
- the defining decomposition of \(\Phi\) on every rewritten family;
- preservation and reflection of equivalence on **all non-realizations**, as required by \(c_{\mathrm{full}}\).

The last check compares exact fibre partitions, thereby testing every pair without relying on fibre sizes alone.

The independent local factors are
\[
U=\{1^4\!\cdot10\},
\qquad
U'=\{1^2,1^3\!\cdot10\}.
\]
Their principal ideals have twelve elements and exactly one isomorphism. Eight full isomorphisms admit witnesses with two expanded core groups on each side; the other eight use three on each side.

The claimed exclusions are also correct:

- **No single \((N^*)\):** Every isomorphism sends
  \[
  \langle1^4\!\cdot10\rangle
  \longmapsto
  \langle1^2,1^3\!\cdot10\rangle.
  \]
  The source group has degree five and is not expandable, even with T4a allowed.
- **No single \((B')\):** The class
  \[
  g=17000^2\!\cdot53000
  \]
  has a non-simple image under every isomorphism. It is contained in no unit class: another realization contains \(17000^2\!\cdot32000\), which overlaps \(g\), but does not contain \(g\). Applying (U1) to these two realizations gives the same obstruction used in Section 28.2.

The chain assertion is correct as well. The added factor is independent, and the construction combines a core \((N)\) move with a \((B')\) exchange on that factor.

Example 29.6 can now be labelled **[refereed]**, citing this report.

**4. Audit of the referee labels**

Every existing **[refereed]** label has the stated support.

| Labelled material | Lines | Support |
|---|---:|---|
| Results of Sections 25–26 | 59–128 | ANS-352 and ANS-354, as detailed above |
| Result 27.1 | 134 | ANS-352’s eighteen comparisons and ANS-354’s \((N^*)\) check for the 117-element example |
| Table 27.3 | 153–173 | Earlier rank-six verification; additionally verified afresh here |
| Result 28.1 | 179–204 | ANS-354’s exhaustive enumeration of all 22,008 isomorphisms |
| Set 1 of Result 28.2 | 210, 230 | ANS-354’s 48 isomorphisms and unit obstruction |
| Proposition 29.1 and the \(u^4v\) obstruction | 250–254 | ANS-356 |
| Remark 29.4 and Example 29.5 | 266–272 | ANS-356, supplemented by the fresh checks above |

For Table 27.3, I checked all seventeen displayed certificates against the reconstructed diagrams. All **3,532** corresponding diagram isomorphisms were enumerated again and verified as \((N)\) moves. All seventeen table rows are unchanged from the previously reviewed table, apart from removal of its final auxiliary column. The twenty rows of Section 28.1 are also transcribed correctly.

The exclusions from referee coverage are accurately retained:

- the twenty positive \((B')\) computations, line 206;
- the other twelve sample comparisons, line 210;
- the random-test totals, line 234;
- the new rank-seven exception, line 281;
- the complete rank-seven comparison and its 482-pair count, line 285.

I did **not** repeat the complete rank-seven census or certify its 482-pair count. Those new results must remain **[not refereed]**. Section 31 correctly describes the limits of the earlier independent computations.

**5. Required scope correction in Section 30**

Line 281 says:
> “In all examples that we found, with one exception, another isomorphism between the same presentations is a move \((N^*)\) or \((B')\).”

**WRONG as an unrestricted summary.** Example 29.6 is another pair with no single move of either kind. It also falls within the literal preceding description concerning failure of (N2): every one of its isomorphisms has \(1^3\in X_0\), while this group is contained in the realization class \(1^4\!\cdot10\), contrary to (N2).

The intended rank-seven statement can be retained by restricting its scope. A suitable replacement is:

> In the rank-seven comparison reported in item 5, all but the following pair admit a single move \((N^*)\) or \((B')\) **[not refereed]**. Example 29.6 gives a further failure of connection by either single move, but its presentations are joined by a chain.

This repairs the survey sentence without changing any theorem or upgrading the status of the census.

The remaining all-rank sufficiency statements and the decreasing-\(\delta\) strategy remain **CONJECTURAL**, as stated.

**6. Reproducibility and limitations**

The independent checking artifacts are in the assigned working folder:

| File | Purpose |
|---|---|
| `check_review.py` | Table transcription, all seventeen rank-six certificates, and Examples 29.5–29.6 |
| `graph_iso_fast.cpp` | Exhaustive diagram-isomorphism enumeration |
| `previous356.py` | Local copy of the earlier independent verifier |
| `table27_results.json` | Rank-six results |
| `example295_results.json` | Alternative-isomorphism counts |
| `example296_results.json` | All sixteen \((R)\) certificates |
| `review360.log`, `recheck356.log` | Verification output |

Reproduction commands:

```sh
c++ -O3 -std=c++17 graph_iso_fast.cpp -o graph_iso
nice -n 15 python3 -B check_review.py > review360.log 2>&1
nice -n 15 python3 -B previous356.py > recheck356.log 2>&1
```

Both verification programs completed successfully; their logs end with `ALL REVIEW ASSERTIONS PASSED` and `ALL ASSERTIONS PASSED`, respectively.

The sandbox denied the requested `nice` priority adjustment; the commands nevertheless executed and completed. No workaround was used. No network access or Lean execution was used, and no answer file was written.