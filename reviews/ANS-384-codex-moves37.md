# ANS-384 — Confirmation of Section 37

**Verdict: CORRECT.** The frozen `moves37.md` faithfully incorporates ANS-381, including its Step 1 completion, full Step 0 product argument, exclusion of (R+) in both directions, and restriction to chains of reduced sum-free presentations. No mathematical repair is required.

The numerical data agree with REQ-381 and with fresh computations described below. All proposed Version 31 notes are accurate as dated updates. Question 9.35 remains open.

Line references concern the submitted `moves37.md` (now Section 37 of [`moves.md`](../papers/general-intervals/moves.md)) unless another file is named.

**1. Findings by location**

| Location | Verdict |
|---|---|
| Status and attribution, line 3 | **CORRECT** |
| Introduction and conventions, lines 7–9 | **CORRECT**; scope is explicit |
| Example 37.2, lines 13–34 | **CORRECT** |
| Example 37.3, lines 36–79 | **CORRECT** |
| Theorem 37.4, statement, line 83 | **CORRECT** |
| Step 0, lines 87–91 | **CORRECT** |
| Step 1, lines 93–117 | **CORRECT**; the ANS-381 gap is repaired |
| Steps 2–4, lines 119–123 | **CORRECT** |
| Step 5: (R+), line 125 | **CORRECT**, in both directions |
| Remark 37.5, line 127 | **CORRECT** |
| Explanation 37.6, line 129 | **CORRECT** in context; optional clarification below |
| Scope of the counterexamples, 37.7, lines 131–136 | **CORRECT** |
| Dependencies and limitations, 37.8, lines 138–143 | **CORRECT** |
| Open questions, lines 145–149 | **CORRECT** |
| Proposed earlier-section notes, lines 157–164 | **CORRECT** |
| Proposed Remark 9.89(a) sentence, lines 168–170 | **CORRECT** |

**2. Numerical verification**

**NUMERICAL — exhaustive enumeration of the four specified finite presentations.** I copied the independent REQ-381 enumerator and checker into the assigned working folder. A new audit program parsed the numerical presentations and displayed tables from the current manuscript. This is a fresh execution of the previous independent implementation, with a new transcription audit; it is not a third independent implementation.

The recomputed data agree exactly with the saved REQ-381 enumeration objects.

| Example | Side | \(|W|\) | Rank | Realizations | Groups | Families | Interval elements |
|---|---|---:|---:|---:|---:|---:|---:|
| 37.2 | \(A\) | 16 | 11 | 2 | 46 | 11,873 | 11,872 |
| 37.2 | \(B\) | 17 | 11 | 2 | 43 | 11,873 | 11,872 |
| 37.3 | \(A\) | 23 | 16 | 2 | 66 | 515,623 | 515,622 |
| 37.3 | \(B\) | 24 | 16 | 2 | 62 | 515,623 | 515,622 |

All four pairs are reduced and sum-free. In every case, the only nonsingleton equivalence class consists of the two realizations. Every realization displayed at lines 17–18 and 45–46 matches the enumeration.

For Example 37.3, both sides have branch sizes
\[
7\cdot15\cdot5^5=328,125,\qquad
12\cdot5^6=187,500.
\]
Their intersections are exactly
\[
\{\varnothing,\langle50,159\rangle\}
\quad\text{and}\quad
\{\varnothing,\langle269,340\rangle\},
\]
respectively. Thus the stated total \(515,623\) follows.

The following checks also passed:

- Every entry of the eight class correspondences in Example 37.2 and the twelve correspondences in Example 37.3, including the **written order of the values**.
- Consistency of all induced subgroup maps where classes overlap.
- All twelve entries of the unit table at lines 57–62, including repeated members, and every lower cover of that local table.
- Full-map bijectivity on all 11,873 and 515,623 families, respectively, with realizations and equivalence respected.
- The admissible* conditions, core-group bijections, and packing conditions: 43 core groups for Example 37.2 and 57 for Example 37.3.
- Condition (U1) on both rewritten sides of Example 37.3.

The statement at line 75 is accurate: the correspondence sends \(25\) to \(55\) in one class and to \(305\) in another, while remaining consistent on groups.

**AUDIT OF PRIOR NUMERICAL CHECKS.** The cover totals at lines 32 and 77 agree with the saved exhaustive REQ-381 logs:

| Example | Families covered by the logs | Lower-cover incidences |
|---|---:|---:|
| 37.2 | 11,873 | 77,249 |
| 37.3 | 515,623 | 4,809,374 |

For Example 37.3, the five logged chunks are contiguous, cover every family exactly once, and sum to the stated total. These full cover checks were audited from their saved records, rather than rerun in this request.

**3. The theorem and its completed proof**

**PROVED, conditional on the cited structural inputs and the verified finite data — Step 0 is correct.** Exclusive atoms from different branches have no proper common upper bound. In a nontrivial product decomposition, placing two such atoms in different factors would produce a rank-two common upper bound, contradicting the top rank of sixteen. Therefore all exclusive atoms lie in one factor. That factor’s top is already the top of the interval, forcing the other factor to be trivial.

This handles lists and splitting. The argument also correctly excludes move (iv) in either direction: the nontrivial factor’s diagram has two realizations over its top and therefore is not value-injective. The distinction between existence of a diagram isomorphism and lifting a prescribed interval isomorphism is correctly retained at line 87.

**PROVED, with the stated P5 inputs — Step 1 contains the complete ANS-381 repair.** In particular:

1. It explicitly admits the alternative normalized special component
   \[
   \{wt,wwt\}.
   \]
2. The second branch forces the common atom to be a pair of distinct values.
3. In \(\downarrow\{ww,wwt\}\), the two atoms have respectively three and two rank-two elements above them. Consequently an automorphism cannot exchange them.
4. Under the alternative placement, the gluing would send the common atom to the repeated pair \(ww\), contradicting the second branch.
5. Normalization fixes atoms, so comparison of the two normalized branches is legitimate.

The normalization-step count is also correct. Each step creates a pair class that persists; the final normal forms each have exactly one pair class. The excluded inverse patterns and the remaining possibilities give precisely the two cardinalities:
\[
\begin{array}{c|cc}
&\text{type I}&\text{type II}\\ \hline
|W|&23&24\\
S_1&\{w^3t\}+F_4+5F_3&\{ww,wwt\}+F_4+5F_3\\
S_0&\{r^4s\}+6F_3&\{rr,rrrs\}+6F_3.
\end{array}
\]
The unequal branch sizes prevent exchanging their labels.

**PROVED — Steps 2–5 correctly exclude every crossing between the types.**

- A local gluing preserves cardinality. A replacement requires a common class, which type I lacks.
- For (B′), the image of \(\langle g_C\rangle\) cannot be simple: its seven-element lower set cannot become the fifteen-element lower set of the only available four-element class. The common atom then propagates its unit into the other realization by (U1), contradicting absence of a common class.
- For (N*), the unexpandable five-element class \(h_C\) must have a simple five-element image. Type II has no such group.
- Every defined (R+) has, on one side, a five-element member common to all rewritten realizations. Expansions cannot create such a member. Type I has no common original class, and type II has no five-element class. Thus neither endpoint can supply that side, regardless of orientation.

Remark 37.5 accurately records the original gap and its repair. The attribution and [refereed] labels at lines 3, 13, 36, 83, 127 and 131 are supported by ANS-381.

**4. Explanation, scope, and open questions**

**CORRECT — 37.6.** The two displayed branch changes each add one element. Performing only one leaves different content cardinalities for the two realizations, so it cannot produce an intermediate reduced presentation.

For precision, the sentence

> “So there is no presentation in between.”

could optionally become:

> “Thus performing only one of these two branch changes does not give an intermediate reduced presentation.”

The theorem supplies the stronger exclusion of arbitrary chains of the other listed moves.

**CORRECT — 37.7 and the treatment of former Open (3).** The draft now distinguishes the unrestricted decomposition expectation from the former conditional formulation. Examples 37.2 and 37.3 refute universal occurrence of the expanded \(uuuv\). Theorem 37.4 refutes the unrestricted factorization expectation within the reduced sum-free category.

Neither example satisfies the additional premise that \(g\) is a class of every realization. Accordingly, neither refutes that conditional expectation or answers Section 36, Open 1. This is exactly the correction requested in ANS-381.

Example 37.2 is itself a move (N*), so it is correctly used for the occurrence assertion and the specified-map obstruction, rather than as a pair requiring (R).

**CORRECT — 37.8 and Open.** The restriction to reduced sum-free intermediate presentations is present in the conventions, theorem, limitations, and proposed summary notes. No extension beyond that category has been proved here. The dependency statements correctly retain the computer-assisted inputs. The minimality question remains open, and no exhaustive-search or novelty claim is made.

Open 3 correctly distinguishes necessity of retaining (R) in the stated list from sufficiency of the enlarged list. Question 9.35 is not claimed to be solved.

**5. Proposed Version 31 notes**

All proposed notes at lines 157–164 are **CORRECT** as dated updates:

| Destination | Confirmation |
|---|---|
| Section 30, item 1 | The smaller move set is insufficient; sufficiency with (R) and (R+) remains open. |
| Section 30, item 2 | Theorem 37.4 supplies the requested pair within the stated category. |
| 33.21 | The example is one-sided and uses precisely shapes T3a and T3b. |
| Sections 34 and 35 | Their historical “No pair … is known” statements can receive the proposed scoped update. |
| Section 35, Open 4 | The existence question is answered within the stated category. |
| Section 36, Open 2 | The examples establish that the non-common-class case occurs; they do not classify that whole case. |
| Section 36, Open 3 | Either proposed update correctly records Theorem 37.4 while leaving Question 9.35 open. |

When integrating the Section 36 note, retain ANS-382’s separate repair: Theorem 36.6 assumes universal occurrence of \(g\), but has no expansion set \(X\); the additional \(g\in X\) assumption belongs to the later expansion results.

One optional placement improvement concerns Section 30, item 1. Insert its Version 31 update **after both original opening sentences**, so that the intervening update does not obscure the antecedent of “The same is true with (R) …”.

**CORRECT — proposed Remark 9.89(a), line 170.** It accurately states the stronger obstruction allowing (R+), explicitly restricts the intermediate presentations, and supports the conclusion that (R) cannot be omitted from this list within that category. Keeping the following sentence that sufficiency remains open is essential and is correctly proposed.

**6. Status and verification record**

After incorporating this report, replace the final sentence of line 3 with, for example:

> “The assembled Section 37 and its proposed cross-reference notes were confirmed in ANS-384.”

This is a status update, not a mathematical repair.

The assigned working folder (now [`v31/referee/ans384/`](../scripts/general-intervals/v31/referee/ans384/)) contains `audit_draft.py`, its passing `audit_draft.log`, and local copies of the REQ-381 independent checker files. The successful audit exited with code 0 and recorded approximately 14.8 seconds elapsed. Computations ran serially under a 58-second alarm.

No network access, Lean run, author-program execution, manuscript modification, or write outside the assigned working folder was performed. The full proofs of the cited P5 results and Theorem 9.84 were not reverified. MoveV and REQ-383 were not refereed.