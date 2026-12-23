**ANS-382 — Confirmation of `moves36.md`**

**Verdict: ACCEPT WITH REPAIRS.** The mathematical statements and proofs in 36.2–36.14 are **CORRECT**, including the newly assembled arguments singled out in the request. The earlier substantive repairs have been incorporated faithfully.

The remaining corrections concern computational limitations and one description of theorem hypotheses. In particular, the searches in 36.15(8) cannot find a failure of (C3): their three-class sampling lies inside a range where an existing theorem already implies (C3).

All unqualified line references below refer to the submitted `moves36.md` (now Section 36 of [`moves.md`](../papers/general-intervals/moves.md), with the corrections required below). No network access or Lean execution was used. `moveU` and REQ-381 were not reviewed.

**1. Statement-by-statement verdicts**

| Item | Lines | Verdict |
|---|---:|---|
| Status, attribution, and history of the withdrawn verdict | 3–5 | **CORRECT**, with publication-status updates suggested below |
| Conventions and separation conditions | 15–21 | **CORRECT** |
| Lemma 36.2 | 25–37 | **CORRECT** |
| Theorem 36.3, including Steps 3, 5, and locality | 39–55 | **CORRECT** |
| Proposition 36.5, including the inserted S.1(1) ending | 61–71 | **CORRECT** |
| Theorem 36.6, including Claim 1 | 73–100 | **CORRECT** |
| Corollary 36.7 | 102–106 | **CORRECT** |
| Proposition 36.8(1), new short proof | 108–113 | **CORRECT**; the displayed proof now depends on P5 |
| Proposition 36.8(2) | 111–115 | **CORRECT** |
| Examples 36.9–36.13 | 117–140 | **CORRECT**; numerical assertions reproduced |
| Both examples in 36.14 and their move classifications | 144–162 | **CORRECT** |
| Computational totals in 36.15 | 168–175 | **CORRECT**, subject to the limitations below |
| Blanket assertion of approximately one-minute time limits | 166 | **WRONG** for the AP searches; repair below |
| Interpretation and limitations of the AP searches | 175 | **GAP**; an existing theorem excludes every possible failure in their sampling range |
| Hypothesis description in Open 2 | 182 | **WRONG** insofar as it attributes \(g\in X\) to Theorem 36.6 |
| Six proposed Version 31 notes | 191–196 | **CORRECT** |

**2. Faithfulness, history, and [refereed] labels**

The correspondence with the earlier reports is accurate:

| Assembled item | Earlier material |
|---|---|
| 36.2 | S.5, accepted in ANS-378 |
| 36.3 | S.6, accepted in ANS-378 |
| 36.5 | T.3, accepted in ANS-379, incorporating the S.1(1) ending |
| 36.6 | T.4, accepted in ANS-379 |
| 36.7 | T.5, accepted in ANS-379 |
| 36.8(1) | Corrected S.1(2), accepted in ANS-379; its displayed proof is new |
| 36.8(2) | S.2, accepted in ANS-378 and confirmed after correction in ANS-379 |
| 36.9 | T.6, independently reproduced in ANS-379 |
| 36.10–36.11, 36.13 | Material accepted in ANS-378 |
| 36.12 | T.2, accepted in ANS-379 |
| 36.14 | T.7–T.8, accepted with repairs in ANS-380 |

The history note at line 5 correctly records that ANS-378 accepted the false universal-realization clause, and that ANS-379 withdrew that verdict. The corrected conclusion is precisely
\[
\forall R\;\forall C\in R,\qquad m\subseteq C\Longrightarrow C=m.
\]
It does not assert that every realization has a class containing \(m\).

The false clause is absent from the current statements and proofs. S.2, S.5, and S.6 do not require it. The statement that it was not published is consistent with the local version-30 public tree and the available repository history; no remote publication audit was performed.

The [refereed] labels correctly identify reports accepting the statements and a proof. They do not falsely attribute the new short proof of 36.8(1) to ANS-379: line 113 expressly distinguishes that proof from the earlier counting proof. This report confirms the replacement proof.

The two substantive ANS-380 repairs are present:

- Line 152 correctly calls the construction an **enlargement** of Example 35.14, with an additional class \(uvw\).
- Lines 157–158 correctly identify the specified map as (N*) without units and supply the proof that it is not a single (B′).

The missing implementation and saved record behind the old 7,560-case claim have now been supplied. Its counts are reproducible, although its mathematical scope needs the correction in Section 7 below.

**3. Lemma 36.2 and Theorem 36.3**

**PROVED — Lemma 36.2 is correct.** The possible problematic shapes are exhausted by the listed normal-form rewritings and P5’s exceptional components. Besides the excluded fourth power, equal-sum splittings would require:

- \(u=v\) for \(u^3v\);
- \(v=0\), or \(v=2u=\sigma(uu)\), for \(u^4v\);
- \(u=0\) for \(u^5\).

These contradict distinctness, positivity, or sum-freeness.

The locality formula inserted at line 31 supplies the needed justification even when copies of \(uv\) are shared:
\[
F(f)=S_u(P_u(f))+(f-P_u(f)).
\]
Since \(G,m_1,m_2\) contain the rewritten apex at most once, the two families have identical \(P_u\)-parts and identical transformed remainders. The isolated product rule causes no mixing.

The exceptional automorphism fixes the component containing \(G\). The gluing acts on \(G\), whose degree is at least four, through a value bijection. Finally, a newly produced normal-form member of degree at least four could only have shape \(u^3v\), already excluded. The inverse steps therefore have the same locality property. The final images differ by exactly one member.

**PROVED — Theorem 36.3 is correct for the given map.** The two additions at line 45 are sufficient.

For an isolated kernel T4a component,
\[
V=\{u^4\},\qquad V'=\{tt,ttt\}.
\]

In **Step 3**, a target realization class overlapping \(V'\) contains \(tt\). It must be a kernel group, since otherwise (U1) would put \(tt\) in a unit. Its kernel preimage contains \(uu\); condition (*) forces its source to be \(g\). Hence the target class is \(tt\) or \(ttt\). Source uniqueness and (A) also give the required multiplicities.

In **Step 5**, the only groups contained in a class of \(V'\) are \(tt\) and \(ttt\). Their kernel preimages are \(uu\) and \(uuu\). Thus no contribution from outside \(V\) can enter the restriction to \(V'\).

The stronger formula at lines 46–47 is valid:
\[
\alpha(f)=a_g(f|_V)+\alpha(f-f|_V).
\]
The local rewritten part consists entirely of kernel groups. Consequently every original unit map receives the same complementary input, even when that map is not additive.

The dependency list at line 49 now includes (*), repairing the omission concerning case (iii). Cases (v) and (vi) correctly replace expansion counting by Lemma 36.2 and equality of image member counts. In case (vi), the added explanation at line 53 correctly establishes that \(N=g\) would be a second realization class, rather than the existing class occupied by \(a\).

After proving (U2) for \(V\), the restriction isomorphism transports it to \(V'\). The remaining assembly is the earlier component-unit construction.

**4. Proposition 36.5, Theorem 36.6, and Proposition 36.8**

**PROVED — the inserted ending of Proposition 36.5 is correct.** The kernel reduction and target exchange give
\[
e_X(S)=e_X(R_0)-\{C,d\}+\{uu,e'\},
\qquad d\subsetneq e'.
\]
Neither \(uu\) nor \(uuv\) occurred in \(e_X(R_0)\). The new \(uu\) forces source \(g\), hence \(e'=uuv\), and then \(d=uv\).

For \(s\in X\setminus\{g\}\), an expansion cannot disappear entirely as \(\{C,uv\}\): \(C\) properly contains \(uu\), which excludes that pair of pieces for every allowed shape. Nor can another expansion appear entirely as \(\{uu,uuv\}\), which determines \(g\). Any surviving expansion member has the same source on both sides.

Thus the expanded classes change only by adding \(g\). Their contents differ by exactly one \(u\), giving
\[
uu+uuv=C+uv+u,
\]
and therefore \(C=uu\), contradicting strict containment. This argument remains valid with arbitrary units.

**PROVED — Theorem 36.6 is correct.** The preliminary exchange at line 77 establishes, for every realization class containing \(m\),
\[
C=(g-t)+m.
\]
For \(t=g\), this immediately gives the correctly quantified conclusion \(C=m\).

The rewritten Claim 1 at line 81 now has the necessary local wording. Its exceptional configuration is exactly
\[
P=ww,\qquad V=wwx,\qquad U=wx.
\]
The inverse R2 step changes the local patterns
\[
\{P,P\},\qquad \{P,V\}.
\]
It fixes families avoiding both patterns; other normalization steps may still transform the complementary part. This is the clarification requested in ANS-379.

Claim 2 retains the necessary \(C=v^4u\) case. Its local alternatives have two versus three members before inverse recombination, or one versus two afterwards. The difference remains one.

Claim 3 excludes \(uv\) from \(m\) and \(C\), making the common-remainder formulas applicable. The remaining contradictions are:

| Case | Source families forced to be equivalent | Contradiction |
|---|---|---|
| \(t=uuu\), no flip | \(\{uuv,m\}\), \(\{uu,C\}\) | Different sum multisets |
| \(t=uuu\), flip | \(\{uu,uv,m\}\), \(\{uu,C\}\) | Three versus two members |
| \(t=uuv\), no flip | \(\{uu,m\}\), \(\{C\}\) | Two versus one member |
| \(t=uuv\), flip | \(\{uu,uv,m\}\), \(\{uv,C\}\) | Three versus two members |

Cancellation uses ordinary content and sum multisets, followed by the diagram isomorphism. It does not assume cancellation for transported rewritten equivalence.

**PROVED — the new proof of Proposition 36.8(1) is correct.** Without units and with \(X'=\varnothing\),
\[
\alpha\langle g\rangle
 =\langle\psi(uu),\psi(uuv)\rangle
\]
is non-simple. Corollary 36.7 supplies (C1), and Theorem 36.6 supplies the full collision conclusion. There is no circular dependence on Proposition 36.8.

The displayed proof now uses P5, Theorem 1.2, through Theorem 36.6. Line 113 correctly distinguishes this from the earlier counting proof. For additional visibility, the proposition’s label could say:

> “[refereed, ANS-379; part 2 also ANS-378; the proof below uses P5, Theorem 1.2].”

Part (2) also follows correctly. A collision would force \(m\) to be a class of some realization, contradicting the stated exclusion. The target realizations are exactly the expanded source realizations, and \(M'\subseteq M\), giving (C3).

**5. Examples and the proof concerning a single (B′)**

**NUMERICAL — fixed presentations independently recomputed.** These checks reused the definitions-based referee implementations from REQ-378–380, copied into this task’s working folder. They did not import the author’s example programs.

| Example or presentation | Families | Realizations |
|---|---:|---:|
| 35.14, either side | 127 | 2 |
| 36.9, either side | 112 | 2 |
| 36.11, either side, before or after perturbation | 254 | 2 |
| 36.12, source | 84 | 1 |
| 36.12, rewritten pair | 117 | 2 |
| 36.13, source, intermediate, and target | 1,524 each | 2 each |
| 36.14(1), \(A\) | 14,700 | 1 |
| 36.14(1), \(C_1\) | 43,036 | 3 |
| 36.14(2), \(A,A_1,B\) | 127,200 each | 3 each |
| 36.14(2), \(C_1\) | 394,368 | 9 |

The uniqueness assertions for Examples 35.14, 36.11, and 36.13 were reproduced. The two successive comparisons in 36.13 each also have exactly one diagram isomorphism.

The checks reproduced:

- Example 36.9’s failure of universal occurrence of \(m\);
- Example 36.12’s displayed (U2) violation;
- the two small configurations discussed after Theorem 36.6;
- two rewritten realizations without \(uu\) in 36.14(1), and six in 36.14(2);
- the stated renaming, separation, and expansion map in 36.14(2);
- the \(\mathcal E\)-only preliminary gluing for 36.14(1).

For 36.14(2), preservation and reflection of equivalence were checked on all 127,200 source families. The order check covered every lower cover in the 424-state core; the unchanged \(\mathcal E\) factor extends it to the full family poset.

**PROVED — line 158 correctly excludes a single (B′).** If the specified map were a single (B′), the non-simple image of \(\langle g\rangle\) would force \(g\) into a unit \(U\). Applying (U1) in a realization containing \(g\) makes \(g\) a member of \(U\). Since \(g\) occurs in every realization, \(U\) must occur in every realization.

The first realization contains \(uvw\), which overlaps \(g\), so (U1) forces \(uvw\in U\). The third realization has no class \(uvw\), a contradiction.

This argument concerns the specified map. The draft correctly avoids claiming that all isomorphisms \(A\to B\) were classified.

The order obstruction at line 162 is also correctly limited: replacement (ii) at the original \(g\) would produce \(C_1\), whose family count is different. The verified factorization begins with a local gluing.

**6. Audit of 36.15(1)–(7)**

**NUMERICAL AUDIT — all quoted totals agree with the saved logs.** The legacy random searches and the census were not rerun.

| Item | Confirmed totals |
|---|---|
| AH lemma tests | 3,361 random presentations; 29,407 qualifying cases; 8,095 with a non-simple image of a simple family |
| AH controls | 16,365 unequal-sum failures; 91,045 fourth-power failures |
| AH theorem tests | 4,974 kernel-T4a cases with units; 351 with several realizations; 8 census kernel cases without units |
| AD | 21,132 random moves; 126 collisions |
| AC | 21 cases, including 9 not single (B′) |
| AL | 7,949 unit cases; 681 with several realizations; 22 collisions |
| AK | 184 unit cases not single (B′): 171 positive gluing factorizations, 3 non-separated cases, 10 without a tested remaining factorization |
| AK census | 29 cases, including 8 with units |
| AM | 2,598 qualifying groups; 24 with several realizations; 1,967 other-collision controls and 166 controls satisfying (C2) |
| AN | 297 positive cases and 2,556 controls satisfying (C3) |

The earlier coverage repairs are present: AD and AM’s class-membership checks are described accurately; AH’s common-class sampling and map caps are stated; the forced-unit restriction is recorded; and AK’s negative factorization result is qualified by the 24-map cap.

For exact wording, change “more than 16 admissible* sets” in items 2 and 5 to **“more than 16 eligible admissible* sets”**. The programs apply this cap after filtering for the relevant shapes.

The `repl2.py` defect and repair at line 185 were also reproduced. The original code raises `TypeError` on the tested pure cubes and fourth powers. The proposed guard repairs those cases and leaves the tested mixed-form cases unchanged.

**7. Required computational repairs**

**WRONG — blanket time-limit description, line 166**

> “Runs have a time limit of about one minute.”

`testAP0.py` and `testAP.py` instead use fixed loops of 60,000 trials and contain no elapsed-time guard. The AC census also has a 100-second guard checked between outer items.

Replace the sentence with, for example:

> “The legacy random runs were time-limited as specified in their programs. The AP searches in item 8 instead use fixed budgets of 60,000 trials, without an elapsed-time limit.”

**NUMERICAL — AP counts reproduced, line 175.** Replaying the supplied programs gave exactly:

| Program | Trials | Accepted presentations | (C1),(C2) cases | (C3) failures |
|---|---:|---:|---:|---:|
| `testAP0.py` | 60,000 | 13,125 | 7,560 | 0 |
| `testAP.py` | 60,000 | 12,805 | 7,490 | 0 |

These are author-code replays, not independent implementations of the searches.

The streams differ because of import and reseeding order. AP0 imports `testAM` inside the loop, causing a reseed to 1 at its first import. AP imports it before its explicit seed of 5. “Different random numbers” is accurate; the runs should not be described as independent samples.

**GAP — essential sampling limitation, line 175.** Both generators construct exactly three source classes. Published `general-intervals/paper.md`, Proposition 9.1, already proves that (C1) and (C2) imply (C3) when \(|y|\le k+1\). Here \(k=3\) and \(|y|=3\).

The obstruction can also be seen directly. In a nonstandard rewritten realization, the classes of sums \(2u\) and \(2u+v\) must contain no \(u\). Otherwise merging them and removing one \(u\) recovers the forced class \(g\), which forces those two classes to be \(uu,uuv\). Each remaining class contains at most one \(u\): exchanging \(uu\) from such a class with the class of sum \(2u\) would otherwise contradict the preceding conclusion. But there are at least four copies of \(u\) and only two remaining classes.

Thus **every qualifying AP candidate necessarily satisfies (C3)**. Equivalently, these generators have \(|W|\le10\), below the 12-block lower bound for failure given by the published Corollary 9.2.

Append to item 8:

> “These searches cannot detect a failure of (C3): every generated presentation has three classes, so (C3) follows from (C1),(C2) by general-intervals, Proposition 9.1. Their zero-failure totals therefore provide no additional evidence beyond that theorem.”

This is stronger than merely observing that the displayed examples were not found.

**Execution-limit exception.** The two replays were configured with a 58-second alarm, but their recorded elapsed times were 124.206 and 125.758 seconds. They completed successfully but exceeded the request’s approximately one-minute job guideline. At most two computational jobs ran concurrently. No further long search was attempted.

**8. Open questions, proposed notes, and status updates**

**WRONG hypothesis attribution — line 182**

> “Theorem 36.6, Corollary 36.7 and Proposition 36.8 assume that \(g=uuuv\in X\) is a class of every realization.”

Theorem 36.6 has no expansion set \(X\) and concerns an arbitrary diagram isomorphism. Replace this with:

> “Theorem 36.6, Corollary 36.7 and Proposition 36.8 assume that \(g=uuuv\) is a class of every realization. The latter two additionally assume \(g\in X\). The non-common-class case is not treated here.”

The remaining open-question descriptions are correct within this review’s scope. No claim is made here about REQ-381.

All six Version 31 notes at lines 191–196 are correct. They accurately record the direct replacement in Example 35.14, the unrestricted-unit T4a theorem, its replacement of the earlier counting argument, the partial T3b results, and the narrowed one-sided obstruction.

After incorporating this report, update the status bookkeeping:

- Line 3 can record confirmation of the assembled draft in ANS-382.
- Line 166 should distinguish the unrepeated legacy searches from the two AP replays.
- Item 8 can replace “not refereed” with “programs and logs audited, and saved counts reproduced with the supplied programs in ANS-382.”

**Verification record.** The working folder (now [`v31/referee/ans382/`](../scripts/general-intervals/v31/referee/ans382/)) contains `audit_logs.py` and its passing log, the copied referee implementations and fixed-example logs, `check_repl.py` with its passing log, and `replay_search.py` with the two AP replay logs. All completed verification commands returned exit code 0. No answer file, source manuscript, or file outside the assigned working folder was written.