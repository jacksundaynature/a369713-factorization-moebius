**Referee report for REQ-373: confirmation of `moves34.md`**

**Verdict: accept the mathematical results. One computational scope correction is required at line 220: replace “272 are none of these” by “272 were not recognized by this procedure.”**

The corrections requested in ANS-370, ANS-371 and ANS-372 have been incorporated faithfully. The rewritten proof of Proposition 34.5 and both parts of Observation 34.21 are **CORRECT**. Example O.3 in Open item 1 was independently reproduced, including its presentation as (R), its failure to be (N*) or a single (B′), and its violation of (Q).

All manuscript line references below are to the frozen `moves34.md` (now Section 34 of [`moves.md`](../papers/general-intervals/moves.md), with the correction required in part 6 below). Example O.3 is the example in Open, item 1, there. **PROVED** denotes a mathematical argument; **NUMERICAL** denotes a finite computation with its scope stated; **HEURISTIC** denotes an unproved suggestion.

**1. Verdicts and faithfulness to the earlier reports**

| Item | Lines | Verdict |
|---|---:|---|
| Lemma 34.2, Proposition 34.3 and Corollary 34.4 | 21–36 | **CORRECT**; faithful to ANS-370 |
| Proposition 34.5, including its expanded proof | 38–44 | **CORRECT — PROVED** |
| Corollary 34.6 | 46–48 | **CORRECT**; arbitrary units and both crossing types are covered |
| Remarks 34.7 | 50–51 | **CORRECT**; the ANS-370 scope correction is incorporated |
| Theorem 34.8 and Corollary 34.9 | 59–83 | **CORRECT**; faithful to ANS-371 |
| Examples 34.10 and 34.11 | 85–91 | **CORRECT**; their conclusions concern the specified map or proposed construction |
| Theorem 34.12 and 34.13 | 101–131 | **CORRECT**; faithful to ANS-372, within the unit-free T2/T3a hypotheses |
| Observation 34.14 | 135–139 | **CORRECT**; both endpoint formulas are repaired |
| Construction 34.15 and Example 34.16 | 141–145 | **CORRECT**; the construction remains explicitly conditional |
| Flip definition, Proposition 34.18 and Proposition 34.19 | 149–174 | **CORRECT**; faithful to ANS-372 |
| Example 34.20 and the nine maps in 34.22 | 176, 187–196 | **CORRECT** as the independently reproduced finite results recorded in ANS-372 |
| Observation 34.21 | 178–183 | **CORRECT — PROVED**, as detailed below |
| Novelty statement | 185 | **CORRECT as an attribution relative to the cited local texts**; no external priority determination |
| Earlier computational summaries | 200–218 | **CORRECT** as qualified summaries of the earlier audits |
| Exchange below \(uuuu\) | 219 | **CORRECT** as a reported computation; the 204-family exception was independently reproduced here |
| Random automorphism classification | 220 | Counts agree with the logs; **GAP** in interpreting the unrecognized category |
| Example O.3 in Open item 1 | 224 | **CORRECT — NUMERICAL**, independently reproduced |
| Remaining open items | 225–230 | Appropriately qualified as open or **HEURISTIC** |

The requested corrections appear in the following places:

- **ANS-370, Remark (2):** line 51 distinguishes return to the same member in the kernel/singleton-pair cases from existential transport within corresponding larger units. It claims no descent from alternation alone.
- **ANS-371, “contained in a member”:** line 170 correctly says that \(uuv\) “lies in a member \(E\) of a unit.” The erroneous inference from nonsimple image to literal membership in a unit is absent.
- **ANS-371, cancellation:** line 203 describes the implemented largest-common-part test. Passing that test is explicitly distinguished from failure of condition 4 of Corollary 34.9.
- **ANS-371, search coverage:** line 217 reports **468 comparison instances**, **219 cap hits**, and the possible repetition of comparisons. It does not claim coverage of all 482 comparisons.
- **ANS-371, endpoints:** line 139 gives \(|y_C|-|y|\) when (B′) comes first and \(|y'|-|y_C|\) when it comes second.
- **ANS-372, count wording:** line 215 separates the **27,270** T2/T3a cases from the **223** additional cases, giving **27,493** when both are included.
- **Search limitations:** lines 196 and 217 distinguish the exhaustive admissible-set search for the nine specified maps from the restricted search used elsewhere.

The existing `[refereed, ANS-37x]` labels are justified by the cited reports. Those labels do not certify the aggregate computations beyond the audits expressly described at lines 200–218.

**2. Proposition 34.5: the rewritten proof**

**CORRECT — PROVED, lines 38–44.**

The proof accommodates a local map \(a_U\) that does not act member by member.

Assume the members of \(U'\) have identical source groups in \(R'\) and \(S'\). For a member \(m\in U\), take the deletion families \(f_R,f_S\) of Lemma 34.2 and put
\[
V=a_U(U-\{m\}).
\]
The unit decomposition gives
\[
\Phi(e_X(f_R))=e_{X'}(R')-U'+V,
\]
and the corresponding formula for \(S'\).

The multiset \(T\) in line 42 is determined by \(U'\) and its source assignments. For an unexpanded source, (U1) accounts for all its occurrences. An expanded source occurs once by (A), including when its expansion supplies two equal members. Counting each touched source occurrence once therefore gives the same \(T\) on both sides.

Consequently
\[
P=e_{X'}(T)-U'+V
\]
is independent of the choice between \(R'\) and \(S'\), and
\[
e_{X'}(R')-U'+V=e_{X'}(R'-T)+P.
\]

The decoding argument is valid. Since \(V\preceq U'\), every member introduced by \(V\) is contained in an original source class belonging to \(T\). The other members of \(P\) have that property as well. An expansion using one member from each displayed summand would thus pack its two members into distinct class occurrences of \(R'\), contradicting (B).

The two summands can therefore be decoded separately:
\[
\alpha(f_R)=(R'-T)+p,\qquad
\alpha(f_S)=(S'-T)+p,\qquad p=c_{X'}(P).
\]
Their contents and member-sum multisets agree. They are nonrealizations because \(\alpha\) is an order isomorphism preserving realizations. Fact (E), equivalence reflection, and Lemma 34.2 now give equality of the sources of \(m\). Applying the argument to the inverse move proves the converse.

One optional explanatory sentence would make the decoding domain explicit:

> The family \(P\) belongs to the target rewritten system because it is a subfamily of \(\Phi(e_X(f_R))\), and that system is a lower ideal.

This is an exposition improvement, not a missing hypothesis or a substantive gap.

**3. Observation 34.21 and its relation to P5**

**CORRECT — PROVED, lines 178–183.**

For \(G=u^3v\), a different class \(C\) in \(R\) contains \(u\) at most once by (T2). It cannot contain both \(u\) and \(v\), by (T1). Hence
\[
|C\wedge G|\le 1.
\]
Thus \(\{G\}\) is a singleton component, and P5, Theorem 2.2 gives
\[
{\downarrow}R\cong
{\downarrow}\langle G\rangle
\times{\downarrow}(R-\{G\}).
\]

The seven elements of the first factor are
\[
\varnothing,\quad
\langle u^2\rangle,\quad
\langle uv\rangle,\quad
\langle u^3\rangle,\quad
\langle u^2v\rangle,\quad
\langle u^2,uv\rangle,\quad
\langle u^3v\rangle.
\]
The two elements
\[
\langle u^2v\rangle,\qquad \langle u^2,uv\rangle
\]
have identical strict lower and upper sets. Their exchange is an automorphism. It is the unique nonidentity automorphism: the two atoms are distinguished by their incidence with the rank-two elements, after which only this exchange remains possible.

Other components contain neither \(u^2\) nor \(uv\), so the flip acts identically on them. Rule R2 gives
\[
\langle u^3v\rangle\longmapsto
\langle u^2,u^2v\rangle.
\]
This component is already in normal form and is one of P5, Theorem 1.2’s nine kinds.

For \(G=u^4\), the stipulated bound on \(u\)-multiplicities similarly isolates \(\{G\}\). Its lower interval consists of
\[
\varnothing,\quad
\langle u^2\rangle,\quad
\langle u^3\rangle,\quad
\langle u^2,u^2\rangle,\quad
\langle u^4\rangle.
\]
The two middle elements are interchangeable, and every other element is fixed. Rule R2 gives the normal component
\[
\langle u^3,u^2\rangle,
\]
also present in P5, Theorem 1.2.

Independent finite enumeration additionally confirmed the sizes \(7,5\), exactly two automorphisms in each case, and the stated R2 target intervals.

This observation concerns the order structure of individual branches. Preservation of the diagram’s equivalence relation across branches still requires the separate global condition (T3), as Proposition 34.18 states.

**4. Novelty wording**

**CORRECT with a scope clarification, line 185.**

P5 already supplies the exceptional component automorphisms and their normal forms. Published `moves.md`, Section 30, item 3 explicitly lists the exceptional component automorphisms among what (N*) does not cover.

Thus the manuscript correctly avoids claiming the local symmetry as new. To make the intended scope unmistakable, I recommend:

> Within this flip discussion, the new contributions relative to Section 30 and P5 are the explicit global equivalence condition (T3) and Proposition 34.19.

This does not characterize the novelty of the entire Section 34. No external priority search was performed, in accordance with the no-network instruction.

**5. Example O.3 in Open item 1**

**CORRECT — NUMERICAL, independently reproduced, line 224.**

Direct reconstruction gives exactly the two stated realizations,
\[
R_1=\{3\cdot3\cdot5,\ 4\cdot4,\ 5^4\},\qquad
R_2=\{3\cdot4\cdot4,\ 3\cdot5,\ 5^4\},
\]
with **9 groups and 60 families**.

Set
\[
X=X'=\{3\cdot3\cdot5,\ 3\cdot4\cdot4\},\qquad
U=U'=\{5^4\}.
\]
Both expansion sets are admissible*. The singleton \(U\) satisfies (U1) and (U2) in the rewritten system.

An explicit kernel certificate is
\[
3\cdot3\mapsto3\cdot3,\qquad
3\cdot4\mapsto3\cdot4,\qquad
3\cdot5\longleftrightarrow4\cdot4.
\]
On \({\downarrow}U\), use
\[
\langle5^3\rangle\longleftrightarrow
\langle5^2,5^2\rangle,
\]
fixing the other three elements.

The resulting formula \(c_X\Phi e_X\) fixes both realizations and has
\[
\alpha\langle3\cdot3\cdot5\rangle
 =\langle3\cdot3,\ 4\cdot4\rangle,
\]
\[
\alpha\langle3\cdot4\cdot4\rangle
 =\langle3\cdot4,\ 3\cdot5\rangle.
\]
The checker verified the complete formula on all 60 families, the kernel packing condition, and preservation and reflection of order and equivalence on all **3,600 ordered family pairs**.

The two exclusions also have direct explanations:

- **Not (N*) — PROVED.** The nonsimple image of \(\langle5^3\rangle\) would require \(5^3\in X_0\), but \(5^3\subsetneq5^4\) violates (N2).
- **Not a single (B′) — PROVED.** The realization class \(g=3\cdot3\cdot5\) has a nonsimple image. If it were contained in a member of a unit, (U1) applied to \(R_1\) would make \(g\) a member of that unit. The class \(3\cdot5\) of \(R_2\) overlaps \(g\), so (U1) would force \(g\in R_2\), a contradiction.

Finally,
\[
3\cdot5\in\varepsilon(3\cdot3\cdot5),\qquad
\psi(3\cdot5)=4\cdot4
 \in\varepsilon(3\cdot4\cdot4).
\]
Thus (Q) fails exactly as stated. The example is not a counterexample to an extension assuming an appropriate (Q).

Its label may now be updated to **“computation; independently reproduced in ANS-373.”** The proposed general theorem with units remains open.

**6. The last two computational items of 34.23**

At line 219, the **`[not audited]` label was appropriate** before this review. Inspection of the supplied logs confirms the arithmetic:
\[
5+33{,}895+1+179=34{,}080,
\]
with
\[
5+33{,}895+1=33{,}901
\]
equivalence-preserving cases. These are log audits, not repeated aggregate searches.

The displayed exception was independently reconstructed. It has exactly **two realizations and 204 families**. The exchange at \(u=9\) fixes both realizations and preserves and reflects order and equivalence on all **41,616 ordered family pairs**.

All **32 admissible*** sets were enumerated using all four shapes. For every one of the **1,024 ordered pairs \((X,X')\)**, a necessary unit obstruction excludes an (R) presentation. This confirms the particular negative assertion without relying on the author’s unit-selection procedure. No (R+) assertion was tested.

The label can therefore distinguish the two scopes:

> Aggregate counts audited from logs, not independently rerun; the 204-family exception independently reproduced in ANS-373.

At line 220, the reported totals agree with the four logs:
\[
15{,}427+1{,}072+3{,}468+272=20{,}239.
\]
The exact number of sampled pair instances is **10,097**. The second program’s logs give **10,572** pair instances, **292** unrecognized automorphisms, and the reported **280/12** split. These sampled instances need not be distinct presentations.

There is, however, a **GAP** in the sentence:

> “272 are none of these.”

`testR.py` records failure of a recognition procedure. Although it tries all admissible-set pairs for retained presentations, `combo.py:40–57` chooses and merges units without an established completeness argument for every negative exit. Moreover, `testR.py:47–49` tests products formed by taking each listed flip at most once in a fixed order; it does not enumerate arbitrary words in the generated flip group.

These facts do not show the 272 maps actually belong to one of the categories. They show that their exclusion has not been established.

**Required replacement:**

> Of the 20,239 sampled automorphism instances, the program recognized 15,427 as single moves (N*), 1,072 as moves (R) after the (N*) test failed, and 3,468 after composition with the tested products of flips. The remaining 272 were not recognized by this procedure.

Also clarify the admissible-set limit:

> Presentations with more than 12 admissible* sets were skipped; all admissible* sets were tried for each retained presentation.

The same recognition qualification should govern the second list of 292. The exceptional-component explanation in Open item 5 is correctly labelled **HEURISTIC**, and these computations do not justify stronger exclusion or classification claims.

**7. Verification record and limits**

The independent checker reused the referee’s multiset and packing primitives from REQ-372 and imported no author modules. This was an independent-code confirmation, not a blind proof review.

The following files were written only in the assigned working folder (now [`v29/referee/ans373/`](../scripts/general-intervals/v29/referee/ans373/)):

- `check.py`, `check_results.json`;
- `audit_logs.py`, `audit_results.json`.

Both programs completed successfully. The finite mathematical checks covered both local intervals, all 60 families of O.3, and all 204 families and 1,024 admissible-set pairs of the \(u^4\) exception. The main verification execution took approximately **1.44 seconds**; no parallel workers were used.

The aggregate searches were not rerun. No network access, Lean run, outward write, external priority claim, or answer-file write was made.