# REQ-358 — Confirmation review of `propertyL.md`

**Verdict: the principal results are CORRECT.** The frozen appendix faithfully incorporates the previously refereed results and applies all six editorial points. The newly written arguments requested for review are also **CORRECT**.

There is one ancillary **GAP in justification**, at line 305: the unqualified minimality assertion is supported there only by a bounded observation. A short proof supplied below repairs it. This does not affect Proposition 6.1 or Theorem 5.1.

All line references below refer to the frozen `propertyL.md`, unless another source is named.

## 1. Results and dependency labels

| Item | Verdict | Status |
|---|---|---|
| Theorem 1.1, Corollary 1.2, cancellation lemma; lines 30–57 | **CORRECT** | **PROVED** |
| Theorem 2.1; lines 63–75 | **CORRECT** | **PROVED** |
| Corollary 2.2; lines 77–79 | **CORRECT** | **COMPUTER-ASSISTED**, through the cited diagram theorem |
| Example 3.1 and Theorem 3.2; lines 87–108 | **CORRECT**, faithful to ANS-353 | **COMPUTER-ASSISTED** |
| Rank-four case \(|y|=2\); lines 122–128 | **CORRECT** | **PROVED** |
| Theorem 4.1 as a whole; lines 114–154 | **CORRECT**, faithful to the earlier proof | **COMPUTER-ASSISTED** |
| Corollary 4.2; lines 156–160 | **CORRECT** | **COMPUTER-ASSISTED** |
| Reduction and lower intervals; lines 170–180 | **CORRECT** | **PROVED** |
| Lemma 5.3 and Theorem 5.4; lines 184–203 | **CORRECT** | **PROVED** for Lemma 5.3; **COMPUTER-ASSISTED** for Theorem 5.4 |
| Lemma 5.5 and its replacement table; lines 209–223 | **CORRECT** | **PROVED** |
| Theorem 5.6 and protection tests; lines 227–238 | **CORRECT** | **COMPUTER-ASSISTED** |
| Proposition 5.7; lines 242–258 | **CORRECT** | **COMPUTER-ASSISTED** |
| Remaining extension argument and Theorem 5.1; lines 262–275 | **CORRECT**, faithful to the refereed adaptation | **COMPUTER-ASSISTED** |
| Proposition 6.1, including every rank \(r\ge2\); lines 293–303 | **CORRECT** | **PROVED** |
| Scope statements; lines 110, 277 and 307 | **CORRECT** | Explicit limitations |
| Unqualified minimality assertion; line 305 | **GAP in the stated justification; repaired below** | **PROVED** after the repair |

No requested theorem needs to be downgraded to **CONJECTURAL**. The finite classifications inherited from paper 6 remain dependencies; the appendix does not replace them with computation-free proofs.

## 2. Faithfulness and the editorial points

Theorems 1.1 and 2.1 preserve the content of the frozen `propL.md`. Omitting the separate “no singleton classes” condition from the statement of Theorem 1.1 is legitimate: condition (R) implies L, and reducedness with L then excludes singleton classes.

The realizations, numerical data and exclusion counts in Section 3 agree with ANS-353. Sections 4 and 5 preserve the arguments in `lowrank_proof.md` and `qext_proof.md`.

All six points in `review353.md`, Section 3, are applied:

| Earlier editorial point | Where it is applied | Verdict |
|---|---|---|
| Remove exactly \(W-C(f)\); do not retain the first sentence of paper 6, Lemma 2.5 | Lines 26 and 174–178 | **CORRECT** |
| Define \(V\) using every equal-sum cross-pair | Lines 63–65; used at line 254 | **CORRECT** |
| Explain both reasons that unprotectedness persists in a rank-four lower interval | Line 248 | **CORRECT** |
| Explain why \(c\) is repeated in the \(ccxx\) case | Line 221 | **CORRECT** |
| Avoid claiming unchecked extensions of other results | Line 277 | **CORRECT** |
| Include reduction from arbitrary L pairs to reduced pairs | Line 170 | **CORRECT** |

The additional issues discussed in that review’s Section 2a are also handled:

- The rank-five step in Theorem 5.4 uses the hand argument with content \(u^5vw\), not an unjustified application of rank-four transfer.
- Lines 227–230 cover the three additional numerical exclusions in `lifting.md`.
- Proposition 5.7 transfers the literal \(C_5\) criterion without importing the unused numerical table for \(C_1,\ldots,C_4\).
- The replacements needed for Theorems 9.64 and 9.82 appear at lines 264 and 270–271.
- The appendix conservatively withholds Theorems 9.46–9.47, although the earlier review discusses further extensions of those results. Withholding them causes no inconsistency.

## 3. Section 4: the case \(|y|=2\)

**CORRECT — PROVED.**

### No other realizations

The argument at lines 122–124 works for multisets, including repeated values.

The unequal-size match gives disjoint groups \(P,Q\), of sizes two and three, with common sum \(s\). Writing \(u\) for the remaining entry gives
\[
R_1=\{P,Q+u\},\qquad R_2=\{Q,P+u\},
\qquad y=\{s,s+u\}.
\]

Let \(P'\) be the pair in another realization of shape \(4+2\).

If \(\sigma(P')=s+u\), the cancellation lemma makes \(P'\) disjoint from \(P+u\). Hence \(P'\subseteq Q\), contradicting
\[
\sigma(P')=s+u>s=\sigma(Q)
\]
under the positive coordinate-total functional.

Therefore \(\sigma(P')=s\). It is disjoint from \(Q\), so it lies in the three-entry multiset \(P+u\). If \(P'\ne P\), the cancellation lemma makes these two pairs disjoint, which requires four entries. Thus \(P'=P\).

Likewise, the triple of sum \(s\) in any \(3+3\) realization is disjoint from \(P\) and lies in \(Q+u\). Its intersection with \(Q\) has at least two entries. The cancellation lemma therefore forces it to equal \(Q\).

Thus the two displayed realizations are the only ones.

### Lower fibres are trivial

The extension steps at line 126 are legitimate.

For shape \(3+2\), a nontrivial fibre matches groups of equal sizes. Choose a packing into a realization. Its last step attaches the unused entry to one group. Make the same attachment to the matched group on the other side. The resulting realizations have the same shape and hence coincide. Their distinct output sums \(s,s+u\) identify the class receiving the attachment; undoing it gives equal original families.

For shape \(2+2+2\), merge corresponding pairs of members to obtain realizations of shape \(4+2\). Both results equal the unique realization of that shape. Their unchanged pair is therefore the same. Cancelling it leaves a two-pair fibre, which is trivial by the earlier cancellation argument.

The other proper-fibre shapes were already dealt with. Consequently
\[
V=\langle c(P)-c(Q)\rangle.
\]
A nonzero multiple cannot have its negative part supported only on an exceptional simple value \(w\): that would require \(P\) or \(Q\), each having at least two entries, to consist entirely of copies of \(w\).

No repair is needed.

## 4. Lemma 5.5: replacement table

**CORRECT — PROVED.**

The preliminary observation at line 211 is essential and valid: every member \(E\) of the formal family survives a split of another member, so \(E\in M\), even though \(F\notin D\).

I checked the replacements against Case II and Case III of ANS-323, Section 3.

| Line | Verification |
|---|---|
| 215 | With \(H=E-w\), Corollary 1.2 gives \(E\subseteq H+e\). Equal cardinalities force \(w=e\). There is then one copy of \(e\) in \(E\) and another outside \(C(F)\), contradicting simplicity. |
| 216 | If \(H=E-u-v\) were a group, the containment \(E\subseteq H+e\) would be impossible by cardinality: \(E\) has two additional entries. |
| 217 | In the first use, \(h\le m-2\), so \(c^{h-1}\) leaves at least three entries in \(c^m\). In the second, \(c^{m-2}\) leaves two. Neither can satisfy the containment rule for a group summing to an entry of \(W\). |
| 218 | Apply the rule inside the member \(c^3\). If \(c^2\) sums to \(x\in W\), then \(c^3\subseteq c^2+x\), forcing \(x=c\), contrary to \(x=2c\) and positivity. |
| 219 | Every available member contains \(c\) and another entry. Its sum has coordinate total strictly larger than that of \(c\). |
| 220 | The completion puts \(vw\) in \(M\) with sum \(c\). The triple and two pair types contribute at least five copies of \(c\) to \(C(F)\), so \(W=C(F)-c\) still contains repeated \(c\). |
| 221 | The completion puts \(xx\) in \(M\) with sum \(c\). The occurrence of \(c^3\) and \(cx\) ensures that \(c\) remains repeated in \(W=C(F)-c\). |

Case I and the remaining multiset comparisons require no further exclusion of a group sum from \(W\). The ten necessary forms and the listed realizations therefore survive.

## 5. Proposition 5.7

**CORRECT — COMPUTER-ASSISTED**, through the rank-four models and the original rank-four classification.

### Unprotectedness in lower intervals

Line 248 uses both parts of the definition correctly.

For a cover \(u>t\), Proposition 5.2 gives a reduced L presentation of \([\hat0,u]\).

1. Its group set is contained in the original group set. Hence \(c^2xe\notin M\) remains true.
2. Failure of global condition 9.51(b) says that every rank-four element above \(t\), including \(u\), has an exceptional lower interval.

Thus neither protection condition becomes true in this lower presentation. The sum-free model preserves the relevant groups, fibres and interval, so \(t\) remains unprotected there.

A small wording improvement would be to replace “its interval” at line 248 by “\([\hat0,u]\)”; the intended rank-four interval is otherwise clear.

### Attachments and the residual interval

The argument at line 250 is valid. An attachment gives a rank-four cover of \(t\), hence would occur in that cover’s model, where the sum-free result excludes it.

If both core groups lay in one realization class, that class would contain \(c^2xe\), contrary to (U1). If they lie in different classes, (U2) makes them whole classes.

Consequently the outputs \(2c,3c\) remain fixed along every merge path above \(t\). Appending either core realization to a residual realization proves reducedness of the residual pair. Appending a fixed core family to an equality of residual families and cancelling its content proves L.

The upper-interval map can be written explicitly as
\[
Z_0\longmapsto Z_0\uplus\{2c,3c\}.
\]
It is injective by multiset cancellation, surjective because the core outputs remain fixed, and reflects order because a merge path cannot enlarge either core group.

### Persistence of the relation in (U3)

Line 254 addresses the necessary relation-persistence issue correctly.

For clarity, fix the particular cover
\[
u_p=q(A_t\uplus\{p\}).
\]
Both
\[
A_t\uplus\{p\},\qquad B_t\uplus\{p\}
\]
belong to its rank-four lower presentation. They are distinct equivalent families. If \(\sigma(p)=2c\), the member \(p\) in the first and \(cc\) in the second give
\[
c(p)-c(cc)\in V_{u_p}.
\]
The model of this lower presentation therefore preserves
\[
\sigma^*(p)=2c^*.
\]
The original sum-free (U3) now gives \(p=cc\).

Thus the argument uses the relation space of the relevant **rank-four lower pair**; it does not assume a sum-free model of the entire interval.

Finally, the criterion
\[
[\hat0,u_p]\cong C_5\quad\Longleftrightarrow\quad p=cc
\]
transfers because the model preserves the interval and the literal pair names. No unused numerical classification of other residual sums is required.

## 6. Proposition 6.1 and minimality

### Proposition 6.1

**CORRECT — PROVED.**

The two base intervals and the displayed sets \(D_1,D_2\) are correct. The second pair is reduced: its realization \(\{11,12\}\) has no singleton class. Its other realization has singleton class \(\{2\}\), and the two top representatives have different contents, so L fails.

For the product construction, embed the original scalar values in the first coordinate and use distinct new coordinates for the \(a_i\).

An output \(2a_i\) must use exactly the two copies of \(a_i\). A class mixing different coordinate supports cannot have any prescribed output value. Hence every realization splits into a base realization and the \(k\) forced classes \(a_i a_i\).

The families and interval elements consequently split independently:
\[
D_{j,k}\cong D_j\times C_2^k,\qquad
P_{j,k}\cong P_j\times C_2^k.
\]
Both pairs remain reduced; the first remains sum-free; and their ranks become \(2+k\). Their diagram domains have sizes
\[
4\cdot2^k,\qquad 5\cdot2^k,
\]
so their diagrams cannot be isomorphic.

### Line 305: repairable GAP

The line reads:

> “A diamond is the smallest possible example: in rank one, and for the chain with three elements, all presentations found in the range below have L.”

The bounded observation does not itself prove the unqualified first assertion. The assertion is nevertheless true.

**Repair — PROVED.** First, two distinct pair groups cannot represent the same atom. Indeed,
\[
[\{A\}]=[\{B\}]
\quad\Longrightarrow\quad
\{\sigma(A)\}\uplus B=\{\sigma(B)\}\uplus A.
\]
Using coordinate totals, if one merged sum had larger total, it would have to equal an entry of the other pair, whose total is smaller than that other pair’s sum: a contradiction. Thus the merged sums have equal totals, must equal each other, and cancellation gives \(A=B\).

Now suppose the interval has only one atom. Its admissible pairs have one common type.

- If that type is \(ab\) with \(a\ne b\), no group of size at least three is possible. Every family consists of copies of \(ab\), and different multiplicities have different ranks.
- If that type is \(cc\), every group is a power of \(c\). The distinct merged values \(jc\), \(j\ge2\), determine the family after cancellation of the fixed unused entries.

Thus \(q\) is injective in either case. Every interval with two or three elements has only one atom, so its diagram is the interval itself. No smaller counterexample exists.

Insert this argument, or qualify line 305 as a statement only about the reported range.

## 7. Scope

**CORRECT.**

Line 277 appropriately avoids transferring the full statements of Theorems 9.45–9.47, 9.52, 9.54, 9.61, Corollary 9.85 and Proposition 9.86.

In particular:

- Diagram determination in ranks five through seven follows from Theorem 5.1, but the published counts of **sum-free types** do not thereby become counts of L types.
- Proposition 5.7 transfers only the stated consequences of Proposition 9.60. It does not claim the unused numerical table.
- The tagged statements of Theorems 3.3 and 3.5 are explicitly separated from the dependency chain.
- Theorem 3.2 excludes local gluings to sum-free pairs; it does not decide whether Example 3.1 has an isomorphic sum-free interval presentation.
- Line 307 correctly states sufficiency of L without asserting maximality of the class or a characterization of all pairs whose diagrams are reconstructible.

The random tests at lines 281–289 are correctly presented as samples. Their aggregate counts agree with the two series in `review353.md`; they do not establish completeness or test simultaneous correction of several marks.

## 8. Fresh independent computations and limits

**COMPUTER-ASSISTED — bounded checks.**

I wrote [`check_appendix.py`](../scripts/general-intervals/v26/property-L-referee/check_appendix.py) from the definitions, without importing the author’s programs. It enumerates partitions and refinements, evaluates fibres directly, and compares cover graphs by exact backtracking. Its final execution exited successfully with all assertions passing. The output file `check_appendix.json` is not included here.

| Check | Range and result |
|---|---|
| Rank-four, two-class argument | All six-entry scalar multisets with values \(1,\ldots,7\), and all obtainable two-entry tops: 8,425 pairs, including 2,967 reduced L pairs. The 121 with unequal-size top matches had exactly the two claimed realizations; all 3,033 proper fibres examined in those pairs were trivial. |
| Residual-pair covers of \(\Delta\) | \(1\le c\le6\), \(1\le x<e\le8\), \(x+e=2c\), and \(1\le u\le v\le8\): 396 presentations, including 208 reduced L presentations. The 189 unprotected cases satisfied the \(C_5\) criterion; all 11 with \(u+v=2c\) had \(u=v=c\). |
| Attachment covers | The same core range, with attachment value \(1,\ldots,8\): 176 presentations, including 102 reduced L presentations. None of those 102 had an exceptional rank-four interval. |
| Proposition 6.1 | Products with \(0,\ldots,4\) new coordinates, giving ranks \(2,\ldots,6\): reducedness, sum-freeness on the first side, interval isomorphism and the claimed sizes all verified. |
| Example 3.1 | Reproduced four realizations, \(|M|=58\), \(|D|=1432\), 1,350 interval elements, the stated rank numbers and fibre-size distribution. |
| Equal-\(|D|\) examples at line 309 | Both have \(|D|=8\), isomorphic six-element intervals and failure of L. Their family posets are non-isomorphic. |

These checks supplement the proofs. They do not replace the unrestricted arguments or the previously accepted finite classifications.

I did not rerun the large finite tables of paper 6, the earlier 1,888 obstruction certificates, the 1,326-space rank-four computation, or the full bounded censuses and random searches quoted in the appendix. This is a confirmation review of previously seen arguments, not a blind review. No network was used, and no novelty claim is made.