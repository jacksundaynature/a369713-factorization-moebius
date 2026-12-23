# ANS-391 — Confirmation of `moves38.md`

**Verdict: the mathematical statements and incorporated repairs are CORRECT, relative to the stated structural dependencies.** The assembly faithfully incorporates ANS-383, ANS-385, ANS-386 and ANS-387. The history at line 5 is **WRONG about the reason for deferral** and must be replaced. Two minor wording clarifications and one citation correction are given below.

Question 9.35 remains **OPEN** in the form “Do (i)–(iv) and (L) suffice?” Neither Theorem 38.5 nor Theorem 38.6 answers that question negatively.

All unqualified line references below concern the submitted `moves38.md` (now Section 38 of [`moves.md`](../papers/general-intervals/moves.md), with the corrections required below), whose SHA-256 is:

```text
ba6ab74306e3b32f7c61a17c1ea0c7cc9286d2b8e20aecff684de7147ad70203
```

**Findings by location**

| Location | Verdict |
|---|---|
| Status and attribution, line 3 | **CORRECT** description of the incorporated contributions |
| History, line 5 | **WRONG causal explanation**; replacement below |
| Introduction, lines 9–11 | **CORRECT**, with the category defined in 38.1 |
| 38.1–38.2, lines 15–24 | **CORRECT** |
| Proposition 38.3, lines 26–32 | **CORRECT**; the merged argument is valid |
| Example 38.4, lines 36–67 | **CORRECT**; faithful to the accepted example |
| Theorem 38.5, lines 69–108 | **CORRECT**, relative to the cited structural inputs |
| Theorem 38.6, lines 110–115 | **CORRECT**; clarify the treatment of trivial list factors |
| Proposition 38.7, lines 119–144 | **CORRECT**, including all coincidence cases |
| Example 38.8 and comparison, lines 146–152 | **CORRECT** |
| Definition 38.9, lines 156–180 | **CORRECT**; the unit-map repair is included |
| Theorem 38.10, lines 182–202 | **CORRECT**; the multi-index proof is faithfully incorporated |
| Proposition 38.11, lines 204–208 | **CORRECT** |
| Corollary 38.12, lines 210–212 | **CORRECT**, using the recorded finite verification |
| Proposition 38.13 and qualification, lines 214–222 | **CORRECT** |
| Computations and dependencies, lines 226–240 | **CORRECT**, with the qualifications discussed below |
| Open items, lines 244–246 | **CORRECT** |
| Proposed earlier-section notes, lines 254–260 | **CORRECT** |
| Proposed Remark 9.89(a), lines 264–266 | **CORRECT under 38.1**; make that scope explicit and add Corollary 38.12 |
| Proposed Question 9.35 and README notes, lines 268–269 | **CORRECT** |

**History — required correction**

Line 5 says:

> “They were left out of version 31 and are included here for the first time, because the same report found that another statement of the same working note was wrong…”

This incorrectly makes the error in V.3 the reason for deferring the accepted V.1/V.2 results. The request explicitly supplies the actual reason: including their extension would have contradicted the then-open Open 1 of Section 37 in that same version.

Replace the history paragraph by:

> **History.** The results of Proposition 38.3 for Example 37.3 and the extension now stated in Theorem 38.6(1) were accepted in ANS-383 before version 31 was published. They were deferred to version 32 because including them would have contradicted the statement in Section 37, Open 1, that the extension remained open. Separately, ANS-383 found that the original Proposition V.3 was false without exclusivity assumptions on the two special classes; Example 38.8 is its counterexample. The author independently identified gaps in that proof and added the source-side exclusivity assumptions used in Proposition 38.7. ANS-385 accepted the corrected statement and proof.

The distinction is historical, not mathematical: V.1/V.2 were accepted despite the separate defect in V.3.

**38.1–38.3 — category and merged classification**

**PROVED — CORRECT.** Lines 15–24 match the category accepted in ANS-386 and ANS-387 §1:

- General pairs are finite positive-integer multiset pairs with \(y\) obtainable by grouping \(W\).
- The extended moves retain **all** their defining conditions and use actual family equivalence.
- Moves (i)–(iv) retain their original domains.
- No extension of Theorem 9.84 or of the assertions about marks is claimed.

For an ordinary family,
\[
[f]=W+\Delta(f)
\]
in the free abelian group on numerical values. Consequently
\[
f\approx g\iff\Delta(f)=\Delta(g),
\]
and additivity supplies the cancellation needed for (B′). The argument does not improperly assume that content and sums are separately recoverable without sum-freeness.

For rewritten systems, equivalence is transported through the rewriting map. The full equivalence conditions retained for the relevant moves handle this correctly; the draft does not replace transported equivalence by an unjustified numerical cancellation rule.

**PROVED — Proposition 38.3 is CORRECT.** The merger preserves both necessary parts of the earlier arguments:

1. Branch classification uses the restrictions of a single diagram isomorphism and their shared atom. For Example 37.3 this retains the completed common-atom argument excluding the alternative \(\{wt,wwt\}\). For Example 38.4 it retains the second-branch alternative \(\{rs,rrs\}\).
2. The singleton exchange then replaces the use of reducedness when equating active contents.

In particular, the exchange at lines 30–32 is valid. Positivity gives \(w\notin K\), so \(K\ne K'\). The replacement preserves content and class sums and increases the singleton multiplicity at \(w\), hence differs from \(S_1\).

Each possible branch shape has seven classes of size at least three. At least five remain unchanged. Thus the replacement cannot be \(S_0\), since a shared unchanged class of size at least three would give a common family of rank at least two. The branch intersection contains only the empty family and an atom.

The singleton multisets therefore agree, and the active cardinalities agree. There is no circular use of reducedness in the merged argument.

**38.4–38.6 — example and obstruction**

**PROVED relative to the stated inputs — CORRECT.** The realization lists and all twelve ordered class renamings in Example 38.4 agree with frozen `moveX.md`. The strengthened property at line 95,

> “every class of a realization has at most four elements,”

correctly incorporates the clarification from ANS-386.

The obstruction proof retains its essential features:

- Step 0 excludes routes through two nontrivial list factors.
- The classification is re-established at each presentation.
- The squarefree class \(E\) containing the common atom survives every admissible expansion.
- If \(G=w^4t\) belonged to a unit, two applications of (U1) would make it common to both realizations.
- Otherwise its image is a simple rank-four family, requiring a five-element group on a side whose realization classes have size at most four.
- Neither endpoint can supply the common five-element member required by (R+).

Theorem 38.6 correctly applies these arguments to active classes after Proposition 38.3 identifies the common singleton multiset.

There is one minor precision issue at line 115:

> “every pair in the chain has the diagram \(\mathcal Q\).”

A list may also contain trivial factors. Replace the opening of that proof by:

> By 38.2 and the Step 0 argument, every list in the chain has exactly one factor with a nontrivial interval, and that factor has diagram \(\mathcal Q\). Apply Proposition 38.3 to this factor.

This is an expository repair; it does not change the theorem or its proof.

**38.7–38.8 — merged minimality proof**

**PROVED — CORRECT.** The renaming \(X\mapsto z\), \(Y\mapsto t\) is consistent. The weaker source-side exclusivity hypotheses accepted in ANS-385 are retained; the stronger “no common target class” condition is not silently introduced.

The individual steps are valid:

- **(a):** Absence of the source unit in the rewritten \(R_1\) excludes \(U'\) from \(R'_1\). Condition (U1) then forbids both repeated \(z\) and the pair \(zt\) in its classes.
- **(b):** The image of \(R_1\) has exactly one additional class. The image of \(R_0\) gains one from the unit and one from each expanded class. Equality of realization class counts forces zero expanded classes in \(R_0\). Equal rank gives \(|W_B|=|W_A|+1\).
- **(c):** Removing the shared occurrence from equal-sum classes produces equivalent nonrealization families with forbidden unequal unit restrictions. Dropping singleton members preserves the represented value.
- **(d):** The exchange permits one occurrence of \(u\) in \(F_0\). Its replacement contains at most two copies of \(u\), so it removes \(uuuv\). Both possibilities \((u,v)=(x,y)\) and \((y,x)\) are correctly excluded.
- **(e)–(f):** The count allows more than five copies of \(z\). If \(q=z\), the core pair supplies a sixth copy. The cases \(t\notin\{p,q\}\), \(t=p\), and \(t=q\) correctly supply an eighth class.
- **(g):** In \(R'_0\), there is exactly one \(zz\), no \(pp\), and the specified four-element class \(zzzt\). Hence
  \[
  |W_B|\ge2+4+6\cdot3=24,\qquad |W_A|\ge23.
  \]

Example 38.8 correctly demonstrates failure without the added exclusions. It does **not** show that each exclusion is individually necessary, and the text makes no such claim.

The comparison at line 150 is also correct. Appending the sufficiently separated common triple preserves the design and its source-side exclusions while violating the stronger condition that target realizations have no common class. The minimality claim remains confined to the specified design.

**38.9–38.10 — definition and soundness of (L)**

**PROVED — CORRECT.** Definition 38.9 includes the necessary repair
\[
a_j:\downarrow U_j\longrightarrow\downarrow U'_j
\]
as **order isomorphisms**, together with the counterexample explaining why arbitrary maps are insufficient. Multiplicities, target-side conditions and the full equivalence condition are retained.

The definition explicitly restricts (L) to reduced sum-free presentations. This restriction is consistent with the accepted result. Nothing in Theorem 38.6 requires extending (L) to general pairs.

The proof incorporates the completed multi-index argument from ANS-387:

- The extracted \(k_i\) are disjoint.
- An inactive index has only the three displayed states, on which its contribution agrees with \(\psi\).
- Units are separated by (L3).
- Shared-atom allocations are handled by local additivity.
- The inverse extracts the corresponding target parts independently of the branch.
- The maps glue on branch intersections and preserve equivalence.

**The added sentence at line 190 is CORRECT.** Here is an explicit justification.

Suppose a group \(T\) is contained in both distinct active classes
\[
G_i=u_i^4v_i,\qquad G_\ell=u_\ell^4v_\ell.
\]
Condition (L1) makes \(G_\ell\) contain \(u_i\) at most once and \(G_i\) contain \(u_\ell\) at most once. Since the apexes are distinct, no value can occur twice in \(T\). To have at least two elements, \(T\) must therefore use both values of each special class. Thus
\[
v_i=u_\ell,\qquad v_\ell=u_i,\qquad T=u_i u_\ell.
\]

The prescribed images under the function \(\psi\) then give
\[
u_i'v_i'=\psi(u_i u_\ell)=u_\ell'v_\ell'.
\]
Distinct target apexes force the corresponding reciprocal overlap. Injectivity prevents different source atoms from being identified. This supplies exactly the compatibility needed for simultaneous local replacements.

No additional mathematical repair is needed in Theorem 38.10.

**38.11–38.13**

**PROVED — CORRECT.**

For Proposition 38.11, \(n=0\) recovers (R). For (R+), extending the old kernel map by the two prescribed groups satisfies condition (a): old kernel groups contain the apex at most once, only \(uv\) can be an old kernel subgroup of \(u^2v\), and two groups cannot fit into a three-element group. Strictness follows from Theorem 38.5 and Corollary 38.12.

Corollary 38.12 faithfully states the accepted (L) construction. Its source and target apex conditions match the displayed realizations.

Proposition 38.13 explicitly states the compatibility with the rest of each realization. Its cancellation argument is correct. The qualification at line 222 appropriately avoids claiming that all possible isomorphisms with repeated source apexes have been excluded.

**38.14–38.15 and the Open items**

**CORRECT.** The computation paragraph retains the essential limitations from ANS-387 §7.2:

- complete bijectivity checks versus sampled order comparisons;
- abstract systems without guaranteed numerical realizability;
- an untested target-side clause;
- missing prescribed-realization checks in the controls;
- omission of units, expansions, other kernel bijections, multiple special indices and numerical equivalence from `testY.py`.

The unsupported inference that the controls establish nonnecessity of (L2) has been removed. Item 4 accurately distinguishes the additional independent cover checks, including the 613 systems satisfying the target clause. Omitting `testAA` is appropriate here.

For maximal precision, item 3 could say “1,282 sampled system occurrences”; the saved count does not establish that all systems were distinct. This does not affect any conclusion.

The dependency and nonminimality qualifications are accurate. The three Open items remain correctly stated:

1. Sufficiency of (i)–(iv) and (L) is open.
2. The stated numerical-presentation question concerning violations of (L2) is not settled by the abstract controls.
3. Proposition 38.7 establishes only design-specific minimality.

**Proposed version-32 notes**

| Proposed note | Verdict and qualification |
|---|---|
| Section 37, Open 1 — line 254 | **CORRECT.** Includes the essential defining-condition/domain qualification. |
| Section 37, Open 2 — line 255 | **CORRECT.** Preserves the distinction between design-specific and global minimality. |
| Section 37, Open 3 — line 256 | **CORRECT.** Refutes the old list and leaves the enlarged question open. |
| 37.8, item 1 — line 257 | **CORRECT.** Does not extend Theorem 9.84. |
| Section 30, item 1 — line 258 | **CORRECT.** Theorem 38.5 excludes sufficiency even after adding (R+) to the old list. |
| Section 32, Open — line 259 | **CORRECT.** The pointer to (L) does not claim to settle every other question in that paragraph. |
| Section 36, Open 3 — line 260 | **CORRECT.** A supplementary pointer, not a sufficiency claim. |
| paper.md, Question 9.35 — line 268 | **CORRECT.** The old list fails; the question with (L) remains open. |
| README row — line 269 | **CORRECT.** Keeping the status **open** is essential. |

The proposed Remark 9.89(a) is mathematically correct when read with 38.1, but its standalone wording should explicitly retain that category. Its claim that (L) joins the example should also cite **Corollary 38.12**; Theorem 38.10 proves soundness rather than that particular application.

Use this replacement:

> Version 32 shows that all these moves together do not suffice: there are two reduced sum-free presentations with isomorphic diagrams that are joined by no chain of the moves (i)–(iv), (B′), (N\*), (R) and (R+). This remains true for extended chains in the precise sense of Section 38.1: intermediate pairs may be nonreduced or not sum-free, the extended moves retain all their defining conditions, and (i)–(iv) are used only on their original domains. A further move (L), defined for reduced sum-free presentations and containing (R) and (R+), joins this example ([`moves.md`](../papers/general-intervals/moves.md), Theorems 38.5, 38.6 and 38.10, Proposition 38.11 and Corollary 38.12). Whether (i)–(iv) and (L) connect all presentations with isomorphic diagrams remains open.

**Verification evidence and limits**

**NUMERICAL — freshly recomputed.** The independent checker [audit391.py](../scripts/general-intervals/v32/referee/ans391/audit391.py) completed successfully; its output is [audit391.json](../scripts/general-intervals/v32/referee/ans391/audit391.json).

| Check | Result |
|---|---|
| Example 38.4 content sizes | 23 and 24 |
| Realizations on each side | Exactly 2 |
| Reducedness and sum-freeness | Confirmed |
| Groups | 66 and 62 |
| Branch cardinalities on each side | 187,500 and 328,125 |
| Branch intersection | Empty family and one atom |
| Families on each side | 515,623 |
| Example 38.8 content sizes | 15 and 17 |
| Example 38.8 realizations | Exactly 2 on each side |
| Example 38.8 families | 3,864 on each side |
| Local (L) map | All 12 states and all 144 order comparisons passed |
| Four two-index abstract systems | Complete order comparisons passed; domain sizes 135, 45, 48 and 135 |

The abstract checks include reciprocal special classes, inactive indices and different active-index sets between branches. They corroborate the packing argument; they do not establish numerical realizability.

I also audited the saved ANS-386 records covering all 515,623 families and 4,809,374 lower-cover incidences, and the ANS-387 records for the full example comparison and 666 abstract systems. Those large computations were **not rerun** here.

The structural P5 results and general diagram-invariance theorems remain dependencies, rather than newly proved results of this review. No conjectural sufficiency, global minimality or novelty claim is established.

No network access, Lean run, outward write or parallel computation was used. Programs and scratch output were written only in the assigned working folder. No part of moveZ, moveAA or moveAB was refereed.