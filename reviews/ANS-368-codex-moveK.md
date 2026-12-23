# Referee report for REQ-368: `moveK.md`

**Verdict.** Lemma K.1, Corollary K.2, Theorem K.3, and Proposition K.4 are **CORRECT**. In particular, Theorem K.3 proves that the **given isomorphism itself** is a single move (B′), without condition (K).

The principal correction concerns T3b: the assertion that \((*)\) remains open is **WRONG**. ANS-367 gives counterexamples, including one involving an actual expanded realization class. The T4a kernel case remains an acknowledged **GAP**. The computational totals agree with the supplied logs, but their sampling restrictions should be stated more precisely.

All line references below are to the version of the working note `moveK.md` that was submitted for this review (not included; its results are now in Section 33 of [`moves.md`](../papers/general-intervals/moves.md): K.1 is Lemma 33.17, K.2 is Corollary 33.18, K.3 is Theorem 33.20, K.4 is contained in Proposition 33.15), unless another file is named. Multiset operations count occurrences.

## 1. Verdict table

| Item | Verdict |
|---|---|
| K.1, restrictions and reduction, lines 16–18 | **CORRECT** |
| K.1, Claim and multiplicity count, lines 20–28 | **CORRECT** |
| K.1, conclusion, line 30 | **CORRECT** |
| Corollary K.2, lines 32–34 | **CORRECT** |
| K.3, construction and occurrence, lines 40–51 | **CORRECT** |
| K.3, Step 2, line 53 | **CORRECT** |
| K.3, Step 3, line 55 | **CORRECT**, including T3a multiplicities |
| K.3, Step 4, line 57 | **CORRECT** |
| K.3, Step 5, lines 59–61 | **CORRECT**; detailed justification below |
| K.3, pull-back of (U2), line 63 | **CORRECT** |
| K.3, Step 7 and consequence, lines 65–67 | **CORRECT** |
| Proposition K.4, lines 71–73 | **CORRECT** |
| T4a kernel case, lines 75 and 86 | **GAP**, explicitly acknowledged |
| T3b described as open, lines 75 and 87 | **WRONG** for \((*)\); repair below |
| Computational statements, lines 79–81 | Totals consistent with logs; scope qualifications required |
| Appendix, lines 90–116 | Historical labels appropriate, with the clarification below |

## 2. Lemma K.1 and Corollary K.2

### 2.1 Restrictions and cancellation

**CORRECT — PROVED.** A group contained in classes of two different blocks would make those classes overlap. Thus every member counted by \(f|_V\) belongs to exactly one block.

For a pair block \(B_i=n_iP_i\), its restriction is necessarily \(kP_i\), with \(0\leq k\leq n_i\).

The reduction in line 18 is valid. Removing a common subfamily cancels the same content and the same multiset of member sums. In an ordinary sum-free system, this preserves equivalence. The resulting families remain non-realizations because they are subfamilies of the original non-realizations.

For a block satisfying (U2), the remaining restrictions are empty on at least one side, and the other side is empty or the whole block. Cancelling common copies gives the corresponding one-sided property for pair blocks.

This cancellation takes place in the ordinary system. It does not assume cancellation for equivalence transported through rewriting.

### 2.2 The Claim’s counting argument

**CORRECT — PROVED.** The critical sentence in line 28 is:

> “they come from classes of \(R\) that are equal to \(E\) and consist of single elements.”

Here “single elements” means elements unused by the packed family.

Fix the packing \(f_1\preceq R\). Since \(F\neq\varnothing\), (U1) forces
\[
R=V+Z,
\]
with no class of \(Z\) overlapping \(V\). Consequently, every packed member belonging to a block is packed into that block, and every member packed into that block belongs to its restriction.

If a unit block’s restriction is its whole block, its members use the block’s entire content. Therefore every class of that block contains a packed member. For a pair block containing \(k\) packed copies, exactly \(n_i-k\) classes are unused.

Thus \(F\neq V\) supplies an entirely unused class \(Q\). Under the sum-preserving replacement construction, \(Q\) survives unchanged. Since it overlaps itself, (U1) forces \(V\subseteq T\).

Now choose \(E\) as in line 28. The restriction of \(h_1\) to its block is empty. Therefore a class of \(T\) equal to \(E\) cannot contain any replacement member: such a member would be contained in \(E\), contradicting that empty restriction.

A reconstructed class containing no replacement member also contained no original packed member. Every original packed member has a nonempty partner. Hence that class was unchanged and already equalled \(E\) in \(R\).

All copies of \(E\) in \(V\) lie in its chosen block, because equal groups overlap. There are no additional copies in \(Z\), by (U1). Therefore:

- for a full unit block, there are no unused classes equal to \(E\);
- for a pair block, there are only \(n_i-k<n_i=n_E\).

Neither can supply the at least \(n_E\) copies required in \(T\). This proves the Claim, including repeated classes and repeated pairs.

### 2.3 Restoring the common subfamily

**CORRECT — PROVED.** If \(F=V\), then \(H=\varnothing\). In a packing of \(f=r+f_1\), the restriction \(F=V\) already uses the entire content of the classes of \(V\). No member of \(r|_V\) can then be packed. Hence \(r|_V=\varnothing\), giving
\[
f|_V=V,\qquad h|_V=\varnothing.
\]
The symmetric case and the case \(F=H=\varnothing\) give exactly (U2).

For complete formal precision, explicitly require \(V\neq\varnothing\), or \(n\geq1\), when concluding that \(V\) is a unit.

### 2.4 Corollary K.2

**CORRECT — PROVED.** A realization overlapping either unit contains that unit. The common occurrence hypothesis then supplies the other unit. Their non-overlap and their individual (U1) conditions exclude outside overlapping classes.

Thus their union satisfies (U1), and K.1 applies with two unit blocks.

## 3. Theorem K.3

### 3.1 Construction and occurrence

**CORRECT — PROVED.** Under the T2/T3a hypotheses, every \(g\in X\) is an actual realization class: (N2) permits a non-class member only through the excluded T3b configuration.

If \(U_j\) contains an expansion member of \(g\), then
\[
g\in S
\quad\Longleftrightarrow\quad
U_j\subseteq e_X(S).
\]
The forward direction follows from (U1); the reverse direction follows from source uniqueness. Therefore all vertices of a connected component occur together.

This also proves that \(\tilde U_\kappa\) and \(\tilde V_\kappa\) actually occur as subfamilies. Isolated \(g\)-vertices cause no problem.

The component construction is important: one expansion can meet more than one original unit. Closing only around a single chosen unit need not include everything required.

### 3.2 Step 2: (U1) in the source

**CORRECT — PROVED.** For an expanded class \(g\), \((*)\) excludes every different overlapping realization class.

Every remaining class \(E\) of \(\tilde U_\kappa\) is an unexpanded member of some \(U_j\in\kappa\). If a source class \(C\) overlaps \(E\), then:

- \(C\in X\) is impossible by \((*)\);
- otherwise \(C\) is a rewritten realization member, so (U1) puts it in \(U_j\).

Its source occurrence forces the entire component. Additional overlapping occurrences are excluded by the original units’ (U1), and repeated occurrences of \(g\) are excluded by (A).

This proves both alternatives of (U1).

### 3.3 Step 3: (U1) in the target

**CORRECT — PROVED.** Suppose a target realization class \(T\) overlaps
\[
P=\psi(p),
\]
where \(p\in\varepsilon(g)\) is a kernel member. Lemma 0.1 makes \(P\) a pair, so \(P\subseteq T\).

The class \(T\) cannot belong to a target unit, since that would place the kernel group \(P\) inside a unit member. By (b),
\[
T=\psi(C)
\]
for a kernel member \(C\) of the corresponding rewritten realization. Condition (a) gives \(p\subseteq C\).

If \(C\neq p\), then \(C\) is not a pair. All expansion members currently under consideration are pairs, so \(C\) is an unexpanded realization class. It overlaps \(g\), contradicting \((*)\). Hence
\[
C=p,\qquad T=P.
\]

Source uniqueness then forces \(g\) to occur and therefore forces the whole component.

The multiplicity argument is also correct. A further copy of \(P\) would require a further occurrence of \(p\), whose source must again be \(g\). Its expansion already accounts for every such occurrence. In particular, T3a supplies exactly two copies when its repeated pair is a kernel group.

### 3.4 Step 4: (U2) in the target

**CORRECT — PROVED.** The target is an ordinary system because \(X'=\varnothing\). Its closure is a union of:

- original target units;
- blocks containing all kernel-image copies of one expansion pair.

Different units do not overlap. A kernel pair cannot overlap a unit member, since it would then be contained in that member. Distinct pairs cannot overlap. Source uniqueness prevents different expanded classes from contributing the same pair.

Thus K.1 applies exactly as stated.

### 3.5 Step 5: locality

**CORRECT — PROVED.** The implication in line 59,

> “So its rewriting has no part in the \(U_j\in\kappa\) or among the \(p\),”

uses \((*)\) and source uniqueness. The following elaboration makes that dependency explicit.

Write
\[
f=f_\kappa+f_0,\qquad f_\kappa=f|_{\tilde U_\kappa}.
\]

A member of \(f_\kappa\) is contained in a class of \(\tilde U_\kappa\). By Step 2, any packing of that member places it in the source closure. After rewriting, it belongs to an original unit in \(\kappa\), or is one of the kernel expansion pairs assigned to \(\kappa\).

Conversely, consider a member of \(f_0\).

- If it is expanded, its source vertex is outside \(\kappa\). An expansion member belonging to a unit in \(\kappa\) would create an edge joining that source to \(\kappa\). Sharing a kernel expansion pair is excluded by source uniqueness.
- If it is unexpanded and contained in a unit member in \(\kappa\), it is contained in a retained source class of that unit or in an expansion pair of a source in \(\kappa\). Either makes it part of \(f_\kappa\).
- An unexpanded member equal to an assigned kernel pair is likewise contained in the corresponding source \(g\), so cannot belong to \(f_0\).

Hence no original unit receives contributions from both pieces. The formula for \(\Phi\) is additive across this split.

On the target side, contributions from the second piece cannot enter \(\tilde V_\kappa\):

- kernel images lie in no original target unit;
- a group contained in an assigned target pair must equal that pair, whose kernel preimage has already been excluded;
- other unit images lie below non-overlapping target units.

Therefore
\[
\alpha(f)|_{\tilde V_\kappa}
=\alpha(f_\kappa).
\]

Since \(\alpha\) is an order isomorphism and sends the closure top to the closure top, its restriction gives
\[
a_\kappa:\downarrow\tilde U_\kappa
\xrightarrow{\;\cong\;}
\downarrow\tilde V_\kappa.
\]
No product decomposition is required.

### 3.6 Step 6: pulling back (U2)

**CORRECT — PROVED.** The already-given move (R) preserves equivalence and maps non-realizations to non-realizations, by Theorem 29.3.

For equivalent non-realizations \(f,h\), target (U2) and locality imply that
\[
a_\kappa(f|_{\tilde U_\kappa}),\qquad
a_\kappa(h|_{\tilde U_\kappa})
\]
are equal, or both belong to
\[
\{\varnothing,\tilde V_\kappa\}.
\]
An order isomorphism is injective and sends bottom and top to bottom and top. Its inverse therefore gives precisely source (U2).

There is no circularity: source (U2) is obtained from the valid move (R), after establishing source (U1) and target (U2).

### 3.7 Step 7 and the consequence

**CORRECT — PROVED.** Untouched original units retain their restrictions under rewriting, so their unit conditions transfer as in I.7.

The new kernel groups are exactly the old rewritten kernel groups after removing the kernel expansion pairs absorbed into the closures. The corresponding target kernel groups are their \(\psi\)-images. Thus (a) is inherited, (b) is the original realization correspondence, and locality identifies the new formula with \(\alpha\).

Condition (c) follows from Theorem 29.3 for that same map.

Consequently,
\[
\boxed{
X'=\varnothing,\quad
X\text{ consists of T2/T3a groups}
\quad\Longrightarrow\quad
\alpha\text{ itself is a single move (B′)}.
}
\]
The symmetric statement and line 67 follow.

## 4. Proposition K.4 and the remaining shape cases

### 4.1 Proposition K.4

**CORRECT — PROVED.** The proof in line 73 handles mixed T2/T3a/T4a sets.

The final T4a step is exactly the repair established in ANS-367, Section 7. After the exchange,
\[
e_X(S)=e_X(R_0)-\{C,d\}+\{h,e'\},
\qquad d\subsetneq e'.
\]
The new occurrence of \(h\) forces source \(g\). Its partner \(\bar h\) cannot already occur in \(e_X(R_0)\), because that would force \(g\in R_0\).

For T2/T3a, \(\bar h\) is a pair and cannot equal \(e'\). For T4a, the only remaining possibility is
\[
g=u^4,\qquad h=u^2,\qquad e'=\bar h=u^3.
\]
Since \(d\) is a proper subgroup with at least two elements,
\[
d=u^2=h.
\]
But \(d\in e_X(R_0)\), again forcing the absent source \(g\). This is the required contradiction.

### 4.2 T4a kernel case

**GAP — correctly acknowledged.** Line 75 correctly identifies why K.1 does not settle the kernel case.

The kernel images of \(u^2,u^3\) have the form
\[
t^2,t^3.
\]
Their overlap prevents treating them as separate non-overlapping blocks. The combined block
\[
\{t^2,t^3\}
\]
is neither a pair block nor an established unit block.

The problematic restriction
\[
\{t^2,t^2\}
\]
can occupy both classes, one pair in each. There is then no wholly unused class \(Q\) to start K.1’s transport argument. The proof therefore does not establish the desired (U2). This is not a counterexample to the T4a extension.

The last positive assertion in line 75 needs an explicit quantifier. Replace it by:

> If every T4a expansion has a member in an original unit, then both members of each such expansion lie in that same unit, and the closure proof extends.

Having this property for one T4a class does not dispose of other T4a classes whose two expansion members are kernel groups.

### 4.3 T3b status correction

**WRONG.** Line 75 says:

> “For T3b, \((*)\) itself is open.”

Line 87 repeats that status. ANS-367 already disproves \((*)\).

An independently rechecked example is
\[
A=(\{1^4,4^2\},\{5,7\}),\qquad
B=(\{1^5,4^2\},\{2,5,6\}),
\]
with
\[
X=\{111,1114\},\qquad X'=\varnothing,
\]
no units, and identity kernel map. Their unique realizations are
\[
\{1114,14\},\qquad \{11,114,14\}.
\]
The actual expanded class \(1114\) overlaps the different class \(14\).

Replace the two passages by:

> For T3b, \((*)\) is false in general, even for actual expanded realization classes. Whether the single-(B′) conclusion admits a suitable T3b extension remains unresolved here.

This counterexample to \((*)\) alone does not disprove such an extension.

## 5. Computational labels and scope

The supplied totals are arithmetically consistent:

| Test | Log totals |
|---|---|
| K.1 unions | \(29+134+1467+3465=5095\) |
| Non-common unions | \(1467+3465=4932\) |
| Unions containing a larger class | \(29+1467=1496\) |
| Singleton controls | \(76+1647=1723\) |
| Closure trials | \(49+1496+64+2604=4213\) |
| Partial-expansion closure trials | \(64+2604=2668\) |
| Modified-map trials | \(4+22+11+527=564\) |
| Partial selected expansions | \(11+527=538\) |
| Selected \(g\) not common | \(22+527=549\) |

These are **code-and-log audits**, not independent reproductions of the aggregate searches.

The following qualifications should accompany lines 79–81.

1. **`testK3.py`.** It tests unions of two blocks and deduplicates the resulting \(V\) within each sampled presentation. The run stops by elapsed time and does not cover the entire census. Its 12 occurrences of \(\{tt,ttt\}\) are all common cases. They do not settle the general T4a gap.

2. **`testK.py C`.** It sampled 471 census pair comparisons, at most two isomorphisms per comparison, and both directions. Its shape filter permits T4a. It skips certain units contained entirely in one expansion, so “all units … not allowed by (K)” in appendix line 115 overstates the loop’s scope. Say “the units retained by the stated filters.”

3. **Promotion to move (R), line 80.** This is **CORRECT**. A memberwise move (N*) transports the selected rewritten unit to its image unit; restricting \(\Phi\) supplies its local isomorphism. Restricting the kernel bijection and retaining full equivalence gives a presentation of the same map as a move (R) violating (K).

4. **`testK4.py`.** It uses the same census and construction type, but different sampling: at most one initial isomorphism per pair, both directions, and limited unit trials. Replace “the same moves” by “moves selected from the same census.” Its 564 cases are accepted trials, not necessarily distinct maps. The count 538 concerns the selected T2 expansion.

5. **What `testK4.py` directly checks.** It checks family membership, bijectivity, realization images, the induced fibre correspondence, closure units, and the formula on every family. It does not directly compare all packing relations. Order preservation follows separately because the accepted swap exchanges distinct isolated pair members.

6. **The skipped case.** The current code and log consistently record one skipped trial. The original failing run was not independently reconstructed here. The reason for the new filter is sound: swapping a pair that lies inside another unit member can destroy containment.

The heading “computation, not refereed” may be refined to **“method and supplied logs audited; aggregate runs not independently repeated.”**

The restricted predicate identified in ANS-367 must also remain explicit when referring to `moveJ.md`’s tests. It omitted T3b and expanded groups that never occur as realization classes.

## 6. Appendix labels

**CORRECT as historical labelling.** I compared the appendix with Sections 4–5 of a later version of the working note `moveJ.md` (not included). The text is identical after changing the two section headings.

Keep Proposition J.4 labelled as a historical, previously unrefereed item. The present request audits that appendix only for labelling.

Line 92 correctly marks “What is missing” and “Limitation” as superseded. For clarity, introduce all of A.2 as historical and direct readers to the connected-component construction of Section 2. Its older single-unit closure notation should not be substituted for the new construction.

## 7. Independent verification record

The standard-library programs `check_core.py`, `check_small.py`, and `check_examples.py` were written and executed in the assigned working folder (now [`v28/referee/ans368/`](../scripts/general-intervals/v28/referee/ans368/)). They do not import the author’s programs. Both check programs completed with exit status zero.

**NUMERICAL — exhaustive bounded check.** For all reduced sum-free pairs with entries in \(1,\ldots,4\), \(2\leq|W|\leq8\), and all realizable target multisets:

| Quantity | Count |
|---|---:|
| Pairs | 2,107 |
| Pairs with multiple realizations | 173 |
| Candidates satisfying (U1) | 5,462 |
| Candidates meeting K.1’s block hypotheses | 5,341 |
| Candidates admitting at least two blocks | 2,081 |
| Candidates admitting at least three blocks | 370 |
| Candidates admitting a repeated-pair block | 945 |
| Failures of (U2) among qualifying candidates | 0 |

All qualifying candidates in this small exhaustive range were common to all realizations. A separate example,
\[
W=\{101,102,103,104,105,106\},\qquad y=\{205,207,209\},
\]
has two realizations and 14 non-common candidates satisfying (U1); all satisfy (U2).

**NUMERICAL — fixed-map checks.**

| Case | Families on each side | Ordered packing/equivalence comparisons |
|---|---:|---:|
| Two T2 sources joined through one unit, with a nontrivial local swap and a proper closure | 64 | 4,096 |
| T3a kernel expansion with two identical target pairs | 12 | 144 |
| Actual-class T3b counterexample above | 12 | 144 |

For the first case, all 64 locality identities and all 64 reconstructed (B′) formulas passed. Its unit joins expansion members of \(10\cdot10\cdot13\) and \(100\cdot100\cdot103\), together with the external pair \(1000\cdot10000\); the local map swaps the first expansion pair with that external pair.

I also independently reproduced the 79-family control from I.6: \(\{10\cdot10\cdot24\}\) satisfies (U1) and fails (U2). Thus source (U2) genuinely requires the pull-back argument used in K.3.

The mathematical proofs above have no finite-range restriction. The computations supplement those proofs. No network, Lean, or external priority search was used, no novelty claim is made, and no answer file was written.