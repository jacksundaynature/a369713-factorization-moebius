# ANS-387 — Referee report on `moveY.md`

**Verdict:** Y.1, Y.4 and Y.5 are **CORRECT**. The intended move (L) preserves diagrams and contains both (R) and (R+). Definition Y.2 has one necessary, repairable omission: it uses the maps \(a_j\) without specifying that they are order isomorphisms. The branch argument in Y.3 also merits an explicit extension from one special class to several; a complete argument is supplied below.

All manuscript line references refer to the version of the working note `moveY.md` that was submitted for this review (not included; its results are now in Section 38 of [`moves.md`](../papers/general-intervals/moves.md): the extension in Y.1 is in 38.2 and Theorem 38.6, Y.2 is Definition 38.9, Y.3 is Theorem 38.10, Section 4 of the report is about Proposition 38.11, Y.4 is Corollary 38.12, Y.5 is Proposition 38.13). References to program lines refer to [`testY.py`](../scripts/general-intervals/v32/author/testY.py).

| Location | Verdict |
|---|---|
| Corollary Y.1, lines 13–19 | **CORRECT**; the category agrees with ANS-386 |
| Definition Y.2, lines 23–35 | **GAP**: specify the unit order isomorphisms \(a_j\) |
| Conditions (L1), (L2), and the decomposition, lines 25–34 | **CORRECT**, with multiplicities interpreted throughout |
| Y.3, “the proof of Theorem 32.4,” lines 43–47 | **GAP in exposition**, repaired below for several special classes |
| Y.3, gluing branches, line 49 | **CORRECT**, once the branch-independent inverse is established |
| Y.3, equivalence, line 51 | **CORRECT** |
| Containment of (R) and (R+), line 37 | **CORRECT** after completing the unit data |
| Corollary Y.4, lines 53–55 | **CORRECT**, verified against the ANS-386 map on every family |
| Proposition Y.5, lines 63–69 | **CORRECT** |
| Computation, line 57 | Saved counts agree; its limitations are detailed below |

## 1. Corollary Y.1 and its category

**PROVED — CORRECT.** This is the extension already established in ANS-386.

The precise category is:

- Objects are finite positive-integer multiset pairs \((W,y)\), with \(y\) obtainable by grouping \(W\).
- Nonreduced and non-sum-free intermediate pairs are permitted.
- Moves (B′), (N*), (R) and (R+) retain **all** defining conditions, using actual family equivalence.
- Moves (i)–(iv) retain their originally defined domains.

No additional assumption that these moves preserve the diagram is needed.

The singleton-exchange argument at line 17 is valid. If singleton multiplicities differ, choose a value \(w\) with more singleton copies in \(S_0\) than in \(S_1\). Equality of output multiplicities supplies a nonsingleton class \(K\in S_1\) with sum \(w\). A copy of \(w\) lies in another nonsingleton class \(C\in S_1\). Positivity ensures \(w\notin K\), hence \(C\ne K\). Replacing
\[
C,\ K
\quad\text{by}\quad
C-\{w\}+K,\ \{w\}
\]
produces a different realization.

Each possible branch shape has seven classes of size at least three. The exchange changes only two classes, leaving a common class of size at least three. Thus the new realization cannot be the other original realization: their branch intersection contains only the empty family and an atom. A third realization is impossible.

Consequently the singleton multisets agree, and the two active contents have equal cardinality. The type classification and crossing obstruction from X.2 then apply.

The diagram-preservation argument at line 15 also survives. Packing and admissible rewriting are combinatorial; full equivalence conditions are retained. Equivalent families have equal rank, so a nonrealization cannot be equivalent to a realization.

This does **not** extend the general interval-to-diagram reconstruction theorem or its hypotheses concerning marks.

## 2. Definition Y.2: necessary repair and well-definedness

### 2.1. The missing unit maps

**GAP — lines 23–34.** The formula contains \(a_j\), but the definition does not introduce them or require their essential property.

Insert:

> Choose equally indexed systems of units \(U_j,U'_j\), together with order isomorphisms  
> \[
> a_j:\downarrow U_j\longrightarrow\downarrow U'_j.
> \]

This is the unit data required in Definition 29.2.

The requirement is essential. For example, take
\[
W=\{1,3,9\},\qquad y=\{13\}.
\]
There is one realization \(R=\{\{1,3,9\}\}\), and \(U=R\) is a unit. Its branch has five elements and value-injective equivalence. Set \(n=0\), use identical source and target pairs, and let \(a\) interchange
\[
\varnothing\quad\text{and}\quad\langle1,3\rangle,
\]
fixing the other elements, including \(R\).

This permutation preserves equivalence and fixes the realization, so the remaining displayed requirements hold. It does not preserve order. Thus arbitrary unit maps cannot be allowed.

With the inserted sentence, this defect is repaired.

### 2.2. Conditions (L1) and (L2)

**PROVED — CORRECT.** Both conditions concern occurrences in a multiset.

In particular, (L1) means that after removing one occurrence of \(G_i\), every remaining occurrence contains \(u_i\) at most once. It therefore excludes a second occurrence of \(G_i\). For clarity, add “counted with multiplicity” to (L1), as already done for (L2).

Fix \(k\preceq S\).

If \(G_i\in S\), every member of \(k_i\) must pack into that occurrence of \(G_i\), by (L1). Hence \(k_i\preceq\{G_i\}\), so \(\Phi_0(k_i)\) is defined.

If \(G_i\notin S\), (L2) gives precisely
\[
k_i\in
\left\{
\varnothing,\ \langle u_i^2\rangle,\ \langle u_i^2v_i\rangle
\right\}.
\]
Indeed, at most one packed group can contain two copies of \(u_i\), and no packed group can contain three. On these three states,
\[
\Phi_0(k_i)=\psi(k_i).
\]

The different \(k_i\) are disjoint as multisets of occurrences. A group contained in \(G_i=u_i^4v_i\) and containing \(u_i\) twice cannot also contain another distinct apex twice.

Condition (L3) separates all these parts from units. The definition of \(k_K\) then gives the genuine decomposition
\[
k=\sum_i k_i+k_K+\sum_j k|_{U_j}.
\]
Although \(u_i^2\) and \(u_i^2v_i\) are kernel groups, their occurrences in \(k_i\) are expressly removed from \(k_K\); they are not counted twice.

The prescribed values of \(\psi\) are requirements that these groups belong to its domain and that their images agree whenever prescriptions coincide.

## 3. Theorem Y.3: completed proof

**PROVED after the unit-data repair.**

The phrase at line 47,

> “on \(\downarrow S\), \(\Phi\) is the map of the proof of Theorem 32.4”

needs an explicit extension: that theorem treats one common member, whereas this definition permits several. The following establishes the required extension.

### 3.1. Packing within a branch

Fix a rewritten realization \(S\), and put
\[
I(S)=\{i:G_i\in S\}.
\]
By the realization condition,
\[
i\in I(S)
\iff H'_i\subseteq\Phi(S).
\]

For indices outside \(I(S)\), the preceding three-state calculation shows that their contribution is simply \(\psi\). Treat those groups as kernel groups within this branch.

For \(i\in I(S)\):

- Groups of type \(G_i\) can pack only into \(G_i\).
- Unit groups remain in their respective units, by (U1).
- Apart from groups already in \(k_i\), the only group that can pack into \(G_i\) is \(u_iv_i\).

The corresponding assertions hold on the target side.

Condition (a) remains applicable to the residual kernel. In particular, its instance
\[
u_i^2\subseteq T
\iff
u_i'^2\subseteq\psi(T)
\]
ensures that kernel groups outside an active local part cannot acquire two copies of that active target apex.

Now pack \(k\preceq l\preceq S\). Allocate occurrences of each shared atom \(u_iv_i\) according to the packing: into an active local part or into a kernel member. On each active local part, apply \(\Phi_0\). On each kernel member, apply condition (a). On units, apply \(a_j\).

The allocation does not affect the result because
\[
\Phi_0(a+u_iv_i)=\Phi_0(a)+u_i'v_i'
\]
whenever the displayed family belongs to the local interval. Therefore these transformed packings establish
\[
\Phi(k)\preceq\Phi(l).
\]
Taking \(l=S\) also proves that \(\Phi(k)\) belongs to the target branch.

### 3.2. Shared atoms between special parts

The additional case mentioned at line 43 is valid.

Distinct active special classes can overlap in a group only when
\[
G_i=u_i^4v_i,\qquad G_\ell=v_i^4u_i.
\]
Their only shared group is the atom \(u_iv_i\).

Since \(\psi\) is a function,
\[
\psi(u_iv_i)
=u_i'v_i'
=u_\ell'v_\ell'.
\]
Since target apexes are distinct, the target special parts have the corresponding reciprocal overlap. Injectivity of \(\psi\) also prevents distinct source atoms from becoming one target atom.

Copies of this atom may be allocated to either local part or to the kernel. The same additive identity handles every allocation. Thus simultaneous local replacements introduce no ambiguity.

### 3.3. The branch-independent inverse

For a target family \(h\), extract its type-\(H'_i\) subfamilies \(h_i\), meaning the members contained in a member of \(H'_i\) and containing \(u'_i\) at least twice. Let \(h_K\) be the remaining kernel family. Define
\[
\Phi'(h)=
\sum_i\Phi_{0,i}^{-1}(h_i)
+\psi^{-1}(h_K)
+\sum_j a_j^{-1}(h|_{U'_j}).
\]

This is well defined on each target branch:

- For an active index, all type-\(H'_i\) members pack into \(H'_i\).
- For an inactive index, their family is empty, \(\langle u_i'^2\rangle\), or \(\langle u_i'^2v_i'\rangle\), where the local inverse agrees with \(\psi^{-1}\).

Local outputs belonging to different indices cannot be confused because apexes are distinct. Kernel outputs cannot be mistaken for the retained local groups \(u_i'^2,u_i'^2v_i'\): their preimages under the bijection \(\psi\) are prescribed. Units are separated by the target version of (L3).

The local map carries families without \(u_iv_i\) exactly onto families without \(u_i'v_i'\). Consequently the extracted parts recover the original parts, giving
\[
\Phi'\Phi=\mathrm{id},\qquad
\Phi\Phi'=\mathrm{id}.
\]
The packing argument above, read backwards, proves that \(\Phi'\) preserves order.

Thus each branch map is an order isomorphism.

### 3.4. Gluing and equivalence

**CORRECT — lines 49–51.** Both formulas depend only on the family, not on a choice of branch. Hence both the forward maps and their inverses agree on intersections.

The realization bijection gives
\[
e_{X'}(D')=\bigcup_S\downarrow\Phi(S).
\]
The mutually inverse formulas therefore glue globally. If \(k\preceq l\), choose a realization above \(l\) and apply its branch result.

Finally, \((c_{\mathrm{full}})\) handles all pairs of nonrealizations. Realizations form one equivalence class, isolated from nonrealizations, and correspond bijectively. The rewriting and decoding maps respect equivalence by definition. Therefore \(\alpha\) is a diagram isomorphism.

## 4. Containment of (R) and (R+)

**PROVED — CORRECT after specifying the unit order isomorphisms.**

For \(n=0\), the kernel, formula, realization condition and full equivalence condition are exactly those of (R).

For (R+), take \(n=1\) with \(G\) present in every rewritten realization. Conditions (L1) and the target active condition are its common-member/common-pair conditions. Condition (L2) is vacuous, and (L3) follows from the unit-separation argument after Definition 32.2.

Extend its kernel bijection by
\[
\psi(u^2)=u'^2,\qquad
\psi(u^2v)=u'^2v'.
\]
The extension satisfies (a):

- Old kernel groups contain \(u\) at most once, and their images contain \(u'\) at most once.
- Among old kernel groups, only \(uv\) is contained in \(u^2v\).
- No two groups, each of size at least two, fit into \(u^2v\).
- The remaining new containments are exactly the prescribed local containments.

The two formulas for \(\Phi\) agree: Y.2 includes the copies of \(uv\) in its kernel term.

These containments are strict on pairs, using Y.4 together with X.2: Example X.1 is joined by (L), while neither a single (R) nor a single (R+) can join it.

## 5. Corollary Y.4: verification on Example X.1

**NUMERICAL — CORRECT.**

I reused the independently constructed ANS-386 data and its complete map, as permitted by the request. The new checker constructs the proposed (L) formula separately and compares it with that map.

| Check | Result |
|---|---:|
| Rewritten source groups | 64 |
| Target groups | 62 |
| Kernel groups on each side | 60 |
| Kernel lower-family states checked for (a), counted over all kernel groups | 182 |
| Original families compared | 515,623 |
| Disagreements with the ANS-386 map | 0 |

The checker also verified:

- admissibility of \(X=\{uuu,uuuv\}\);
- (L1), (L2), and the target realization conditions;
- consistency and bijectivity of the kernel renaming;
- bijectivity of the complete map;
- that the saved ANS-386 equivalence logs identify only the two realizations.

For condition (a), every lower family of every kernel group was enumerated, and its image set was compared with the complete lower-family set of the target group. Thus the verification includes packing several groups into one group.

The equality with the ANS-386 map holds on **every family**. Its previously exhaustive verification of all lower-cover incidences and equivalence therefore applies to this (L) formula. Those cover computations and numerical equivalence computations were reused, not rerun here.

## 6. Proposition Y.5

**PROVED — CORRECT.**

The stated compatibility gives the asserted preimages of
\[
f'=R'-\langle p^2\rangle,\qquad
h'=S'-\langle p^2\rangle,
\]
because
\[
\Phi_0(\langle u^2,u^2v\rangle)=\langle p^3q\rangle
\]
and likewise for \(w,r\).

Removing the pair \(p^2\) leaves its two entries as singletons, so
\[
[f']=[h']
=y'-\{2p\}+\{p,p\}.
\]
Thus \(f'\approx h'\).

The source values are
\[
[f]=y-\{4u+v\}+\{2u,2u+v\},
\]
\[
[h]=y-\{4u+w\}+\{2u,2u+w\}.
\]
If equal, cancellation in the free abelian group on numerical values gives
\[
\{4u+w,\,2u+v\}
=
\{4u+v,\,2u+w\}.
\]
The occurrence \(4u+w\) must match either \(4u+v\), forcing \(w=v\), or \(2u+w\), forcing \(u=0\). Both are impossible.

Hence \(f\not\approx h\), contradicting preservation of equivalence.

This proof uses positivity and the stated compatibility; it does not otherwise require reducedness or sum-freeness. Its conclusion is confined to that compatible local action.

## 7. Audit of `testY.py`

### 7.1. Code and saved counts

**CORRECT within its stated order-model scope.**

The partition and packing routines at program lines 9–37 implement the required numberless packing order. The nine-entry table at line 39 is the restriction of the twelve-state local map to families without the shared atom \(xy\); leaving copies of \(xy\) unchanged supplies the complete local map.

The saved log agrees with manuscript line 57:

| Source conditions | Occurrences | Reported failures |
|---|---:|---:|
| (L1), (L2) hold | 1,282 | 0 |
| (L1) fails | 301 | 301 |
| (L2a) fails | 217 | 153 |
| (L2b) fails | 57 | 48 |
| Either form of (L2) failure | 274 | 201 |

The log also records 1,270 mixed accepted occurrences and 478 accepted occurrences with a twice-occurring apex in a class outside a \(G\)-containing realization.

These are audited saved counts, not counts independently reproduced by rerunning the timed random experiment.

### 7.2. Limits requiring explicit qualification

1. **Positive order results are partly sampled.** Bijectivity is checked exhaustively. Order preservation and reflection are checked on all pairs only when there are at most 70 source families; larger systems use sampled pairs.

2. **These are abstract systems.** The generated “realizations” need not have common content or rank. They may repeat or be comparable. They are not necessarily realizations of any numerical presentation.

3. **The target condition of Y.2 is not tested.** An inactive source branch may contain the class \(xx\), which remains a target class. Such a branch violates line 29’s requirement that neither member of \(H'\) occur there.

4. **Negative-control success does not check prescribed realization correspondence.** Outside (L1)/(L2), the code checks the map on the unions of lower sets, without checking that each displayed source realization maps to its displayed replacement.

   A small exact illustration is
   \[
   R_1=\langle x^4y\rangle,\qquad R_0=\langle x^3\rangle.
   \]
   The source union is \(\downarrow R_1\). Its target union is \(\downarrow\langle x^2,x^3y\rangle\), and \(\Phi\) is an order isomorphism between these twelve-element sets. Nevertheless,
   \[
   \Phi(R_0)=\langle x^2,x^2\rangle
   \ne R'_0=\langle x^3\rangle.
   \]
   Thus “(L2) is not necessary in this model” concerns this weaker union-of-lower-sets model.

5. **Other omitted features:** units, admissible rewritings, nonidentity kernel bijections, multiple special indices, numerical realizability and numerical equivalence.

6. The size cutoff at line 67 bounds the source union. Counts concern sampled occurrences, not necessarily distinct systems. A time-limited run is not determined by its seed alone.

The docstring’s “Theorem Y.2” should be changed to “Theorem Y.3.”

### 7.3. Independent exact model checks

**NUMERICAL.** A new checker, importing no author code, verified the twelve-state local map and then checked complete lower-cover sets in 666 model systems:

| Quantity | Count |
|---|---:|
| One-special-index systems | 645 |
| Two-special-index systems | 21 |
| Family occurrences checked | 72,751 |
| Lower-cover incidences checked | 247,719 |
| Systems satisfying the full target clause | 613 |
| Additional source-(L1)/(L2) systems violating that clause | 53 |

The two-index cases include reciprocal special classes sharing an atom and systems with different active-index sets in different branches. Every comparison passed.

Bijectivity and equality of complete lower-cover sets establish the full packing-order isomorphism for each checked system. These finite experiments corroborate the proof; they do not establish numerical equivalence or realizability.

## 8. Required edits and verification scope

The necessary definition repair is to specify
\[
a_j:\downarrow U_j\longrightarrow\downarrow U'_j
\]
as order isomorphisms. The proof should replace “applies unchanged” with the multi-index packing and inverse argument above. The computation paragraph should retain its order-only qualification and distinguish the full move from the weaker control model.

The new artifacts are:

- `check_example.py`, with output `check_example.json`;
- `check_models.py`, with output `check_models.json`.

Both checkers completed successfully. Programs and scratch output were written only in the assigned working folder (now [`v32/referee/ans387/`](../scripts/general-intervals/v32/referee/ans387/)). No network access, Lean run, or outward write was used; at most two computational jobs ran concurrently.

The accepted structural results and the ANS-386 exhaustive example verification remain dependencies. No sufficiency theorem for (i)–(iv) and (L), global minimality claim, or novelty claim is established here.