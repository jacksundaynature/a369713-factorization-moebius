# Referee report for REQ-372: `moveN.md`

**Verdict: ACCEPT the mathematical results, with one clarification to the computational reporting at line 103.**

Propositions N.1 and N.2, Example N.3, and all three conclusions of Theorem N.4 are **CORRECT**. The exhaustive rejection of presentations as (R) for the nine specified maps is independently reproduced, including expansion sets outside the canonical sets and sets containing T3b.

All manuscript line references below refer to the version of the working note `moveN.md` that was submitted for this review (not included; its results are now in Section 34 of [`moves.md`](../papers/general-intervals/moves.md): N.1 is Proposition 34.18, N.2 is Proposition 34.19, N.3 is Example 34.20, N.4 is Theorem 34.12). **PROVED** identifies mathematical arguments; **NUMERICAL** identifies finite computations with their scope stated; **HEURISTIC** identifies proposed research directions.

## 1. Verdicts by item

| Item | Lines | Verdict |
|---|---:|---|
| ANS-370 corrections | 7–10 | **CORRECT** |
| No presentation as (R) for the nine maps | 14–16 | **CORRECT — NUMERICAL**, independently reproduced |
| Definition and well-definedness of the flip | 20–27 | **CORRECT** |
| Proposition N.1(1): involutive order automorphism fixing realizations | 29–35 | **CORRECT — PROVED** |
| Proposition N.1(2): diagram automorphism exactly under (T3) | 32–37 | **CORRECT — PROVED** |
| Proposition N.2: neither (R) nor (R+) | 39–43 | **CORRECT — PROVED** |
| Singleton-unit observation | 45 | **CORRECT** |
| Example N.3 | 47 | **CORRECT — NUMERICAL**, independently reproduced |
| Automorphisms of the eight census presentations | 51 | **CORRECT — NUMERICAL**, independently reproduced |
| Aggregate tests of (T3) | 53 | **CORRECT as saved reports**; aggregate searches not independently repeated |
| Theorem N.4(1): unique sources | 75, 79–81 | **CORRECT — PROVED** |
| Theorem N.4(2): condition (*) on both sides | 76, 83–91 | **CORRECT — PROVED** |
| Theorem N.4(3): the given map is a single (B′) | 77, 93–101 | **CORRECT — PROVED** |
| Aggregate tests of (Q) | 103 | **GAP in reporting scope**, repaired below |
| Canonical sets: failures of (Q) are partial matches | 105 | **CORRECT — PROVED**, within the stated T2/T3a setting |
| Suggested extensions and searches | 59–61, 107 | **HEURISTIC/open**, appropriately qualified |

## 2. ANS-370 corrections

**CORRECT — lines 7–10.**

The two corrections accurately reflect ANS-370:

1. For kernel members and singleton-pair units, forward and backward transport returns to the same member. For larger units, the existential witnesses remain within the corresponding units; they need not be the same member.
2. Source stability alone does not produce an ordinary intermediate presentation.

For the second point, the cited example has
\[
R=\{3\cdot5\cdot5,\ 1\cdot7\cdot11\},\qquad
S=\{1\cdot5\cdot7,\ 3\cdot5\cdot11\}.
\]
Expanding \(g=3\cdot5\cdot5\) produces three classes in the first rewritten realization and two in the second. Their contents are respectively \(W+\{5\}\) and \(W\). Moreover, \(g\) overlaps \(3\cdot5\cdot11\). Thus the correction correctly distinguishes source stability from both presentation balance and condition (*).

The statement concerning genuinely non-memberwise unit maps is supported by ANS-370, Section 8.2. That earlier computation was not repeated here.

## 3. The flip

### 3.1 Well-definedness and order preservation

**CORRECT — PROVED, lines 20–35.**

Write
\[
a=\{uuv\},\qquad b=\{uu,uv\}.
\]
The seven families below \(\{G\}\), where \(G=uuuv\), are
\[
\varnothing,\quad
\{uu\},\quad\{uv\},\quad
\{uuu\},\quad a,\quad b,\quad
\{G\}.
\]
The elements \(a,b\) have identical strict lower and upper sets in this lower interval. Exchanging them is therefore an involutive order automorphism.

The global extension requires both hypotheses:

- By (T1), any member containing \(uv\) must be packed into a class \(G\).
- In a realization containing \(G\), (T2) prevents any other class from containing \(uu\).

Consequently, the affected members are confined to the \(G\)-part of any relevant packing. The local exchange preserves that packing relation and fixes its other parts. If the upper family has no member containing \(uv\), neither does a family below it, and both are fixed.

These observations also exclude competing occurrences of the replacement patterns. Thus the replacement is well defined globally, satisfies \(\tau^2=1\), and preserves order in both directions.

A realization contains neither the proper class \(uuv\) nor the class pair \(uu,uv\): either occurrence would contradict (T1). Hence every realization is fixed.

### 3.2 Equivalence preservation

**CORRECT — PROVED, lines 32–37.**

The three cases change the content by
\[
C(\tau f)-C(f)=
\begin{cases}
+\{u\},&uuv\in f,\\
-\{u\},&\{uu,uv\}\subseteq f,\\
0,&\text{otherwise}.
\end{cases}
\]
These cases are mutually exclusive under (T1),(T2).

Under (T3), equivalent nonrealizations undergo the same replacement. Their contents remain equal, and their member-sum multisets undergo the same change. Fact (E) therefore gives
\[
f\approx h\Longrightarrow\tau(f)\approx\tau(h).
\]
The involution gives reflection as well.

Conversely, if \(\tau\) preserves equivalence, equivalent \(f,h\) have equal contents both before and after applying \(\tau\). The three displayed content changes are distinct, so \(f,h\) must be in the same case. This is exactly (T3).

No additional condition on the member sums is needed.

## 4. Proposition N.2

### 4.1 Exclusion of every presentation as (R)

**CORRECT — PROVED, lines 39–41.**

Let \(a=uuv\). Its image is the nonsimple family \(\{uu,uv\}\).

First, \(a\notin X\): it is a proper subgroup of the realization class \(G\), and the exceptional proper containment permitted by (N2) is \(uuu\subsetneq uuuv\), not \(uuv\subsetneq uuuv\).

If \(a\) were a kernel group, its image before decoding would have one member. Decoding cannot turn one member into two. Therefore \(a\) lies in a member \(E\) of a unit \(U\) of the rewritten system.

The original source of \(E\) contains \(uv\), so (T1) makes it \(G\). Hence
\[
E=G,\qquad\text{or}\qquad E=uuv\in\varepsilon(G).
\]
In particular, \(uu\subseteq E\).

Now take the stipulated realization \(R_1\) without \(G\), with a class \(C\) containing \(uu\).

- If \(C\notin X\), then \(C\) is a rewritten member overlapping \(E\).
- If \(C\in X\), its apex is \(u\), and \(uu\in\varepsilon(C)\) is such a rewritten member.

Condition (U1) forces \(U\subseteq e_X(R_1)\), hence \(E\in e_X(R_1)\). Its source contains \(uv\), so (T1) forces \(G\in R_1\), a contradiction.

This argument permits arbitrary admissible* \(X,X'\), all four shapes, and arbitrary local unit maps.

### 4.2 Exclusion of (R+)

**CORRECT — PROVED, line 43.**

The preceding argument applies unless \(uuv\) is handled by the distinguished common-member or common-pair part.

In the common-member direction, \(uuv\) would be contained in an original realization class \(\bar u^4\bar v\). This class contains \(uv\), contradicting (T1).

In the inverse direction, the three-element group \(uuv\) must lie in the four-element member \(\bar u^3\bar v\). This member cannot arise as an expansion member, so it is an original realization class. By (T1), it equals \(G\). Its presence in every rewritten realization would then put \(G\) in every original realization, contradicting \(R_1\).

Thus the stated hypothesis excludes both orientations.

## 5. Small examples

### 5.1 Example N.3

**CORRECT — NUMERICAL, line 47.**

Independent reconstruction gives exactly two realizations:
\[
\{2\cdot2\cdot2\cdot3,\ 3\cdot3,\ 3\cdot3\},
\qquad
\{2\cdot2\cdot2,\ 3\cdot3,\ 3\cdot3\cdot3\},
\]
and exactly **27 families**.

For \(G=2\cdot2\cdot2\cdot3\), the checker verified:

- (T1),(T2),(T3);
- the flip’s bijectivity and involutivity;
- fixation of every realization;
- preservation and reflection of packing on all \(27^2=729\) ordered family pairs.

The second realization supplies the hypothesis of N.2. Therefore this diagram automorphism is neither (R) nor (R+).

### 5.2 The stated failure of (T3)

**CORRECT — NUMERICAL and explicit witness, line 53.**

For
\[
W=\{7^4,15^2,16\},\qquad y=\{37,37\},
\]
there is one realization,
\[
\{7\cdot7\cdot7\cdot16,\ 7\cdot15\cdot15\},
\]
and **28 families**.

Take
\[
f=\{7\cdot7\cdot16,\ 7\cdot15\cdot15\},\qquad
h=\{7\cdot7\cdot7\cdot16,\ 15\cdot15\}.
\]
Both are nonrealizations with content \(\{7^3,15^2,16\}\) and member sums \(\{30,37\}\), so \(f\approx h\). Only \(f\) contains the replacement member \(uuv\). Its flip adds one \(7\) to the content, whereas \(h\) is fixed. Thus (T3) fails and the flip fails to preserve equivalence.

The flip nevertheless preserves order on all \(28^2=784\) ordered family pairs, as N.1 predicts.

## 6. The nine census maps

**CORRECT — NUMERICAL, lines 14–16 and 51.**

The independent checker reconstructed both presentations of all four pairs and enumerated all diagram isomorphisms, without a cap.

| Pair in `moveM.md` | Families per side | Realizations per side | All isomorphisms | Not single (N*) | Admissible* sets \(A,B\) | Rejected presentations |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 208 | 3 | 8 | 4 | \(4,8\) | 128 |
| 3 | 208 | 3 | 4 | 2 | \(4,8\) | 64 |
| 4 | 156 | 3 | 2 | 1 | \(8,4\) | 32 |
| 5 | 156 | 3 | 4 | 2 | \(8,4\) | 64 |
| **Total** | | | **18** | **9** | | **288** |

For each map, all **32** admissible* pairs \((X,X')\) were examined. The sets were enumerated from every expandable group of all four shapes, rather than from subsets of \(X_0,X'_0\). In particular, admissible T3b sets and their required T3a closures were included.

Every one of the 288 presentations failed a necessary unit condition: a group or family forced to belong to one unit was contained in no unit of the rewritten source system.

This rejection does not depend on completeness of the later unit-merging choices in `bprime`. All units were enumerated, and the failure occurs before those choices. A nonsimple image of a singleton must be handled inside one local unit map; the inverse condition applies to singleton target groups with nonsimple preimages.

For the eight individual presentations, independent automorphism enumeration gave totals
\[
8,8;\quad4,4;\quad2,2;\quad4,4.
\]
Exactly half were single moves (N*). Each presentation had exactly one flip satisfying (T1)–(T3), and composing every remaining automorphism with that flip produced a single (N*).

**Limits.** The rejection is exhaustive for these nine maps. It does not remove the original 30-isomorphism cap for the other census pairs, establish a general classification of diagram isomorphisms, or establish connectivity of arbitrary presentations.

## 7. Theorem N.4

### 7.1 Unique sources

**CORRECT — PROVED, lines 79–81.**

Every \(g\in X\) is a realization class: the proper-containment alternative in (N2) would require T3b, excluded here.

Suppose a rewritten member \(k\) has different source groups in two realizations. At least one source is expanded, so
\[
k\in\varepsilon(X).
\]
There are no units, so Proposition L.1 applies to \(k\). Its image has different sources as well, forcing
\[
\psi(k)\in\varepsilon(X'),
\]
contrary to (Q). The inverse argument gives the other side.

“Single source” uses the source-**group** convention of L.0; it does not assert uniqueness of an occurrence among repeated unexpanded classes.

For T2/T3a, every pair contained in an expandable group belongs to its expansion. Thus overlapping distinct groups in \(X\) would supply a common expansion member with two source groups. Consequently distinct groups in \(X\) do not overlap; likewise for \(X'\).

### 7.2 Condition (*) on both sides

**CORRECT — PROVED, lines 83–91.**

The exchange argument remains valid with target-side expansions.

If \(C\ne g\) overlaps \(g\), choose
\[
h\in\varepsilon(g),\qquad h\subsetneq C.
\]
Unique sources imply that neither member of \(\varepsilon(g)\) occurs in \(e_X(R_0)\). Also \(C\notin X\).

Put \(H=\psi(h)\), \(T=\psi(C)\). Then \(H\subsetneq T\), and \(H\) is a pair. Condition (Q) makes \(H\) an original target class. Since \(T\) properly contains a pair, it is not an expansion member and is also an original target class.

Lemma 33.5 supplies the target exchange. Pulling back its rewritten form gives
\[
e_X(S)=e_X(R_0)-\{C\}-\psi^{-1}(\widehat D)
       +\{h\}+\psi^{-1}(\widehat E).
\]
The occurrence of \(h\) forces source \(g\), hence the whole expansion of \(g\). Its complementary occurrence must therefore come from \(\psi^{-1}(\widehat E)\).

If \(E\notin X'\), its inverse image is not a pair, by Lemma 33.2 applied to the inverse map. If \(E\in X'\), the complementary expansion member maps into \(\varepsilon(E)\), violating (Q). Both alternatives are impossible.

This also handles T3a: after adding the first copy of \(uu\), the required second copy must come from the last term. Symmetry proves (*) on the other side.

### 7.3 The single move (B′)

**CORRECT — PROVED, lines 93–101.**

For \(g\in X\), let
\[
V_g=\psi(\varepsilon(g)).
\]
Condition (Q) makes its members original target classes. If a target class overlaps one of its pairs, condition (*) excludes its being expanded. Pulling back the containment then forces its source to be \(g\). Thus it is exactly the corresponding pair, and the whole \(V_g\) occurs.

This proves (U1), including multiplicities: T2 supplies one occurrence of each distinct pair; T3a supplies two occurrences of one pair. Lemma 33.17 supplies (U2).

The singleton \(\{g\}\) satisfies (U1) by (*) and (A). Moreover,
\[
\alpha(f)|_{V_g}=a_g\bigl(f|_{\{g\}}\bigr).
\]
Condition (Q) prevents decoding from consuming these pairs. The equality transports (U2) from \(V_g\) to \(\{g\}\), because \(\alpha\) preserves equivalence and \(a_g\) sends the two endpoints to the two endpoints.

The inverse argument gives the units
\[
W_{g'}=\psi^{-1}(\varepsilon(g'))\longleftrightarrow\{g'\}.
\]
Unique sources and (*) show that the resulting units do not overlap. Removing their groups leaves a kernel bijection inherited from \(\psi\), with condition (a) inherited as well.

Finally, decoding contracts an expansion \(\varepsilon(g')\) exactly when the original family contains all of \(W_{g'}\). Thus the formula is precisely that of Definition 19.2. Conditions (b),(c) follow from the realization bijection and the already established diagram isomorphism.

The conclusion concerns **the given map itself**, not merely existence of some (B′) between the presentations.

### 7.4 Canonical sets and partial matches

**CORRECT — PROVED, line 105.**

If
\[
\psi(\varepsilon(g))=\varepsilon(g'),
\]
as multisets, then
\[
\alpha\langle g\rangle
=c_{X'}\bigl(\psi(\varepsilon(g))\bigr)
=\langle g'\rangle.
\]
Therefore \(g\notin X_0\).

With canonical sets, a failure of (Q) cannot be a complete expansion match. It is necessarily a proper partial match. Multiplicities matter here, particularly for T3a.

The conclusion remains subject to the theorem’s unit-free T2/T3a hypotheses.

## 8. Computational reporting clarification

**GAP in scope — line 103.**

The saved random log contains **28,284** accepted moves, including **223** with shapes T3a/T3b. All 223 violate (Q) and are single moves (B′).

Consequently:

- Across **all logged shapes**, the number violating (Q) and satisfying (B′) is
  \[
  27,270+223=27,493.
  \]
- Restricted to **T2/T3a**, the denominator is
  \[
  28,284-223=28,061,
  \]
  with 500 satisfying (Q) and 27,270 violating (Q) while satisfying (B′).

The manuscript combines the unrestricted denominator with the restricted final count. Either reporting convention is valid once stated consistently.

A precise replacement is:

> Random small pairs: 28,284 accepted moves, including 223 T3a/T3b cases. Exactly 500 satisfy (Q), all single moves (B′). Among the T2/T3a cases, 27,270 violate (Q) and are single moves (B′); including the T3a/T3b cases gives 27,493.

The census figures—207 moves, 55 satisfying (Q), and 29 violating (Q) while satisfying (B′)—agree with the saved log.

The aggregate 951-presentation, 52,558-pair, and 31,873-pair searches were audited through their programs and logs, not independently rerun.

## 9. Independent verification and limits

The standard-library checker `check.py` reconstructs realizations, families, packing, equivalence, admissibility, rewritten systems, units, and diagram isomorphisms. It imports none of the author’s modules. This was not a blind review.

Both executions completed with status zero:

- `examples`: **PASS**;
- `census`: **PASS**.

Besides the checks above, the example run verified Theorem N.4’s unit construction in an 18-family two-sided T3a example with repeated expansion pairs. It also found four qualifying maps between the displayed 144-family census presentations and verified the proposed units and the complete (B′) formula on every family.

Results are saved as `examples_results.json` and `census_results.json` in the assigned working folder (now [`v29/referee/ans372/`](../scripts/general-intervals/v29/referee/ans372/)).

The requested `nice -n 15` priority adjustment was denied with `Operation not permitted`; the launcher nevertheless executed both short checks to completion. No further priority adjustment was attempted. No network access, Lean run, external write, or novelty claim was made, and no answer file was written.

The proposed searches and extensions remain **HEURISTIC/open**. In particular, the results do not prove that arbitrary isomorphisms always admit a removable flip factor or that moves with units satisfy an analogue of N.4.