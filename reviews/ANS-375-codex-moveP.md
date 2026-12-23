# Referee report for REQ-375: `moveP.md`

**Verdict: accept Theorem P.2.** Both directions, including the characterization of the **given map itself** as a single move (B′), are **CORRECT**. Examples P.1 and P.4 are correct.

Two amendments are required:

1. Corollary P.3 must say **nonempty submultiset**.
2. The computational discussion must distinguish the tests performed under (*) from the cases where (*) fails, and describe the limits of `bprime`.

Line references below refer to the version of the working note `moveP.md` that was submitted for this review (not included; its results are now in Section 35 of [`moves.md`](../papers/general-intervals/moves.md): P.1 is Example 35.12, P.2 is Theorem 35.7, P.3 is Lemma 35.2, P.4 is Example 35.9 (1)), unless another file is named. **PROVED** denotes a mathematical argument; **NUMERICAL** denotes a finite computation with its scope stated. The proposed extension to general moves (R) remains **HEURISTIC**.

## 1. Verdicts

| Item | Lines | Verdict |
|---|---:|---|
| Corrections to `moveO.md` | 7–9 | **CORRECT**, with an additional sampling limitation noted below |
| Example P.1 | 13–15 | **CORRECT — PROVED**, independently recomputed |
| Canonical setup and closure definitions | 19–22, 31 | **CORRECT** |
| Preparation (i): unique sources | 35 | **CORRECT — PROVED** |
| Preparation (ii): multiplicities | 37 | **CORRECT — PROVED**; make the occurrence implication explicit |
| Preparations (iii)–(iv) | 39–41 | **CORRECT — PROVED** |
| Preparation (v): (U1) | 43 | **CORRECT — PROVED**, including unmatched multiplicity-two pairs |
| Preparation (vi): restrictions | 45 | **CORRECT — PROVED** |
| Sufficiency | 47 | **CORRECT — PROVED** |
| Necessity and containment in every unit presentation | 49–51 | **CORRECT — PROVED** |
| Components without edges | 53 | **CORRECT — PROVED** |
| Corollary P.3 | 55 | **WRONG literally**, because the empty submultiset is allowed; repaired by adding “nonempty” |
| Component classification | 57 | **CORRECT — PROVED** |
| Example P.4 | 59–61 | **CORRECT — PROVED**, with the family count and map independently recomputed |
| Computational totals | 65–74 | **CORRECT as saved-log counts** |
| Computational coverage wording | 65 | **GAP**, repaired in Section 6 below |
| No abstract-graph-only criterion | 78 | **CORRECT — PROVED**, with an explicit contrasting example below |
| Proposed extension to (R) | 79 | **HEURISTIC**, appropriately identified as unchecked |
| Consequence for Question 9.35 | 80 | **CORRECT** |

## 2. Example P.1 and the corrections to `moveO.md`

### The example is the previous 16-family configuration

**CORRECT — PROVED, lines 13–15.**

Write
\[
g=2\cdot2\cdot12,\qquad h=2\cdot7\cdot7,
\]
and
\[
p=2\cdot2,\quad q=2\cdot7,\quad
r=2\cdot12,\quad s=7\cdot7.
\]
The unique realization is \(R=\{g,h\}\), and expansion gives
\[
e_X(R)=\{p,q,r,s\}.
\]

The ordinary branch is the product
\[
\{\varnothing,\{p\},\{r\},\{g\}\}
\times
\{\varnothing,\{q\},\{s\},\{h\}\}.
\]
Expansion identifies it with the Boolean lattice on the four distinct pairs \(p,q,r,s\). Thus exchanging \(p,q\) gives an order automorphism.

The only distinct families with equal contents are
\[
f=\{r,h\},\qquad k=\{g,s\}.
\]
Indeed, the second coordinate has the same number of \(7\)'s in two different choices only for \(\{s\}\) and \(\{h\}\). Their contents differ by one \(2\), forcing the first coordinates to be \(\{g\}\) and \(\{r\}\). Both families have sums \(\{14,16\}\) and leave one \(2\) single. Hence \(f\approx k\), and these form the only nontrivial equivalence class. The map exchanges them.

This proves preservation and reflection of equivalence, and therefore the full condition \(\mathrm c_{\mathrm{full}}\).

Each singleton \(\{p\},\{q\},\{r\},\{s\}\) is a unit of the rewritten system. Its restrictions are always empty or full, so its (U2) is automatic even though rewritten equivalence need not be cancellative. There are no kernel groups in the proposed presentation. Consequently (Q\(_U\)i) holds vacuously and (Q\(_U\)ii) fails.

The map is not a single (B′). The only possible nonempty ordinary units are \(\{g\},\{h\},R\), and the same equivalent families violate (U2) for all three:

| Candidate | \(f\)-restriction | \(k\)-restriction |
|---|---|---|
| \(\{g\}\) | \(\{r\}\) | \(\{g\}\) |
| \(\{h\}\) | \(\{h\}\) | \(\{s\}\) |
| \(R\) | \(f\) | \(k\) |

Thus there are no ordinary units, whereas
\[
\alpha(\{g\})=\{q,r\}
\]
is non-simple.

The correspondence with ANS-374 is exactly
\[
1\mapsto2,\qquad3\mapsto7,\qquad5\mapsto12.
\]
It carries that report’s realization \(\{115,133\}\), pair exchange, and equivalence witness to the present ones.

**NUMERICAL:** both value assignments were independently reconstructed from the definitions. Each has six groups and sixteen families; order and equivalence were checked on all \(256\) ordered family pairs.

### Opening corrections

**CORRECT, lines 7–9.**

- Line 7 correctly replaces the open question: retaining only (i) does not imply the conclusion of O.4.
- Line 8 correctly deletes an explanation that was not established.
- Line 9 correctly distinguishes the selected unit presentation from the underlying map. Since the rewritten map acts member by member, `bprime` can return the empty unit system; it does not enumerate its redundant singleton-unit presentations.

There is an additional limitation: `testW.py:47` excludes random presentations with fewer than two realizations. P.1 has one realization, so that random sampler could not reach it anyway.

Here “(ii) is necessary” means **indispensable to the stated sufficient criterion when only (i) is retained**. It does not mean that every (B′) map must satisfy (ii) in every (R) presentation.

## 3. Theorem P.2

### Preparation (i): unique sources

**CORRECT — PROVED, line 35.**

If a rewritten member \(m\) has different source group types, one source is expanded. Thus \(m\) is a pair contained in some \(g\in X\) and in another realization class \(C\ne g\). This contradicts (*).

In particular:

- two different expansions on one side share no pair type;
- a pair occurring in an expansion cannot also occur as an ordinary realization class;
- when an expansion pair occurs in a rewritten realization, its expanded source occurs there.

These statements hold symmetrically on the target side.

### Preparation (ii): multiplicities

**CORRECT — PROVED, line 37.**

The occurrence implication should be stated before comparing multiplicities.

Suppose
\[
p\in\varepsilon(g),\qquad \psi(p)\in\varepsilon(g'),
\]
and choose \(S\ni g\). Then \(\psi(p)\) occurs in \(e_{X'}(S')\). By source uniqueness, its source is \(g'\), so \(g'\in S'\).

Condition (A) permits only one copy of either expanded triple \(g,g'\). Source uniqueness therefore gives
\[
\operatorname{mult}_{e_X(S)}(p)
=\operatorname{mult}_{\varepsilon(g)}(p),
\]
and
\[
\operatorname{mult}_{e_{X'}(S')}(\psi(p))
=\operatorname{mult}_{\varepsilon(g')}(\psi(p)).
\]
Condition (b) makes these equal.

If the common multiplicity is two, both triples have shape T3a, and their entire expansions correspond. Decoding then gives
\[
\alpha\langle g\rangle=\langle g'\rangle,
\]
contradicting \(g\in X_0\). Thus every matched pair has multiplicity one, and T3a vertices are isolated.

This is a clarification of the order of the argument, not an additional hypothesis.

### Preparations (iii)–(iv): component pairs and occurrence

**CORRECT — PROVED, lines 39–41.**

Every matched pair has a unique expanded source on each side. Its two sources lie in the same graph component. Unmatched expansion pairs supply exactly the extra ordinary pair classes in the opposite closure. Consequently
\[
\psi\bigl(e_X(\widetilde U_\kappa)\bigr)
=e_{X'}(\widetilde V_\kappa),
\]
as multisets, and different components have disjoint pair supports.

For an edge \(g\!-\!g'\), source uniqueness and (b) give
\[
g\in S
\iff p\in e_X(S)
\iff\psi(p)\in e_{X'}(S')
\iff g'\in S'.
\]
Occurrence propagates through the component. All its unmatched pair contributions occur with the prescribed multiplicities as well. Hence both closures occur in corresponding realizations.

This also proves that the closures are legitimate submultisets of realization classes.

### Preparation (v): (U1), including multiplicities

**CORRECT — PROVED, line 43.**

For \(E=g\in X\), any realization class overlapping \(E\) equals \(g\), by (*). Its occurrence forces the whole closure by (iv).

Now let
\[
E=\psi^{-1}(p')
\]
be an unmatched pair contribution, with \(p'\in\varepsilon(g')\), and suppose a realization class \(C\) overlaps \(E\). Since \(E\) is a pair, \(E\subseteq C\).

The class \(C\) cannot lie in \(X\): \(E\) is itself a realization class, so (*) for \(C\) would be contradicted. Thus \(C\) survives rewriting. Condition (a) gives
\[
p'\subseteq\psi(C).
\]
The source of \(\psi(C)\) in the corresponding target realization overlaps \(g'\), hence equals \(g'\) by (*). Therefore \(\psi(C)\) is one of the pair members of \(\varepsilon(g')\), so
\[
\psi(C)=p',\qquad C=E.
\]
Again, occurrence forces the whole component.

The multiplicity sentence should explicitly include unmatched pairs. Put
\[
n=\operatorname{mult}_{\varepsilon(g')}(p').
\]
All copies of \(p'\) in a rewritten realization have source \(g'\), and (A) excludes a second copy of that source. Hence exactly \(n\) copies occur whenever \(g'\) occurs. By (b), exactly \(n\) copies of \(E\) occur on the source side. The closure includes all of them.

This covers \(n=2\), which can occur for an unmatched pair from an isolated T3a vertex. It excludes residual copies outside the closure and completes (U1). The target argument is symmetric.

### Preparation (vi): restriction identity

**CORRECT — PROVED, line 45.**

Let \(P_\kappa\) be the pair support of
\[
K_\kappa=e_X(\widetilde U_\kappa).
\]
The groups contained in closure classes are exactly
\[
(X\cap\kappa)\ \cup\ P_\kappa.
\]
This uses the restriction to T2/T3a: every proper group below one of these triples is an expansion pair.

A rewritten member belongs to \(P_\kappa\) precisely when its source member belongs to \(f|_{\widetilde U_\kappa}\):

- an expanded source is identified by uniqueness;
- an unexpanded source must be the pair itself.

Thus
\[
e_X(f|_{\widetilde U_\kappa})
=\bigl(e_X(f)\bigr)_{P_\kappa},
\]
where the right side retains every occurrence whose pair type lies in \(P_\kappa\). The symmetric identity holds in \(B\).

Applying \(\psi\), using
\[
e_{X'}(\alpha(f))=\psi(e_X(f)),
\]
and then injectivity of \(e_{X'}\), gives
\[
\boxed{\alpha(f)|_{\widetilde V_\kappa}
=\alpha(f|_{\widetilde U_\kappa}).}
\]

In particular \(\alpha(\widetilde U_\kappa)=\widetilde V_\kappa\), and \(\alpha\) restricts to an order isomorphism between their lower ideals.

### Sufficiency

**CORRECT — PROVED, line 47.**

By (v) and the assumed (U2), each \(\widetilde U_\kappa\) is a unit. The restriction identity transfers (U2) to \(\widetilde V_\kappa\).

Different closures have no overlapping classes: an overlap would supply a common pair, contradicting disjointness of the component pair supports.

The new kernel groups are exactly
\[
M\setminus\left(X\cup\bigcup_\kappa P_\kappa\right).
\]
The symmetric description holds in \(B\), and \(\psi\) maps these sets bijectively. Condition (a) is inherited.

The restriction identities account for all component contributions. Every remaining member is mapped individually by the restricted kernel bijection. This is precisely the formula of Definition 19.2 for the specified \(\alpha\). Realization correspondence gives (b), and diagram equivalence gives (c).

### Necessity

**CORRECT — PROVED, lines 49–51.**

First suppose \(\alpha\) is presented as a single (B′). For \(g\in X_0\), its image is non-simple, so \(g\) lies in a class of some unit \(V_i\). Applying (U1) to a realization containing \(g\) gives \(g\in V_i\).

If a distinct realization class \(C\) overlaps \(g\), (U1) forces \(V_i\), and hence \(g\), into that realization. This contradicts (A). For T3a the common pair is \(uu\), so the apex clause of (A) supplies the contradiction. Thus (*) holds on both sides.

Preparations (i)–(vi) now apply.

For a matched edge \(g\!-\!g'\), suppose \(g\in V_i\). Canonicality ensures
\[
\alpha\langle g\rangle=\psi(\varepsilon(g)):
\]
decoding either of its two members would decode the entire two-member family and make the image simple.

Therefore \(\psi(p)\) lies in a class of \(V'_i\). In a corresponding realization containing \(g'\), that class overlaps \(g'\); (U1) forces \(g'\in V'_i\). Applying the inverse argument propagates membership through the component.

An unmatched pair \(w=\psi^{-1}(p')\) belongs to
\[
\alpha^{-1}\langle g'\rangle\preceq V_i.
\]
It is also an ordinary class in every relevant realization. Hence (U1) puts it in \(V_i\), with all its copies. Consequently
\[
\widetilde U_\kappa\subseteq V_i,\qquad
\widetilde V_\kappa\subseteq V'_i.
\]

Finally,
\[
f|_{\widetilde U_\kappa}
=(f|_{V_i})|_{\widetilde U_\kappa},
\qquad
V_i|_{\widetilde U_\kappa}=\widetilde U_\kappa.
\]
Applying (U2) for \(V_i\) proves (U2) for the closure.

The containment assertion at line 29 is therefore correct. Its quantifiers would be clearer as:

> For every component \(\kappa\), every (B′) presentation of \(\alpha\) has a corresponding unit pair containing \(\widetilde U_\kappa\) and \(\widetilde V_\kappa\).

Additional units are allowed.

### Components without edges and graph classification

**CORRECT — PROVED, lines 53 and 57.**

For an isolated source vertex, the target closure consists entirely of pairs and satisfies (U1). Lemma 33.17 gives (U2), which transfers back by (vi). An isolated target vertex is symmetric.

Every nonisolated vertex has shape T2 and two distinct expansion pairs. Each pair can meet at most one opposite expansion, by source uniqueness. Thus every vertex has degree at most two. A finite connected component is therefore a point, a path, or a cycle. The graph is bipartite, so its cycles have even length.

Canonicality is essential to the assertion that T3a vertices are isolated.

## 4. Corollary P.3

**WRONG literally, line 55; fully repaired by one word.**

The statement

> “A submultiset of a unit that satisfies (U1) is a unit”

includes the empty submultiset. It satisfies (U1), but Definition 19.1 requires units to be nonempty.

For example, in \((W,y)=(\{1,1\},\{2\})\), the family \(\{11\}\) is a unit; its empty submultiset satisfies (U1) and is not a unit.

Replace the statement by:

> **A nonempty submultiset of a unit that satisfies (U1) is a unit.**

**PROOF.** Let \(U\subseteq V\), where \(V\) is a unit and \(U\ne\varnothing\) satisfies (U1). Choose a realization containing \(V\). Condition (U1) for \(U\) gives
\[
V|_U=U.
\]
Indeed, every class of \(V\) overlapping \(U\) belongs to \(U\), with all its copies.

For every family \(f\),
\[
f|_U=(f|_V)|_U.
\]
If equivalent non-realizations have equal \(V\)-restrictions, their \(U\)-restrictions agree. Otherwise their \(V\)-restrictions are empty or \(V\), so their \(U\)-restrictions are empty or \(U\). This proves (U2). \(\square\)

This amendment does not affect P.2, whose closures are nonempty.

## 5. Example P.4 and the graph-only claim

### Example P.4

**CORRECT — PROVED, lines 59–61.**

The only possible classes with sum \(18\) are \(9\cdot9\) and \(7\cdot11\). The only possible classes with sum \(21\) are
\[
5\cdot5\cdot11,\qquad5\cdot7\cdot9,\qquad7\cdot7\cdot7.
\]
Allocating the available values gives exactly the two displayed realizations.

The kernel exchange \(5\cdot11\leftrightarrow9\cdot9\) has canonical sets
\[
X=X'=\{g\},\qquad g=5\cdot5\cdot11.
\]
The only matched expansion pair is \(5\cdot5\), and
\[
\widetilde U_\kappa=\widetilde V_\kappa=\{g,9\cdot9\}.
\]

For the displayed families
\[
f=\{5\cdot11,\ 7\cdot7\cdot7,\ 9\cdot9\},
\]
\[
h=\{5\cdot7\cdot9,\ 7\cdot9,\ 7\cdot11\},
\]
both contents are
\[
\{5,7^3,9^2,11\},
\]
both sum multisets are \(\{16,18,21\}\), and both leave one \(5\) single. Thus \(f\approx h\). Their closure restrictions are exactly those stated, so (U2) fails.

There is also a direct obstruction independent of P.2. Any ordinary unit containing \(g\) lies in the first realization. Its restriction of \(h\) is empty, while its restriction of \(f\) contains \(5\cdot11\) and omits \(g\). This is neither empty nor the whole unit. Hence no unit contains \(g\), although
\[
\alpha\langle g\rangle
=\langle5\cdot5,\ 9\cdot9\rangle
\]
is non-simple. Therefore the map is not a single (B′).

**NUMERICAL:** the independent construction gives eleven groups and fifty-three families. The map’s order and equivalence properties were checked on all \(2{,}809\) ordered family pairs.

### The abstract graph does not determine (U2)

**CORRECT — PROVED, lines 74 and 78.**

A positive example with the same one-edge graph is
\[
W=\{3,7,12^4,13\},\qquad y=\{19,25,27\},
\]
with unique realization
\[
R=\{3\cdot12\cdot12,\ 7\cdot12,\ 12\cdot13\}.
\]
Expand \(g=3\cdot12\cdot12\) on both sides, exchange
\[
3\cdot12\leftrightarrow12\cdot13,
\]
and fix the other rewritten pairs. Its canonical match graph has one T2 vertex on each side and one edge, just as in P.4. Its closure is
\[
U=\{3\cdot12\cdot12,\ 12\cdot13\}.
\]

Here (U1) holds. Contents distinguish all sixteen families: the numbers of \(7\)'s and \(13\)'s determine the two pair coordinates, after which the remaining contents determine the triple coordinate. Thus (U2) is automatic, and \(U\) is a unit.

The abstract graph, even with T2/T3a vertex types recorded, therefore cannot decide (U2).

## 6. Computational comparison and its limits

### Counts

**CORRECT — NUMERICAL, lines 65–74.**

I audited the saved logs and counted the supplied census comparison entries without rerunning the large searches.

| Quantity | Census log | Random log |
|---|---:|---:|
| Processed comparison/presentation instances | 482 | 14,562 |
| Retained moves | 207 | 8,186 |
| (*) fails | 82 | 146 |
| (*) holds, no partial match | 55 | 485 |
| (*) holds, partial match, closure test fails | 41 | 42 |
| (*) holds, partial match, closure test passes | 29 | 7,513 |
| Recorded exceptions | 0 | 0 |

The supplied census input has exactly 482 eligible comparison entries, matching the log.

The component totals also agree:

| Component | Unit | Not a unit |
|---|---:|---:|
| One edge | 5,529 | 19 |
| Four-cycle | 1,837 | 41 |

These count component occurrences across sampled maps, not distinct component types.

### Required scope amendments

**GAP in the wording at line 65; repairable.**

The following qualifications should be stated.

1. **Closure checks are conditional on (*).**  
   `testX.py:30–38` constructs and tests closures only when (*) holds on both sides. Therefore the assertion that the target closure was always the image, and was a unit exactly when the source closure was, needs the prefix:

   > Among moves satisfying (*) on both sides, …

2. **The program tests units, not (U2) separately.**  
   At `testX.py:33`, `isunit` checks occurrence, (U1), and (U2). Under the proved preparation (v), this gives the intended prediction. However, the implementation does not separately record (U1) and (U2), so it should not be described as an independent isolated test of each.

3. **The census is exhaustive only over its supplied comparison list.**  
   It uses at most three isomorphisms per comparison and one orientation. It does not enumerate every isomorphism or every presentation in a mathematical rank range.

4. **The random sample is restricted and capped.**  
   It generates presentations with \(6\le |W|\le11\), using two to five selected values from \(\{1,\ldots,15\}\), and initial classes of sizes two or three. Retained presentations are reduced and sum-free, have at least two classes, and have at most 200 families. At most eight automorphisms are taken per instance. These instances need not be distinct.

5. **Both canonical sets must be nonempty.**  
   `testX.py:28` excludes empty and one-sided canonical cases, as well as other shapes and maps failing the (N*) checks.

6. **The nominal 52-second bound is checked between instances.**  
   It is not an interrupting timeout inside diagram construction or isomorphism search. The saved random counts describe that particular completed run.

7. **`bprime` enumerates units, but selects unit systems greedily.**  
   `combo.py:31–33` enumerates all individual units. Lines 39–54 choose smallest covering units and merge them; they do not enumerate every unit system. Thus “enumerates all units” is accurate, whereas “exhaustively enumerates all (B′) presentations” would require an additional argument. A `no unit for` rejection is a conclusive obstruction; the saved aggregate logs do not record every rejection branch.

A precise replacement description is:

> For each retained move, the program tested (*) on both sides. When (*) held, it constructed the component closures, checked their unit conditions on both sides, and checked that the map sent each source closure to its target closure. The resulting prediction was compared with `bprime`, which enumerates all individual units and selects a system from the units forced by the map. No disagreement was recorded in the stated samples.

### Independent finite verification

**NUMERICAL.** A separate definition-based program used the earlier independent referee framework, without importing the author’s libraries. It enumerated all automorphisms of five fixed presentations and used exhaustive compatible-unit-system enumeration for (B′).

| Presentation | Families | All automorphisms | Single (B′) |
|---|---:|---:|---:|
| P.1 | 16 | 4 | 2 |
| ANS-374 value assignment | 16 | 4 | 2 |
| P.4 | 53 | 2 | 1 |
| Positive one-edge example above | 16 | 24 | 24 |
| Positive four-cycle example | 16 | 24 | 24 |
| **Total** | — | **58** | **53** |

P.2 agreed with the exhaustive decision for all 58 maps. Closure occurrence, (U1), image correspondence, and the restriction identity were checked separately whenever applicable.

A further two-sided example with eighteen families on each side checked isolated T3a vertices and multiplicity-two unmatched pair blocks:
\[
\{2^3\}\leftrightarrow\{5^2,5^2\},
\qquad
\{101^2,101^2\}\leftrightarrow\{201^3\}.
\]
Its prescribed map was verified on all \(324\) ordered family pairs and is a single (B′).

The corrected P.3 was also checked on all 26 qualifying nonempty submultiset instances among the units of the five fixed presentations.

The verification programs and results are `check.py`, `check_results.json`, `audit.py`, and `audit_results.json` in the working folder (now [`v30/referee/ans375/`](../scripts/general-intervals/v30/referee/ans375/)). The large author searches were not repeated. No network or external priority search was used, and no novelty claim is made.

## 7. Remaining discussion

**Line 79 — HEURISTIC, appropriately qualified.** Adding old units as graph vertices is a possible direction, not a proved extension. The identified obstruction is real: groups below an old unit class need not be pairs or expanded triples, so preparation (vi) does not carry over as written. This report establishes no general closure criterion for (R).

**Line 80 — CORRECT.** A move (N*) that is not a single (B′) is still an allowed move (N*) itself. P.2 classifies the specified map within these move classes; it does not produce a pair of presentations requiring (R).