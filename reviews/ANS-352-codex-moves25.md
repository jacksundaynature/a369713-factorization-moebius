# Referee report on move (N)

**Scope:** the frozen `moves25.md`, especially Sections 2–5, with an attack on all-rank sufficiency.

**Overall verdict:** the principal results of Sections 2–4 are **CORRECT**. The decision claim immediately after Corollary 4.3 needs an additional necessity argument, supplied below. The computational connection claims are confirmed after repairing several integer representatives. Four representatives, taken literally, describe larger intervals than claimed.

The all-rank sufficiency question remains open. I give a proved invariant for further counterexample searches, a rejected construction illustrating the fibre obstruction, and a precise sufficient proof strategy.

Labels below mean:

- **PROVED:** a mathematical argument is supplied, sometimes using the stated results of [P5].
- **COMPUTER-ASSISTED:** independently computed over the explicitly stated finite range.
- **CONJECTURAL:** a proposed route whose missing step remains unproved.

## 1. Verdicts on Sections 2–4

Line references refer to the frozen `moves25.md`.

| Item | Verdict | Finding |
|---|---|---|
| Definition 2.1, lines 21–29 | **CORRECT** | All three expansions preserve rank. The non-iterated definition is appropriate. |
| Definition 2.2, lines 31–37 | **CORRECT** | (N1) gives saturation of the apex; (N2) isolates rewritten factors on each branch; (N3) supplies the necessary internal rewriting of \(uuu\subset uuuv\). |
| Definition 2.3(a), line 41 | **CORRECT** | It gives packing preservation for arbitrary families of unexpanded groups. Repeated \(D_i\) must be allowed. |
| Definition 2.3(b), line 42 | **CORRECT** | Together with the branch lemma, this controls the entire expanded down-set. |
| Definition 2.3(c), line 43 | **CORRECT** | Restricting the test to non-realizations is sufficient: all realizations form the top fibre, and Proposition 3.3 maps them bijectively. |
| Symmetry assertion, line 45 | **CORRECT** | It follows from Proposition 3.3 and the inverse \(c_X\psi^{-1}e_{X'}\). |
| Lemma 3.1, lines 49–51 | **CORRECT** | The saturation test identifies precisely the expanded apexes, and the decoding operations have disjoint supports. |
| Lemma 3.2(1), line 55 | **CORRECT** | This is exactly the rigidity imposed by (N2). |
| Lemma 3.2(2), lines 56, 59 | **CORRECT** | Expanded members have no subgroup in \(X\). In particular, a resulting \(uuv\) has \(\mu(u)=3\), so it cannot belong to \(X\) as T2. |
| Lemma 3.2(3), lines 57–65 | **CORRECT** | The component decomposition is applicable, and the three displayed factor checks are complete. |
| Proposition 3.3, lines 67–69 | **CORRECT** | The branch maps agree globally because decoding is a single inverse on \(e_{X'}(D')\), rather than separately chosen branch inverses. |
| Theorem 3.4, lines 71–73 | **CORRECT** | The order isomorphism and fibre equivalence induce the claimed diagram isomorphism. Mark preservation follows from the cited result in paper 6. |
| Remark 3.5, line 75 | **CORRECT** | The branch map has the stated rewrite–glue–inverse-rewrite form. |
| Lemma 4.1, lines 79–81 | **CORRECT** | The induction works in the universal poset, including the potentially delicate use of \(\psi(z)\) before knowing that it belongs to the target lower interval. |
| Theorem 4.2, lines 83–91 | **CORRECT** | Apply Lemma 4.1 on each expanded branch. Surjectivity on its simple elements follows by applying the same argument to the inverse. |
| Corollary 4.3, line 93 | **CORRECT** | Empty expansion sets give exactly a local gluing. |
| Decision claim, line 95 | **GAP, repaired below** | Theorem 4.2 proves sufficiency of the canonical admissibility test. Necessity for an arbitrary witnessing move requires an additional argument. |

### 1.1 Lemma 3.1: why simultaneous decoding is valid

**PROVED.** An expanded group of apex \(u\) uses every available copy of \(u\), by (N1). Consequently:

1. at most one member of a family can be expanded with apex \(u\);
2. expansion increases its total \(u\)-content from \(\mu(u)\) to \(\mu(u)+1\);
3. no other original member contains \(u\);
4. both expanded members contain \(u\), and their sum minus one \(u\) recovers the original group.

If two flagged apexes \(u\ne v\) had overlapping decoding supports, the original group with apex \(u\) would contain \(v\), in addition to the group using all \(\mu(v)\) copies of \(v\). This contradicts the content bound.

Thus the prescribed replacements can be performed simultaneously and recover the original family. This proves injectivity. The proof actually uses only (N1) and the content bound, not the full admissibility hypothesis.

### 1.2 Lemma 3.2: the product decomposition and finite factors

**PROVED.** Suppose \(g\in R\cap X\), with apex \(u\). Every other class of \(R\) contains no \(u\). Since \(g\) contains at most one non-\(u\) entry, its intersection with another class has cardinality at most one. Therefore \(g\) is an isolated component in the sense of [P5, Theorem 2.2].

After expansion, the same separation holds between \(\varepsilon(g)\) and all other classes. For T2 the two expanded pairs are separate components; for T3a and T3b they form one component. Different expanded factors remain separated.

The factor sizes are:

| Shape | Original factor | Expanded factor | Size |
|---|---|---|---:|
| \(uuv\) | \(\downarrow\langle uuv\rangle\) | \(\downarrow\langle uu,uv\rangle\) | 4 |
| \(uuu\) | \(\downarrow\langle uuu\rangle\) | \(\downarrow\langle uu,uu\rangle\) | 3 |
| \(uuuv\) | \(\downarrow\langle uuuv\rangle\) | \(\downarrow\langle uu,uuv\rangle\) | 7 |

For the seven-element factor, the rank-two elements on the original side are
\[
\langle uuu\rangle,\qquad
\langle uuv\rangle,\qquad
\langle uu,uv\rangle.
\]
The first lies over just \(\langle uu\rangle\); the other two lie over both atoms. Expansion replaces only the first by \(\langle uu,uu\rangle\), and replaces the top by \(\langle uu,uuv\rangle\). This preserves every cover.

The component product therefore proves the branch isomorphism. I also independently enumerated these three factors and checked every ordered pair.

### 1.3 Lemma 4.1: the induction is sound

**PROVED, using [P5, Lemmas 3.1 and 3.2].** For a non-simple \(z\), every member \(E\) satisfies
\[
\operatorname{rk}\langle E\rangle<\operatorname{rk}z.
\]
Hence the induction applies to all replacements in \(\mathrm{Spl}(E)\). Applying \(\Theta\) to the lower covers of \(\langle E\rangle\) shows
\[
\psi(\mathrm{Spl}(E))=\mathrm{Spl}(\psi(E)).
\]

It follows that
\[
\mathrm{LC}(\Theta z)=\mathrm{LC}_{\mathcal U}(\psi z).
\]
Both families have at least two members. The universal lower-cover rigidity theorem gives \(\Theta z=\psi z\).

There is no circularity in using \(\psi z\): it is already a legitimate element of the universal poset, regardless of whether membership in \(\downarrow y\) has been established.

“Monomial bijection” here means a bijection of groups applied member by member; it need not be induced by a bijection of colours.

## 2. Repair of the decision claim after Corollary 4.3

Line 95 states:

> “The data \(X,X',\psi\) are read off from \(\alpha\), and only (N1)–(N3) have to be tested.”

The missing direction is that a move witnessed by possibly nonminimal expansion sets also has admissible **canonical** expansion sets.

### Canonical-set lemma

**PROVED.** Suppose a move is witnessed by \((Y,Y',\phi)\), and induces \(\alpha\). Define
\[
X_0=\{g:\alpha\langle g\rangle\text{ is non-simple}\},
\qquad
X'_0=\{h:\alpha^{-1}\langle h\rangle\text{ is non-simple}\}.
\]
Then \(X_0,X'_0\) are admissible.

**Proof.** Groups outside \(Y\) map to groups, so \(X_0\subseteq Y\); similarly \(X'_0\subseteq Y'\). Thus (N1) is inherited.

For (N2), the only possible issue is
\[
g=u^3\in X_0,\qquad C=u^3v\in Y,
\]
where \(C\) is a realization class. Suppose \(\alpha\langle C\rangle=\langle H\rangle\) is simple. The identity
\[
e_{Y'}\alpha=\phi e_Y
\]
shows \(H\in Y'\). Rank forces \(H\) to have shape T3b. In each of the seven-element ideals below \(C\) and \(H\), there is exactly one rank-two element with only one atom below it: the simple cube. Hence \(\alpha\langle g\rangle\) is simple, a contradiction. Therefore \(C\in X_0\).

For completeness, (N3) is automatic for the canonical non-group set of **any** diagram isomorphism. Suppose \(u^3v\in X_0\) but
\[
\alpha\langle u^3\rangle=\langle H\rangle
\]
is simple. Its three-element lower ideal forces \(H=t^3\). The image of \(\langle u^3v\rangle\) has rank three, covers \(\langle t^3\rangle\), and is non-simple. By the universal cover description it must be
\[
\langle t^3,P\rangle
\]
for a pair \(P\). Its lower ideal has five elements if \(P=t^2\), and six otherwise, by the component decomposition. It cannot have the required seven elements. This contradiction proves (N3).

Apply the same argument to \(\alpha^{-1}\). ∎

Theorem 4.2 now applies to \(X_0,X'_0\). Thus the decision claim is valid after adding this lemma.

The word “determined” should refer to these **canonical** data. Arbitrary witnessing triples are not unique. For example, the identity on the presentation
\[
W=\{1,1,10\},\qquad y=\{12\}
\]
has witnesses both with empty expansion sets and with
\[
X=X'=\{1\cdot1\cdot10\}.
\]

## 3. Errors in the integer computational certificates

### 3.1 Four displayed integer pairs have additional realizations

**COMPUTER-ASSISTED — WRONG as literal integer presentations.**

In `table18.txt`, four second representatives have a value common to \(W\) and \(y\). A realization may use that value as a singleton class.

The author’s `lib.py`, lines 14–23, instead enumerates only classes satisfying

```python
len(g) > 1
```

at line 22. This omits valid realizations for these inputs.

Independent enumeration gives:

| Intended size | Distinguishing row | Shared value | Actual realizations | Actual \(|D|\) | Actual interval size |
|---:|---|---:|---:|---:|---:|
| 214 | second representative, five-type case | 28 | 8 | 554 | **471** |
| 230 | second representative, six-type case | 18 | 7 | 537 | **437** |
| 239 | second representative | 29 | 8 | 613 | **477** |
| 252 | second representative | 29 | 8 | 682 | **579** |

For example, the displayed 214-element representative is
\[
W=\{2,4^2,5^2,19,20,26,28,34\},
\qquad y=\{28,30,36,53\}.
\]
It has the additional realization
\[
\bigl\{\{28\},\ \{2,4,4,20\},\ \{5,5,26\},\ \{19,34\}\bigr\}.
\]
The class sums are \(28,30,36,53\), and the classes exhaust \(W\).

Therefore this literal pair cannot be related by (N) to its displayed 214-element partner: their intervals have different cardinalities.

### 3.2 Three further representative sides fail sum-freeness

**COMPUTER-ASSISTED.** These have the intended interval cardinalities, but violate the stated sum-free scope:

| Representative | Groups witnessing failure |
|---|---|
| 232, second side | \(8+12=20\) and \(10+10=20\), with \(20\in W\) |
| 255, first side | \(4+28=32\), with \(32\in W\) |
| 255, second side | \(13+13=26\), with \(26\in W\) |

Thus seven sides among the 36 selected representatives require repair. Among the complete supplied lists of 120 presentations, I repaired thirteen entries.

### 3.3 Repair and validation

**COMPUTER-ASSISTED.** I repaired the representatives by replacing their colour values with positive integers satisfying all equalities between sums of intended groups, while avoiding the accidental equalities.

For each repaired presentation I independently verified:

1. its complete realization set, including singleton classes;
2. the intended class patterns under colour renaming;
3. sum-freeness for every group in its actual \(M\);
4. the complete intended fibre partition on \(D\).

One explicit repair of the erroneous 214-element representative is
\[
\begin{aligned}
W={}&\{945,1857^2,2313^2,8761,9217,11986,12898,15667\},\\
y={}&\{12931,13843,16612,24428\}.
\end{aligned}
\]
It has exactly three realizations, \(218\) families and \(214\) interval elements.

All seven selected repairs, including their colour maps and realization lists, are recorded in `results18.json`. The repair procedure is in `check.py`.

**Required pipeline correction:** either enumerate singleton classes correctly, or establish sum-freeness before using the specialized enumerator. Merely checking intended realization and interval counts with that enumerator does not establish that its integer encoding is faithful.

## 4. Independent verification of the 18 connections

**COMPUTER-ASSISTED.** I used a new standard-library-only program. Realizations, families, splitting covers, packing and evaluations were implemented from the definitions. The author’s computation code was not imported.

After the repairs above, exhaustive diagram-isomorphism enumeration gives:

| Interval size | Supplied class sizes | Diagram isomorphisms | Canonically admissible |
|---:|---:|---:|---:|
| 117 | \(19,9\) | 1,440 | 144 |
| 213 | \(3,1\) | 16 | 16 |
| 214, five-type case | \(2,3\) | 96 | 96 |
| 214, two-type case | \(1,1\) | 96 | 96 |
| 219, four-type case | \(2,2\) | 4 | 4 |
| 219, six-type case | \(2,4\) | 1,152 | 1,152 |
| 219, ten-type case | \(4,6\) | 1,152 | 1,152 |
| 227 | \(7,2\) | 4 | 4 |
| 229 | \(2,2\) | 12 | 12 |
| 230, six-type case | \(5,1\) | 192 | 192 |
| 230, fourteen-type case | \(5,9\) | 192 | 192 |
| 232 | \(1,2\) | 96 | 96 |
| 236 | \(2,3\) | 16 | 16 |
| 239 | \(2,2\) | 24 | 24 |
| 250 | \(4,1\) | 192 | 192 |
| 252 | \(3,3\) | 96 | 96 |
| 255 | \(1,1\) | 96 | 96 |
| 272 | \(1,2\) | 96 | 96 |
| **Total** | **120 presentations** | **4,972** | **3,676** |

For every enumerated admissible isomorphism, I checked the expansion identity on every family and condition (b). For one certificate per row, I additionally checked condition (a) directly, and preservation of packing and fibre equivalence for every ordered pair of families.

Within the supplied class lists, I confirmed a local gluing from a representative to every other member of its class. Between the two classes of each row, exhaustive search found no isomorphism preserving simple elements in both directions. The products of the class sizes sum to **313**.

For each of the seventeen three-realization cases, a minimum certificate has
\[
|X|=|X'|=2.
\]
The two rewritten triples occur in one realization on each side. Expanding that realization gives six distinct pairs. I also checked this six-pair property for every realization containing two individually admissible T2 classes in the selected repaired presentations.

These results confirm the intended connection claim for the supplied eighteen cases. I did **not** repeat the extraction of 502 groups, the filtering to 471 groups, or the complete rank-six census. The global rank-at-most-six consequence must retain its stated census and connectivity dependencies.

### 4.1 The 117-element example

**COMPUTER-ASSISTED — CORRECT.** The selected representatives in this row are already faithful and sum-free. Both have
\[
|D|=118,\qquad |[W,y]|=117,
\]
with interval rank numbers
\[
1,10,27,37,29,12,1.
\]

The 1,440 isomorphisms split exactly as claimed:

- 144 have admissible canonical sets;
- 576 fail only (N1);
- 720 fail both (N1) and (N2).

For a successful certificate,
\[
X=\varnothing,\qquad
X'=\{16^3,\ 16^3\cdot33,\ 16\cdot37^2\}.
\]
One independently obtained \(\psi\) is:

| Source group | Target group |
|---|---|
| \(2\cdot8\) | \(16\cdot37\) |
| \(2\cdot19\) | \(33\cdot37\) |
| \(5^2\) | \(36\cdot54\) |
| \(5\cdot8\) | \(33^2\) |
| \(5\cdot8^2\) | \(16\cdot33^2\) |
| \(5\cdot17\) | \(37^2\) |
| \(8^2\) | \(16\cdot33\) |
| \(8^2\cdot14\) | \(16^2\cdot33\) |
| \(8\cdot14\) | \(16^2\) |
| \(11\cdot17\) | \(37\cdot45\) |
| \(11\cdot19\) | \(36\cdot45\) |
| \(14^2\) | \(16\cdot54\) |

This certificate passed all ordered-pair packing and fibre checks.

The explanation in line 140 is correct: (N) can rewrite the four-element class involved in the invariant of Proposition 20.4, whereas the proof for (B′) places that class in the fixed monomial part.

## 5. Attack on all-rank sufficiency

### 5.1 Rank seven: Example 18.1 is a single (N)

**COMPUTER-ASSISTED.** I reconstructed Example 18.1 independently. Both sides have
\[
|D|=284,\qquad |[W,y]|=266,
\]
and rank numbers
\[
1,11,39,72,78,49,15,1.
\]

There are exactly **144** diagram isomorphisms. Every one has admissible canonical sets and is a move (N). On the displayed orientation, a certificate has
\[
X=\varnothing,\qquad
X'=\{1\cdot9^2,\ 1\cdot13^2\}.
\]
One certificate was additionally checked on all \(284^2=80{,}656\) ordered pairs of families.

Thus Example 18.1 is not a counterexample, even to connection by a single (N).

The twenty rank-seven pairs mentioned in `moves.md` Section 19 already have (B′) connections according to that section. Consequently they cannot obstruct the enlarged move system if those certificates are correct. I did not independently replay all twenty.

### 5.2 A proved invariant for further searches

Define property \(P_5\) for a presentation as follows: there are realizations \(R,S\) and classes \(C\in R\), \(E\in S\) such that
\[
|C|,|E|\ge5,\qquad C\notin S,\qquad E\notin R,
\qquad |C\cap E|\ge2.
\]

For a list of presentations, require that at least one member have \(P_5\).

**PROVED.** Property \(P_5\) is invariant under chains of (i)–(iv), (B′) and (N), acting on lists as in Conjecture 9.22.

**Proof.**

**Local gluing.** It preserves group degrees, inclusion, overlap and occurrence as realization classes.

**Move (N).** A group of degree at least five is outside both expansion sets and maps to a group of the same degree. Its occurrence as a realization class is preserved: expansions and decodings only replace or create groups of degree at most four. A common non-unit subgroup of \(C,E\) cannot belong to \(X\), by (N2), because it is contained in a class of degree at least five. Its image therefore witnesses overlap of the two image classes. Apply the inverse move for the converse.

**Move (B′).** Neither \(C\) nor \(E\) can be contained in a unit. Indeed, if a unit contains \(C\), applying (U1) to \(R\) makes \(C\) a class of that unit. Since \(E\) overlaps \(C\), applying (U1) to \(S\) then forces \(C\in S\), a contradiction. The same applies to \(E\). Their common non-unit subgroups also lie in \(M^K\): otherwise (U1) would again put \(C\) in a unit. Thus \(\psi\) preserves the witnessing classes, their degrees, their exclusive occurrences and their overlap.

**Replacement.** A replaced class occurs in every realization, so it cannot be either witnessing class. The standard realization correspondence leaves both witnesses unchanged. On the expanded side, all newly introduced classes have degree at most four, so an inverse replacement cannot absorb either witness.

**Splitting.** Under (P2), the two factors cannot share a feasible non-unit group: merging that group in either factor would give two decompositions of the same interval element. Hence overlapping classes \(C,E\) must belong to the same factor. Their witnessing realization occurrences project to that factor. Conversely, witnesses in a factor extend to witnesses in the product.

**Value-injective exchange.** A value-injective presentation has only one realization, so it cannot have \(P_5\). Such an exchange cannot remove witnesses in another list member.

All arguments are reversible. ∎

This gives a concrete counterexample target: find isomorphic diagrams for which \(P_5\) holds on exactly one side.

### 5.3 A rejected construction: isomorphic \(D\) is insufficient

**COMPUTER-ASSISTED.** I tested
\[
\begin{aligned}
A:\quad&W=\{7,9,10^4,14,1000\},&
y&=\{30,1040\},\\
B:\quad&W'=\{3,6,10^5,11,1000\},&
y'&=\{20,20,1030\}.
\end{aligned}
\]

Their realizations are
\[
\begin{aligned}
A:\quad&
\{\{7,9,14\},\{10^4,1000\}\},\\
&
\{\{10^3\},\{7,9,10,14,1000\}\};
\\[2mm]
B:\quad&
\{\{3,6,11\},\{10^2\},\{10^3,1000\}\},\\
&
\{\{10^2\},\{10^2\},\{3,6,10,11,1000\}\}.
\end{aligned}
\]

The first presentation has \(P_5\); the second does not. The branchwise \(k=4\) R2 maps glue to an order isomorphism between their underlying family posets, each having **186** elements.

However, the fibres are incompatible:
\[
|[A]|=183,\qquad |[B]|=180.
\]
Their interval rank numbers are respectively
\[
(1,11,38,59,53,20,1),\qquad
(1,11,38,59,51,19,1).
\]

For an explicit failure, consider
\[
f=\{\{7,9,10,14\},\{10,10\}\},\qquad
g=\{\{7,9,14\},\{10,10\},\{10,10\}\}.
\]
They are inequivalent in \(A\). The glued R2 map sends them to
\[
\alpha f=\{\{3,6,10,11\},\{10,10\}\},\qquad
\alpha g=\{\{3,6,11\},\{10,10,10\}\},
\]
which are equivalent in \(B\): they have the same content and group sums \(30,20\).

Therefore this is **not** a counterexample to sufficiency. It shows why compatible branch normalizations must also control fibres.

### 5.4 A precise sufficient proof strategy

**CONJECTURAL.** Fix a diagram isomorphism and identify both diagrams with one finite abstract diagram \(D\). Let \(S_P,S_Q\subset D\) be the subsets represented by simple families in the two presentations. Define
\[
\delta(P,Q)=|S_P\triangle S_Q|.
\]

The following localization statement would prove all-rank sufficiency:

> Whenever \(\delta(P,Q)>0\), an allowed move, or a finite allowed sequence, changes one presentation so that, under the induced identification of diagrams, \(\delta\) strictly decreases.

Termination would follow because \(\delta\) is a nonnegative integer. At \(\delta=0\), the remaining isomorphism preserves simple elements in both directions and is a local gluing by Corollary 4.3.

[P5] suggests how to attack this statement:

1. Localize a simple-to-non-simple change to one of the exceptional single-block shapes or small components.
2. Handle isolated compatible pieces by (B′), common separated pieces by replacement, and factors by splitting and value-injective exchange.
3. Handle overlapping degree-three and degree-four rewritings by (N), possibly after local gluings.
4. Prove that the selected correction decreases \(\delta\) while preserving all cross-branch fibres.

The unproved part is the existence of such a correction. Branch classification alone does not establish it. In particular, excessive global apex multiplicity, containment in larger classes, and the non-additive \(k=4\) switch must be addressed together with fibre compatibility. The rejected construction above demonstrates that the fibre requirement is substantive.

## 6. Reproducibility and remaining limits

The working folder contains:

| File | Purpose |
|---|---|
| `check.py` | Independent definitions, complete diagram-isomorphism search, move checks and integer repairs |
| `results18.json`, `check18.log` | Eighteen representative comparisons and explicit certificates |
| `classes.py` | Verification of the supplied 120 presentations and their class memberships |
| `classes_results.json`, `classes.log` | Class sizes, repair counts and 313 cross pairs |
| `attack.py` | Rank-seven Example 18.1 and the rejected \(P_5\) construction |
| `attack_results.json`, `attack.log` | Detailed attack results |

Replay from the working folder:

```sh
python3 check.py > check18.log
python3 classes.py > classes.log
python3 attack.py > attack.log
```

The final independent consistency check confirmed all eighteen repaired representative comparisons, sum-freeness of all selected repaired representatives, the 4,972/3,676 isomorphism totals, the 120 supplied presentations, and the 313 cross pairs.

I did not rerun Lean, the complete census, the random-test totals of Sections 5.3–5.4, or the twenty rank-seven (B′) certificates. No network was used; no external novelty claim is made.

An optional byte-compilation check was blocked because the system Python attempted to create a cache outside the permitted working folder. I did not retry or bypass that restriction. Direct execution and the mathematical consistency checks completed successfully.