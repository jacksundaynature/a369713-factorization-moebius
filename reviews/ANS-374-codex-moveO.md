# Referee report for REQ-374: `moveO.md`

**Verdict: accept Theorem O.4.** Its three conclusions are **CORRECT**, including the assertion that the **given map itself** is a single move (B′). No assumption that unit maps act member by member is needed.

Two revisions are required elsewhere:

1. The question at line 99(vi) can be settled: **condition (ii) cannot simply be deleted**. A 16-family counterexample satisfying (i) is given below.
2. Some computational exclusions need recognition-based wording and more precise coverage statements.

All manuscript line references refer to the version of the working note `moveO.md` that was submitted for this review (not included; its results are now in Section 35 of [`moves.md`](../papers/general-intervals/moves.md): O.4 is Theorem 35.11; O.1 is Observation 34.21 and O.3 is the example in Open, item 1, of Section 34). **PROVED** identifies mathematical arguments; **NUMERICAL** identifies finite checks or log audits with their scope stated. Observation O.1 was skipped as requested.

## 1. Verdicts

| Item | Lines | Verdict |
|---|---:|---|
| Three corrections to `moveM.md` | 7–11 | **CORRECT** |
| Correction of the novelty claim | 15 | **CORRECT**, relative to the cited local texts |
| Further computations and exceptional-component discussion | 20–24, 42–47 | Counts agree with logs; recognition qualifications remain necessary |
| Definition and symmetry of (Q_U) | 51–56 | **CORRECT** |
| Theorem O.4(1), unique sources | 66–68 | **CORRECT — PROVED** |
| Theorem O.4(2), condition (*) | 70–86 | **CORRECT — PROVED**, including the one-sided-unit cases |
| Component construction and unit conditions | 88–95 | **CORRECT — PROVED**, with details supplied below |
| Reconstruction of the specified map as (B′) | 97 | **CORRECT — PROVED** |
| Necessity discussion | 99(vi) | Replace the open-status statement: dropping (ii) makes the implication **WRONG** |
| Test 3 | 101 | Counts agree; coverage wording needs correction |
| Test 1 | 105 | **CORRECT** as a limited test |
| Test 2 | 107–116 | **GAP** in interpreting failed recognition as mathematical exclusion |
| Example O.3 | 118 | **CORRECT**, using the independent verification already recorded in ANS-373 |

## 2. Theorem O.4

### Step 1: unique sources

**CORRECT — PROVED, lines 66–68.**

Suppose a common rewritten member \(m\) has different sources in \(R\) and \(S\). At least one source is expanded, so \(m\) belongs to an expansion for \(X\).

If \(m\) is a kernel group, Proposition 34.3 transfers the source discrepancy to \(\psi(m)\). Consequently \(\psi(m)\) belongs to an expansion for \(X'\), contradicting (Q_U i).

Otherwise Lemma 33.2(1) puts \(m\) in a unit \(U_j\). Condition (U1) puts the whole unit in both rewritten realizations. The **contrapositive** of Proposition 34.5 gives some member of \(U'_j\) with different target sources. That member belongs to an expansion for \(X'\). Hence \(U_j\) meets \(X\) and \(U'_j\) meets \(X'\), contradicting (ii).

This uses only the existence of a target witness within \(U'_j\), not a memberwise correspondence.

The inverse move satisfies the same hypotheses, proving the target statement. Distinct groups of \(X\) cannot overlap: every common pair would occur in both expansions with different sources. The same holds for \(X'\).

### Step 2: condition (*)

**CORRECT — PROVED, lines 70–86.**

The initial reductions are valid. Here \(g\in X\) should be made explicit at line 70.

Source uniqueness gives
\[
\varepsilon(g)\cap e_X(R_0)=\varnothing
\]
as a statement about member types. The overlapping class \(C\) is unexpanded, and contains a pair \(h\in\varepsilon(g)\) properly.

The arguments making \(C\) and \(h\) kernel groups are sound:

- If \(C\) belonged to a unit, the occurrence of \(h\) in \(e_X(R_2)\) would force that unit, hence \(C\), into \(e_X(R_2)\). Since \(C\) has at least three elements, it would be an ordinary class overlapping \(g\), contrary to (A).
- If \(h\) lay in a unit member, (U1), applied to \(C\in e_X(R_0)\), would put \(C\) in that unit, contradicting its kernel status.

Thus \(H=\psi(h)\) is a pair, \(H\subsetneq T=\psi(C)\), and \(T\) is an ordinary target class. By (i), \(H\) is also an ordinary target class wherever it occurs. The exchange lemma therefore applies.

#### The cancelled exchange

The formulas at lines 79–80 correctly retain multiplicities:
\[
e_{X'}(R'_0)=Z'+\{T\}+\widehat D_0,\qquad
e_{X'}(S')=Z'+\{H\}+\widehat E_0.
\]

If \(E\in X'\), then
\[
|E|=|D|+|T|-2=3,
\]
so \(D\) is a pair, \(T\) is a triple, and
\[
\varepsilon(E)=\{D,e\}.
\]
After cancellation,
\[
\widehat D_0=\varnothing,\qquad \widehat E_0=\{e\}.
\]
This includes T3a, where \(D=e\): cancellation removes one occurrence and leaves one.

#### Units present on only one side

The case analysis at line 82 is valid.

- A unit present only in \(e_{X'}(R'_0)\) cannot use \(T\), which is kernel. Every remaining candidate member lies in \(\widehat D_0\). If \(E\notin X'\), it overlaps the member \(E\) of the other rewritten realization, contradicting (U1). If \(E\in X'\), there is no residual member on this side.
- A unit present only in \(e_{X'}(S')\) cannot use \(H\). If \(E\notin X'\), its remaining candidate member \(E\) overlaps \(D\), or an expansion member of \(D\), on the other side. Thus the only remaining possibility is the singleton unit \(\{e\}\) when \(E\in X'\).
- A common unit contains all occurrences of each of its member types. It cannot contain a residual type whose multiplicity changes. Its contribution under the inverse local map consequently cancels unchanged.

In particular, when \(E\in X'\) and a common unit contains \(D\), that contribution belongs to \(Z'\). The cancelled formulation handles exactly this situation.

The inverse image of the exceptional singleton unit is a singleton pair by Lemma 33.2(2). No memberwise hypothesis on larger units enters.

#### Final contradiction

The source of \(h\) in \(S\) is \(g\), so \(e_X(S)\) contains all of \(\varepsilon(g)=\{h,\bar h\}\). Since \(Z\subseteq e_X(R_0)\), it contains neither expansion member.

If \(E\notin X'\), the remaining contribution is one kernel group \(\psi^{-1}(E)\), which is not a pair. It cannot supply \(\bar h\).

If \(E\in X'\), the remaining contribution supplies the pair \(\bar h\). Either:

- it is transported by the kernel bijection to \(e\), contradicting (i); or
- it is the singleton unit paired with \(\{e\}\), contradicting (ii).

The multiplicity argument also works when \(h=\bar h\). Applying the same proof to the inverse establishes (*) on both sides.

### Step 3: components and units

**CORRECT — PROVED, lines 88–95.**

Use **tagged copies** of \(X\) and \(X'\) as graph vertices, even if the same numerical group occurs in both sets.

Every edge joins an expansion vertex to a unit index. Condition (ii) forbids an index from adjoining both sides. A path therefore cannot pass from \(X\) to \(X'\), proving the asserted one-sidedness of every relevant component.

For a component rooted in \(X\), occurrence propagates along every edge: \(g\) occurs precisely when the adjoining unit occurs, by (U1) and Step 1. This proves simultaneous occurrence and makes \(\widetilde U_\kappa\) a subfamily of an ordinary realization.

The source-side (U1) argument from Theorem 33.20 transfers directly using the newly proved (*). The target-side modification at line 93 is also valid. In its kernel-pair case, containment gives \(C\supseteq p\); the source class of \(C\) overlaps \(g\), hence equals \(g\) by (*). Since the rewritten members supplied by \(g\) are pairs, \(C=p\).

Two details deserve explicit inclusion.

#### Old target units are ordinary units here

The blocks \(U'_j\) are initially units of the rewritten system. To invoke Lemma 33.17 in the ordinary target diagram, justify the transition as follows.

Let \(V\) be such a unit, containing no expansion member for \(X'\). Its members are ordinary realization classes. By (*) for \(X'\), none overlaps any expanded class. Hence, for every \(f'\in D'\),
\[
e_{X'}(f')|_V=f'|_V.
\]

Condition (U1) consequently transfers to ordinary realizations. Condition (U2) transfers because expansion preserves the distinction between realizations and non-realizations and carries the equivalence by definition.

Thus these \(U'_j\) really are ordinary unit blocks. Together with the kernel pair blocks, they satisfy all hypotheses of Lemma 33.17. Repeated T3a pairs remain one pair block with the correct multiplicity.

The same observation proves the assertion about remaining units at line 95.

#### Decoding cannot remove or introduce a contribution inside the new unit

The decoding argument at line 93 is correct, and resolves the difficulty identified in ANS-371.

Let \(P\) be a class of \(\widetilde V_\kappa\). It is an ordinary realization class outside \(X'\).

If a member \(m\subseteq P\) participates in a decoded expansion \(\varepsilon(g')\), then \(m\subseteq g'\). Since \(m\) is a pair, \(P\) overlaps \(g'\). But \(P\ne g'\), contradicting (*).

Conversely, decoding cannot create a group \(g'\) contained in \(P\): that too would make the distinct realization classes \(g'\) and \(P\) overlap.

Thus decoding neither removes members from this restriction nor introduces new ones into it. Combining this with the kernel and unit decomposition gives the required identity
\[
\alpha(f)|_{\widetilde V_\kappa}
=
\alpha(f|_{\widetilde U_\kappa}).
\]

The global order isomorphism restricts to
\[
a_\kappa:
{\downarrow}\widetilde U_\kappa
\longrightarrow
{\downarrow}\widetilde V_\kappa.
\]
Ordinary (U2) for \(\widetilde V_\kappa\), equivalence preservation, and this restriction identity yield (U2) for \(\widetilde U_\kappa\).

Components rooted in \(X'\) are handled by the inverse move. Their forward restriction identities follow from the inverse identities. Arbitrary local unit maps are allowed throughout.

### Step 4: the specified map is (B′)

**CORRECT — PROVED, line 97.**

The listed non-overlap arguments cover the different new units:

- expanded classes are separated by (*);
- old unit members are separated by the original unit system;
- a kernel pair cannot overlap an old unit member, because such overlap would put the pair inside that member;
- different kernel pair types cannot overlap;
- source uniqueness controls pairs arising from different expansions on the opposite side.

Every group outside the new units is an old kernel group. It is neither an expansion member for \(X\) nor the inverse image of an expansion member for \(X'\). The argument in line 97 therefore proves that \(\psi\) restricts to a bijection of the new kernels. Its packing condition is inherited.

The component restriction identities, together with the unchanged kernel contributions, give exactly the formula of Definition 19.2 for **this \(\alpha\)**. The realization correspondence supplies (b), and diagram equivalence supplies (c).

Thus all three conclusions of O.4 hold.

## 3. Condition (ii) cannot be deleted

**PROVED; independently verified on all 256 ordered family pairs.**

Take
\[
A=B=(\{1^3,3^2,5\},\{7,7\}).
\]
Its unique realization is
\[
R=\{g,h\},\qquad g=115,\quad h=133.
\]
Write
\[
p=11,\quad q=13,\quad r=15,\quad s=33.
\]

The six groups are \(p,q,r,s,g,h\). Their sums are \(2,4,6,6,7,7\), so the presentation is reduced and sum-free.

Set
\[
X=X'=\{g,h\}.
\]
These sets are admissible*: the classes share only one element, neither expansion packs into \(R\), and (N2) holds. Expansion gives
\[
e_X(R)=\{p,q,r,s\}.
\]

Use four singleton unit pairs:
\[
\{p\}\leftrightarrow\{q\},\qquad
\{q\}\leftrightarrow\{p\},\qquad
\{r\}\leftrightarrow\{r\},\qquad
\{s\}\leftrightarrow\{s\}.
\]
Each satisfies (U1), since the unique rewritten realization has four distinct pairs. Its (U2) is automatic: a singleton pair has only the empty and full restrictions.

There are no kernel groups. Thus **(i) holds vacuously**, while **(ii) fails**.

Let \(\Phi\) exchange \(p,q\) and fix \(r,s\), and put
\[
\alpha=c_X\Phi e_X.
\]

### This is a move (R)

The ordinary branch is the product
\[
\{\varnothing,\{p\},\{r\},\{g\}\}
\times
\{\varnothing,\{q\},\{s\},\{h\}\},
\]
so it has 16 families. Expansion identifies it with the Boolean lattice on \(p,q,r,s\). Hence \(\alpha\) is an order automorphism fixing \(R\).

There is exactly one nontrivial equivalence class:
\[
f=\{r,h\}\approx k=\{g,s\}.
\]
Both have content \(\{1^2,3^2,5\}\) and sums \(\{6,7\}\).

For completeness, equality of contents between distinct families in the displayed product forces the second coordinates to be \(\{s\}\) and \(\{h\}\): these are the only distinct second coordinates having the same number of \(3\)'s. Their contents differ by one \(1\), forcing the first coordinates to be \(\{g\}\) and \(\{r\}\). Thus \(f,k\) are the only distinct families with equal content.

The map exchanges them:
\[
\alpha(f)=k,\qquad \alpha(k)=f.
\]
It therefore preserves and reflects equivalence, proving the full condition \(\mathrm c_{\mathrm{full}}\).

### It is not a single move (B′)

The only possible ordinary units are
\[
\{g\},\qquad \{h\},\qquad \{g,h\}.
\]
The same equivalent non-realizations \(f,k\) violate (U2) for all three:

| Candidate | \(f\)-restriction | \(k\)-restriction |
|---|---|---|
| \(\{g\}\) | \(\{r\}\) | \(\{g\}\) |
| \(\{h\}\) | \(\{h\}\) | \(\{s\}\) |
| \(\{g,h\}\) | \(f\) | \(k\) |

Thus there are **no ordinary units**. Nevertheless,
\[
\alpha(\{g\})=\{q,r\}
\]
is non-simple. A (B′) without units maps every group to one group, so it cannot realize \(\alpha\).

This example retains unique sources and (*) on both sides; the third conclusion fails.

It is the same Boolean configuration as Example M.3/34.10, with the rewritten pairs reassigned to singleton units. No external novelty claim is intended.

**Required replacement for line 99(vi):**

> Condition (ii) cannot be omitted while retaining only (i): the 16-family example above satisfies (i) and is a move (R), but its map is not a single (B′).

This means that (ii) is indispensable to the stated sufficient criterion. It does not mean that every individual (B′) map must satisfy (ii) in every redundant (R) presentation.

## 4. Opening corrections and novelty

**CORRECT, lines 7–15.**

The three corrections faithfully reflect ANS-371:

- 468 processed comparison instances replace the unsupported claim of complete coverage of 482 comparisons.
- “Contained in a member” replaces the invalid inference of literal unit membership. The five-family counterexample is correctly reported. The restricted realization-class inference is valid by (U1).
- Passing maximal-common cancellation is distinguished from full cancellativity.

The novelty correction agrees with Section 30, item 3, and the cited P5 discussion. The exceptional local automorphisms were already available there. The global compatibility conditions and their consequences must be distinguished from discovery of those local symmetries.

The stated local automorphism orders
\[
2,\quad2,\quad4
\]
for \(V_{(3,1)},V_{(4)},V_{(5)}\) agree with P5 and were independently recomputed.

The further-computation totals agree with the saved logs:

- \(34{,}080\) tested \(u^4\)-exchange cases;
- \(33{,}901\) equivalence-preserving cases;
- \(20{,}239\) sampled automorphism instances, partitioned as
  \[
  15{,}427+1{,}072+3{,}468+272;
  \]
- the later run: \(10{,}572\) sampled presentation instances and \(292=280+12\) unrecognized automorphisms.

The original four automorphism runs processed **10,097 presentation instances**. These need not be distinct presentations.

“Not explained” at line 24 and the qualification at line 47 are appropriate. Positive recognitions are certificates; the remaining categories are not automatically mathematical exclusions. The specific 204-family exception and Example O.3 retain the independent verification recorded in ANS-373; those earlier checks were not rerun here.

No external priority search was performed, as required by the no-network instruction.

## 5. Computational scope corrections

### Test 3

**Counts CORRECT; coverage wording needs repair, line 101.**

The logs give:

| Log | Directed pair instances | Maps | Both sides nonempty, units, (Q_U) | Of these, a unit meets an expansion |
|---|---:|---:|---:|---:|
| `testW_C2b.log` | 78 | 196 | 36 | 16 |
| `testW_C3.log` | 80 | 208 | 0 | 0 |
| `testW_C4.log` | 88 | 226 | 0 | 0 |
| **Total** | **246** | **630** | **36** | **16** |

`testW.py:14` increments the pair counter inside `run`, and lines 37 call `run` separately in both directions. Therefore 246 means **246 directed instances**, corresponding to 123 processed comparison instances, each tried in both directions. Distinct coverage across runs is not established.

Replace “all in run 2” by the unambiguous **“all in `testW_C2b.log`.”**

Both Test 3 and Test 2 skip presentations having more than 12 admissible* sets **before** filtering to T2/T3a. This limit should be stated.

The 3,187 random presentation instances agree with the log. The absence of qualifying two-sided presentations is recorded; the explanation involving identity-like kernel maps is an interpretation, not an independently established cause.

The limitation that only selected unit presentations are recognized is correctly acknowledged.

### Test 1

**CORRECT as a limited computational report, line 105.**

The final recorded run has 110 qualifying starting moves and 117 constructed maps. Its log records all 117 as (N*) and as single (B′).

The three logs repeat these totals; they should not be added as 351 distinct constructions. The manuscript correctly concludes that this test does not establish a need for units.

### Test 2

**GAP in exclusion scope, lines 107–116.**

The table’s numbers agree with the four logs, including
\[
4931+4919+4810+4847=19{,}507.
\]

The problematic wording is:

> “(R) only means … neither (N*) nor a single (B′).”

Here `testV.py:22` uses failure of `bprime` as a negative (B′) classification. But `combo.py:40–57` makes unit choices and has negative exits without a supplied general completeness proof. Failure of this procedure alone is not a certificate of nonexistence.

Likewise, the sentence

> “none of these 14 moves satisfies (Q) for any \((X,X')\) that makes it (R)”

quantifies beyond the recorded recognitions.

**Repair:**

> “(R) after failed earlier recognition” means that the program rejected the canonical (N*) test, did not recognize a single (B′), and recognized an (R) presentation. In runs 3 and 4, none of the 14 such instances had a recognized (R) presentation passing the program’s Q predicate.

That predicate should be stated explicitly. At `testV.py:25–27` it means that no expansion pair \(p\) has an original singleton image
\[
\alpha(\{p\})=\{q\}
\]
with \(q\) an expansion member for \(X'\). This is not a test of the full condition (Q_U) for arbitrary unit maps.

The last column should read **“unrecognized by these tests.”** State also the eight-automorphism cap and the admissible-set skip.

Finally, “Target O.2” at line 116 is undefined in this frozen document. Replace it with the explicit intended statement. The “Section 5 above” references likewise need their intended destinations identified.

## 6. Independent positive test with a non-memberwise unit map

**NUMERICAL — all 80 families and all 6,400 ordered family pairs checked.**

This test exercises two nonempty expansion sets, a unit meeting one expansion, and a genuinely non-memberwise unit map.

Define groups
\[
\begin{aligned}
g&=(1,1,3),& L&=(100,100,100,100),\\
S&=(10000,30000),&T&=(1000000,3000000),\\
P&=(7,11),&V&=(1000000,1000001),\\
h&=(10^8,10^8,3\cdot10^8).
\end{aligned}
\]

Take \(A\) and \(B\) from the contents and sums of
\[
R_A=\{g,L,S,T\},\qquad R_B=\{P,L,V,h\}.
\]
Direct enumeration gives one realization and 80 families on each side.

Set \(X=\{g\}\), \(X'=\{h\}\), with the old unit pair
\[
U=\{11,L\}\longleftrightarrow U'=\{P,L\}.
\]
Its local map sends \(11\) to \(P\) and exchanges
\[
\{100,100,100\}
\longleftrightarrow
\{100^2,100^2\}
\]
inside \(L\). Thus it does not act member by member.

The kernel map is
\[
13\mapsto V,\qquad
S\mapsto(10^8,10^8),\qquad
T\mapsto(10^8,3\cdot10^8).
\]

Both parts of (Q_U) hold. The component construction produces
\[
\{g,L\}\longleftrightarrow\{P,L,V\},
\qquad
\{S,T\}\longleftrightarrow\{h\}.
\]

The checker verified admissibility, the old unit conditions, local order isomorphism, kernel packing, the complete (R) formula, order and equivalence preservation and reflection, the new ordinary units, their restriction identities, and the reconstructed (B′) formula.

This particular map is not (N*): the non-simple image of \(100^3\subsetneq L\) would force an inadmissible canonical expansion.

## 7. Verification record

The independent checker imports only prior referee multiset and packing primitives, and imports no author modules. This was not a blind manuscript review.

Files written solely in the assigned working folder (now [`v30/referee/ans374/`](../scripts/general-intervals/v30/referee/ans374/)):

- `check.py`, `check_results.json`;
- `audit.py`, `audit_results.json`.

Both programs exited successfully. Fresh checks covered the 16-family counterexample, the 80-family positive example, and the local automorphism groups of orders \(2,2,4\). The two main examples involved **6,656 ordered family-pair comparisons**.

Aggregate author searches were audited from saved logs, not rerun. Published Sections 18–33 were confirmed identical to the corresponding background prefix used in this review. No network access, Lean process, parallel worker, outward write, or answer-file write was used.