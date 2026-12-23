# ANS-381 — Referee report on `moveU.md`

**Main verdict: PROVED, within the stated category of reduced sum-free presentations, after completing Step 1 as below.** The proof is computer-assisted through the finite data and the cited structural results.

Example U.2 survives independent recomputation. Its presentations are joined by the specified one-sided move (R), and no finite chain of (i)–(iv), (B′), and (N*) joins them. Adding the defined moves (R+) does not change this conclusion.

The frozen proof has a **repairable GAP at line 53**: gluing permits an additional placement of the pair in the normalized first branch. The compatibility of the two branches excludes that placement. A complete argument is supplied below.

Two surrounding statements also need correction: the description of U.5 as merely Q.3 with changed values, and the claim that U.2 refutes the literal conditional formulation of the former Open (3).

All line references below concern the version of the working note `moveU.md` that was submitted for this review (not included; its results are now in Section 37 of [`moves.md`](../papers/general-intervals/moves.md): U.1 is Example 37.2, U.2 is Example 37.3, U.3 is Theorem 37.4; U.4 and U.5 are the examples of 36.14), unless another file is named.

## 1. Findings by location

| Location | Finding |
|---|---|
| U.1, lines 13–23 | **CORRECT** |
| U.2, lines 29–43 | **CORRECT**, independently recomputed |
| U.3, Step 0, line 49 | **CORRECT**; product argument expanded below |
| U.3, Step 1, lines 51–58 | **GAP, repaired below** |
| U.3, Step 2, line 60 | **CORRECT** |
| U.3, Step 3, line 62 | **CORRECT**, with the common-atom location justified below |
| U.3, Step 4, line 64 | **CORRECT** |
| Exclusion of defined moves (R+) | **CORRECT**, in either direction |
| U.4, lines 85–87 | **CORRECT**, recomputed |
| U.5, lines 89–95 | Mathematical construction **CORRECT**; descriptive identification at line 89 **WRONG** |
| Interpretation of former Open (3), line 8 | Needs a scope correction |
| Search claim, line 105 | Documentation **GAP**, already identified in ANS-380 |

## 2. Independent finite computation

I wrote `independent.py`, `check_maps.py`, and `structure.py` in the assigned working folder (now [`v31/referee/ans381/`](../scripts/general-intervals/v31/referee/ans381/)). No author module was imported or executed. The realization and family enumerators were written, and the U.2 presentations computed, before reading `exBL.py`–`exBN.py`. I subsequently read those programs to identify the intended local renamings.

The enumeration proceeds directly from the definitions:

1. Enumerate every submultiset with a prescribed target sum.
2. Enumerate all choices of these classes that partition \(W\).
3. Partition each realization class in every possible way, discard singleton blocks, and unite the resulting family sets.
4. Check sum-freeness on every group contained in a realization class.
5. Compute equivalence by the actual multiset
   \[
   [f]=(W-C(f))\uplus\{\!\{\sigma(g):g\in f\}\!\}.
   \]
6. Compute lower covers by splitting one group into two nonempty parts.

These are **numerical results from exhaustive enumeration of the four specified finite presentations**:

| Example | Side | \(|W|\) | Rank | Realizations | Groups | Families | Interval elements |
|---|---|---:|---:|---:|---:|---:|---:|
| U.1 | \(A\) | 16 | 11 | 2 | 46 | 11,873 | 11,872 |
| U.1 | \(B\) | 17 | 11 | 2 | 43 | 11,873 | 11,872 |
| U.2 | \(A\) | 23 | 16 | 2 | 66 | 515,623 | 515,622 |
| U.2 | \(B\) | 24 | 16 | 2 | 62 | 515,623 | 515,622 |

All four pairs are reduced and sum-free. In each diagram, the only nonsingleton equivalence class consists of the two realizations.

The U.2 map was checked on all **515,623 families** and all **4,809,374 lower-cover incidences**. It is bijective and preserves and reflects lower covers. The U.1 map passed the corresponding checks on all **11,873 families** and **77,249 lower-cover incidences**.

### The realizations of U.2

The independently obtained realizations are exactly the following. Here the labels agree with the frozen text.

```text
A, R1:
{19,161,254}, {25,90,167,181}, {50,159,159,159},
{56,161,174}, {71,161,222}, {101,161,270}, {139,286,309}

A, R0:
{19,222,286}, {25,159,270}, {50,159,254},
{56,167,309}, {71,139,181}, {90,161,161,161,161},
{101,159,174}

B, R1:
{20,100,147,305}, {55,196,286}, {141,150,286},
{168,179,286}, {214,253,286}, {242,249,286},
{269,269}, {269,269,340}

B, R0:
{20,286,286,286}, {55,253,269}, {100,196,242},
{141,147,249}, {150,214,269}, {168,269,340},
{179,269,305}, {286,286}
```

On \(A\),
\[
\downarrow R_1\cap\downarrow R_0
=\{\varnothing,\langle50,159\rangle\}.
\]
On \(B\), the corresponding intersection is
\[
\{\varnothing,\langle269,340\rangle\}.
\]

The two branch sizes are, on either side,
\[
328,125,\qquad187,500.
\]

These counts also have the following **structural derivation**, once the realization lists and absence of other overlaps are established:
\[
|\downarrow R_1|=7\cdot15\cdot5^5=328,125,
\]
\[
|\downarrow R_0|=12\cdot5^6=187,500.
\]
Thus
\[
|D|=328,125+187,500-2=515,623.
\]

## 3. U.2 is the stated one-sided move (R)

**CORRECT — lines 41–43.**

For
\[
X=\{uuu,uuuv\},\qquad X'=\varnothing,
\]
all admissible* conditions were checked independently:

- (A): the required bounds on other occurrences of the apex;
- (B): neither expansion is already a family;
- (N2): every realization class containing an expanded group has the prescribed form;
- (N3): \(uuu\) accompanies \(uuuv\).

After rewriting, the kernel map is a bijection on **57 core groups**. For every core group, I checked that the map carries exactly the families whose total content fits into that group onto the corresponding target families. This verifies the packing condition (a).

The units are
\[
U=\{x^4y\},\qquad U'=\{XX,XXXY\}.
\]
Condition (U1) holds in both rewritten systems. Condition (U2) and \((c_{\mathrm{full}})\) follow here because all proper equivalence classes are singletons.

The unit map is the twelve-state isomorphism of P5, Theorem 5.2. For clarity, its full local action is:

| Source family | Target family |
|---|---|
| \(\varnothing\) | \(\varnothing\) |
| \(\{xx\}\) | \(\{XX\}\) |
| \(\{xy\}\) | \(\{XY\}\) |
| \(\{xxx\}\) | \(\{XX,XX\}\) |
| \(\{xxy\}\) | \(\{XXY\}\) |
| \(\{xx,xx\}\) | \(\{XXX\}\) |
| \(\{xx,xy\}\) | \(\{XX,XY\}\) |
| \(\{xxx,xy\}\) | \(\{XX,XX,XY\}\) |
| \(\{xx,xxy\}\) | \(\{XXXY\}\) |
| \(\{xxxy\}\) | \(\{XX,XXY\}\) |
| \(\{xxxx\}\) | \(\{XX,XXX\}\) |
| \(\{xxxxy\}\) | \(\{XX,XXXY\}\) |

The independent program checks this local map and the full diagram map. Consequently the specified map is indeed a one-sided move (R).

“Rename the rest” should be understood as the compatible local group maps specified in `exBN.py`, rather than as one global bijection of numerical values.

## 4. U.3, Step 0: all intermediate diagrams and lists

**CORRECT — line 49.**

Every permitted move preserves the interval. For a reduced sum-free intermediate pair, Theorem 9.84 therefore supplies an isomorphism of its diagram with \(\mathcal Q\).

Only existence of such a diagram isomorphism is needed here. Theorem 9.84 does **not** assert that every chosen interval isomorphism lifts. Alternatively, for (i)–(iv), one can use the diagram invariant already stated in Theorem 9.25.

Here is a complete product argument.

Let \(b\) be the common atom. Let \(A_1\) and \(A_0\) be the sets of atoms exclusive to the two branches. Both sets are nonempty. For every
\[
a\in A_1,\qquad c\in A_0,
\]
their only common upper bound in the interval is the top: any proper common upper bound would have a unique family representative belonging to a branch containing both atoms, which is impossible.

Suppose
\[
I=P\times Q
\]
with both factors nontrivial. Every atom belongs to one coordinate factor. If \(a\) and \(c\) belonged to different factors, their coordinatewise combination would be a common upper bound of rank two. The top has rank sixteen, a contradiction.

Thus every atom in \(A_1\cup A_0\) belongs to the same factor. That factor top contains an atom from each set, so it must be the top of \(I\). The other factor is trivial.

Hence \(I\) is directly indecomposable. Every intermediate list has only one nontrivial interval factor; trivial factors cannot supply additional routes. Move (iii) cannot separate two nontrivial parts.

Move (iv), including its inverse, is unavailable on the nontrivial factor because its diagram has a nonsingleton equivalence class.

## 5. U.3, Step 1: the two cardinality types

### The missing justification

**GAP — line 53, repairable.**

The passage to

> “with \(N(S_1)=\{ww,wwt\}+\dots\)”

needs justification beyond preservation of block multiplicities.

P5 permits the gluing
\[
\{aa,aab\}\longleftrightarrow\{ab,aab\},
\]
obtained by exchanging the two pair groups \(aa\) and \(ab\) and fixing \(aab\). Thus the normalized first branch, considered alone, could initially have either
\[
\{ww,wwt\}
\quad\text{or}\quad
\{wt,wwt\}.
\]

The second possibility is a real gluing exception, not merely a change of notation. I independently verified its seven-state map.

### Completion of the argument

Write \(F_j\) for a squarefree class of size \(j\), with each occurrence representing its own component. The normalized original branches have component descriptions
\[
N(R_1)=\{uu,uuv\}+F_4+5F_3,
\]
\[
N(R_0)=\{xx,xxxy\}+6F_3.
\]

By the P5 classification and Proposition 3.7, the normalized branches of any presentation \(C\) with diagram \(\mathcal Q\) have the same block sizes and multiplicities. The possible ambiguity in the first special component is precisely the pair placement above.

Let \(b_C\) be the common atom of the two branches.

In the second original branch, \(b\) lies in the squarefree triple \(\{254,u,v\}\). None of the components of \(N(R_0)\) is among the nine exceptional components in P5, Theorem 1.2. Therefore the normalized branch isomorphism is induced by a gluing. Its image of that squarefree triple is again squarefree, and consequently **\(b_C\) is a pair of distinct values**.

Now consider the first branch. In
\[
K=\{uu,uuv\},
\]
every automorphism fixes both atoms: \(uu\) lies below three rank-two elements, whereas \(uv\) lies below two. Hence the exceptional automorphism allowed by P5, Theorem 1.2 does not change the location of the common atom.

If the target component were
\[
\{wt,wwt\},
\]
the gluing would send the class pair \(uu\) to \(wt\), and the other atom \(uv\) to \(ww\). It would make \(b_C\) a repeated pair, contradicting the conclusion from the second branch.

Thus the normalized forms really are
\[
N(S_1)=\{ww,wwt\}+F_4+5F_3,
\]
\[
N(S_0)=\{rr,rrrs\}+6F_3.
\]

The normalization maps used here fix atoms, so the common atom is the same underlying pair when viewed in either normalized branch.

### Counting possible normalization steps

Each normalization step adds one element to the content and creates at least one pair class. Pair classes are never subsequently removed. Each final normal form above has exactly one pair class. Therefore at most one normalization step occurred.

The possible inverse steps are now exhaustive:

- \(w^2t\mapsto\{ww,wt\}\) would require two pair classes.
- \(w^3\mapsto\{ww,ww\}\) would also require two pair classes.
- \(w^4\mapsto\{ww,www\}\) would require a pure cubic class.
- The first branch can therefore only be unchanged or have come from \(w^3t\).
- The second branch can only be unchanged or have come from \(r^4s\).

Consequently:
\[
S_1=
\begin{cases}
\{w^3t\}+F_4+5F_3,& |C(S_1)|=23,\\
\{ww,wwt\}+F_4+5F_3,& |C(S_1)|=24,
\end{cases}
\]
and
\[
S_0=
\begin{cases}
\{r^4s\}+6F_3,& |C(S_0)|=23,\\
\{rr,rrrs\}+6F_3,& |C(S_0)|=24.
\end{cases}
\]

Reducedness ensures that both realizations use all of \(W_C\). Their content cardinalities agree. Hence only the two asserted **cardinality types** occur:

- **Type I:** both special components are unnormalized, and \(|W_C|=23\).
- **Type II:** both are normalized, and \(|W_C|=24\).

This argument places no bound on the numerical values and does not assume that an intermediate presentation resembles the displayed examples beyond what its diagram forces.

Finally, the branch sizes \(328,125\) and \(187,500\) differ. Every diagram isomorphism therefore preserves the labels \(S_1,S_0\).

**With this completion, Step 1 is PROVED.**

## 6. Exclusion of every possible crossing between types

Every finite chain from \(A\) to \(B\) must contain a step from a type-I presentation \(C\) to a type-II presentation \(D\). It suffices to exclude that step. Moves within a type need not be excluded individually.

### Moves (i)–(iv)

**CORRECT — lines 49 and 60.**

A local gluing preserves group sizes and the classes of realizations, hence preserves \(|W|\).

A replacement (ii), in either direction, requires a class common to all realizations on each side. A common class \(K\) would give
\[
\langle K\rangle\in\downarrow S_1\cap\downarrow S_0
=\{\varnothing,b_C\}.
\]
Thus \(K\) would be the common pair. But a type-I realization \(S_1\) has no pair class. Therefore no replacement can cross from type I.

Move (iii) is excluded by direct indecomposability, and move (iv) by failure of value-injectivity, as above.

### Move (B′)

**CORRECT — line 62.**

By P5, Theorem 1.2, the common atom of a type-I presentation lies below its special class
\[
g_C=w^3t.
\]
The normalized-branch argument above justifies this location for an arbitrary diagram isomorphism.

Let \(E\) be a class of \(S_0\) containing that pair. Then \(E\) overlaps \(g_C\).

Suppose a move (B′) induced
\[
\beta:D(C)\longrightarrow D(D).
\]
The image of \(\langle g_C\rangle\) has rank three and lies below \(S'_1\). If it were simple, it would be a four-element group. The only four-element class in \(S'_1\) is squarefree. Its lower set has fifteen elements, whereas
\[
|\downarrow\langle g_C\rangle|=7.
\]
Thus the image is not simple.

A core group has a simple image under (B′). Hence \(g_C\) is contained in a unit class. Condition (U1), applied to \(S_1\), forces a unit \(U\) with
\[
g_C\in U\subseteq S_1.
\]
Since \(E\in S_0\) overlaps \(g_C\), another application of (U1) gives
\[
U\subseteq S_0.
\]
This would make \(g_C\) a common class, which is impossible.

Therefore no (B′), by **any** diagram isomorphism, crosses between the types.

### Move (N*)

**CORRECT — line 64.**

The class
\[
h_C=r^4s
\]
has five elements and is not among the permitted expansion shapes T2, T3a, T3b, T4a. Thus \(h_C\notin X\) for every admissible* set.

For any proposed move (N*),
\[
\beta\langle h_C\rangle
=c_{X'}\bigl(\{\psi(h_C)\}\bigr)
=\langle\psi(h_C)\rangle.
\]
Decoding cannot change a singleton family, because every expansion has two members.

The image is therefore simple of rank four, so its group has five elements. But every realization class of a type-II presentation has at most four elements. This is impossible.

Symmetry of (N*) handles the opposite direction.

### Defined moves (R+)

**CORRECT, in both directions.**

The common member required by Definition 32.1 is a class \(a^4b\) in every rewritten realization. No permitted expansion creates a five-element member. Such a common member would therefore already be a common original class.

Type I has no common class, and type II has no five-element class. Neither side can supply the common-member side of an (R+) move.

These exclusions prove Theorem U.3.

## 7. Scope: non-sum-free intermediates

**The restriction is essential to what has been proved.**

Line 45 explicitly requires all intermediate pairs to be reduced and sum-free, and line 72 correctly repeats this limitation. Under that convention, no non-sum-free or nonreduced intermediate is an allowed escape.

This report does not establish the same statement for an enlarged category allowing such intermediates. In particular, the use of Theorem 9.84 cannot simply be extended outside its hypotheses.

The summaries at lines 8 and 68 should retain the reduced sum-free qualification.

## 8. Example U.1

**CORRECT — lines 13–23.**

The two realizations of \(A\) are exactly
\[
\begin{aligned}
&\{\{15,63,112\},\{26,31,74\},\{27,59,114\},
  \{54,63,171\},\{62,62,62,70\}\},\\
&\{\{15,54,62\},\{26,59,171\},\{27,31,62,70\},
  \{62,112,114\},\{63,63,74\}\}.
\end{aligned}
\]

Thus \(g=62^3\cdot70\) is a class of precisely one realization.

The map with
\[
X=\{uuu,uuuv,xxy\},\qquad X'=\varnothing
\]
passes all admissible* conditions. Its remaining group map is a bijection on 43 groups and satisfies the packing conditions. It is the asserted move (N*), hence a one-sided move (R).

The failure of the specified map to be a single (B′) has the same short proof as in U.3: its non-simple image of \(g\) would force \(g\) into a unit; the other realization’s class \(\{27,31,u,v\}\), which overlaps \(g\), would force that unit into the other realization, where \(g\) is absent.

Therefore U.1 does refute the universal-realization assertion in former Open (2).

## 9. Section 3: U.4 and U.5

I copied my independent ANS-380 checker into the current working folder and reran it. This is a fresh execution of that independent implementation, rather than a third implementation.

The following **exhaustive numerical results** were reproduced:

| Presentation | Realizations | Families | Realizations without \(uu\) |
|---|---:|---:|---:|
| U.4: \(A_0\) | 1 | 2,100 | 1 |
| U.4: rewritten \(A_0\) | 3 | 6,148 | 2 |
| U.4: \(A\) | 1 | 14,700 | 1 |
| U.4: \(C_1\) | 3 | 43,036 | 2 |
| U.5: \(A\) | 3 | 127,200 | 3 |
| U.5: \(A_1\) | 3 | 127,200 | 3 |
| U.5: \(B\) | 3 | 127,200 | 0 |
| U.5: \(C_1\) | 9 | 394,368 | 6 |

All are sum-free. Conditions (C1) and (C2) hold in the original presentations.

For U.4, the exchange automorphism, its single-(B′) presentation, and the displayed alternative realization were confirmed. Its 14,700-family count is
\[
300\cdot7\cdot7.
\]

For U.5, the renaming of \(\mathcal E\), the diagram maps, and separation of \(g\) after that renaming were confirmed. The specified map is actually a **move (N*) with no units**, in addition to being a one-sided move (R).

The argument excluding a single (B′) for this map remains valid: a unit containing \(g\) would occur in all three realizations; overlap would force \(uvw\) into it, although one realization contains no \(uvw\).

### Descriptive error retained from ANS-380

**WRONG — line 89:**

> “This is Example Q.3 (35.14) with other values, and \(\mathcal E\) added.”

Q.3 has two realizations. U.5 uses an enlarged core with three realizations. Replace that sentence by:

> “This enlarges the construction of Example Q.3 (35.14), using different values and an additional class \(uvw\), with \(\mathcal E\) added.”

This does not affect U.5’s defined presentation or its mathematical conclusions.

### Search documentation

**GAP — line 105.**

The claimed search of 7,560 groups remains unverified. ANS-380 already identified the missing generator and saved output; the frozen text supplies neither. I did not reproduce that search.

The phrase “except by great luck” is **heuristic**. The counterexamples themselves do not depend on this search.

The question at line 99 remains open in this report. U.2 does not answer it, because its expanded class is not common to all realizations.

## 10. What U.2 refutes about former Open (3)

U.2 proves that the **unrestricted** expectation

> Every one-sided move (R) factors through gluings, replacements (ii), and a single (B′)

is false: its endpoints are not connected even by arbitrarily many of those moves, or by adding (N*).

However, the literal former formulation at the submitted `moveT.md`, line 73, begins:

> “If (2) and (C3) hold, one expects…”

U.2 does not satisfy the universal-realization premise suggested by (2): \(g\) belongs to only one realization. Therefore it is **not a counterexample to that conditional formulation**.

Line 8 should say that U.2 refutes the unrestricted decomposition expectation, while U.1 already refutes the proposed universal assertion (2). It should not present U.2 as satisfying the old conditional hypotheses.

## 11. Verification records and limits

The programs and logs are in [`v31/referee/ans381/`](../scripts/general-intervals/v31/referee/ans381/):

- `independent.py`: realizations, groups, families, sum-freeness, and equivalence classes.
- `check_maps.py`: full maps, core packing conditions, admissibility, units, and cover checks.
- `structure.py`: the pair-placement exception, count formulas, and complete coverage of the U.2 cover-check chunks.
- `section3.py`: the locally copied independent ANS-380 checker.
- `U1*.log`, `U2*.log`, `U4*.log`, `U5*.log`: results.

All measured computation runs completed in under six seconds, with at most two computations running concurrently. Requested priority adjustment reported `nice: setpriority: Operation not permitted`; the launched commands nevertheless executed successfully. No alternative priority mechanism was used.

No network access, Lean run, author-program execution, or outward write was used. The cited P5 structural theorems and Theorem 9.84 were used as established inputs; their complete proofs were not reverified here.

**Theorem U.3 is accepted with the Step 1 completion above and with its reduced sum-free scope explicit.**