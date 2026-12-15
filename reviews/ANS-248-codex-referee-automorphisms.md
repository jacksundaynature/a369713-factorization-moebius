# Referee report on REQ-248

**Overall verdict: ACCEPT AFTER LISTED EDITS.**

The principal conclusions survive this review as computer-assisted theorems. However, **Lemma 2(a) of ANS-246 is false as stated**: its asserted admissible split need not exist. The counterexample is \(\alpha=(3)\), \(\beta=(2)\). I give a complete repair below that preserves Theorem D and the subsequent induction.

There are also a boundary defect in Lemma U and several inaccurate statements about computational scope. No counterexample to Theorems A, B, D, E, or F was found.

Throughout this report:

- **Proved** means supported by a mathematical argument, including the explicit repairs below.
- **Numerical** means an exact finite computation, with its range stated.
- **Audited computational evidence** means existing source code and recorded output were inspected, without independently rerunning the entire computation.

References **244**, **245**, and **246** denote the requested `ANS-244-claude-automorphisms-proofs.md`, `ANS-245-claude-automorphisms-one-colour.md`, and `ANS-246-claude-automorphisms-many-colours.md`. Line numbers refer to the supplied versions.

## Verdicts by claim

| Claim | Verdict | Finding |
|---|---|---|
| 244, Lemma U: adjoining a singleton identifies the lower interval | **CORRECT** | Deleting that singleton gives an order-preserving inverse. |
| 244, Lemma U: intersection assertion, with the stated hypothesis \(N\ge2\) | **GAP** | At \(N=2,\lambda=(1,1)\), the claimed \(c'_j\) is not defined. Require \(N\ge3\) for this assertion. |
| 244, Lemma T | **CORRECT** | The minimum-block argument uses equal rank correctly. |
| 244, pointwise fixation of \(W\) implies identity | **CORRECT** | Follows from Lemma T and rank preservation. |
| 244, reduction theorem R | **CORRECT** | Its actual applications satisfy the hypotheses, including those needed for distinct singleton coatoms. |
| 244, reconstruction theorem R′ | **CORRECT** | The recurrence reconstructing the multiplicities of the parts is valid. |
| 245, Fact 0 and the unequal-split counting argument | **CORRECT** | The formula for \(p_3\), injectivity, disjointness, and lower bound are valid. |
| 245, inequality and range \(n\ge27\) | **CORRECT** | The expansion, nonnegativity requirements, and endpoint estimates are correct. |
| 245, equal-split case | **CORRECT** | The upper bound proves the required inequality for even \(n\ge12\). |
| 245, finite coverage \(6\le n\le26\) | **CORRECT** | The stated cases cover the range. The larger finite calculation was source-audited; hand certificates for the six difficult cases are given below. |
| 245, Theorems A and B | **CORRECT**, computer-assisted | The induction is valid. The heading of B should also disclose its finite computational component. |
| 246, definition and invariance of \(D\) | **CORRECT** | Coranks and upper covers are taken in the appropriate ambient poset. |
| 246, Lemma 1 | **CORRECT** | The bound is per coatom, not a bound on the total number of qualifying triples. |
| 246, three-block membership criterion | **CORRECT** | A grouping of three blocks into two nonempty groups has a singleton group. |
| 246, Lemma 2(a), existence assertion | **WRONG** | Counterexample: \(\alpha=(3)\), \(\beta=(2)\). |
| 246, Lemma 2(a), bound conditional on an admissible split | **CORRECT** | The exclusion of at most three splits and the injectivity argument are valid. |
| 246, Lemma 2(b) | **CORRECT** | The crossed merges cannot contribute unless the two splits coincide. |
| 246, Theorem D | **GAP in the cited proof, repaired below** | Its hypotheses exclude the exceptional pair responsible for the false existence assertion. |
| 246, finiteness and completeness of the residual reduction | **CORRECT** | The product bound gives finitely many block shapes and overlap patterns. |
| 246, counts \(778/74/25\) and residual rank-vector separation | **CORRECT on the audited computational evidence** | Full enumeration was not rerun outside the permitted ranges. The mass-\(\le8\) portion was independently reproduced. |
| 246, \((C')\), Theorems E and F | **CORRECT after the Lemma 2(a) repair**, computer-assisted | The simultaneous induction has the required base cases and no circular dependency. |

## 1. Concrete errors and required edits

### 1. Lemma 2(a) asserts a split that does not always exist

**246:50:**

> α ≠ β の場合。α の 2 分割 {α_1, α_2} で、どちらの部分も β と異なるものが存在する。

The supporting sentence at **246:56** is:

> s(α) = 1 なら |α| = 2 で、唯一の分割は単元 2 つからなり、|β| ≥ 2 の β とは異なる。

Both assertions fail for
\[
\alpha=(3),\qquad \beta=(2).
\]
Here \(s(\alpha)=1\), but \(|\alpha|=3\). Its only split is \(\{(1),(2)\}\), which contains \(\beta\).

**Complete repair — proved.** For a nonzero vector of mass at least two,
\[
s(\alpha)=1
\quad\Longleftrightarrow\quad
\operatorname{shape}(\alpha)\in\{(2),(3),(1,1)\}.
\]
Indeed, \(s(\alpha)=1\) means \(P(\alpha)+\epsilon=4\), where \(\epsilon\) indicates that every component is even.

If \(s(\alpha)\ge2\), at most one split contains \(\beta\), so an admissible split exists. For shapes \((2)\) and \((1,1)\), the parts are singletons. For shape \((3)\), the only failure, under \(|\beta|\ge2\), is
\[
\alpha=3e_i,\qquad \beta=2e_i.
\]

Replace the existence assertion by this classification, and retain the lower bound conditional on an admissible split.

This repairs **Theorem D** completely: in its unequal-block case, orient the blocks so that \(s(\beta)\ge7\). The exceptional \(\beta=2e_i\) has \(s(\beta)=1\), so cannot occur. Consequently an admissible split exists and
\[
D_I(a)\ge s(\beta)-3\ge4.
\]
The equal-block case remains unchanged:
\[
D_I(a)\ge s(\alpha)-1\ge4.
\]

The published verification checks only *eligible* splits: `many-colours/verify.py:76–84` skips an ineligible split without testing whether any eligible split exists. Thus its zero violations do not validate the false existence assertion. The same issue affects the explicit endorsement in **ANS-247:45**.

### 2. Lemma U needs a separate hypothesis for its intersection assertion

**244:26** states \(N\ge2\), then defines

> c′_j は V_{λ−e_i} の単元余原子 {λ−e_i−e_j, e_j}。

For \(\lambda=(1,1)\), \(i\ne j\), the proposed block \(\lambda-e_i-e_j\) is zero. The singleton poset \(V_{\lambda-e_i}\) has no coatom.

**Repair:** retain \(N\ge2\) for the interval isomorphism, and require \(N\ge3\) for the intersection assertion. This causes no problem in R, where \(N\ge7\).

### 3. The claimed absence of rank-vector matches needs a multicolour restriction

**246:87:**

> 質量 7〜11 の全ての余原子(色の入れ替えで同一視しない)について、`coatom_rv.py`・`diffpos.py` で rank vector の比較をした。単元でない余原子の区間と V_ν(|ν| = N−1)の rank vector が一致する例は無い。

As written, this is false. My independent computation gives:
\[
\begin{aligned}
\operatorname{rv}([0,(2,5)])
&=\operatorname{rv}([0,(3,4)])
=\operatorname{rv}(V_{(6)})
=(1,1,2,3,3,1),\\
\operatorname{rv}([0,(3,5)])
&=\operatorname{rv}(V_{(7)})
=(1,1,2,3,4,3,1).
\end{aligned}
\]
The first two intervals are in \(V_{(7)}\); the third is in \(V_{(8)}\).

These are **rank-vector matches, not poset isomorphisms**.

**Repair:** insert “for shapes with at least two colours.” The source `many-colours/coatom_rv.py:80–82` explicitly skips one-colour shapes. The multicolour residual argument is unaffected.

### 4. The maximum-\(D\) verification sentence has an incorrect literal reading

**246:111:**

> 補題 1: |ν| ≤ 12 の全ての形で max D(V_ν) = 3(上限に達するが超えない)。

It is not true that every such shape has maximum \(3\). For example, \(V_{(6)}\) has coatom values \(1,1,0\).

**Repair:** write
\[
D_{V_\nu}(c)\le3\quad\text{for every tested }\nu,c,
\qquad
\max_{\substack{|\nu|\le12\\c\text{ a coatom}}}D_{V_\nu}(c)=3.
\]
This is what `many-colours/verify.py:60–64` actually computes.

### 5. The \(1,332\)-interval verification range starts at mass \(4\)

**246:110:**

> 対象は質量 ≤ 8 の全形の全余原子(1,332 区間)と、全ての V_λ。

The loop in `many-colours/verify.py:21` is `range(4, 9)`. There are **1,332** coatom intervals at masses \(4,\ldots,8\), but **1,340** at positive masses at most \(8\). The difference consists of two intervals at mass \(2\) and six at mass \(3\).

**Repair:** replace “mass \(\le8\)” by “masses \(4\) through \(8\)” in this description. My computation included all 1,340 intervals.

### 6. Make Theorem B’s computational label explicit

**245:9:**

> **定理 B((C′) の 1 色版; 証明済み).**

The following paragraphs correctly disclose the finite computation, but the heading should say “computer-assisted; the finite part \(6\le n\le26\) is computational,” consistently with Theorems A, E, and F.

This is a disclosure edit, not a mathematical gap.

### 7. Delete an incorrect overlap observation in the provisional discussion

**244:84:**

> 具体的には、重複は同じ値の部分が繰り返されるときにしか起きず、1 つの多重集合への寄与は高々 3 回。

The first clause is false. For \(n=10,a=3\), the partition
\[
\{1,2,3,4\}
\]
belongs both to type A, as \(\{3\}\uplus\{1,2,4\}\), and to type B, as \(\{1,2\}\uplus\{3,4\}\). All four parts are distinct.

This observation is in a provisional discussion and is not used in the completed proof in ANS-245. Delete the first clause.

## 2. Mathematical verification

### Ranks and the reduction theorems

**Proved.** The refinement poset is graded by
\[
r(\pi)=N-b(\pi).
\]
Merging two blocks changes rank by one, and any refinement can be implemented by successive merges.

For \(I=[0,c]\), where \(c\) has two blocks,
\[
r(I)=N-2.
\]
If \(I\cong V_\nu\), then necessarily \(|\nu|=N-1\). The comparisons in the proofs therefore align correctly:

| Object | In \(I\subseteq V_\lambda\) | In \(V_\nu\), \(|\nu|=N-1\) |
|---|---|---|
| Top | Two blocks, rank \(N-2\) | One block, rank \(N-2\) |
| Coatom | Three blocks, rank \(N-3\) | Two blocks, rank \(N-3\) |
| Corank-two element | Four blocks, rank \(N-4\) | Three blocks, rank \(N-4\) |

There is no rank-shift error.

For **Lemma T**, splitting a smallest block of \(\pi\) into singletons forces any distinct \(\pi'\) of the same rank above that refinement to have a strictly smaller smallest block. Applying the argument in both directions gives a contradiction. The equal-rank hypothesis is used exactly where needed.

For **R**, equality of the deletion shapes forces equality of the deleted multiplicities. One short justification is that deleting from a part \(a\) changes the sum of squared parts by \(2a-1\); deleting a part of size one still obeys this formula after its zero remainder is omitted.

After compensating by the resulting colour permutation, every singleton coatom is fixed. The intersections supplied by Lemma U force each induced colour permutation on \(V_{\lambda-e_i}\) to fix all surviving colours. Lemma T then gives pointwise fixation of the whole poset.

For **R′**, with \(d\ge2\),
\[
T_v=(d-1)m_v+m_{v+1}
\]
is correct for positive \(v\), including deletion of parts of size one. Descending recursion determines all \(m_v\). The \(d=1\) case is immediate.

### Lemma 1 and the requested hand counts

**Proved.** A three-block element has exactly two distinct upper covers precisely when
\[
w=\{x,x,z\},\qquad x,z\ne0,\quad x\ne z.
\]
Its upper covers are
\[
\{2x,z\},\qquad \{x,x+z\}.
\]

For a fixed coatom \(c=\{\gamma,\delta\}\), the first form allows at most two choices of \(x\). The second allows at most one: its repeated block must be the smaller of two strictly comparable vectors. Here “strictly” means componentwise inequality with unequal vectors, not strict inequality in every coordinate. Therefore \(D(c)\le3\).

The hand counts are:

| Shape \(\nu\) | Qualifying three-block elements, total | Multiset of \(D(c)\) over coatoms | Maximum |
|---|---:|---|---:|
| \((6)\) | 1 | \(0,1,1\) | 1 |
| \((4,4)\) | 7 | \(0^{\times3},1^{\times6},2,3,3\) | 3 |
| \((2,2,2)\) | 6 | \(0^{\times4},1^{\times6},2^{\times3}\) | 2 |

Details:

- For \((6)\), only \(\{1,1,4\}\) qualifies. The triple \(\{2,2,2\}\) has one upper cover.
- For \((4,4)\), write \(z=(4,4)-2x\). The seven possible repeated blocks are
  \[
  (0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1).
  \]
  Each contributes to its two displayed upper covers. The coatoms
  \(\{(0,2),(4,2)\}\) and \(\{(2,0),(2,4)\}\) each receive three contributions.
- For \((2,2,2)\), \(x\) is the indicator vector of a nonempty proper subset of the three coordinates. There are six choices. The three coatoms \(\{2x,2\mathbf1-2x\}\), with complementary subsets identified, each receive two contributions. Six other coatoms receive one each.

These counts agree with the independent program.

### Lemma 2 and Theorem D

**Proved, subject to the existence correction above.**

The statement
\[
\pi\le\{\alpha,\beta\}
\quad\Longleftrightarrow\quad
\pi\text{ contains a block equal to }\alpha\text{ or }\beta
\]
is correct **when \(\pi\) has exactly three blocks**. It is not being asserted for arbitrary block counts.

Given an admissible split \(\alpha=\alpha_1+\alpha_2\), different splits of \(\beta\) give different four-block multisets: multiset cancellation of \(\{\alpha_1,\alpha_2\}\) proves injectivity.

A crossed merge can remain in \(I\) only when the split of \(\beta\) contains one of
\[
\alpha_1,\quad\alpha_2,\quad\alpha.
\]
Each prescribed part belongs to at most one two-block split of \(\beta\). Removing at most three splits therefore leaves the claimed lower bound.

For \(\alpha=\beta\), a crossed merge could equal \(\alpha\) only if the two splits coincide. Removing that one split proves Lemma 2(b).

The corrected existence argument completes Theorem D for all shapes, including one-colour shapes.

### The one-colour inequality and finite coverage

**Proved.** The comparison in ANS-245 is between equal absolute ranks \(n-4\).

For \(a<n/2\), the three families A, B′, and C are disjoint. The pairing argument proves injectivity for B′. The exclusion of at most two possible parameter values is conservative and valid. Thus
\[
X\ge L
=p_3(n-a)+p_3(a)
+\left\lfloor\frac a2\right\rfloor
 \left(\left\lfloor\frac{n-a}{2}\right\rfloor-2\right).
\]

The identity
\[
p_3(m)=\left\lfloor\frac{m^2+6}{12}\right\rfloor
\]
also follows by summing
\[
\sum_{u=1}^{\lfloor m/3\rfloor}
\left(\left\lfloor\frac{m-u}{2}\right\rfloor-u+1\right).
\]
Its error from \(m^2/12\) is at most \(1/3\).

When \(n\ge27\), both factors used in the product lower bound are nonnegative. The expansion is exactly
\[
\begin{aligned}
12(L-Y)
&\ge(n-a)^2+a^2-8
 +3(a-1)(n-a-5)-(n-1)^2-4\\
&=a(n-a)-12a-n+2.
\end{aligned}
\]
This quadratic is concave in \(a\), so its minimum on the specified interval occurs at an endpoint. The endpoint estimates in **245:60–62** are correct and positive.

For \(a=n/2\), the stated upper bound is valid. The comparison reduces to
\[
3n^2-28n-56>0,
\]
which holds for \(n\ge12\).

For \(6\le n\le12\), the listed nine equalities \(X=Y\) leave no unaddressed case. The three cases \((6,2),(6,3),(8,4)\) have coatom counts respectively \(3,1,2\), compared with \(2,2,3\) on the target side.

The other six cases admit small **hand-counted non-isomorphism certificates**, so exhaustive isomorphism search is not essential for them. Let \(\ell(x)\) and \(u(x)\) denote the numbers of lower and upper covers in the relevant poset.

| \((n,a)\) | Rank inspected | Invariant in the interval | Invariant in \(V_{(n-1)}\) |
|---|---:|---|---|
| \((7,2)\) | 4 | Lower-degree multiset \(2,2,3\) | \(1,2,3\) |
| \((7,3)\) | 3 | \((\ell,u)\): \((1,2),(2,1),(2,3)\) | \((1,1),(2,2),(2,3)\) |
| \((8,3)\) | 5 | Lower-degree multiset \(2,3,3\) | \(3,3,3\) |
| \((9,4)\) | 5 | Lower-degree multiset \(2,2,3,3,3\) | \(2,3,3,3,3\) |
| \((10,3)\) | 7 | Lower-degree multiset \(3,4,4,4\) | \(4,4,4,4\) |
| \((12,5)\) | 9 | Lower-degree multiset \(3,5,5,5,5\) | \(5,5,5,5,5\) |

These counts use
\[
\ell(\pi)=\sum_{\substack{t\text{ a distinct}\\\text{part of }\pi}}
\left\lfloor t/2\right\rfloor.
\]
Splitting different part sizes produces different partitions; repeated equal parts do not multiply the count.

For example, the rank-five elements for \((9,4)\) are
\[
(1,1,3,4),\ (1,2,2,4),\ (1,1,2,5),\
(1,2,3,3),\ (2,2,2,3),
\]
whereas the corresponding elements of \(V_{(8)}\) are
\[
(1,1,6),\ (1,2,5),\ (1,3,4),\ (2,2,4),\ (2,3,3).
\]
This proves the indicated discrepancy directly.

The range \(13\le n\le26\) is covered by the published finite \(X\ne Y\) calculation. I inspected its enumeration and comparison code; I did not rerun that range, because the request prohibited computations outside its specified list.

### Completeness of the finite residual reduction

**Proved.** The formula
\[
s(v)=\frac{P(v)-2+\epsilon(v)}2
\]
counts unordered nontrivial complementary subvectors, including the fixed point when every component is even.

The equivalences
\[
s(v)\le6\iff P(v)\le14,\qquad
s(v)\le4\iff P(v)\le10
\]
are correct. In the boundary cases \(P=15\) and \(P=11\), all positive components are even, giving \(s=7\) and \(s=5\), respectively.

For \(P(v)\le14\):

- one positive component gives \((2),\ldots,(13)\);
- two give \((1,1),\ldots,(6,1),(2,2),(3,2)\);
- three give \((1,1,1),(2,1,1)\);
- four positive components are impossible.

This gives exactly the listed 22 shapes. Moreover,
\[
P(v)\ge1+|v|,
\]
so \(|v|\le13\). A residual pair has total mass at most \(26\) and uses at most six colours.

Every overlap pattern is represented by matching some colours of \(\beta\) injectively to colours of \(\alpha\), with the unmatched colours new. This proves completeness of the finite construction.

I inspected `residual.py`, `dinv.py`, `coatom_rv.py`, `rankvec.py`, and the relevant verification code and outputs. Their enumeration, deduplication, interval construction, and rank alignment implement this reduction correctly.

The full figures **778 / 74 / 25** are **audited computational evidence**, not a fresh full recomputation in this review. My permitted computation independently reproduces the following multicolour survivor counts:

| Mass | Before identifying colour permutations | After identification |
|---:|---:|---:|
| 4 | 8 | 6 |
| 5 | 31 | 15 |
| 6 | 46 | 28 |
| 7 | 14 | 13 |
| 8 | 7 | 7 |

Thus it independently covers 20 of the 25 survivors at mass at least seven. The remaining four at mass nine and one at mass ten were source-audited.

### Induction and theorem labels

The necessary base cases are **\(H1(6)\) and \(H2(6)\)**. My independent computation verifies both: all 11 shapes have the expected automorphism orders, and their rank vectors are pairwise distinct.

For \(N\ge7\):

1. Corrected Theorem D, the residual finite computation, and the one-colour argument establish \((C')\).
2. R′ uses \(H2(N-1)\) to establish \(H2(N)\).
3. \((C')\) identifies singleton coatoms intrinsically and therefore implies \((C)\).
4. R uses \(H1(N-1)\) and \(H2(N-1)\) to establish \(H1(N)\).

There is no use of \((C')\) at mass six and no circularity. The one-colour induction separately needs only \(\operatorname{Aut}(V_{(n-1)})=1\).

Faithfulness of the colour action at mass at least six follows because singleton coatoms are distinct already at mass at least three.

Theorems A, E, and F correctly disclose computational assistance. Their unrestricted conclusions are supported by induction and finite reductions, not merely extrapolated from tested ranges. Theorem B needs only the label clarification listed above.

## 3. Independent recomputation

All new programs use only the Python standard library. They were written from the definitions before inspecting the authors’ scripts.

Elements were generated by inserting colour copies into block multisets and deduplicating. Hasse edges were generated by merging two blocks. Automorphism orders were calculated by exact orbit–stabilizer recursion, using individualization and colour refinement followed by complete isomorphism search. A discrete candidate mapping was checked against the actual directed edges.

The commands, run in the assigned working directory, were:

```sh
python3 -u check.py auto > auto.log 2>&1
python3 -u check.py d > d.log 2>&1
python3 -u check.py search > search.log 2>&1
python3 -u audit_results.py > audit_results.log 2>&1
```

Complete results are retained in `auto.json`, `d.json`, and `search.json`. The scripts and logs remain in the working directory.

### Automorphism groups: every positive mass at most seven

**Numerical, exact.** All **44 shapes** were processed.

| Mass | Shapes checked | Exceptions to \(|\operatorname{Aut}(V_\lambda)|=|G_\lambda|\) |
|---:|---:|---|
| 1 | 1 | None |
| 2 | 2 | \((1,1)\) |
| 3 | 3 | \((2,1)\) |
| 4 | 5 | \((4),(3,1)\) |
| 5 | 7 | \((5)\) |
| 6 | 11 | None |
| 7 | 15 | None |

The exceptional orders are:

| Shape | \(|\operatorname{Aut}(V_\lambda)|\) | \(|G_\lambda|\) |
|---|---:|---:|
| \((1,1)\) | 1 | 2 |
| \((2,1)\) | 2 | 1 |
| \((3,1)\) | 2 | 1 |
| \((4)\) | 2 | 1 |
| \((5)\) | 4 | 1 |

For \((1,1)\), the natural group’s **image** has order one; the discrepancy is nonfaithfulness.

At each mass through seven, distinct shapes have distinct rank vectors except for \((2)\) and \((1,1)\).

### \(D\): all coatom intervals through mass eight, ambient maxima through mass nine

**Numerical, exact.** `d.json` records each individual ambient coatom value and, through mass eight, every coatom value inside every coatom interval.

| Mass | Shapes | Ambient coatoms | Maximum ambient \(D(c)\) | Maximum \(D_I(a)\) over all coatom intervals |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0* | 0* |
| 2 | 2 | 2 | 0 | 0 |
| 3 | 3 | 6 | 1 | 0 |
| 4 | 5 | 21 | 2 | 1 |
| 5 | 7 | 52 | 2 | 3 |
| 6 | 11 | 141 | 3 | 7 |
| 7 | 15 | 327 | 2 | 15 |
| 8 | 22 | 791 | 3 | 31 |
| 9 | 30 | 1,780 | 2 | Not requested |

\(*\) Zero denotes an empty maximum for this reporting table.

The ambient maximum over the entire tested range is **3**.

A second implementation using explicit principal ideals reproduced all local \(D\) values in **1,340 intervals**. It also checked **12,747 eligible instances** of Lemma 2’s lower bounds, counting the two block orientations as in the script, with zero violations. Its separate existence test found exactly the counterexample \(\alpha=(3),\beta=(2)\).

### Direct non-singleton interval search at masses seven and eight

**Numerical, exact.**

| Mass | Non-singleton coatoms checked | Target shapes of mass \(N-1\) | Rank-vector candidate pairs | Actual isomorphisms |
|---:|---:|---:|---:|---:|
| 7 | 273 | 11 | 2 | 0 |
| 8 | 705 | 15 | 1 | 0 |

Every candidate pair was tested for actual poset isomorphism. They are precisely the three one-colour rank-vector matches listed in error 3.

All singleton intervals were also tested as positive controls: **54 at mass seven and 86 at mass eight**, all successful.

### Resources and blocked operations

| Run | Measured duration | Peak resident memory |
|---|---:|---:|
| Automorphisms | 1.55 seconds | 16.7 MB |
| \(D\) computation | 1.47 seconds | 47.5 MB |
| Interval search | 1.67 seconds | 22.9 MB |
| Additional in-range audit | 0.32 seconds | 55.4 MB |

All runs finished normally, well below 20 minutes and 4 GB.

`nice` was denied; I then ran without it, as instructed. The operating system also rejected the requested address-space limit. The successful runs instead used a 19-minute alarm and a resident-memory monitor with a 3 GB stopping threshold. No resource threshold was reached.

## 4. What was not checked

- I did **not** independently rerun the full mass-\(\le26\) residual enumeration, the residual interval calculations at masses nine and ten, or the one-colour computation through 26. Those would exceed the expressly permitted computation list. Their relevant source code and recorded results were audited.
- I did not reproduce the wider numerical claims through masses 10–14 or one-colour ranges extending to 100–600.
- I did not undertake formal verification or literature/novelty checking.
- No public files were modified, no external messages or uploads were made, and the answer file itself was not written.