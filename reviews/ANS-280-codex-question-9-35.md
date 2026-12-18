# REQ-280: Question 9.35

## 1. Summary

**No counterexample to (Q) was found.** Every interval isomorphism class in the requested catalogues contains exactly one diagram isomorphism class.

A concrete branch move **(B)** is given below. It preserves the full diagram, connects the seven presentations of Theorem 9.33 within their three classes, and completes the connections in the supplied rank-five catalogue. The general assertion that the interval determines its diagram remains open.

| Item | Status | Result |
|---|---|---|
| Candidate (Q) with moves (ii)–(iv) | **PROVED reduction** | The generated relation is exactly diagram isomorphism. Thus the candidate is equivalent to “the interval determines \(\mathcal Q\).” |
| Reconstruction in rank at most four | **PROVED** | Follows from Theorems 9.25, 9.27 and 9.30, for unbounded values. |
| Requested rank-five catalogues | **NUMERICAL only** | All 360,714 supplied types, including supplements, give 6,615 interval classes and 6,615 diagram classes. No interval class contains two diagram classes. |
| Additional rank-six search | **NUMERICAL only** | The bounded census gives 12,905 interval classes; structured extensions increase this to 12,954. Every class still has one diagram class. |
| Unqualified independent branch normalization | **REFUTED** | Two rank-three examples below have the same two branch posets, no common realization class, and injective branch evaluations, but have 11 and 14 interval elements. |
| Move (B) below | **PROVED** | Sound in every rank; complete within its stated elementary isolated-branch subclass in rank at least three. |
| Moves (i)–(iv)+(B) on the supplied rank-five catalogue | **NUMERICAL only** | Four explicit (B) edges reduce the certified move graph from 6,619 components to 6,615, exactly the interval classes. |
| Uniqueness of \(\mathcal Q\) for arbitrary reduced sum-free pairs | **OPEN** | No counterexample was obtained. Any counterexample has rank at least five. |
| Deciding uniqueness for a specified finite interval | **PROVED** | A finite, generally impractical algorithm follows from the bounded-presentation theorem, Theorem 9.26. |

**The requested list of interval classes containing two different \(\mathcal Q\)-classes is empty in every catalogue and search reported here.**

## 2. Explicit examples

Throughout, powers denote multiset multiplicities. In a realization, semicolons separate classes. Thus \((3,7)^2\) means two copies of the class \(\{3,7\}\).

### 2.1. The seven presentations and the new connections

The presentations are:

| Name | \(W\) | \(y\) |
|---|---|---|
| \(A_9\) | \(\{1^2,3^2,4,7^2,9^2\}\) | \(\{6,10^2,18\}\) |
| \(A_{10}\) | \(\{1,3^2,5,7^2,9^2,13^2\}\) | \(\{6,14,16^2,18\}\) |
| \(B_{9a}\) | \(\{1^2,3^2,4,7,8^2,10\}\) | \(\{6,11^2,17\}\) |
| \(B_{9b}\) | \(\{2,3,4^2,6^3,7^2\}\) | \(\{8,9,10,18\}\) |
| \(B_{10}\) | \(\{1,3^2,5^2,7^2,9^2,11\}\) | \(\{6,8,14^2,18\}\) |
| \(C_9\) | \(\{1,2,3^2,5,7^2,8^2\}\) | \(\{6,9,10,19\}\) |
| \(C_{10}\) | \(\{1,3^2,5^2,7^2,9^2,11\}\) | \(\{6,8,12,16,18\}\) |

Their complete realization lists are:

| Name | First realization | Second realization |
|---|---|---|
| \(A_9\) | \((1,1,4);(3,7)^2;(9,9)\) | \((1,9)^2;(3,3);(4,7,7)\) |
| \(A_{10}\) | \((1,5);(3,13)^2;(7,7);(9,9)\) | \((1,13);(3,3);(5,13);(7,9)^2\) |
| \(B_{9a}\) | \((1,1,4);(3,8)^2;(7,10)\) | \((1,8,8);(1,10);(3,3);(4,7)\) |
| \(B_{9b}\) | \((2,6);(3,6);(4,6);(4,7,7)\) | \((2,7);(3,7);(4,4);(6,6,6)\) |
| \(B_{10}\) | \((1,5);(3,5);(3,11);(7,7);(9,9)\) | \((1,7);(3,3);(5,9)^2;(7,11)\) |
| \(C_9\) | \((1,5);(2,7);(3,7);(3,8,8)\) | \((1,8);(2,8);(3,3);(5,7,7)\) |
| \(C_{10}\) | \((1,5);(3,5);(3,9);(7,9);(7,11)\) | \((1,7);(3,3);(5,7);(5,11);(9,9)\) |

Let \(C_j\) denote the chain with \(j\) elements, and put
\[
X=C_3\times B_3,\qquad Y=B_5.
\]
The following identifications are **proved** in Section 3 and independently verified computationally.

| Presentations | Branches | Interval | Rank numbers | \(|D|\) | Interval size |
|---|---|---|---|---:|---:|
| \(A_9,A_{10}\) | \(X,X\) | \(H(X,X)\) | \(1,8,14,14,8,1\) | 47 | 46 |
| \(B_{9a},B_{9b},B_{10}\) | \(X,Y\) | \(H(X,Y)\) | \(1,9,17,17,9,1\) | 55 | 54 |
| \(C_9,C_{10}\) | \(Y,Y\) | \(H(Y,Y)\) | \(1,10,20,20,10,1\) | 63 | 62 |

Four applications of the concrete move (B) suffice:
\[
A_9\leftrightarrow A_{10},\qquad
B_{9a}\leftrightarrow B_{9b},\qquad
B_{9a}\leftrightarrow B_{10},\qquad
C_9\leftrightarrow C_{10}.
\]

These are genuine presentation changes: the branch chain factor can come from a triple \(aaa\) or a repeated pair, and a square factor can come from \(aab\) or two different pairs.

### 2.2. Why “no common class and injective branches” is insufficient

Consider
\[
E=(\{1,1,3,3,5\},\{6,7\}).
\]
Its realizations are exactly
\[
R_1=\{(1,1,5),(3,3)\},\qquad
R_2=\{(1,3,3),(1,5)\}.
\]
Both branch posets are \(B_3\), and evaluation is injective on each branch. The realizations have no class in common.

However, their family posets intersect in
\[
\varnothing,\quad
\{(1,5)\},\quad
\{(3,3)\},\quad
\{(1,5),(3,3)\}.
\]
This intersection is a square. Consequently,
\[
|D(E)|=12,\qquad |[E]|=11,
\]
with rank numbers \(1,4,5,1\).

Now consider
\[
F=(\{3,4,5,6,7,8\},\{9,11,13\}).
\]
Its realizations are exactly
\[
S_1=\{(3,6),(4,7),(5,8)\},\qquad
S_2=\{(3,8),(4,5),(6,7)\}.
\]
Again both branches are \(B_3\), their evaluations are injective, and the realizations have no common class. Here the branches intersect only in the empty family, so
\[
|D(F)|=15,\qquad [F]\cong H(B_3,B_3),\qquad |[F]|=14.
\]

Both pairs are reduced and sum-free. For \(E\), the possible group sums are \(2,4,6,7\), none of which belongs to \(W\). For \(F\), every group is a pair of sum \(9,11\), or \(13\).

Thus the multiset of branch posets, under the informal conditions in Question 9.35, does **not** determine the interval. A sound branch move must control branch intersections.

### 2.3. A tested example with three realizations and a proper multiple fiber

The rank-five pair
\[
W=\{1,2,3,3,3,4,4,4\},\qquad y=\{5,6,13\}
\]
has exactly the three realizations
\[
\begin{aligned}
&\{(1,4),(2,3,4,4),(3,3)\},\\
&\{(1,4),(2,4),(3,3,3,4)\},\\
&\{(1,4,4,4),(2,3),(3,3)\}.
\end{aligned}
\]
Indeed, the class of sum \(5\) is either \((1,4)\) or \((2,3)\). In the first case the class of sum \(6\) is \((3,3)\) or \((2,4)\); in the second it must be \((3,3)\). These choices give precisely the displayed list. All admissible group sums exceed \(4\), so the pair is sum-free.

The proper element
\[
Z=\{4,5,6,9\}
\]
has exactly these three representatives:
\[
\begin{aligned}
&\{(1,4),(2,3,4),(3,3)\},\\
&\{(1,4),(2,4),(3,3,3)\},\\
&\{(1,4,4),(2,3),(3,3)\}.
\end{aligned}
\]
This example was included in the full diagram comparison. It illustrates that the tests extend beyond identifying several maximal elements.

## 3. Statements and complete proofs

### 3.1. The exact conjecture represented by (Q)

Write
\[
\pi:D(W,y)\longrightarrow [W,y].
\]

**Proposition.** For pairs, equivalence generated by (ii), (iii), (iv), and (Q) is exactly isomorphism of their diagrams \(\mathcal Q\).

**Proof.** Each of (ii)–(iv) preserves the diagram isomorphism class by Theorem 9.25, including when intermediate objects are lists and their diagrams are products. Move (Q) preserves it by definition. Hence every allowed path preserves \(\mathcal Q\).

Conversely, two pairs with isomorphic diagrams are related by one application of (Q). ∎

Therefore the precise surviving conjecture is:

> **Conjecture \(C_{\mathcal Q}\).** For all reduced sum-free pairs,
> \[
> [W,y]\cong[W',y']
> \quad\Longrightarrow\quad
> \mathcal Q(W,y)\cong\mathcal Q(W',y').
> \]
> Explicitly, there exist order isomorphisms
> \[
> \alpha:D(W,y)\to D(W',y'),\qquad
> \beta:[W,y]\to[W',y']
> \]
> satisfying \(\pi'\alpha=\beta\pi\).

The reverse implication is immediate. There is no additional “up to moves” qualification that weakens this conjecture.

Value-injective pairs have diagrams isomorphic to identity maps. **Having only one realization is insufficient:** proper elements can still have several representatives.

Example 9.20 cannot refute \(C_{\mathcal Q}\): its relevant presentations are connected by replacements, so Theorem 9.25 already supplies diagram isomorphisms.

### 3.2. A branch assembly theorem

For a realization \(R\), define
\[
\mathcal F(R)=\{f:f\preceq R\},
\]
with the packing order.

Call a presentation **isolated at its branches** when:

1. For distinct realizations \(R,S\),
   \[
   \mathcal F(R)\cap\mathcal F(S)=\{\varnothing\}.
   \]
2. If \(f\ne g\) and \([f]=[g]\), then \(f\) and \(g\) are complete realizations.

Condition 1 is equivalent to disjointness of the sets of all groups below different realizations. It is stronger than disjointness of their sets of classes.

**Branch assembly theorem.** Suppose two reduced sum-free presentations satisfy conditions 1–2. A bijection of their realizations, together with order isomorphisms between corresponding branch posets, induces an isomorphism of their diagrams.

**Proof.** Every nonempty family belongs to exactly one branch. There are no comparabilities between nonempty families in different branches: if \(f\preceq g\preceq S\), then \(f\in\mathcal F(S)\).

Thus \(D\) is the union of the branch posets with only their bottoms identified. Branch isomorphisms combine into an order isomorphism \(\alpha:D\to D'\).

By condition 2, the equivalence relation on either source identifies precisely its maximal elements with one another and makes no other identifications. Hence \(\alpha\) preserves equivalence in both directions. It induces a bijection \(\beta\) of the quotient elements. Lemma 1.1 shows that \(\beta\) preserves and reflects order, and its definition gives \(\pi'\alpha=\beta\pi\). ∎

### 3.3. A concrete move (B)

The following version requires no interval-isomorphism or diagram-isomorphism test in its definition.

An **elementary realization** consists of pair classes and unrepeated triples of types \(aaa\) or \(aab\), where \(a\ne b\). Require that the sets of groups below distinct class types in the realization be disjoint. Identical pair classes may occur repeatedly.

Define the multiset \(\lambda(R)\) of chain lengths by:

| Class type | Contribution to \(\lambda(R)\) |
|---|---|
| A pair occurring \(h\) times | \(h+1\) |
| An unrepeated triple \(aaa\) | \(3\) |
| An unrepeated triple \(aab\) | \(2,2\) |

**Move (B).** Replace one actual reduced sum-free pair by another when:

- both presentations are isolated at their branches;
- all their realizations are elementary;
- their multisets
  \[
  \{\!\{\lambda(R):R\text{ a realization}\}\!\}
  \]
  agree.

The realization lists used in these tests must be complete. The proposed endpoint is part of the move’s data; arbitrary formal branch rewrites are not assumed to admit a simultaneous numerical realization. As with the original moves, (B) can be applied to a member of a list.

**Theorem.** Move (B) preserves \(\mathcal Q\), hence preserves the interval.

**Proof.** A family below an elementary realization decomposes uniquely according to its distinct class types. There is also no packing between different factors: a group packing into a group of another class type would belong to both sets of groups, contrary to the hypothesis.

The families below \(h\) copies of one pair form \(C_{h+1}\). The families below \(aaa\) are
\[
\varnothing,\quad \{aa\},\quad \{aaa\},
\]
forming \(C_3\). The families below \(aab\) are
\[
\varnothing,\quad \{aa\},\quad \{ab\},\quad \{aab\},
\]
forming \(C_2\times C_2\).

Consequently,
\[
\mathcal F(R)\cong\prod_{\ell\in\lambda(R)}C_\ell.
\]
Matching signatures provide explicit branch isomorphisms. The branch assembly theorem gives the required diagram isomorphism. Taking its product with the identity proves soundness in lists. ∎

This gives concrete branch replacements
\[
aab\ \longleftrightarrow\ \text{two different pair classes},
\qquad
aaa\ \longleftrightarrow\ \text{two copies of one pair class},
\]
subject to the stated endpoint conditions.

### 3.4. Verification of (B) for the seven presentations

Reducedness forces every realization of a nine-block example to contain one triple and three pairs, and every realization of a ten-block example to contain five pairs.

The realization lists in Section 2.1 are exhaustive. In \(A_9,B_{9a}\), the class of sum \(6\) is \((1,1,4)\) or \((3,3)\). In \(B_{9b}\), the class of sum \(8\) is \((2,6)\) or \((4,4)\). In \(C_9\), the class of sum \(6\) is \((1,5),(3,3)\), or \((1,2,3)\); the last choice leaves no class of sum \(9\). The remaining choices force the displayed completions. For each ten-block example, the class of sum \(6\) is \((1,5)\) or \((3,3)\), again forcing the displayed completions.

For the nine-block examples, all group sums are:

| Pair | Group sums |
|---|---|
| \(A_9\) | \(2,5,6,10,11,14,18\) |
| \(B_{9a}\) | \(2,5,6,9,11,16,17\) |
| \(B_{9b}\) | \(8,9,10,11,12,14,18\) |
| \(C_9\) | \(6,9,10,11,12,14,16,19\) |

None belongs to its bottom multiset. In the ten-block examples every bottom value is odd and every group is a pair. Thus all seven pairs are sum-free. Their tops contain no bottom value, so they are reduced.

Inspection of the classes and their subgroups shows that different branches have disjoint group sets.

It remains to check condition 2. For a nine-block example, equality of two evaluations requires equal content and equal multisets of group sums. Within each branch, group sums distinguish group types, except for the two groups of sum \(11\) in the second branch of \(B_{9a}\); their multiplicities are distinguished by content coordinates \(10\) and \(4\).

Across branches, the following content equations leave only the empty-family solution and the complete-realization solution:

| Pair | Multiplicities of common sums | Necessary equations |
|---|---|---|
| \(A_9\) | \(a,b,c\) at \(6,10,18\) | \(a=c,\ b=2a\) |
| \(B_{9a}\) | \(a,b,c\) at \(6,11,17\); second-branch sum-\(11\) counts \(d,e\) | \(a=e=c=d,\ b=d+e=2a\) |
| \(B_{9b}\) | \(a,b,c,d\) at \(8,9,10,18\) | \(a=b=c=d\) |
| \(C_9\) | \(a,b,c,d\) at \(6,9,10,19\) | \(a=b=c=d\) |

Here the relevant counts are bounded by the multiplicities in the displayed realizations.

For a pair-only example, suppose \(f\ne g\) are equivalent proper families. Complete \(f\) to a realization \(f+h\). Since equivalent families have the same content and sum multiset, \(g+h\) is another realization. Properness makes \(h\) nonempty, contradicting the absence of a common class between the two realizations. Thus every proper fiber is a singleton. This argument allows coincidences such as \(3+11=7+7\) in \(B_{10}\).

All branches are elementary. Their signatures are
\[
\lambda_X=(2,2,2,3),\qquad
\lambda_Y=(2,2,2,2,2),
\]
with branch pairs \(XX,XY,YY\) exactly as listed in Section 2.1. Therefore the four displayed (B) moves are valid, and the asserted diagrams and horizontal sums follow. ∎

### 3.5. Reconstruction and completeness within the branch subclass

**Theorem.** In rank at least three, the interval determines the diagram among presentations isolated at their branches. Within the elementary subclass, isomorphic intervals are directly related by (B).

**Proof.** First, the proper part of every \(\mathcal F(R)\) is connected in its comparability graph.

Every nonbottom family lies above an atom. Given two distinct atoms, choose occurrences of their pairs inside a fixed occurrence realization of \(R\). If the pairs are disjoint, their two-group family is a common upper bound of rank two. If they overlap, their union is a triple in one class, again providing a common upper bound of rank two. This upper bound is proper because the rank is at least three. Hence all atoms, and then all nonbottom proper elements, are connected.

Under the isolation conditions, proper fibers are singletons and different branches have no cross-comparabilities below the top. Therefore the connected components of the proper part of the interval are exactly the proper parts of its branches.

Recover \(D\) by retaining the interval below its top and replacing the top by one maximal element for each such component, above precisely that component and the bottom. Map these maximal elements to the original top. This reconstructs the diagram.

For elementary branches, the recovered branch posets determine their chain-length signatures. Indeed, in a product of finite chains, the nonzero join-irreducible elements have exactly one nonzero coordinate. Their induced order is a disjoint union of chains of lengths \(\ell-1\), one for each factor \(C_\ell\). This intrinsic order recovers the multiset of factor lengths.

Thus isomorphic intervals in the elementary isolated-branch subclass have matching multisets of signatures and are related by (B). ∎

This theorem concerns presentations satisfying its hypotheses. It does not establish that every presentation of the same abstract interval satisfies them.

### 3.6. Reconstruction in rank at most four

**Corollary.** For reduced sum-free pairs of rank at most four,
\[
[W,y]\cong[W',y']
\quad\Longleftrightarrow\quad
\mathcal Q(W,y)\cong\mathcal Q(W',y').
\]

**Proof.** Theorems 9.27 and 9.30 give equivalence under moves (i)–(iv). Theorem 9.25 makes \(\mathcal Q\) invariant under that equivalence. The converse follows by taking the target isomorphism of a diagram isomorphism. Rank zero is trivial. ∎

Thus any failure of \(C_{\mathcal Q}\) has rank at least five.

### 3.7. Decidability for a fixed abstract interval

**Proposition.** Given a finite poset \(P\), one can decide whether it has reduced sum-free presentations and compute all diagram isomorphism classes arising from such presentations. In particular, uniqueness of the diagram for this particular \(P\) is decidable.

**Proof.** Suppose \(P\) has positive rank \(r\). A reduced sum-free presentation has at most \(N=2r\) bottom blocks. By Theorem 9.26, every such presentation has a local gluing to one with positive integer values at most
\[
L_N=N!\,N^{N-1}.
\]
Local gluings preserve the diagram.

Enumerate all bottom multisets with at most \(N\) entries from \(\{1,\ldots,L_N\}\), and all tops obtained by partitioning those entries. Keep the reduced sum-free pairs whose intervals are isomorphic to \(P\). Compute their diagrams and classify them by exact isomorphism tests.

This is finite. Every possible diagram occurs, by the bounded-presentation theorem and diagram invariance. An empty output means that \(P\) has no such presentation; one class gives reconstruction up to diagram isomorphism; several classes give explicit witnesses to failure. Rank zero is handled separately. ∎

This also makes \(C_{\mathcal Q}\) decidable separately in each fixed rank. It does not prove that uniqueness always holds.

### 3.8. A stronger lifting assertion already fails in rank three

The conjecture asserts the existence of a commuting pair of isomorphisms. It does not require every specified interval isomorphism to lift.

For
\[
(\{1,3,3,3,5\},\{6,9\}),
\]
the realizations are
\[
\{(1,5),(3,3,3)\},\qquad
\{(1,3,5),(3,3)\}.
\]
Their branch sizes are \(6\) and \(10\).

Name the atoms
\[
A=\langle1,3\rangle,\quad B=\langle1,5\rangle,\quad
C=\langle3,3\rangle,\quad D=\langle3,5\rangle.
\]
The lower-cover sets of the five coatoms are
\[
\{C\},\quad\{A,B,D\},\quad
\{A,C\},\quad\{B,C\},\quad\{D,C\}.
\]
Thus exchanging \(A,B\), and exchanging the corresponding two coatoms, defines an interval automorphism.

A lift would have to fix the source maximal element with six elements in its principal ideal. But \(B\) lies below that maximal element and \(A\) does not. Since atoms have unique representatives, this is impossible.

This refutes universal lifting of automorphisms, **not** \(C_{\mathcal Q}\).

## 4. Computations: ranges, counts, commands

All computations used standard-library Python and ran sequentially.

### 4.1. Exact comparison method

The diagram test uses a two-sorted directed graph containing:

- the cover graph of \(D\);
- the cover graph of the interval;
- an evaluation edge from each family to its image.

Sorts and ranks are preserved. Isomorphism is decided by color refinement followed by exhaustive adjacency-preserving backtracking. Refinement and numerical invariants are filters only. Every successful graph map is checked against the complete adjacency relation.

For value-injective pairs, an already verified interval isomorphism supplies an isomorphism of their identity diagrams.

Repeated numerical presentations in the bounded searches were compressed using multiplicities, the complete realization set, and all nontrivial proper fibers. This compression retains the full diagram data.

### 4.2. Ranks at most four

Commands:
```sh
nice -n 15 python3 limited.py qcheck.py ../REQ-277/rank3-census.json q-rank123.json
nice -n 15 python3 limited.py qcheck.py ../REQ-278/rank4-census.json q-rank4.json
```

| Range | Catalogue types | Interval classes | Diagram classes | Classes containing different diagrams |
|---|---:|---:|---:|---:|
| Ranks 1–3, complete | 281 | 19: respectively 1, 3, 15 | 19 | 0 |
| Rank 4, complete | 8,144 | 163 | 163 | 0 |

The rank-four catalogue includes 530 types with at least three realizations and 2,828 types with a proper multiple fiber.

### 4.3. Requested rank-five coverage

Commands:
```sh
nice -n 15 python3 limited.py qcheck.py ../REQ-279/r5-main-classification.json q-rank5-main.json
nice -n 15 python3 limited.py coverage_check.py
```

The supplied catalogue coverage was checked against the expanded catalogue:

| Bottom blocks | Coverage | Types | Interval classes |
|---:|---|---:|---:|
| 6 | Complete, unbounded values | 6,661 | 1,216 |
| 7 | Complete, unbounded values | 32,228 | 2,395 |
| 8 | All bottom values \(1,\ldots,10\) | 26,049 | 1,634 |
| 9 | All bottom values \(1,\ldots,10\) | 68,768 | 1,037 |
| 10 | Complete, unbounded values | 222,331 | 231 |

The bounded eight- and nine-block inputs represent respectively **377,878** and **1,110,544** numerical pairs.

I also included the supplied partial unbounded runs and supplementary product/value-injective presentations. The resulting block-count totals are
\[
6,661,\quad32,228,\quad28,857,\quad70,637,\quad222,331,
\]
giving **360,714 types** in **6,615 interval classes**.

The unbounded eight- and nine-block enumerations remain incomplete: their complete prefixes are 41 of 12,456 bases and 108 of 40,168 bases. I reused the supplied relation-type enumerations; I checked their coverage and comparison certificates rather than regenerating them.

The full catalogue contains:

| Property | Types |
|---|---:|
| Not value-injective | 278,580 |
| At least three realizations | 93,847 |
| A proper element with several representatives | 255,424 |

There are **136 value-injective interval classes**. The maximum realization count is **8**, and the maximum proper fiber size is **4**.

All 6,615 interval classes have exactly one diagram class. The per-class and per-record assignments are recorded in `q-rank5-all-classes.json`.

### 4.4. Move certificates and (B)-connectivity

Commands:
```sh
for start in 0 70000 140000 210000 280000 350000; do
  nice -n 15 python3 limited.py audit_catalogue.py "$start" "$((start+70000))"
done
nice -n 15 python3 limited.py branch_examples.py
nice -n 15 python3 limited.py catalogue_summary.py
```

All **354,095** stored move certificates were replayed:

| Certificate kind | Count |
|---|---:|
| Local gluing (i) | 354,020 |
| Replacement (ii) | 5 |
| Splitting with rank-at-most-four factor equivalences (iii) | 5 |
| Value-injective equivalence (iv) | 65 |

The local-gluing checks verify the group bijection, realizations, families fitting into every group, and equivalence of all families.

The resulting graph has **6,619 components**. The four proved (B) edges from Section 2.1 reduce this to **6,615 components**, one for every interval class.

The branch checker also made **21,431** independent comparisons of packing with reachability in the constructed family posets. The coordinator’s example program was rerun as a further check.

### 4.5. Fresh bounded rank-six census

Commands:
```sh
for n in 7 8 9 10 11 12; do
  nice -n 15 python3 limited.py bounded_search.py 6 "$n" 1 7
done

nice -n 15 python3 limited.py merge_search.py rank6-search-input.json \
  bounded-r6-n7-1-7.json bounded-r6-n8-1-7.json bounded-r6-n9-1-7.json \
  bounded-r6-n10-1-7.json bounded-r6-n11-1-7.json bounded-r6-n12-1-7.json

nice -n 15 python3 limited.py qsearch_resume.py rank6-search-input.json q-rank6.json
nice -n 15 python3 limited.py qsearch_resume.py rank6-search-input.json q-rank6.json
nice -n 15 python3 limited.py search_report.py
```

The two classification calls are consecutive checkpoint/resume runs.

| Bottom blocks | Numerical pairs | Enriched types | Interval classes represented |
|---:|---:|---:|---:|
| 7 | 331 | 129 | 97 |
| 8 | 7,895 | 2,342 | 1,084 |
| 9 | 54,283 | 16,118 | 3,860 |
| 10 | 155,931 | 50,028 | 5,505 |
| 11 | 207,972 | 70,033 | 2,447 |
| 12 | 137,399 | 41,131 | 216 |

These are exhaustive for **bottom values \(1,\ldots,7\)**, not for unbounded values. Interval-class counts in different rows overlap.

The union contains:

- **563,811 numerical pairs**;
- **179,781 enriched types**;
- **12,905 interval classes and 12,905 diagram classes**;
- **0 interval classes with different diagrams**;
- **19,875 types with at least three realizations**;
- **70,112 types with a proper multiple fiber**;
- maximum realization count **13**;
- maximum proper fiber size **7**.

### 4.6. Structured searches beyond that range

The starting rank-three families were
\[
\begin{aligned}
D(c,d)&=(\{c-d,c^3,c+d\},\{2c,3c\}),\\
E(c,d)&=(\{(c-d)^2,c^2,c+d\},\{2c,3c-d\}),
\end{aligned}
\]
with \(2\le c\le12\), \(1\le d<c\), retaining reduced sum-free cores with two realizations.

For rank five, I added every multiset of two admissible pair groups, adding their entries to the bottom and their sums to the top. For rank six, I used three such groups and also all unordered unions of two cores. Each resulting pair was re-enumerated, including any additional realizations. Bottom values are at most \(23\).

Commands:
```sh
nice -n 15 python3 limited.py structured_search.py 5 12
nice -n 15 python3 limited.py structured_search.py 6 12

nice -n 15 python3 limited.py merge_representatives.py \
  q-rank5-main.json structured-r5.json structured-r5-input.json
nice -n 15 python3 limited.py qsearch_resume.py \
  structured-r5-input.json q-structured-r5.json

nice -n 15 python3 limited.py merge_representatives.py \
  q-rank6.json structured-r6.json structured-r6-input.json
nice -n 15 python3 limited.py qsearch_resume.py \
  structured-r6-input.json q-structured-r6.json
```

| Rank | Candidate constructions | Admissible constructions | Structured types | Additional interval classes | Classes with different diagrams |
|---:|---:|---:|---:|---:|---:|
| 5 | 1,160 | 1,160 | 20 | 0 | 0 |
| 6 | 9,106 | 5,325 | 300 | 49 | 0 |

The comparisons included representatives of **all previous diagram classes**, so these are cross-comparisons with the earlier catalogues, not merely comparisons within the structured families.

The augmented rank-six collection has **12,954 interval classes and 12,954 diagram classes**. Its maximum realization count is **15**, and its maximum proper fiber size is **8**.

### 4.7. Independent checks and resource limits

Commands:
```sh
nice -n 15 python3 limited.py fast_iso_test.py
nice -n 15 python3 limited.py independent_check.py
nice -n 15 python3 limited.py final_checks.py
```

The bitset implementation of exact isomorphism agreed with the original search in **602 comparisons**, including negative examples not distinguished by color refinement.

The independent labeled-occurrence checker reconstructed **23 witnesses**, examining **156,831 labeled top partitions**, **4,062 families**, and **1,246,746 packing comparisons**, without a discrepancy.

The final audit printed `FINAL_CHECKS_PASS`.

Recorded computation was **2,310.269 seconds**; with a **60-second setup allowance**, **2,370.269 seconds**. The longest run was **1,001.114 seconds**, and peak recorded RSS was **2,151,514,112 bytes**. These satisfy the requested limits.

The environment denied the priority adjustment requested by `nice`; it nevertheless launched the Python commands.

## 5. What I would try next

1. **Complete the unbounded eight- and nine-block rank-five catalogues.** This is the most direct remaining route to a complete rank-five theorem for \(C_{\mathcal Q}\).

2. **Extend branch moves while retaining overlap data.** The rank-three counterexample shows that branch normal forms alone are insufficient. A broader rule must preserve branch intersections and the identifications over proper interval elements.

3. **Investigate intrinsic recovery of those overlaps and fibers.** The isolated-branch reconstruction identifies exactly what is missing from the general proof. The structured rank-six families provide finite parameter models in which to replace bounded integer searches by exact relation-type enumeration.

The supported replacement at present is therefore **Conjecture \(C_{\mathcal Q}\)**, together with the **proved move (B)** above. Its validity in all ranks remains open.