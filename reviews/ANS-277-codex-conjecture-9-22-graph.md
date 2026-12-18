# REQ-277: Conjecture 9.22 — relation types, finite classification, and searches

## 1. Summary

**No counterexample to Conjecture 9.22 was found.** The large-interval searches reached cases where (C3) genuinely fails and the original interval has at least three realizations.

For rank at most three, the requested finite decision procedure is implemented. Moreover, a case analysis gives a proof of Conjecture 9.22 in this range, with exactly **1, 3, and 15 classes** in ranks 1, 2, and 3.

| Item | Status | Result |
|---|---|---|
| Counterexample to Conjecture 9.22 | **OPEN** | None found. |
| Search in the range where (C3) can fail | **NUMERICAL only** | 257 distinct verified failure instances; 168 have at least three original realizations. |
| Isomorphic pairs distinguished by realization data | **NUMERICAL only** | Across 4,774 retained intervals, 75 surviving candidate pairs underwent actual poset-isomorphism tests; 0 hits and 0 unresolved candidate tests. |
| Practical finite description at rank at most three | **PROVED** | Color multiplicities and the set of abstract realizations suffice; the enumeration below is complete without a numerical value bound. |
| Implementation of the finite move graph | **NUMERICAL only** | 281 relation presentations; isomorphism-class counts and certified-move component counts agree: 1, 3, 15. |
| Conjecture 9.22 at rank at most three | **PROVED** | Follows from the case analysis below and the supplied value-injective classification and Theorem 9.13. |
| General modification to a simple-preserving isomorphism after moves | **OPEN** | The missing step is choosing compatible simple-element and realization decorations, not merely extending an arbitrary atom bijection. |
| Repairing an arbitrary isomorphism while keeping its atom action fixed | **REFUTED with explicit example** | Example 9.7 already prevents this repair. |

All theorem numbers refer to the supplied `paper6.md`, version 13. The implementation covers **rank at most three**, rather than all intervals with at most eight blocks. This is one of the two scopes permitted by the request.

The proofs are hand proofs, not Lean formalizations. No novelty claim is made.

## 2. Counterexample status and an explicit stress-test example

There is no counterexample to Conjecture 9.22 to report. The following example demonstrates that the search did reach the intended combination of multiple realizations and failure of (C3).

### A 19-block example with three realizations and failure of (C3)

Let
\[
\begin{aligned}
W=\{&
1,12,14^2,17,23,27,30,36,41,50,51^3,53,55,76,79,836
\},\\
y={}&\{65,77,77,92,140,153,913\},
\qquad G=51^3.
\end{aligned}
\]

Put \(t=836\), and define
\[
\begin{aligned}
H={}&\bigl\{
\{12,53\},
\{14,17,30,79\},
\{14,23,55\},
\{51,51,51\}
\bigr\},\\
P_1={}&\{1,76\},\qquad
P_2=\{27,50\},\qquad
P_3=\{36,41\}.
\end{aligned}
\]
Each \(P_i\) has sum \(77\).

The three realizations are
\[
H\uplus\{P_i\uplus\{t\}\}\uplus\{P_j:j\ne i\},
\qquad i=1,2,3.
\]

The formal replacement at \(G\) gives
\[
W'=W\uplus\{51\},\qquad
y'=\{65,77,77,92,102,102,140,913\}.
\]

There are three standard realizations, obtained by replacing \(51^3\) with two copies of \(51^2\). The other three can also be written compactly. Set
\[
\begin{aligned}
K={}&\bigl\{
\{14,51\},
\{17,30,55\},
\{23,79\},
\{36,51,53\},
\{41,51\}
\bigr\},\\
Q_1={}&\{1,76\},\qquad
Q_2=\{27,50\},\qquad
Q_3=\{12,14,51\}.
\end{aligned}
\]
Again, each \(Q_i\) has sum \(77\). The three additional realizations are
\[
K\uplus\{Q_i\uplus\{t\}\}\uplus\{Q_j:j\ne i\},
\qquad i=1,2,3.
\]

In these additional realizations, the two classes of sum \(102=2\cdot51\) are
\[
\{17,30,55\},\qquad \{23,79\}.
\]
Neither contains \(51\). Thus these are explicit witnesses to failure of (C3).

**Numerical certification.** Complete realization enumeration verifies that the displayed lists are exhaustive, both presentations are reduced and sum-free, and \(G\) satisfies (C1) and (C2).

| Presentation | Realizations | Elements | Rank profile begins |
|---|---:|---:|---|
| \((W,y)\) | 3 | 17,550 | \(1,20,163,\ldots\) |
| \((W',y')\) | 6 | 38,004 | \(1,33,313,\ldots\) |

The actual poset-isomorphism test returns false. This is therefore a stress-test example, **not** a counterexample to Conjecture 9.22.

Command:
```sh
python3 chosen_example.py
```

The complete data, all realizations, and full rank profiles are retained in `chosen-example.json`.

## 3. Statements and complete proofs

### 3.1 At rank at most three, only the top fiber can be nontrivial

Write \(\mathcal R(W,y)\) for the set of realizations and
\[
\rho(W,y)=|\mathcal R(W,y)|.
\]

**Lemma 1.** Let \((W,y)\) be reduced and sum-free, of rank at most three. Every proper element of \([W,y]\) has exactly one representative in \(D\). The representatives of the top are precisely its realizations.

Consequently,
\[
|D|=|[W,y]|+\rho(W,y)-1,
\]
and the interval is value-injective if and only if \(\rho(W,y)=1\).

**Proof.** By sum-freeness, an interval element determines its merged content and the multiset of its merged sums, and also the number of merged groups.

A rank-one representative consists of one pair, so its content determines it.

A rank-two representative is either one triple or two pairs. A single triple is again determined by its content. It cannot be equivalent to two pairs, since the number of merged groups is determined.

For two pairs, consider two partitions of the same four occurrences. If they differ, label them
\[
\{\{a,b\},\{c,d\}\},
\qquad
\{\{a,c\},\{b,d\}\}.
\]
Equality of their multisets of sums makes \(a+b\) equal to either \(a+c\) or \(b+d\). In the first case \(b=c\); in the second \(a=d\). In either case the two families of value-multisets are identical.

Thus every element of rank at most two has a unique representative.

In an interval of rank at most three, every proper element has rank at most two. A representative of the top has no unmerged blocks: a top entry belonging to \(W\) would contradict reducedness and sum-freeness. Its groups therefore partition all of \(W\), so it is a realization. The converse is the definition of realization. This proves all assertions. \(\square\)

### 3.2 Three pair classes allow at most two realizations

**Lemma 2.** Suppose a reduced sum-free rank-three interval has six blocks. Then every realization consists of three pairs.

If it has more than one realization, it has exactly two, each consisting of three distinct pairs. The two realizations have no pair in common. Its poset consists of two copies of \(B_3\) with their bottoms identified and their tops identified.

**Proof.** Reducedness and sum-freeness force every realization class to have at least two elements. Six blocks and rank three give three classes, hence three pairs.

Two distinct realizations cannot share a pair. Cancelling a common pair would leave two families of two pairs with the same content and sums, which are equal by Lemma 1’s argument.

Suppose one realization is \(\{P,P,Q\}\). Any other realization must contain a pair \(P'\) with sum \(\sigma(P)\). It cannot contain \(P\), and two different pairs with the same sum cannot share a value. Therefore \(P'\) must use only entries outside the two copies of \(P\). Those entries lie in \(Q\), so \(P'=Q\), contradicting the absence of a shared pair. Thus every realization has three distinct pairs.

We may replace the finitely many vector values by positive scalar values preserving the relevant equalities. Let \(a\) and \(f\) be the smallest and largest block values.

Every realization contains a pair involving \(a\). For a fixed target sum there is at most one such pair. Different realizations use different pairs involving \(a\), since they share no pair. There are at most three target sums, so there are at most three realizations.

If there were three realizations, all three target sums would be distinct and each would occur as the sum of a pair involving \(a\). Hence
\[
\max y\le a+f.
\]
Applying the same argument to \(f\) gives
\[
a+f\le\min y.
\]
All target sums would then be equal, a contradiction. Thus there are exactly two realizations.

Below either realization, the family poset is \(B_3\), since its three pairs are distinct. The two family downsets share only the empty family. Lemma 1 says the only additional identification in the quotient is the identification of their two maximal families. This gives the asserted poset. \(\square\)

This class exists, for example, at
\[
W=\{11,12,13,14,15,16\},\qquad y=\{25,27,29\}.
\]
Its realizations are
\[
\{\{11,14\},\{12,15\},\{13,16\}\},
\quad
\{\{12,13\},\{11,16\},\{14,15\}\}.
\]

### 3.3 Complete classification through rank three

**Theorem 3.** Among nonempty reduced sum-free intervals, there are exactly:

- one isomorphism class of rank one;
- three isomorphism classes of rank two;
- fifteen isomorphism classes of rank three.

In each of these ranks, isomorphism and \(\sim\)-equivalence coincide.

**Proof.**

A reduced sum-free rank-\(r\) pair satisfies \(|W|\le2r\), because every realization class has at least two elements.

Rank one gives the two-element chain.

At rank two, a realization is either one triple or two pairs. The resulting posets are the three-element chain, the four-element diamond, and the five-element partition lattice of three distinct elements. They are value-injective by Lemma 1.

At rank three, the possible realization sizes are exactly
\[
(4),\qquad (3,2),\qquad (2,2,2).
\]

For a bounded rank-three poset, its atom–coatom incidence graph determines the poset. In the following table, \(a\) denotes the number of atoms and \(\delta\) is the sorted list of numbers of lower covers of its coatoms.

Letters in the first ten rows denote distinct free colors. Semicolons separate realization classes.

| Representative or type | \(\rho\) | \(a\) | \(\delta\) |
|---|---:|---:|---|
| \(aaaa\) | 1 | 1 | \(1,1\) |
| \(aaab\) | 1 | 2 | \(1,2,2\) |
| \(aabb\) | 1 | 3 | \(1,2,2,2\) |
| \(aabc\) | 1 | 4 | \(2,2,2,2,3\) |
| \(abcd\) | 1 | 6 | \(2,2,2,3,3,3,3\) |
| \(aaa;bc\) | 1 | 2 | \(1,2\) |
| \(aab;cc\) | 1 | 3 | \(2,2,2\) |
| \(abc;ab\) | 1 | 3 | \(1,2,2,3\) |
| \(abc;dd\) | 1 | 4 | \(2,2,2,3\) |
| \(aa;aa;aa\) | 1 | 1 | \(1\) |
| Type A of Theorem 9.13 | 2 | 6 | \(2,2,2,2,2,3,3\) |
| Types B/C of Theorem 9.13 | 2 | 5 | \(2,2,2,2,2,3\) |
| Type D of Theorem 9.13 | 2 | 4 | \(1,2,2,2,3\) |
| Type E of Theorem 9.13 | 2 | 4 | \(2,2,2,2,2\) |
| Two three-pair realizations | 2 | 6 | \(2,2,2,2,2,2\) |

Here is why the table is exhaustive.

**One class of size four.** There is one realization and, by Lemma 1, no quotient identification. The five multiplicity patterns of four elements give the first five rows.

**One triple \(T\) and one pair \(P\), with a unique realization.** The atoms are the pairs contained in \(T\), together with \(P\). The coatoms are:

1. the simple element \(\langle T\rangle\);
2. the families \(\{q,P\}\), for pairs \(q\subseteq T\).

If \(T=aaa\), the cases \(P\subseteq T\) and \(P\not\subseteq T\) give respectively the \(aaaa\) row and the \(aaa;bc\) row.

If \(T=aab\), the inside case gives the \(aaab\) row; either choice of the inside pair gives the same incidence graph. The outside case gives the \(aab;cc\) row.

If \(T=abc\), the inside and outside cases give respectively \(abc;ab\) and \(abc;dd\).

These descriptions specify the entire incidence graphs, not just their degree lists.

**Three pairs, with a unique realization.** The family poset is the product of chains determined by the multiplicities of the distinct pairs. The multiplicity patterns \(3\), \(2+1\), and \(1+1+1\) give respectively the rows \(aa;aa;aa\), \(aaa;bc\), and \(aab;cc\).

**Multiple realizations.** For the \((3,2)\) case, Theorem 9.13 gives exactly the four isomorphism types A, B/C, D, E. For the three-pair case, Lemma 2 gives exactly the last row.

All fifteen displayed signatures are different, so the fifteen constructed graphs are pairwise nonisomorphic. The signature is used here only to distinguish these listed graphs; it is not asserted to classify arbitrary posets.

It remains to prove the statement about \(\sim\).

All value-injective cases are covered by the supplied value-injective classification: normalize by move (iv), apply a local gluing, and undo normalization if needed. In the non-value-injective \((3,2)\) cases, Theorem 9.13 supplies the required equivalences, including the local gluing between B and C. For two three-pair realizations, a bijection between the pair labels, taking the two realizations to the two realizations, is a local gluing: packing into a pair is trivial, and Lemma 1 says that the only distinct equivalent families are the two realizations.

Conversely, every allowed move preserves the interval isomorphism class. Therefore isomorphism and \(\sim\) coincide. \(\square\)

The table was also independently instantiated and checked computationally:
```sh
python3 rank3_table.py
```
Its output ends with:
```text
DISTINCT_SIGNATURES 15
```

**Corollary 3.1.** At rank at most three, isomorphic reduced sum-free intervals can be transformed so that an isomorphism preserves simple elements in both directions.

**Proof.** In the non-value-injective cases above, a local gluing already exists. In the value-injective cases, apply move (iv) on both sides and use a local gluing between normal forms. Local gluings preserve simple elements. \(\square\)

For lists of positive-rank members, combine the members in disjoint coordinate sets. Nonnegativity prevents realizations from crossing coordinate sets, and the interval is their Cartesian product. This is an inverse splitting by Proposition 2.6 and preserves total block count. Thus the result also covers such lists of total rank at most three.

The empty list is a separate rank-zero convention. Empty pair factors are not silently deleted by the implementation.

### 3.4 A complete finite relation description at rank at most three

Define the **realization type**
\[
\tau=(m_1,\ldots,m_d;\mathcal R),
\]
where \(m_i\) are the multiplicities of the distinct colors and \(\mathcal R\) is the set of realizations written as multisets of color-multisets.

**Proposition 4.** For reduced sum-free intervals of rank at most three:

1. \(\tau\) determines the interval and its quotient diagram up to the identity correspondence on abstract groups.
2. All possible types can be enumerated by finite exact rational linear algebra.
3. The implemented enumeration does not require an upper bound on numerical block values.

**Proof.**

The multiplicities and realizations determine \(M\), \(D\), and packing. By Lemma 1, the quotient identifies only the maximal families, namely the realizations. Thus no additional additive data are needed.

For completeness of enumeration, first scalarize a vector presentation. Choose a positive rational linear functional avoiding every nonzero difference between the finitely many relevant submultiset sums. After scaling, it produces positive integer values preserving all relevant equalities and inequalities. Order the distinct scalar values increasingly.

Fix an ordered multiplicity composition and a base realization
\[
E=(E_1,\ldots,E_k).
\]
For every other abstract partition \(R=(R_1,\ldots,R_k)\), and every permutation \(\pi\), form the homogeneous equations
\[
\sigma(E_i)=\sigma(R_{\pi(i)}),\qquad 1\le i\le k.
\]
Enumerate row spaces generated by unions of these systems, retaining those admitting
\[
0<x_1<x_2<\cdots<x_d.
\]

This feasibility test is exact. Substitute
\[
x_j=t_1+\cdots+t_j.
\]
Strict ordered positivity becomes \(t_i>0\). Intersect the resulting homogeneous kernel with
\[
t_i\ge0,\qquad \sum_i t_i=1.
\]
This is a compact rational polytope. Enumerating its basic feasible solutions determines whether their supports together cover every coordinate. They do precisely when a strictly positive point exists.

Clear denominators in these solutions and convert them back to vectors of block values. When strict feasibility holds, these rays span the kernel: the positive cone contains a relatively open subset of that kernel. A combination using successive powers of a sufficiently large integer base consequently avoids every bounded additive equality not forced by the row space. Indeed, each unwanted equality becomes a nonzero integer polynomial in the base, and a base exceeding twice the coefficient bound makes its leading term dominate.

Finally, take any original presentation and impose the equations for **all** its actual realizations. Every original realization is then forced. A new realization cannot be forced: its equations would also hold at the original values. A generic positive point avoiding unforced equalities therefore has exactly the original realization set. It also remains sum-free, since a forced forbidden equality would already have violated sum-freeness in the original presentation.

Every type is therefore represented in the enumeration. \(\square\)

#### Certified graph edges

For local-gluing tests, the implementation augments the actual interval cover graph with:

- a flag identifying simple elements;
- a node for each realization;
- incidence nodes recording which simple groups occur in that realization, with multiplicities.

By Theorem 9.17, an isomorphism of these decorated graphs is exactly a local gluing.

The move graph uses only:

- verified local-gluing edges;
- normalization, a verified local gluing between normal forms, and inverse normalization.

It does **not** declare two vertices equivalent merely because their undecorated posets are isomorphic.

These certified edges already connect every isomorphism class in the complete census. Omitting other legal edges cannot invalidate the result: legal edges cannot join nonisomorphic intervals, and each isomorphism class is already connected.

The classifier consequently computes the actual \(\sim\)-class. Selecting the minimum block count among its component representatives also gives the global minimum block count in this rank range.

### 3.5 The precise obstruction to the general proof direction

A tempting induction is:

> Fix the action on atoms, then repair images of higher-rank simple elements by changing only higher-rank images.

This step is false.

Take Example 9.7:
\[
W=\{1,1,3,3,5\},\qquad y=\{6,7\}.
\]
Label its atoms
\[
A=\langle11\rangle,\quad
B=\langle13\rangle,\quad
C=\langle15\rangle,\quad
D=\langle33\rangle.
\]

Its rank-two elements have the following lower-cover sets:

| Rank-two element | Simple? | Lower covers |
|---|---|---|
| \(\langle115\rangle\) | Yes | \(\{A,C\}\) |
| \(\langle133\rangle\) | Yes | \(\{B,D\}\) |
| \([\{11,33\}]\) | No | \(\{A,D\}\) |
| \([\{13,15\}]\) | No | \(\{B,C\}\) |
| \([\{15,33\}]\) | No | \(\{C,D\}\) |

The atom transposition \(A\leftrightarrow B\), fixing \(C,D\), permutes these five lower-cover sets. It therefore extends to a poset automorphism. It sends both simple rank-two elements to non-simple elements.

All five lower-cover sets are different. Consequently an automorphism fixing the atoms pointwise fixes every rank-two element, and then fixes the top. There is no alternative extension of this atom action that preserves simple elements.

This is a smallest **non-value-injective** obstruction by rank and block count: Lemma 1 makes every rank-at-most-two interval value-injective, and a reduced sum-free interval with at most four blocks is value-injective. It is not a counterexample to the requested modification statement, because one may change the atom action.

Example 9.14 exhibits the same difficulty beyond rank three. The computations give:

| Example | Automorphisms | Simple-preserving | Local gluings | Atom-pointwise stabilizer |
|---|---:|---:|---:|---:|
| 9.7 | 4 | 2 | 2 | 1 |
| 9.14 | 72 | 8 | 8 | 1 |

Neither example has two distinct elements of rank at least two with the same lower-cover set.

Command:
```sh
python3 automorphisms.py
```

There is also a second obstruction: **preserving simple elements alone does not guarantee preservation of realizations**. In Example 6.2, all six automorphisms preserve simple elements, but only two preserve the realization decoration and come from local gluings.

Thus the missing general step is the following existence assertion:

> After allowed changes of presentation, the simple-element decorations induced by the two presentations can be matched by a poset isomorphism, with compatible realization hypergraphs.

For fixed presentations and an isomorphism \(f:P\to P'\), even its simple-element part asks whether
\[
f(S_P)
\]
and \(S_{P'}\) lie in the same orbit under \(\operatorname{Aut}(P')\). The examples show why an arbitrary atom action cannot be frozen before answering this question.

I have not proved this orbit assertion after moves (ii)–(iv) in general.

## 4. Searches: ranges, counts, commands, and verification

### 4.1 Independent implementation

The principal files are:

| File | Purpose |
|---|---|
| `engine.py` | Realizations, groups, sum-freeness, (C1)–(C3), families, interval covers, exact isomorphism |
| `search.py` | Scalar mutations and random presentations |
| `structured.py` | Supplied large seeds, floor relabellings, and a three-realization attachment |
| `c3_family.py` | A six-parameter family preserving the failure mechanism of Example 9.8 |
| `c3_enriched.py` | Multiple-realization enrichment of failing seeds |
| `relations.py` | Complete rank-at-most-three relation enumeration and certified move graph |
| `classify.py` | Usable class comparison |
| `verify_census.py` | Independent labeled-set-partition cross-check |
| `compare_all.py` | Cross-campaign candidate comparison |

Realization enumeration uses a meet-in-the-middle subset-sum calculation followed by exact multiset consumption. Equal target sums are handled without counting permutations of equal classes as different realizations.

Interval elements are generated from refinements of every realization. Their directed cover graph is obtained by merging two numerical entries and retaining the result exactly when it belongs to the interval.

The isomorphism test uses joint color refinement followed, when necessary, by complete backtracking. A successful mapping is checked against every cover relation. Rank numbers are filters, not acceptance criteria.

The measured diagram invariants were
\[
\rho,\qquad |D|,\qquad
\{\!\{|q^{-1}(Z)|:Z\in[W,y]\}\!\}.
\]
These are invariants of Theorem 9.25, but they are not claimed to be a complete invariant of its diagram.

### 4.2 Large-interval campaigns

The following counts are copied from `report_stats.py` and the retained campaign outputs.

| Campaign | Distinct valid intervals | Block range | Rank range | Intervals with \(\rho\ge3\) | (C3)-failure instances with original \(\rho\ge3\) |
|---|---:|---|---|---:|---:|
| Pilot mutations, seed 277 | 337 | 11–17 | 6–12 | 133 | 0 |
| Main mutations, seed 278 | 4,095 | 11–17 | 6–12 | 527 | 0 |
| Six-parameter failing family, seed 279 | 160 | 14–15 | 9 | 7 | 0 |
| Structured supplied-seed families | 81 | 18–32 | 13–24 | 71 | 33 |
| Equal-sum enrichment, seed 280 | 245 | 19–20 | 12 | 240 | 135 |

Campaigns overlap; the rows must not be added as counts of distinct intervals.

#### Mutation campaigns

These included:

- Example 9.8 and its formal replacement;
- floor relabellings with divisors \(2,\ldots,30\) and offsets \(0,1,5,15,40\), recomputing the top from a chosen realization;
- one merge inside a non-\(G\) class of Example 9.8;
- random bottom multisets with 11–16 entries, using 3–6 values selected from \(10,\ldots,30\);
- random realization classes of size at least two;
- applicable formal replacements, which can increase the bottom size to 17.

Commands:
```sh
python3 search.py mutate --attempts 200 --seed 277 --cap 4000
python3 search.py mutate --attempts 4000 --seed 278 --cap 8000
```

The main campaign generated 5,110 inputs, comprising 5,063 distinct presentations, of which 4,095 were reduced and sum-free.

#### A parameterized (C3)-failure mechanism

For parameters \(u,a,b,c,d,e\), put
\[
\begin{aligned}
f&=b-e+c+d,&g&=2u-c-d,\\
h&=a+u-b,&i&=a+b+u-e,\\
j&=2u-b+e-c-d.
\end{aligned}
\]
Use
\[
W=\{a^2,b,c,d,e,f,h,u^3,i,g,j\}
\]
with the original realization
\[
\{\{b,h\},\{e,i\},\{a,f,g\},\{a,c,d,j\},u^3\}.
\]

These equations preserve the alternative realization pattern after splitting \(u^3\). The run sampled \(u=12,\ldots,70\), with the remaining parameters in the intervals specified in `c3_family.py`.

Of 6,000 parameter draws:

- 4,415 gave distinct positive presentations passing the preliminary exclusions;
- 524 were reduced and sum-free;
- 80 satisfied (C1), (C2), and not (C3).

Their originals and replacements supplied the 160 intervals in the table.

Command:
```sh
python3 c3_family.py --attempts 6000 --seed 279
```

#### Structured large seeds

The structured run included Example 9.16 and the supplied 26-, 27-, and 30-block examples, their individual replacements, and their double replacements.

Floor relabellings used:

- Example 9.16: divisors \(2,3,5,7,10,20\);
- 26-block seed: \(2,3,5,7,11,17,23\);
- 27- and 30-block seeds: \(2,5,11,23,47,97\);

with offsets \(0,10\).

It also attached the three-realization interval
\[
(\{11,12,13,14,15,16,17,18\},\{25,28,30,33\})
\]
to Example 9.8, using scale factors \(1,\ldots,40\), before and after the replacement.

No block-merging minimization of Example 9.20 was performed.

Command:
```sh
python3 structured.py
```

#### Equal-sum enrichment

Starting from a verified failing seed, select a pair of sum \(s\), add two more pairs of sum \(s\), and add a large block \(t\). Replace the selected top entry \(s\) by
\[
s,\ s,\ s+t.
\]
The large block can move among equal-sum classes, creating multiple realizations while retaining an explicit nonstandard realization after replacement.

Among 600 draws, there were 599 distinct presentations, 260 reduced sum-free presentations, and 140 satisfying (C1), (C2), and not (C3). Of these 140 originals, 135 had at least three realizations.

Command:
```sh
python3 c3_enriched.py
```

After deduplication across campaigns, the verification command reported:
```text
distinct_C3_failure_instances: 257
with_rho_ge_3: 168
```
Command:
```sh
python3 verify_c3.py
```

These families are structured samples, often with substantial product structure. They are not an exhaustive search of large relation types.

### 4.3 Candidate comparisons and treatment of caps

The initial main run fully constructed 3,965 of its 4,095 valid intervals. The other 130 exceeded the 8,000-element construction threshold.

All 130 were subsequently recovered for the low-rank filtering audit. A separate check verified that **each really has more than 8,000 elements**. Every surviving different-realization-count pair among them was fully constructed and tested.

The pilot’s 19 initially omitted inputs were all subsequently fully recovered.

Commands:
```sh
python3 audit_caps.py
python3 verify_caps.py
python3 recover_pilot.py
python3 compare_all.py
python3 report_stats.py
```

The final cross-campaign output was:

| Quantity | Count |
|---|---:|
| Distinct retained intervals | 4,774 |
| Pairs rejected by different full rank profiles | 28,302 |
| Equal-full-profile pairs with different measured diagram invariants | 56 |
| Additional partial-profile candidates requiring full construction | 19 |
| Actual poset-isomorphism tests | 75 |
| Tests with different realization counts | 74 |
| Tests with equal realization counts but another measured invariant differing | 1 |
| Isomorphic hits | **0** |
| Unresolved candidate tests | **0** |

The partial filter was
\[
(\operatorname{rank},\#P_0,\#P_1,\#P_2).
\]
Available full rank profiles and certified cardinality bounds were then used as stronger filters.

`combined-comparison.json` records the tested pairs and results. For large inputs without full family enumeration, the compared diagram invariant was the realization count; I do not claim that all possible differences of their full quotient diagrams were tested.

### 4.4 Complete relation-type census

Command:
```sh
python3 relations.py
```

Output:

| Rank | Relation presentations | Non-value-injective presentations | Isomorphism classes | Certified-move components |
|---|---:|---:|---:|---:|
| 1 | 2 | 0 | 1 | 1 |
| 2 | 18 | 0 | 3 | 3 |
| 3 | 261 | 27 | 15 | 15 |

Additional output:

- 254 base realizations;
- 414 admissible presentation outputs before deduplication;
- 281 distinct realization types;
- 274 actual poset-isomorphism tests;
- 95 local-gluing forest edges;
- 167 normalization–gluing–inverse-normalization forest edges;
- no isomorphism class split between move components.

The 262 forest edges connect the 281 vertices into 19 components.

The certificate is `rank3-census.json`. Examples of use:

```sh
python3 classify.py --w 1,1,3,3,5 --y 6,7
python3 classify.py --list '[[[1,1,1],[3]],[[2,3],[5]]]'
```

The CLI accepts valid positive-integer inputs. Vector presentations are covered by Proposition 4’s scalarization argument, but vector parsing is not implemented in the CLI.

### 4.5 Independent finite cross-check

`verify_census.py` generates labeled set partitions independently, converts them to multiset realizations, and independently generates all refinements. It checks both the complete realization sets and the complete interval-element sets against the main engine.

Command:
```sh
python3 verify_census.py
```

For 2–6 blocks, restricted to reduced sum-free intervals of ranks 1–3:

| Values | Intervals checked | With multiple realizations | Relation types encountered | \(\sim\)-classes encountered |
|---|---:|---:|---:|---:|
| \(1,\ldots,8\) | 7,819 | 193 | 281 | 19 |
| \(11,\ldots,18\) | 13,566 | 342 | 281 | 19 |

Thus each numerical range independently encountered every type in the relation census. Completeness for unbounded values nevertheless rests on Proposition 4, not on these numerical ranges.

### 4.6 Verification and execution limits

The final test command was:
```sh
python3 -m unittest discover -v
```
Result: **10 tests passed**.

A read-only review identified a color-refinement exception on certain incompatible decorated graphs. It was reproduced and fixed. A separate regression exposed an incorrect reported value of (C3) when (C1) already failed; that was also fixed. The searches admitted candidates only when (C1) and (C2) held, and all 257 distinct reported failure instances were rechecked with the corrected implementation.

The additional reviewer inspected code and arguments without independently rerunning the computations.

All computations were sequential and used the Python standard library. The longest recorded search took 67.785 seconds; recorded resident-memory usage stayed below 0.5 GiB.

The environment rejected priority adjustment by `nice` and the attempted address-space-limit setting. Those setting operations were not retried. The computations used explicit construction bounds, wall timers, and recorded memory usage.

No external writes, Lean runs, or literature searches were performed. The answer document itself was not written to a file.

## 5. What I would try next

1. **Extend the complete relation census to rank four.** The realization type alone then ceases to suffice: proper rank-three elements can have nontrivial fibers. Add the required family-equivalence equations explicitly, and compare certified move components with actual isomorphism classes.

2. **Make the enriched failing examples less decomposable.** The equal-sum construction reliably produces \(\rho\ge3\) together with failure of (C3). The next search should couple its variable classes to other classes through shared pairs, retaining the forced equations while testing whether the product splittings disappear.

3. **Attack the decoration-orbit statement directly.** The rank-three classification supplies a complete base case. A general induction must select compatible atom actions and realization hypergraphs together; Example 9.7 rules out fixing an arbitrary atom action first, and Example 6.2 rules out stopping after simple-element preservation.