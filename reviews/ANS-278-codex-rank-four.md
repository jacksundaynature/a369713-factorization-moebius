# REQ-278: Complete rank-four census

## 1. Summary

**The complete census has 163 isomorphism classes and 163 certified-move components. No isomorphism class remains disconnected.** Of these classes, 40 are value-injective and 123 are not.

The enumeration has no bound on the numerical values. It uses a finite additive description whose completeness is proved below. The resulting proof of Conjecture 9.22 in rank four is **computer-assisted**: its finite classification step is supported by exact enumeration and replayable certificates, rather than a hand classification of every remaining case.

| Item | Status | Result |
|---|---|---|
| Additive data determining the quotient diagram in rank four | **PROVED** | Multiplicities, realizations, and the equivalence classes of rank-three families suffice. |
| Completeness without a value bound | **PROVED** | Exact rational row-space enumeration covers every reduced sum-free rank-four pair, including vector-valued pairs. |
| Realization type alone suffices | **REFUTED with explicit example** | The two five-block examples in §2 have identical realization types but different interval cardinalities. |
| Complete census and comparison with \(\sim\) | **PROVED by exhaustive finite computation** | 8,144 presentation types; 163 isomorphism classes; 163 certified-move components. |
| Conjecture 9.22 in rank four | **PROVED, computer-assisted** | Completeness plus the certified forest proves the implication from isomorphism to \(\sim\). |
| Hand proof for all comparisons involving five blocks | **PROVED** | Uses the upper-interval classification and Theorem 4.1. |
| Separated groups in rank at most four | **PROVED** | Conditions (C1) and (C2) already imply value-injectivity. |
| Entirely hand-written classification of the remaining mixed cases | **OPEN** | The cases identified in §3.7 still rely on the exhaustive census. |
| Independent bounded numerical check | **NUMERICAL only** | All 1,195,333 valid intervals with values \(1,\ldots,12\), covering 162 of the 163 classes, agree with the census. |

Here “computer-assisted” does not mean inference from a bounded numerical search. The argument consists of an unbounded completeness proof, a finite exhaustive calculation, and verification of the connecting moves directly from their definitions. It is not a Lean formalization.

## 2. Counterexamples and unconnected classes

### 2.1 No unconnected class

The final output is:

```text
UNCONNECTED_CLASSES 0
```

Consequently there is no unresolved class to list, and no counterexample to Conjecture 9.22 was found.

Every isomorphism class is already connected using local gluings and normalization. Adding the tested separated replacements and product splittings changes no component.

No unresolved pair required a separate isomorphism test of its full diagram \(\mathcal Q\). Instead, Theorem 9.25 supplies diagram isomorphisms along every certified connecting path.

### 2.2 Realizations alone do not determine the interval

Consider
\[
W=\{11,12,12,13,30\},\qquad y=\{78\},
\]
and
\[
W'=\{11,12,12,14,30\},\qquad y'=\{79\}.
\]

Both pairs are reduced and sum-free. Both have ordered multiplicities \((1,2,1,1)\) and exactly one realization: the entire bottom multiset as one class.

For the first pair, however,
\[
\bigl[\{\{11,13\},\{12,12,30\}\}\bigr]
=
\bigl[\{\{12,12\},\{11,13,30\}\}\bigr]
=\{24,54\}.
\]
These are different rank-three families.

There is no corresponding coincidence for the second pair. The computed data are:

| Pair | Realizations | \(|D|\) | Rank numbers of the interval |
|---|---:|---:|---|
| \((W,y)\) | 1 | 36 | \(1,7,16,10,1\) |
| \((W',y')\) | 1 | 36 | \(1,7,16,11,1\) |

Command:

```sh
python3 rank4_report.py > report.log
```

The difference also has a direct proof. In the first multiset, the only equality between different disjoint pairs is
\[
11+13=12+12.
\]
In the second, there is none. The rank-three classification of Theorem 9.27 shows that these are precisely the possible nontrivial proper fibers here. All lower-rank fibers are singletons.

Thus realization type alone is insufficient. This example also shows why **one realization must not be used as the test for value-injectivity in rank four**.

## 3. Statements and proofs

### 3.1 The possible shapes and proper fibers

**Lemma 1.** Let \((W,y)\) be reduced, sum-free, and of rank four. Then:

1. \(5\le |W|\le8\).
2. Every realization has one of the shapes
   \[
   (5),\quad(4,2),\quad(3,3),\quad(3,2,2),\quad(2,2,2,2).
   \]
3. Every fiber of \(D\to[W,y]\) in ranks zero, one, and two is a singleton.
4. Every rank-three fiber has at most two members. A nonsingleton fiber consists either of two families of shape \((3,2)\), or of two families of shape \((2,2,2)\).

**Proof.** Reducedness and sum-freeness imply that no entry of \(y\) is a value occurring in \(W\). Hence every class of every realization has at least two elements. Writing \(n=|W|\) and \(k=|y|=n-4\), we obtain
\[
1\le k\le n/2,
\]
which gives the bounds and the listed shapes.

By Lemma 2.5, equivalent families have the same content and the same number of groups. A family with one group is determined by its content. The only other case in rank at most two is a family of two pairs.

Two different pairings of four occurrences can be written
\[
\{ab,cd\},\qquad\{ac,bd\}.
\]
Equality of their multisets of sums implies either \(a+b=a+c\), or \(a+b=b+d\). Thus \(b=c\) or \(a=d\), and the families of value-multisets are identical.

A rank-three family has shape \((4)\), \((3,2)\), or \((2,2,2)\). The first has a singleton fiber. For either other shape, remove the unmerged blocks. Its fiber is exactly the realization set of the reduced sum-free rank-three pair
\[
\left(C(z),\{\sigma(g):g\in z\}\right).
\]
Every realization of this smaller pair is a representative of the original element: its numerical evaluation is the same element, which can still be merged to \(y\). Theorem 9.27 bounds the number of these realizations by two. ∎

At six blocks, a pair can have realizations of **both** shapes \((4,2)\) and \((3,3)\). This mixed case must be included explicitly.

### 3.2 Exactly which additive data are sufficient

Fix ordered abstract colors \(1,\ldots,d\), with multiplicities \(m=(m_1,\ldots,m_d)\).

Define the enriched type
\[
\tau_4=(m,\mathcal R,\mathcal F_3),
\]
where:

- \(\mathcal R\) is the complete set of realizations as multisets of color-multisets;
- \(\mathcal F_3\) is the collection of nonsingleton equivalence classes of rank-three families.

More explicitly, for rank-three families
\[
f=(g_1,\ldots,g_\ell),\qquad
f'=(h_1,\ldots,h_\ell)
\]
with equal content, record whether
\[
\{\sigma(g_1),\ldots,\sigma(g_\ell)\}
=
\{\sigma(h_1),\ldots,\sigma(h_\ell)\}.
\tag{1}
\]
Only \(\ell=2,3\) can contribute a nonsingleton fiber.

**Proposition 2.** The data \(\tau_4\) determine the entire quotient diagram
\[
(D,\preceq)\longrightarrow[W,y].
\]
Two presentations with identical enriched types are related by the identity correspondence on abstract groups, which is a local gluing.

**Proof.** Multiplicities and realizations determine \(M\), \(D\), and packing. They therefore determine the domain poset.

Lemma 1 determines all fibers below rank three. The data \(\mathcal F_3\) determine the rank-three fibers. The rank-four families are precisely the realizations, and they all map to the top. These are all fibers.

Lemma 1.1 then determines the quotient order. The identity correspondence preserves packing, realizations, and equivalence of families, so it satisfies Definition 1.2(a), (b), and (c). ∎

Thus arbitrary extra equalities between submultiset sums need not be retained. What must be retained is their effect on realizations and on (1).

### 3.3 Complete enumeration without bounded values

**Theorem 3.** Every enriched type of a reduced sum-free rank-four pair occurs in the enumeration implemented in `rank4_enum.py`.

**Proof.**

**Scalarization.** For a vector-valued presentation, choose a linear functional with positive rational coefficients avoiding the finitely many hyperplanes given by nonzero differences of submultiset sums of \(W\). Scale to obtain positive integer values.

This preserves all relevant equalities and inequalities, including distinct colors, realizations, sum-freeness, and all fibers. Order the resulting distinct values:
\[
0<x_1<\cdots<x_d.
\]

**Finite starting data.** Enumerate every ordered multiplicity composition of \(n\), for \(5\le n\le8\), and every base realization \(E\) with \(n-4\) classes of size at least two.

For every other partition \(H\) into the same number of nonsingleton classes, and every matching of its classes with those of \(E\), form the equations
\[
\sigma(E_i)=\sigma(H_{\pi(i)}).
\tag{2}
\]
These include matchings arising from repeated target sums.

For a current presentation, enumerate its rank-three families \(f\). For every partition \(f'\) of the same content into the same number of nonsingleton groups, form every matching system
\[
\sigma(g_i)=\sigma(h_{\pi(i)}).
\tag{3}
\]
The partner \(f'\) need not already belong to the current \(D\); allowing it only over-enumerates.

Starting from the zero row space, repeatedly adjoin systems (2) and (3), reducing to rational row-echelon form.

**Exact feasibility.** Substitute
\[
x_j=t_1+\cdots+t_j.
\]
Ordered positivity becomes \(t_i>0\). For a candidate row space, intersect its transformed kernel with
\[
t_i\ge0,\qquad \sum_i t_i=1.
\]
This is a compact rational polytope. The program enumerates its basic feasible solutions exactly. A strictly positive point exists precisely when the union of their supports contains every coordinate.

**Generic integer witnesses.** Clear denominators in these solutions and transform back to \(x\)-coordinates, obtaining integer vectors \(r_0,\ldots,r_s\). When strict feasibility holds, these vectors span the kernel: a strictly positive point has a relatively open neighborhood within that kernel.

Let \(M\) bound their coordinates, and take
\[
B=2ndM+1,\qquad
x=\sum_{i=0}^s B^i r_i.
\]
For every relevant difference vector \(\delta\), its coefficients satisfy \(|\delta_j|\le n\). If \(\delta\) is not in the imposed row space, at least one integer coefficient \(\delta\cdot r_i\) is nonzero. Each has absolute value at most \(ndM\), so the leading term of
\[
\sum_i(\delta\cdot r_i)B^i
\]
dominates the remaining terms. It cannot vanish.

The witness therefore satisfies exactly the bounded additive equalities forced by the row space.

**Completeness.** Take an arbitrary original presentation and choose one of its realizations as \(E\). Adjoin matching systems (2) for all its realizations. These systems are feasible at the original ordered values, and their generic witness has exactly the original realization set: any forced additional realization would also occur in the original presentation.

Now adjoin matching systems (3) for every original nonsingleton rank-three fiber. All relevant families are available because the realization set has already been recovered. Again, a forced additional equality would also hold in the original presentation.

Every intermediate system is feasible at the original values. None can be pruned for a forced violation of reducedness or sum-freeness. The resulting witness has precisely the original enriched type.

There are finitely many candidate systems and therefore finitely many generated row spaces. Deduplication by \(\tau_4\) is legitimate by Proposition 2. ∎

### 3.4 Separated replacements cannot repair a noninjective rank-four presentation

**Proposition 4.** Let a sum-free pair have rank at most four. If an eligible group
\[
G=u^kv^\varepsilon,\qquad k\in\{3,4\},\quad\varepsilon\in\{0,1\},
\]
satisfies (C1) and (C2), then the pair is value-injective.

**Proof.** Groups of type \(G\) have mutually different sums, as in step 2 of Theorem 5.2. Condition (C2) separates these sums from the sums of all other groups.

Consequently equivalent families have identical subfamilies consisting of groups of type \(G\). Cancel these subfamilies.

By (C1), every realization is \(\{G\}+R\). A group contained in \(G\) but not of type \(G\) can only be \(uv\), and at most one such group packs into \(G\). Thus the remaining, untyped subfamily has rank at most
\[
r-(k+\varepsilon-1)+\varepsilon=r-k+1\le2.
\]
After cancellation, the two remaining families have equal content and equal multisets of sums. Lemma 1 makes them identical. Hence every fiber is a singleton. ∎

In particular, move (ii) never acts on a non-value-injective member of rank at most four. The program checked this assertion for every legal replacement it found.

Condition (C3) also cannot fail in this range by Corollary 9.2; nevertheless, the implementation checked it explicitly.

### 3.5 What splitting can change in the noninjective case

**Lemma 5.** A splitting satisfying Proposition 2.6 is locally glued to the presentation obtained by placing the factors in disjoint coordinate sets.

**Proof.** Write the factors as \((W_1,y_1)\) and \((W_2,y_2)\), with group sets \(M_1,M_2\).

These group sets are disjoint. Otherwise, merging a common group in the first factor or in the second would give two different elements of the product with the same union, contradicting the bijectivity supplied by (P2).

By (P1), every realization separates into factor realizations. Conversely, any two factor realizations can be united. Disjointness of the group sets makes this separation unique.

Send each group to its copy in its factor’s coordinate set. Packing into an individual group is preserved: a group from the other factor cannot be contained in it, since that would put the group in both \(M_1\) and \(M_2\). Realizations are preserved by the preceding paragraph.

Finally, equality of evaluations is factorwise, because the union map on factor intervals is injective by Proposition 2.6. Thus Definition 1.2(c) is preserved as well. ∎

**Corollary 6.** For non-value-injective reduced sum-free rank-four pairs,
\[
(W,y)\sim(W',y')
\quad\Longleftrightarrow\quad
\text{there is a local gluing between them}.
\tag{4}
\]

**Proof.** Injectivity of the quotient map is invariant under all moves by Theorem 9.25. A noninjective member has rank at least three by Lemma 1.

Therefore a noninjective list of positive total rank four consists either of one noninjective rank-four member, or of a noninjective rank-three member and a rank-one member.

Proposition 4 excludes replacements on the noninjective member. Normalization does not apply to it. Any normalization of the remaining rank-one factor is a local gluing, since all rank-one presentations have one group and a two-element interval.

Lemma 5 shows that splitting and inverse splitting preserve local-gluing equivalence after joining the factors in disjoint coordinates. Thus every allowed path reduces to local gluings between the joined presentations. The converse is move (i). ∎

A useful consequence is that \(|W|\) is invariant under \(\sim\) for noninjective rank-four pairs: local gluings preserve group sizes and realization multiplicities.

Thus a missing local gluing between two isomorphic noninjective rank-four presentations would not merely call for an overlooked separated replacement.

### 3.6 Computer-assisted rank-four theorem

**Finite verification lemma.** In the complete catalogue:

1. no isomorphism class contains both a value-injective and a non-value-injective presentation;
2. every non-value-injective isomorphism class is connected by local gluings;
3. the value-injective classes are connected after normalization and local gluing.

The numerical class counts are respectively 40 value-injective classes and 123 non-value-injective classes.

The verification uses exact directed-cover-graph isomorphism, followed by direct verification of the forest’s local gluings under Definition 1.2. Its commands and counts are in §4.

**Theorem 7 — computer-assisted.** Conjecture 9.22 holds for reduced sum-free rank-four pairs, and for lists of positive-rank members of total rank four.

**Proof.** Given two isomorphic pairs, Theorem 3 and Proposition 2 locally glue them to catalogue representatives. The representatives belong to the same actual poset-isomorphism class. The certified forest connects that class using allowed moves. Composing these paths proves equivalence under \(\sim\).

The converse is the already-proved soundness of moves (i)–(iv).

For a list, place its members in disjoint coordinate sets. Nonnegativity forces every realization class to remain inside one coordinate set, so Proposition 2.6 identifies the resulting interval with the product. This is an allowed inverse splitting. The combined pair is reduced, sum-free, and has rank four, so the result for single pairs applies.

As in the corrected scope of Theorem 9.27, this statement concerns positive-rank members; it adds no convention for inserting or deleting empty rank-zero members. ∎

This proof depends on the finite verification lemma. The independent bounded search is additional evidence, not a substitute for that lemma or for Theorem 3.

### 3.7 Which cases have hand proofs?

**Value-injective pairs.** These are covered by [P5, Theorem 1.1]: normalize, glue the normal forms, and reverse normalization.

**Any comparison involving shape \((5)\).** If both sides have five blocks, [P5, Theorem 2.14] gives a multiplicity-preserving color bijection preserving the proper disjoint-sum relations. Its exceptional cases have two or four blocks, so do not apply. The induced group correspondence is a local gluing.

If the other side has more than five blocks, its top is nonsimple. Theorem 4.1 forces both intervals to be value-injective; the five-block shape must be \(aaaab\). The value-injective classification then applies.

There are also exactly fifteen five-block types by hand:

| Multiplicities of \(W\) | Isomorphism types |
|---|---:|
| \((5)\) | 1 |
| \((4,1)\) | 1 |
| \((3,2)\) | 1 |
| \((3,1,1)\) | 2 |
| \((2,2,1)\) | 2 |
| \((2,1,1,1)\) | 4 |
| \((1,1,1,1,1)\) | 4 |

The table is reproduced by `rank4_report.py`.

To justify exhaustion, sum-freeness excludes proper relations involving a singleton. With five blocks, the remaining proper relations are equalities between disjoint pairs.

For three colors, the only possible nontrivial relation is \(2a=b+c\), giving one additional type for each of \((3,1,1)\) and \((2,2,1)\).

For four colors with \(a\) repeated, there can be at most one relation of the form \(2a=b+c\), and at most one relation involving all four colors. Up to renaming, the three nonempty possibilities are
\[
2a=b+c;\qquad a+b=c+d;\qquad
2a=b+c,\ a+b=c+d.
\]

For five distinct ordered values \(a<b<c<d<e\), the possible relations are
\[
\begin{array}{lll}
E_1:b+e=c+d,&E_2:a+e=c+d,&E_3:a+e=b+d,\\
E_4:a+e=b+c,&E_5:a+d=b+c.&
\end{array}
\]
The compatible pairs of equations are
\[
\{1,3\},\{1,4\},\{1,5\},\{2,5\},\{3,5\}.
\]
Up to renaming, two relations give a single type: their four pair-edges form a path on five vertices. The only compatible triple is \(\{1,3,5\}\), which forces a five-term arithmetic progression. Thus there are four types: zero, one, two, or three relations.

All listed patterns are realizable. A sufficiently large common translation preserves these balanced pair equations and ensures sum-freeness. The upper-interval classification distinguishes the resulting relation types.

**Both sides of shape \((2,2,2,2)\).** Theorem 9.9 directly supplies a local gluing.

**Classes of size at most three, with every triple having three distinct values on both sides.** Theorem 9.18 supplies a local gluing for every isomorphism.

**Explicit product comparisons with corresponding lower-rank factors.** Proposition 2.6 and Theorem 9.27 provide the required moves.

**Cases still relying on the census.** These include the general noninjective \((4,2)\) case, mixed \((4,2)/(3,3)\) realizations, repeated-color triple cases outside the preceding theorems, and the remaining comparisons across shapes. I have not replaced their finite verification by a hand classification.

## 4. Census, commands, counts, and verification

### 4.1 Complete unbounded catalogue

Commands:

```sh
python3 rank4_enum.py 5 > enum5.log
python3 rank4_enum.py 6 > enum6.log
python3 rank4_enum.py 7 > enum7.log
python3 rank4_enum.py 8 > enum8.log
python3 rank4_classify.py > classify.log
python3 rank4_report.py > report.log
```

An “enriched presentation type” means \(\tau_4\), with colors ordered by the scalar witness. Different types can be locally glued.

| \(|W|\) | Enriched types | Noninjective types | Isomorphism classes represented | Final move components represented |
|---:|---:|---:|---:|---:|
| 5 | 40 | 24 | 15 | 15 |
| 6 | 727 | 391 | 83 | 83 |
| 7 | 3,837 | 2,213 | 64 | 64 |
| 8 | 3,540 | 1,330 | 13 | 13 |
| **Global total** | **8,144** | **3,958** | **163** | **163** |

The class columns cannot be added: value-injective classes can occur at different block counts.

The more detailed shape table is:

| Shapes occurring among realizations | Enriched types | Noninjective types | Isomorphism classes | Noninjective classes |
|---|---:|---:|---:|---:|
| \((5)\) | 40 | 24 | 15 | 8 |
| Only \((4,2)\) | 330 | 122 | 38 | 24 |
| Only \((3,3)\) | 221 | 93 | 28 | 15 |
| Both \((4,2)\) and \((3,3)\) | 176 | 176 | 17 | 17 |
| \((3,2,2)\) | 3,837 | 2,213 | 64 | 51 |
| \((2,2,2,2)\) | 3,540 | 1,330 | 13 | 8 |

Additional output:

```text
base_realizations: 4186
admissible_spaces: 18167
injective_presentations: 4186
noninjective_presentations: 3958
REALIZATION_TYPES 8066
WITH_MULTIPLE_FIBER_TYPES 52
MAX_FIBER_TYPES_PER_REALIZATION_TYPE 12
PROPER_NONTRIVIAL_FIBERS 2828
```

The final line counts presentations having at least one nonsingleton proper fiber.

The 163 classes have realization-count distribution:

| Number of realizations | Isomorphism classes |
|---:|---:|
| 1 | 52 |
| 2 | 73 |
| 3 | 36 |
| 4 | 2 |

Only 40 of the 52 one-realization classes are value-injective.

### 4.2 Actual isomorphism tests and certified moves

The isomorphism routine uses joint color refinement and complete backtracking on directed cover graphs. Every accepted bijection is checked against every cover relation. Rank numbers serve only as rejection filters.

Local-gluing candidates are found using the interval decorated by simple-element flags and multiplicity-labelled realization incidences, as justified by Theorem 9.17. The audit then checks the resulting group bijections directly:

- all families packing into each individual group, for condition (a);
- the realization sets with multiplicities, for condition (b);
- the complete evaluation fibers, for condition (c).

The output is:

| Check or certificate | Count |
|---|---:|
| Main poset-isomorphism tests | 9,852 |
| Local-gluing tests | 14,268 |
| Local-gluing forest edges | 7,968 |
| Normalization–gluing–inverse-normalization forest edges | 13 |
| Local-gluing components before normalization | 176 |
| Final components | 163 |
| Eligible replacement candidates tested | 319 |
| Legal separated replacements | 144 |
| Legal binary splittings satisfying (P1) and (P2) | 20,029 |
| Unconnected isomorphism classes | **0** |

Replacement edges are undirected, so their inverses are included. Splittings are compared through actual isomorphism classes of their lower-rank factors, using Theorem 9.27.

These move checks were performed on the chosen catalogue witnesses. It is unnecessary to claim that every possible legal edge for every numerical realization of a type was enumerated: the recorded forest already connects every isomorphism class, and no legal move can connect different isomorphism classes.

The retained forest has \(7,968+13=7,981\) edges. Its components are exactly the 163 isomorphism classes.

### 4.3 Independent reconstruction of every catalogue witness

Command:

```sh
python3 rank4_catalog_check.py > catalog-check.log
```

This independently enumerates partitions of labelled occurrences, then converts them to multisets. For every catalogue witness it checks the full realization set, all families, the evaluation of each family, every interval element, and every cover relation.

Output:

```text
CATALOG_CHECK_PASS
records: 8144
families: 202656
poset_elements: 194363
cover_relations: 434615
```

The counts of families, elements, and covers are totals over all catalogue records, not counts of distinct abstract objects across records.

The certificate replay command is:

```sh
python3 rank4_audit.py > audit.log
```

Its final output is:

```text
AUDIT_PASS
records: 8144
edges_i: 7968
edges_iv-i-iv: 13
iso_classes: 163
components: 163
unresolved: 0
```

`rank4_report.py` also rechecked the 83 pairs of different class representatives having identical rank profiles. Every pair was nonisomorphic.

### 4.4 Independent bounded census

Commands:

```sh
python3 rank4_crosscheck.py 1 8 > crosscheck.log
python3 rank4_crosscheck.py 1 12 > crosscheck12.log
```

For values \(1,\ldots,12\), the output is:

| \(|W|\) | Valid intervals | Noninjective | Multiple realizations | Enriched types encountered | Classes encountered |
|---:|---:|---:|---:|---:|---:|
| 5 | 1,862 | 445 | 0 | 40 | 15 |
| 6 | 61,232 | 8,868 | 7,845 | 708 | 82 |
| 7 | 409,993 | 47,777 | 47,777 | 3,578 | 64 |
| 8 | 722,246 | 18,184 | 18,184 | 3,448 | 13 |
| **Global total** | **1,195,333** | **75,274** | **73,806** | **7,774** | **162** |

Every realization set, family set, interval-element set, and cover relation agreed with the main engine.

The earlier range \(1,\ldots,8\) contained 57,218 valid intervals, covering 4,565 enriched types and 145 classes. These ranges overlap and must not be added.

The class absent from \(1,\ldots,12\) has the small representative
\[
W=\{1,4,6,11,13,16\},\qquad y=\{17,34\}.
\]
Its realizations are
\[
\begin{aligned}
&\{\{1,4,13,16\},\{6,11\}\},\\
&\{\{1,6,11,16\},\{4,13\}\},\\
&\{\{1,16\},\{4,6,11,13\}\}.
\end{aligned}
\]
It has \(|D|=74\) and rank numbers
\[
(1,15,33,16,1).
\]

Command:

```sh
python3 missing_class_example.py
```

An actual poset-isomorphism test identifies this example with the missing catalogue class. No claim of minimality is made.

### 4.5 Retained artifacts and execution limits

The working folder contains:

| Artifact | Contents |
|---|---|
| `rank4_enum.py` | Exact unbounded enriched-type enumeration |
| `enum-5-0-None.json` through `enum-8-0-None.json` | Witnesses and enriched types |
| `rank4_classify.py` | Actual isomorphism classes and certified move forest |
| `rank4-census.json` | Complete records, class IDs, component IDs, forest, and splitting data |
| `rank4_catalog_check.py` | Independent reconstruction of every witness |
| `rank4_audit.py` | Direct verification of recorded connecting moves |
| `rank4_crosscheck.py` | Independent bounded occurrence-partition census |
| `rank4_report.py` | Reproduction of the reported tables and invariants |
| `missing_class_example.py` | Small representative of the class missed by values \(1,\ldots,12\) |

All computations used standard-library Python and ran sequentially. The principal recorded runs totalled **635.838 seconds**. The longest took **305.974 seconds**, and the largest recorded resident-memory usage was **386,301,952 bytes**. Each principal computational program had a 19-minute alarm.

No computation hit its time or construction limit. One initial bounded-check invocation failed because Python 3.9 lacks `int.bit_count`; it was changed to the compatible population-count expression and restarted from the beginning.

No Lean runs, external writes, or literature searches were performed. No novelty claim is made. The answer document itself was not written to a file.

## 5. What I would try next

1. **Replace the remaining finite verification with a hand classification.** Corollary 6 reduces the noninjective rank-four problem to finding a local gluing; separated replacements cannot help there. The main unresolved hand cases are the noninjective \((4,2)\), mixed \((4,2)/(3,3)\), and repeated-triple cases.

2. **Classify the realization and coatom-fiber decorations directly.** The census gives 123 noninjective classes, distributed as 8, 56, 51, and 8 at block counts 5, 6, 7, and 8. A structural description of these decorations could replace the row-space calculation with a shorter proof.

3. **Extend the enriched-type method to rank five.** Rank-four fibers would then need to be recorded below the top. The complete rank-four catalogue supplies those local models, while Proposition 4 identifies a simplification that will no longer apply automatically.