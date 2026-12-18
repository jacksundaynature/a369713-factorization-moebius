# REQ-281 — Conjecture 9.39: reconstruction and lifting

## 1. Summary

**Conjecture 9.39 remains open. No counterexample was found.** The results below substantially restrict a possible rank-five counterexample and give a complete description of lifting in ranks at most four.

“Computer-assisted” below uses the completeness results of Theorems 9.27 and 9.30 in the supplied paper. The finite lifting calculations were performed here in two implementations.

| Item | Status | Result |
|---|---|---|
| Conjecture 9.39 in general | **OPEN** | Neither a proof nor an actual counterexample was obtained. |
| All proper fibre sizes in rank five | **PROVED**, computer-assisted | Every interval isomorphism preserves them pointwise. In particular, \(|D|-\rho\) is determined by the interval. |
| Rank five when one presentation has a one-entry top | **PROVED**, computer-assisted | Every interval isomorphism lifts. This covers six-block presentations without a value bound. |
| General reconstruction when only the top fibre is multiple | **OPEN** | It reduces exactly to an orbit problem for a collection of proper branch ideals. |
| Reconstruction for flag simplicial sources | **PROVED** | The interval reconstructs the entire diagram; every isomorphism lifts. This includes Example 9.38(a), \(E\). |
| Two Boolean branches overlapping in a principal Boolean ideal | **PROVED** | Reconstruction holds in every rank at least three, including nontrivial overlaps. |
| Uniqueness of a lift | **PROVED** | A given interval isomorphism has at most one diagram lift, in every rank. |
| Lifting in ranks at most four | **PROVED**, computer-assisted | Complete indices are given below. Only six interval classes have index greater than one. |
| Preserving simple elements suffices for lifting | **REFUTED** | The explicit automorphism of \(\Delta\) in §2.1 preserves all simple elements but does not lift. |
| The endpoint Möbius number, or proper-part homotopy type, determines \(\rho\) | **REFUTED** | \(\Delta\) and \(V\) in §2.3 have different realization counts but the same Möbius number and homotopy type. |
| Searches in ranks five through seven | **NUMERICAL only** | No counterexample among the constructed samples, their selected subintervals, or the invariant-mismatch candidates. |
| Complete unbounded rank-five catalogue for eight and nine blocks | **OPEN** | Not completed in this work. |

Write \(P=[W,y]\), \(q:D\to P\), and \(\rho=|q^{-1}(y)|\).

## 2. Explicit examples

### 2.1. The obstruction to lifting: \(\Delta\)

Let
\[
\Delta=\bigl(\{1,3,3,3,5\},\{6,9\}\bigr).
\]
Its complete realization list is
\[
R_s=\{15,333\},\qquad R_\ell=\{135,33\}.
\]
Here a word denotes a group, not a product. These are the only realizations because a class of sum \(6\) must be \(15\) or \(33\).

The possible group sums are \(4,6,8,9\), none of which belongs to \(W\); hence the pair is reduced and sum-free.

Name the atoms
\[
a=\langle13\rangle,\quad b=\langle15\rangle,\quad
c=\langle35\rangle,\quad d=\langle33\rangle.
\]
The complete rank-two incidence table is:

| Element | Representative family | Lower covers |
|---|---|---|
| \(u\) | \(\{333\}\) | \(d\) |
| \(v\) | \(\{135\}\) | \(a,b,c\) |
| \(x_a\) | \(\{13,33\}\) | \(a,d\) |
| \(x_b\) | \(\{15,33\}\) | \(b,d\) |
| \(x_c\) | \(\{35,33\}\) | \(c,d\) |

Together with the bottom and top, this specifies the whole interval. Every proper fibre is a singleton; the top fibre consists of \(R_s,R_\ell\).

The proper branch ideals are
\[
I_s=\{0,b,d,u,x_b\},
\]
and
\[
I_\ell=\{0,a,b,c,d,v,x_a,x_b,x_c\}.
\]
The branches have respectively \(6\) and \(10\) elements.

Every permutation of \(a,b,c\), fixing \(d\), extends uniquely to an interval automorphism. Thus
\[
\operatorname{Aut}(P)\cong S_3.
\]
The ideal \(I_\ell\) is invariant under this group. Preserving \(I_s\) is equivalent to fixing \(b\). Consequently,
\[
|\operatorname{Aut}(\mathcal Q)|=2,\qquad
[\operatorname{Aut}(P):\operatorname{im}\operatorname{Aut}(\mathcal Q)]=3.
\]

In particular, exchange \(a,b\) and exchange \(x_a,x_b\), fixing the other elements. This automorphism does not lift.

It nevertheless preserves all simple elements: these are the four atoms and \(u,v\). Thus preserving simple elements alone does not solve the lifting problem.

### 2.2. Overlapping branches that are reconstructible: \(E\)

Let
\[
E=\bigl(\{1,1,3,3,5\},\{6,7\}\bigr).
\]
Its complete realization list is
\[
\{115,33\},\qquad \{133,15\}.
\]
Again, the sum-\(6\) class is either \(33\) or \(15\). The possible group sums are \(2,4,6,7\), so the pair is reduced and sum-free.

Name the atoms
\[
A=\langle11\rangle,\quad B=\langle15\rangle,\quad
C=\langle13\rangle,\quad D=\langle33\rangle.
\]
The rank-two representatives and their atom supports are
\[
\begin{array}{c|c}
\{115\}&AB\\
\{11,33\}&AD\\
\{15,33\}&BD\\
\{13,15\}&BC\\
\{133\}&CD.
\end{array}
\]
Their evaluated multisets are, respectively,
\[
(3,3,7),\ (2,5,6),\ (1,6,6),\ (3,4,6),\ (1,5,7),
\]
so they are distinct.

The source \(D\) is the face poset of two triangles
\[
ABD,\qquad BCD
\]
sharing the edge \(BD\). Its graph is \(K_4\) with the edge \(AC\) removed. The two maximal cliques recover the two realizations.

Therefore all four interval automorphisms lift:
\[
|P|=11,\qquad |D|=12,\qquad
|\operatorname{Aut}(P)|=|\operatorname{Aut}(\mathcal Q)|=4.
\]

This directly resolves the overlapping-branch example requested in target 2(c).

### 2.3. The Möbius number and homotopy type do not determine \(\rho\)

Compare \(\Delta\) with
\[
V=\bigl(\{1,1,10,10,100\},\{11,111\}\bigr).
\]
The latter has exactly one realization,
\[
\{(1,10),(1,10,100)\}.
\]
Indeed, the sum-\(11\) class must be \((1,10)\), after which the remaining class is forced.

Writing \(a=1,b=10,c=100\), its families are
\[
\varnothing;\quad ab,ac,bc;\quad
\{ab,ab\},\{ab,ac\},\{ab,bc\},\{abc\};\quad
\{ab,abc\}.
\]
Their evaluations are distinct. Thus \(V\) is value-injective and has rank numbers
\[
(1,3,4,1).
\]
Its four coatoms have respectively \(1,2,2,3\) lower covers.

For \(\Delta\), the coatom lower-cover counts are \(1,2,2,2,3\). Hence
\[
\mu_\Delta(0,1)
=-\bigl(1-4+(0+1+1+1+2)\bigr)=-2,
\]
whereas
\[
\mu_V(0,1)
=-\bigl(1-3+(0+1+1+2)\bigr)=-2.
\]

The proper-part order complexes are connected graphs:

- for \(\Delta\): \(9\) vertices and \(10\) edges;
- for \(V\): \(7\) vertices and \(8\) edges.

Contracting a spanning tree shows that both are homotopy equivalent to a wedge of two circles. Nevertheless,
\[
\rho(\Delta)=2,\qquad \rho(V)=1.
\]

These intervals are not isomorphic. This refutes only determination by the endpoint Möbius number or homotopy type alone, not Conjecture 9.39.

### 2.4. Representatives of the five exceptional rank-four classes

The following labels are used in the lifting table.

| Label | \(W\) | \(y\) | Complete realizations |
|---|---|---|---|
| \(C_1\) | \(1^3,3^3,5\) | \(2,6,9\) | \(\{11,135,33\}\), \(\{11,15,333\}\) |
| \(C_2\) | \(1,2,5^3,8,12\) | \(10,13,15\) | \(\{(1,2,12),55,58\}\), \(\{(1,12),(2,5,8),55\}\), \(\{(1,12),28,555\}\) |
| \(C_3\) | \(1^2,3^3,5,7\) | \(6,8,9\) | \(\{117,33,35\}\), \(\{135,17,33\}\), \(\{15,17,333\}\) |
| \(C_4\) | \(1^2,3^4,5\) | \(4,6,9\) | \(\{13,135,33\}\), \(\{13,15,333\}\) |
| \(C_5\) | \(1,3^5,5\) | \(6,6,9\) | \(\{135,33,33\}\), \(\{15,33,333\}\) |

All are reduced and sum-free. Their full realization lists, families, evaluations, and automorphisms were independently enumerated.

These examples include multiple coatom fibres. For instance, \(C_2\) has the nontrivial fibres
\[
\begin{array}{c|c}
Z&|q^{-1}(Z)|\\ \hline
(1,10,12,15)&2\\
(5,5,13,15)&2\\
(10,13,15)&3.
\end{array}
\]

A separated product benchmark is
\[
\bigl(\{1,3^3,5,20,20\},\{6,9,40\}\bigr).
\]
Its realizations are those of \(\Delta\), each with the additional class \((20,20)\). No small block can enter the sum-\(40\) class: all the small blocks together sum to \(15\). Thus its interval and diagram are respectively
\[
P_\Delta\times B_1,\qquad \mathcal Q_\Delta\times\operatorname{id}_{B_1}.
\]
It has the same diagram type as \(C_1\), including a double coatom fibre.

### 2.5. An abstract near-counterexample: arithmetic realizability is essential

This construction is **not an actual counterexample to Conjecture 9.39**.

Fix \(r\ge3\) and a set \(A\) of \(r+1\) vertices. Consider two simplicial complexes:

1. all proper subsets of \(A\);
2. the same complex with one \(r\)-element facet deleted, retaining its proper faces.

The second complex is still pure of dimension \(r-1\): every \((r-1)\)-element face belongs to two facets before deletion.

In each face poset, identify all facets to one top. Both quotients are the same poset:
\[
P_r=\{S\subseteq A:|S|<r\}\ \cup\ \{1\}.
\]
However, the source sizes are
\[
2^{r+1}-2,\qquad 2^{r+1}-1,
\]
and the top fibres have sizes \(r\) and \(r+1\).

Thus Boolean branches, principal Boolean pairwise intersections, and singleton proper fibres do not, as abstract poset conditions, force unique ungluing.

For \(r=3\), neither diagram can arise from a reduced sum-free pair, since Theorem 9.27 bounds the number of realizations by two. For \(r=5,6,7\), arithmetic realizability was not established. Their quotients, and products \(P_3\times B_{r-3}\), were explicit search targets; none matched the sampled actual intervals.

## 3. Statements and complete proofs

### 3.1. Lower intervals recover individual fibres

**Lemma 1.** Let \((W,y)\) be sum-free and \(x\in[W,y]\). There is a reduced sum-free pair \((C,s)\) of rank \(\operatorname{rk}(x)\) whose diagram is isomorphic to
\[
q^{-1}([W,x])\longrightarrow[W,x].
\]
Under this isomorphism, the realizations of \(s\) are exactly \(q^{-1}(x)\).

**Proof.** Let \(U\) be the submultiset of entries of \(x\) whose values occur in \(W\). By Lemma 2.5, these are exactly the unmerged entries in every representative of \(x\). Put
\[
C=W-U,\qquad s=x-U.
\]
Every representative of \(x\) partitions \(C\) into nonsingleton groups with sums \(s\). No entry of \(s\) is a value of \(W\), so this pair is reduced. Its allowed groups are allowed groups of the original pair; hence it is sum-free.

By Lemma 1.1, a family \(f\in D(W,y)\) satisfies \([f]\le x\) exactly when it packs into a representative of \(x\). Consequently,
\[
q^{-1}([W,x])=D(C,s)
\]
as family posets. Evaluation in the original pair is evaluation in \((C,s)\) followed by adjoining \(U\). Cancellation of \(U\), together with the packing description of order, gives the target order isomorphism. Finally,
\[
|C|-|s|=|W|-|x|=\operatorname{rk}(x).
\]
The top representatives are precisely the realizations. ∎

**Corollary 2.** Suppose Conjecture 9.39 holds through rank \(k\). Every isomorphism between sum-free intervals preserves the fibre sizes of elements of rank at most \(k\).

**Proof.** Restrict the isomorphism to the lower interval of such an element and apply Lemma 1. The resulting reduced pairs have rank at most \(k\), so their diagrams, and therefore their top fibres, are isomorphic. ∎

**Corollary 3 — rank five.** Every isomorphism
\[
\beta:[W,y]\longrightarrow[W',y']
\]
between reduced sum-free intervals of rank five satisfies
\[
|q^{-1}(x)|=|(q')^{-1}(\beta x)|\qquad(x<y).
\]
In particular,
\[
|D(W,y)|-\rho(W,y)
=
|D(W',y')|-\rho(W',y').
\]

**Proof.** Conjecture 9.39 holds through rank four by the supplied Theorems 9.25, 9.27 and 9.30. Apply Corollary 2 and sum over the proper elements. ∎

Thus, in rank five:

- a presentation with only a multiple top fibre cannot be isomorphic to one having a multiple proper fibre;
- different values of \(|D|\) would necessarily mean different realization counts;
- a counterexample with equal realization counts must have equal \(|D|\) and matching fibre sizes at every element.

The same conclusions hold for proper elements at the least rank of any counterexample.

### 3.2. A lift, if it exists, is unique

For a family \(f\), write \(\partial f\) for its set of lower covers in \(D\).

**Lemma 4.** In a sum-free pair, a family \(f\) is determined by
\[
\bigl(q(f),\partial f\bigr).
\]

**Proof.** Suppose \(q(f)=q(g)\) and \(\partial f=\partial g\). Lemma 2.5 gives equal contents and equal numbers of groups.

If there are no groups, both families are empty. If there is one group, equality of contents gives \(f=g\).

Otherwise both families have at least two groups. Replace each distinct value occurring in \(W\) by a distinct coordinate unit vector, retaining its multiplicity. In the universal interval with this formal bottom and a one-entry top, families are faithfully represented by their formal evaluated multisets. This interval is sum-free.

The original family poset \(D\) is a lower ideal in that universal family poset: refining a family that packs into a realization still packs into it. Therefore \(\partial f\) and \(\partial g\) are also their full lower-cover sets in the universal interval.

Both corresponding elements are non-simple. Theorem 3.3, applied to this formal sum-free interval, says that distinct non-simple elements cannot have equal lower-cover sets. Hence \(f=g\). ∎

**Theorem 5.** The projection
\[
\operatorname{Aut}(\mathcal Q)\longrightarrow\operatorname{Aut}(P)
\]
is injective. More generally, any fixed interval isomorphism has at most one diagram lift.

**Proof.** An automorphism over the identity fixes the empty family. Inductively suppose it fixes all families of smaller rank. A family and its image then have the same evaluation and the same lower covers, so Lemma 4 fixes that family too.

Two lifts of the same isomorphism differ by an automorphism over the identity. ∎

This gives an exact lifting algorithm. Process source families by increasing rank. The image of \(f\), if it exists, must be the unique \(f'\) satisfying
\[
q'(f')=\beta(q(f)),\qquad
\partial f'=\{\alpha(g):g\in\partial f\}.
\]
Reject if no candidate exists; at the end verify bijectivity. This is the independent lifting algorithm used in the computations.

### 3.3. Local lifts glue uniquely; the remaining obstruction is at the top

Let \(D^-=q^{-1}(P\setminus\{1\})\).

**Theorem 6.** Let \(\beta:P\to P'\) be an interval isomorphism.

1. It lifts to an isomorphism \(D^-\to(D')^-\) if and only if its restriction to every coatom lower interval lifts.
2. When this proper lift \(\alpha^-\) exists, a full lift exists if and only if
   \[
   \{\alpha^-(\partial R):R\text{ a realization}\}
   =
   \{\partial R':R'\text{ a realization}\}.
   \]

**Proof.** Necessity in both assertions is immediate.

For sufficiency in the first assertion, choose the lifts over coatom lower intervals. If \(x\) lies below two coatoms, their lifts restrict to lifts of the same map on the diagram over \([0,x]\). Theorem 5 makes these restrictions equal. Hence all the local lifts agree on overlaps and assemble into a bijection \(\alpha^-\). Any comparison between proper source elements occurs in a coatom lower diagram, so this bijection and its inverse preserve order.

For the second assertion, distinct realizations have distinct lower-cover sets by Lemma 4. The displayed equality therefore determines a bijection of realizations. Extend \(\alpha^-\) by that bijection. Every proper element below a realization lies below one of its lower covers, so matching lower-cover sets preserves and reflects all remaining order relations. Evaluation commutes because every realization maps to the top. ∎

**Corollary 7 — exact formulation for singleton proper fibres.** Suppose all proper fibres are singletons. Identify \(D^-\) with \(P^-=P\setminus\{1\}\), and define
\[
I_R=q(\mathcal F(R)\setminus\{R\})\subseteq P^-.
\]
Then \(D\) is recovered by adjoining one maximal element above each ideal \(I_R\). An interval isomorphism lifts exactly when it carries the collection \(\{I_R\}\) onto the corresponding collection on the other side.

**Proof.** The restricted evaluation is an order isomorphism by Lemma 1.1 and uniqueness of proper representatives. The remaining assertions follow by adjoining the realizations with their proper lower ideals. ∎

Therefore the general top-only question is precisely:

> For a fixed abstract interval \(P\), do all arithmetically realizable collections \(\{I_R\}\) lie in one \(\operatorname{Aut}(P)\)-orbit?

This is an orbit question, not a claim that the individual branch ideals are invariant under every automorphism. Example \(\Delta\) rules out the latter.

### 3.4. Reconstruction for flag simplicial sources

A simplicial complex is *flag* if its faces are exactly the cliques of its graph.

**Theorem 8.** Let two reduced sum-free pairs have rank \(r\ge3\). Assume on both sides that:

1. every proper fibre is a singleton;
2. the source family poset is the face poset, including the empty face, of a pure flag simplicial complex.

Then every interval isomorphism lifts. In particular, the interval determines the diagram and the number of realizations within this class.

**Proof.** The vertices of the complex are the atoms of the interval. Since \(r\ge3\), every rank-two face lies below the top and has a unique representative. Thus the interval recovers the graph: two atoms are adjacent exactly when some rank-two element lies above both.

Flagness reconstructs every source face as a clique of this graph. Purity says that maximal cliques have size \(r\); these are precisely the realizations.

An interval isomorphism induces a graph isomorphism and hence a face-poset isomorphism \(\alpha\). For a proper face \(f\), the elements \(\beta(q(f))\) and \(q'(\alpha(f))\) have the same atom support. Such a support determines a proper face and, by injectivity of proper evaluation, a unique proper interval element. These evaluations therefore agree. For maximal faces they both equal the top. Thus \((\alpha,\beta)\) is a diagram isomorphism. ∎

This is a theorem within the stated class. It does not assert that an arbitrary presentation of the same interval must have a flag source.

**Corollary 9 — two overlapping Boolean branches.** Suppose \(D\) is obtained by gluing two copies of \(B_r\) along a common principal ideal \(B_k\), where
\[
r\ge3,\qquad 0\le k<r,
\]
and evaluation identifies only the two maxima. Then every interval isomorphism between two such presentations lifts.

Moreover,
\[
|P|=2^{r+1}-2^k-1,
\qquad
|P_j|=2\binom rj-\binom kj\quad(0\le j<r).
\]

**Proof.** This source is the face poset of two \(r\)-vertex simplices sharing exactly \(k\) vertices. A clique cannot contain both a vertex exclusive to the first simplex and one exclusive to the second, since those vertices are not adjacent. Hence the complex is flag. Apply Theorem 8.

The formulas follow by inclusion-exclusion, followed by identification of the two maxima. ∎

The case \(k=0\) gives isolated Boolean branches. Example \(E\) is \(r=3,k=2\), so this genuinely includes overlapping branches.

### 3.5. Complete lifting classification through rank four

Here is the index for **every** interval class: the six classes in the first table have the displayed index; every other class has index one.

| Rank | Class | Rank numbers | \(|D|\) | \(\rho\) | \(|\operatorname{Aut}(P)|\) | \(|\operatorname{Aut}(\mathcal Q)|\) | Index |
|---|---|---|---:|---:|---:|---:|---:|
| 3 | \(\Delta\) | \(1,4,5,1\) | 12 | 2 | 6 | 2 | 3 |
| 4 | \(C_1\) | \(1,5,9,6,1\) | 24 | 2 | 6 | 2 | 3 |
| 4 | \(C_2\) | \(1,7,14,9,1\) | 36 | 3 | 4 | 2 | 2 |
| 4 | \(C_3\) | \(1,6,12,8,1\) | 32 | 3 | 2 | 1 | 2 |
| 4 | \(C_4\) | \(1,4,8,6,1\) | 22 | 2 | 2 | 1 | 2 |
| 4 | \(C_5\) | \(1,4,6,5,1\) | 19 | 2 | 6 | 2 | 3 |

Equivalently:

| Rank | Classes of index 1 | Classes of index 2 | Classes of index 3 |
|---|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 3 | 0 | 0 |
| 3 | 14 | 0 | 1 |
| 4 | 158 | 3 | 2 |

The rank-zero diagram is trivial and also has index one.

There is a useful concrete criterion behind this table.

Whenever \(z\) has rank three and \([0,z]\) has type \(\Delta\), its restricted diagram has branches of sizes \(6\) and \(10\). In the smaller branch, one atom lies below one coatom and the other lies below two. Mark the former atom and call its image in the interval \(\delta(z)\). In §2.1 this is \(b\).

**Theorem 10 — computer-assisted.** For reduced sum-free intervals of rank at most four, an isomorphism \(\beta\) lifts if and only if
\[
\beta(\delta(z))=\delta'(\beta z)
\]
for every rank-three element \(z\) whose lower interval has type \(\Delta\).

**Proof.** In rank three the assertion follows from §2.1 and the complete lifting table: all other classes have index one.

In rank four, Theorem 6 and the rank-three assertion show that the condition is equivalent to existence of a proper lift. The finite calculation found, in every one of the 163 rank-four classes, that every automorphism with a proper lift also has a full lift.

To transfer this calculation from the representative of a class to arbitrary presentations, use the diagram isomorphisms supplied by Theorems 9.25 and 9.30. Conjugation transports both lifting and the marked-atom condition. Likewise, composing an arbitrary isomorphism between two presentations with one known diagram isomorphism reduces the assertion to an automorphism. Thus the representative calculations prove the stated result for all values. ∎

The finite assertion was checked by enumerating all interval automorphisms and testing full and proper lifts separately. There were \(4,535\) interval automorphisms across the 182 representatives and \(4,519\) full lifts. The only class where a proper lift failed to extend was the rank-three class \(\Delta\), not a rank-four class.

**Corollary 11 — rank-five proper diagrams.** For rank-five pairs, an interval isomorphism has a lift on \(D^-\) if and only if it preserves all the marks \(\delta(z)\) just defined.

**Proof.** Apply Theorem 10 to each rank-four coatom lower interval, then apply Theorem 6. The restricted marks agree with the marks of the original diagram by Lemma 1. ∎

Thus a rank-five counterexample with matching fibre sizes could still involve incompatible configurations of these marks. Fibre sizes alone do not encode this information.

The marks are not a canonical selection from the bare interval: \(\Delta\) has three symmetric possible choices. What is needed for “some isomorphism lifts” is uniqueness of the realizable marking configuration up to automorphism. Preserving simple elements does not impose that condition.

### 3.6. One-entry tops

**Proposition 12.** If a reduced sum-free interval has a presentation with a one-entry top, then every isomorphic reduced sum-free presentation has exactly one realization.

**Proof.** Such an interval is \(U(W)\). If the other top is simple, its only realization is the whole bottom multiset. If it is non-simple, Theorem 4.1 says that both intervals are value-injective. The other presentation again has one realization. ∎

**Theorem 13 — rank five, computer-assisted.** If a reduced sum-free rank-five interval has a one-entry top, every isomorphism to another reduced sum-free interval lifts.

**Proof.** If the other top is non-simple, Theorem 4.1 makes both diagrams identity diagrams, so every isomorphism lifts.

Otherwise both tops have one entry and both bottoms have six blocks. Every coatom lower interval reduces, by Lemma 1, to a rank-four pair with at most six blocks.

None of these lower intervals can belong to the five exceptional rank-four classes: each exceptional class is non-value-injective and has seven blocks. Theorems 9.30 and 9.32 imply that the number of blocks is constant among reduced non-value-injective presentations of the same rank-four interval class.

Consequently every coatom restriction lifts. Theorem 6 supplies the proper lift. Each full source has a single maximal realization, above its entire proper source. Adjoining these unique maxima extends the proper lift to the full diagram. ∎

This proof has no bound on values and applies to vector values as well as scalar values.

## 4. Computations, ranges, counts, and commands

All programs used only the Python standard library. Computational jobs ran one at a time.

### 4.1. Complete low-rank lifting calculation

Commands:
```sh
python3 limited.py automorphisms.py > automorphisms.log 2>&1
python3 limited.py independent_lifts.py > independent-lifts.log 2>&1
python3 limited.py examples.py > examples.log 2>&1
```

The first program used the supplied complete class representatives:

- 19 classes in ranks one through three;
- 163 classes in rank four.

For every interval automorphism, it tested a two-coloured directed graph encoding both posets and evaluation, with the action on the target forced.

The second implementation independently enumerated multiset partitions and packing from labelled set partitions. It constructed both cover graphs and used the bottom-up criterion of Lemma 4 to test lifts. It also tested proper lifts separately.

Results:
```text
SUMMARY 182 classes agree; every tested lift is unique
AUTOMORPHISMS 4535 LIFTS 4519
RANK4_NO_ADDITIONAL_TOP_OBSTRUCTION 163
```

The initial slower independent run was interrupted and replaced by the completed run with exact graph-search pruning. Its time is included in the resource accounting; its partial output is not used as evidence.

The full per-class tables are in `automorphisms.json` and `independent-lifts.json`. `examples.json` contains the complete realization lists and nontrivial fibres of the nine explicit numerical examples checked.

### 4.2. Constructed and randomized attacks

Command:
```sh
python3 limited.py attack.py 600 > attack.log 2>&1
```

The random seed was `281939`; the completed run recorded `374083` loop iterations.

The construction families included:

- extensions of \(\Delta\), \(E\), and exceptional rank-four examples by additional pair classes;
- adding a block to a top class;
- combinations of cores with overlapping value sets;
- the isolated Boolean-branch example used as a higher-rank seed;
- random multiset partitions using small repeated palettes.

The main target ranges were:

| Rank | Number of blocks | Distinct enriched types encountered |
|---|---|---:|
| 5 | 7–10 | 8,234 |
| 6 | 8–12 | 14,573 |
| 7 | 9–14 | 19,788 |

Bottom values were between \(1\) and \(35\). These were samples, **not exhaustive censuses of those boxes**.

Including six seed types of ranks three and four, the output was:
```text
attempts: 374090
admissible_pairs: 74539
types: 42601
interval_classes: 12117
interval_iso_tests: 30484
diagram_iso_tests: 30484
counterexamples: 0
```

There were \(42,595\) target-rank types. Across all encountered types, \(5,191\) had at least three realizations and \(15,788\) had a multiple proper fibre.

Deduplication used the full enriched description: bottom multiplicities, realizations, and all nontrivial evaluation fibres. Classification of different enriched types used actual interval and diagram isomorphism tests.

### 4.3. Lower and upper intervals

Command:
```sh
python3 limited.py subinterval_attack.py > subintervals.log 2>&1
```

The program selected 119 rank-seven representatives, emphasizing large realization counts and also including a random sample. It examined lower intervals of ranks five and six and upper intervals above elements of ranks one and two. Fixed unmerged blocks were cancelled; upper intervals failing sum-freeness were rejected.

Output:
```text
sources_processed: 119
lower_attempts: 11363
lower_sumfree: 11363
upper_attempts: 9331
upper_sumfree: 4764
new_types: 11346
rank_5: 9159
rank_6: 2187
interval_iso_tests: 10113
diagram_iso_tests: 10113
new_classes: 1233
bad: 0
```

Here `new_types` means distinct enriched types encountered in this subinterval pass; they need not be new relative to the main pass.

The combined archive had:
```text
COMBINED_INTERVAL_CLASSES 13350
BY_RANK {3: 2, 4: 4, 5: 1245, 7: 8508, 6: 3591}
MAX_REALIZATIONS 15
MAX_PROPER_FIBER 12
```

The family cap was 2,500 in both construction passes. No candidate hit it.

### 4.4. Every invariant-mismatch candidate was tested

Command:
```sh
python3 limited.py audit_candidates.py > candidate-audit.log 2>&1
```

For the combined 13,350 interval representatives, this compared every pair having equal rank numbers but different diagram invariants
\[
\left(\rho,\ |D|,\ \text{rank-by-fibre-size histogram}\right).
\]

Output:
```text
representatives: 13350
different_invariant_equal_profile_pairs: 3093
counterexamples: 0
```

Every one of these 3,093 candidates received an exact directed-cover-graph isomorphism test. Colour refinement was used for rejection and pruning, never for accepting an isomorphism.

### 4.5. Explicit ambiguous-gluing targets

Command:
```sh
python3 limited.py toy_gluings.py > toy-gluings.log 2>&1
```

The targets were \(P_r\) from §2.5 and \(P_3\times B_{r-3}\), for \(r=5,6,7\).

There were:
```text
equal_profile_iso_tests: 19
matches: []
```

Thus none of the equal-rank-profile candidates was actually isomorphic to a target. This does not prove that these targets have no sum-free realization outside the sample.

### 4.6. Final verification and resources

Commands:
```sh
python3 limited.py final_checks.py > final-checks.log 2>&1
python3 resource_report.py
```

The final checks verified actual isomorphisms between all 182 representatives used by the two lifting implementations, checked the flag reconstruction of \(E\), and checked the abstract quotient examples. They ended with:
```text
FINAL_CHECKS_PASS
```

Recorded resources, including the interrupted preliminary run:
```text
total_recorded_seconds: 823.055
longest_seconds: 600.613
maxrss_bytes: 2589900800
including_30_second_inspection_allowance: 853.055
```

All computational jobs were below 20 minutes and 4 GB, and the total was below 150 minutes.

The searches do not complete the unbounded eight- or nine-block rank-five catalogue. No claim of exhaustive rank-five verification is made.

## 5. What I would try next

1. **Search for incompatible rank-five marking configurations.** For a fixed interval \(P\), each rank-three \(\Delta\)-type lower interval has three possible distinguished atoms. The rank-four catalogue imposes compatibility constraints on these choices. Enumerate their \(\operatorname{Aut}(P)\)-orbits, then ask which orbits admit actual numerical presentations. Two realizable orbits would already obstruct isomorphism of the proper diagrams.

2. **Attack arithmetic realizability of different top-ideal collections.** In the singleton-proper-fibre case, the exact target is two realizable collections \(\{I_R\}\) in different automorphism orbits. The deleted-facet constructions of §2.5 give explicit abstract candidates. Proving that sum-freeness excludes them would also identify a substantive missing reconstruction principle.

3. **Complete the eight- and nine-block relation-type enumeration while retaining full fibre data.** Realization lists alone are insufficient. The useful output is the entire enriched type, followed by the marked-proper-diagram and top-boundary tests above.

The unresolved alternatives are now precise: a rank-five counterexample must evade pointwise fibre reconstruction through a different realization count, incompatible proper-diagram markings, or a different orbit of realizable top boundaries.