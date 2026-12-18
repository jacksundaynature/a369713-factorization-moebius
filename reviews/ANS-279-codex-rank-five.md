# REQ-279 — Rank five: explicit counterexamples to Conjecture 9.22

**Conjecture 9.22 is false in rank five.** In particular, the two nine-block pairs \(B_{9a}\) and \(B_{9b}\) below have values in \(1,\ldots,10\), isomorphic intervals, and are not equivalent under \(\sim\). Their full quotient diagrams \(\mathcal Q\) are also isomorphic.

The non-equivalence proof is by hand and does not depend on the completeness of a computational search. Rank five is minimal, using the supplied results for ranks at most four.

## 1. Status summary

| Item | Status | Result |
|---|---|---|
| Rank-five analogue of Theorem 9.30(1–2) | **PROVED** | Record all nontrivial fibers in ranks three **and four**, together with multiplicities and realizations. These data determine \(D\to[W,y]\). |
| Enumeration without a value bound | **PROVED** | A finite exact relation-space enumeration is complete; proof below. |
| Complete enumeration for \(|W|=6\) | **PROVED, computer-assisted** | 6,661 enriched types; 1,216 interval isomorphism classes. |
| Complete enumeration for \(|W|=7\) | **PROVED, computer-assisted** | 32,228 enriched types; 2,395 classes. |
| Complete enumeration for \(|W|=10\) | **PROVED, computer-assisted** | 222,331 enriched types; 231 classes. |
| Complete unbounded enumeration for \(|W|=8,9\) | **OPEN** | Pilots only; exact completed prefixes are reported below. |
| Exhaustive bounded enumeration for \(|W|=8,9\) | **NUMERICAL only outside the stated range** | Both completed for values \(1,\ldots,10\), and independently recounted. |
| Conjecture 9.22 in rank five | **REFUTED with explicit examples** | Three isomorphism classes contain respectively two, three, and two inequivalent presentations listed below. |
| Sharpness of Proposition 9.31 | **PROVED** | A non-value-injective separated example exists in rank five with eight blocks. |
| Rank-five extension of Proposition 9.32 | **REFUTED with explicit example** | A legal replacement connects non-value-injective presentations with eight and nine blocks and different \(|M|\). |
| Sufficiency of the invariant \(\mathcal Q\) | **REFUTED with explicit examples** | Within each counterexample class, the full quotient diagrams are isomorphic although the presentations are not equivalent. |

The combined examined collection contains **360,714 enriched types**, **6,615 interval isomorphism classes**, and **6,619 certified-move components**. Exactly **three** of these isomorphism classes are disconnected by the certified moves. The proof below shows that these disconnections are genuine.

The statements about complete finite classifications are computer-assisted, not formalized proofs. The bounded results do not establish completeness for unrestricted eight- or nine-block pairs.

## 2. All disconnected classes, with complete realizations

Write \(B_j\) for the Boolean lattice of rank \(j\), and \(C_3\) for the three-element chain. Put
\[
X=C_3\times B_3,\qquad Y=B_5.
\]
For bounded posets \(S,T\), let \(H(S,T)\) identify their bottoms and identify their tops, with no other identifications or cross-comparabilities.

In the displays below, each parenthesized group is a multiset. Repeated groups are written explicitly. **Each displayed pair has exactly the two realizations listed.**

### Class A: \(H(X,X)\)

**\(A_9\):**
```text
W  = (1,1,3,3,4,7,7,9,9)
y  = (6,10,10,18)

R1 = ((1,1,4), (3,7), (3,7), (9,9))
R2 = ((1,9), (1,9), (3,3), (4,7,7))
```

**\(A_{10}\):**
```text
W  = (1,3,3,5,7,7,9,9,13,13)
y  = (6,14,16,16,18)

R1 = ((1,5), (3,13), (3,13), (7,7), (9,9))
R2 = ((1,13), (3,3), (5,13), (7,9), (7,9))
```

Their intervals are isomorphic, but \(A_9\not\sim A_{10}\).

### Class B: \(H(X,Y)\)

**\(B_{9a}\):**
```text
W  = (1,1,3,3,4,7,8,8,10)
y  = (6,11,11,17)

R1 = ((1,1,4), (3,8), (3,8), (7,10))
R2 = ((1,8,8), (1,10), (3,3), (4,7))
```

**\(B_{9b}\):**
```text
W  = (2,3,4,4,6,6,6,7,7)
y  = (8,9,10,18)

R1 = ((2,6), (3,6), (4,6), (4,7,7))
R2 = ((2,7), (3,7), (4,4), (6,6,6))
```

**\(B_{10}\):**
```text
W  = (1,3,3,5,5,7,7,9,9,11)
y  = (6,8,14,14,18)

R1 = ((1,5), (3,5), (3,11), (7,7), (9,9))
R2 = ((1,7), (3,3), (5,9), (5,9), (7,11))
```

The three intervals are pairwise isomorphic. The three presentations are pairwise inequivalent under \(\sim\).

Thus \(B_{9a},B_{9b}\) give a counterexample with the **same block count**, entirely within the bounded census \(1,\ldots,10\).

### Class C: \(H(Y,Y)\)

**\(C_9\):**
```text
W  = (1,2,3,3,5,7,7,8,8)
y  = (6,9,10,19)

R1 = ((1,5), (2,7), (3,7), (3,8,8))
R2 = ((1,8), (2,8), (3,3), (5,7,7))
```

**\(C_{10}\):**
```text
W  = (1,3,3,5,5,7,7,9,9,11)
y  = (6,8,12,16,18)

R1 = ((1,5), (3,5), (3,9), (7,9), (7,11))
R2 = ((1,7), (3,3), (5,7), (5,11), (9,9))
```

Their intervals are isomorphic, but \(C_9\not\sim C_{10}\).

### Rank numbers and component sizes

Every pair is reduced, sum-free, of rank five, and has \(\rho=2\).

| Class | Rank numbers, from rank 0 through 5 | \(|[W,y]|\) | \(|D|\) |
|---|---|---:|---:|
| A | \((1,8,14,14,8,1)\) | 46 | 47 |
| B | \((1,9,17,17,9,1)\) | 54 | 55 |
| C | \((1,10,20,20,10,1)\) | 62 | 63 |

The following counts concern the **examined enriched types**, not all unbounded nine-block types.

| Representative | \(|M|\) | Examined types in its certified component |
|---|---:|---:|
| \(A_9\) | 10 | 3 |
| \(A_{10}\) | 8 | 6 |
| \(B_{9a}\) | 11 | 3 |
| \(B_{9b}\) | 11 | 15 |
| \(B_{10}\) | 9 | 203 |
| \(C_9\) | 12 | 37 |
| \(C_{10}\) | 10 | 21,180 |

Consequently the three disconnected classes contain respectively **9**, **221**, and **21,217** examined types. Every member of each listed component has a certified connection to its displayed representative.

The full machine-readable listing of every examined member, including \(W,y\), realizations, rank numbers, and component, is in `report-data.json` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`). The seven smaller representatives and explicit interval-isomorphism maps are in `small-counterexamples.json` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`).

### What was tried

For all seven representatives, the programs reconstructed the complete realizations and families, built the actual cover graphs, and checked:

- interval isomorphisms within each class;
- local gluings against Definition 1.2;
- forward and inverse legal replacements;
- every binary splitting satisfying (P1) and (P2);
- isomorphism of the full quotient diagrams \(\mathcal Q\).

None has a positive-rank (P1)/(P2) splitting or a legal replacement in either direction. Six have no forward candidate of the required shape. For \(B_{9b}\), the candidate \(6^3\) has
\[
(C1,C2,C3)=(\mathrm{false},\mathrm{false},\mathrm{true}),
\]
so it is not separated.

These negative computational findings are supplemented by the following proof, which excludes paths through presentations outside the census.

## 3. Statements and complete proofs

### 3.1. Proof of the counterexamples

#### Complete realization lists and sum-freeness

For the nine-block examples, reducedness and \(|y|=4\) force one triple and three pairs. For the ten-block examples, all five classes are pairs.

The realization lists can therefore be checked by the following short case divisions.

- For \(A_9\), the class of sum \(6\) is either \((1,1,4)\) or \((3,3)\). The first choice forces the two \((3,7)\) classes and \((9,9)\). The second forces the two \((1,9)\) classes and \((4,7,7)\).
- For \(B_{9a}\), the class of sum \(6\) is again \((1,1,4)\) or \((3,3)\). The first forces \((3,8),(3,8),(7,10)\). In the second case, the two classes of sum \(11\) are \((1,10),(4,7)\), leaving \((1,8,8)\). No available triple sums to \(11\).
- For \(B_{9b}\), the class of sum \(8\) is \((2,6)\) or \((4,4)\). The first forces \((3,6),(4,6),(4,7,7)\). The second forces \((6,6,6)\), followed by \((2,7),(3,7)\).
- For \(C_9\), a class of sum \(6\) is \((1,5),(3,3)\), or \((1,2,3)\). The last choice leaves no class of sum \(9\). After \((1,5)\), the classes of sums \(9,10\) are \((2,7),(3,7)\), leaving \((3,8,8)\). After \((3,3)\), choosing \((2,7)\) for sum \(9\) leaves no class of sum \(10\); hence \((1,8),(2,8)\) are forced, leaving \((5,7,7)\).
- For \(A_{10}\), the pair of sum \(6\) is \((1,5)\) or \((3,3)\). The first forces \((7,7),(9,9)\) and two \((3,13)\) pairs. The second forces two \((7,9)\) pairs, then \((1,13),(5,13)\).
- For \(B_{10}\) and \(C_{10}\), the pair of sum \(6\) is \((1,5)\) or \((3,3)\). The pair of sum \(8\) is respectively \((3,5)\) or \((1,7)\); the remaining pairs are then forced by their displayed sums.

The ten-block bottoms contain only odd values, and every admissible group is a pair, so sum-freeness follows immediately.

For the nine-block examples, all admissible-group sums are:

| Pair | Set of admissible-group sums |
|---|---|
| \(A_9\) | \(\{2,5,6,10,11,14,18\}\) |
| \(B_{9a}\) | \(\{2,5,6,9,11,16,17\}\) |
| \(B_{9b}\) | \(\{8,9,10,11,12,14,18\}\) |
| \(C_9\) | \(\{6,9,10,11,12,14,16,19\}\) |

Each set is disjoint from its bottom \(W\). Thus all seven pairs are sum-free. Their displayed \(W,y\) also have disjoint supports, so they are reduced.

#### The only nontrivial fiber is the top fiber

Call the families packing into \(R_i\) branch \(i\).

Within every branch, evaluation is injective. Its group sums determine the family, except that in the second branch of \(B_{9a}\), the groups \((1,10)\) and \((4,7)\) both sum to \(11\). Their multiplicities are nevertheless determined by the content coordinates \(10\) and \(4\).

For equivalent families from different branches, sum-freeness gives equality of contents and equality of the multisets of group sums. Only sums occurring in both branches can therefore occur.

For the nine-block examples, the resulting equations are as follows.

- **\(A_9\).** The common sums are \(6,10,18\). Let their multiplicities be \(a,b,c\). Comparing content coordinates \(4\) and \(1\) gives
  \[
  a=c,\qquad b=2a.
  \]
  Since \(a,c\le1\) and \(b\le2\), the families are either both empty or both full realizations.
- **\(B_{9a}\).** In the first branch let \(a,b,c\) count sums \(6,11,17\). In the second branch, let \(d,e\) count \((1,10),(4,7)\); its other groups have multiplicities \(a,c\). Then \(b=d+e\). Coordinates \(4,7,10\) give
  \[
  a=e=c=d,\qquad b=2a.
  \]
  Again only the empty and full solutions occur.
- **\(B_{9b}\).** Let \(a,b,c,d\) count common sums \(8,9,10,18\). Coordinates \(2,3,7\) give
  \[
  a=b=c,\qquad 2d=b+c.
  \]
  All four counts are zero or all are one.
- **\(C_9\).** Let \(a,b,c,d\) count common sums \(6,9,10,19\). Coordinates \(1,2,5\) give
  \[
  a=b=c=d.
  \]
  Only the empty and full solutions occur.

For a pair-only presentation, equivalent families \(f,g\) have a common complement to realizations: choose \(h\) with \(f+h\) a realization. Equality of contents and sums makes \(g+h\) a realization too. In each displayed ten-block pair, the two realizations have no group in common. Thus, if \(f\ne g\), their common complement \(h\) is empty and \(f,g\) are the two full realizations.

Hence every proper fiber is a singleton, while the top has exactly two representatives.

#### The exact interval orders

In every example, the two branches have disjoint admissible-group sets. A nonempty family from one branch cannot pack into a proper family from the other: one of its groups would then belong to both admissible-group sets. Thus there are no cross-branch proper comparabilities.

Within a branch:

- a triple \(aab\), \(a\ne b\), gives \(B_2\);
- a triple \(aaa\) gives \(C_3\);
- two occurrences of the same pair give \(C_3\);
- each other distinct pair gives \(B_1\).

The admissible-group sets of these factors within a branch are disjoint, so these are actual product decompositions of the packing posets.

It follows that the branch posets are:

| Presentations | Two branch posets |
|---|---|
| \(A_9,A_{10}\) | \(X,X\) |
| \(B_{9a},B_{9b},B_{10}\) | \(X,Y\), possibly in reversed order |
| \(C_9,C_{10}\) | \(Y,Y\) |

This proves the asserted interval isomorphisms, rather than merely equality of rank numbers.

The rank polynomials are
\[
\begin{aligned}
A &: 2(1+t+t^2)(1+t)^3-1-t^5,\\
B &: (1+t+t^2)(1+t)^3+(1+t)^5-1-t^5,\\
C &: 2(1+t)^5-1-t^5.
\end{aligned}
\]
They give exactly the profiles in Section 2.

Moreover, \(D\) consists of the two branch posets with only their bottoms identified; the quotient additionally identifies their tops. Therefore the **full quotient diagrams** \(\mathcal Q\) are isomorphic within each class.

#### No sequence of moves can connect the displayed presentations

First, a nontrivial product of bounded graded positive-rank posets of total rank five has connected proper-part comparability graph.

To see this, write the product as \(S\times T\). At least one factor, say \(S\), has an internal element \(a\). Every proper nonzero \((x,y)\) with \(x\ne0\) connects through \((x,0)\) to \((1,0)\). Every \((0,y)\), \(y\ne0\), connects to \((0,1)\). The path
\[
(0,1)\le(a,1)\ge(a,0)\le(1,0)
\]
lies in the proper part and joins these two sets. More factors can be grouped into two.

Each of \(H(X,X),H(X,Y),H(Y,Y)\) has disconnected proper part. Consequently none is a nontrivial product, and none can admit a positive-rank splitting by Proposition 2.6—even after passing to an isomorphic presentation.

Now start at any of the seven displayed pairs and apply any sequence of local gluings. Definition 1.2(b) preserves the two realizations and the fact that they have no common group. Definition 1.2(c) preserves non-value-injectivity. Therefore:

1. A forward replacement cannot occur: (C1) requires a class common to every realization.
2. An inverse replacement cannot occur: at the target of a legal forward replacement, (C3) requires common classes \(u^2\) and \(u^{k-1}v^\varepsilon\).
3. A positive-rank splitting cannot occur, by product indecomposability.
4. A value-injective normalization cannot occur in either direction.

Thus a path under \(\sim\) starting at one of these single pairs can use only local gluings. Trivial rank-zero factors do not change this conclusion. Local gluings compose, so it remains to exclude a direct one.

The \(|M|\) values in Section 2 exclude every displayed cross-block gluing. To separate \(B_{9a}\) from \(B_{9b}\), consider simple rank-two elements. Their lower intervals have atom-count multisets
\[
B_{9a}:\ (2,2),\qquad B_{9b}:\ (1,2).
\]
Indeed, both triples of \(B_{9a}\) have shape \(aab\), whereas \(B_{9b}\) has one \(aab\) triple and one \(aaa\) triple. A local gluing preserves simple elements and their lower intervals, so these presentations cannot be locally glued.

All claimed non-equivalences follow. \(\square\)

### 3.2. Rank-five fibers and enriched types

**Proposition.** Let \((W,y)\) be reduced and sum-free of rank five.

1. Then \(6\le |W|\le10\), and the possible realization shapes are
   \[
   (6),\ (5,2),\ (4,3),\ (4,2,2),\ (3,3,2),\
   (3,2,2,2),\ (2,2,2,2,2).
   \]
2. Fibers in ranks zero through two are singletons. A rank-three fiber has at most two members, and a rank-four fiber has at most four members. The top fiber is the realization set.
3. The ordered color multiplicities, all realizations, and all nontrivial fibers in ranks three and four determine \(D\to[W,y]\). Equal enriched types give a local gluing.

**Proof.** Write \(m=|y|\). Reducedness excludes singleton realization classes, so
\[
|W|=m+5\ge2m.
\]
This gives the block-count bounds and the seven shapes.

For a family \(f\), sum-freeness shows that its evaluation determines both \(C(f)\) and the multiset \(\sigma(f)\) of group sums. Its fiber is precisely the realization set of
\[
(C(f),\sigma(f)).
\]
Every alternative realization of this smaller pair extends to a realization of the original top: use the prescribed-representative assertion of Lemma 1.1. The smaller pair is reduced and sum-free, and its rank is the rank of \(f\).

The rank-at-most-three theorem and the complete rank-four catalogue therefore give the fiber bounds.

The realizations determine \(M\), the families \(D\), and the packing order. The recorded proper fibers, the singleton low-rank fibers, and the top fiber determine the evaluation equivalence. Lemma 1.1 then determines the quotient order and quotient map.

A color-renaming map between equal enriched types preserves packing into every group, the realization set, and evaluation equivalence. These are exactly Definition 1.2(a), (b), and (c). \(\square\)

The rank-four fiber data cannot be omitted. Consider
\[
\begin{aligned}
P&=((10,14,18,19,25,100),(186)),\\
P'&=((10,14,18,19,26,100),(187)).
\end{aligned}
\]
Both have six different colors, one realization consisting of the whole bottom, and no nontrivial rank-three fiber. Their rank numbers are respectively
\[
(1,15,65,90,30,1),\qquad(1,15,65,90,31,1).
\]
For \(P\), the only nontrivial fiber is
\[
\begin{aligned}
&((10,14,19),(18,25,100)),\\
&((10,14,19,100),(18,25)),
\end{aligned}
\]
both evaluating to \((43,143)\).

Here the only nontrivial subset-sum relation among the first five values is
\[
10+14+19=18+25.
\]
Since \(100\) exceeds their total, a relation involving it must have \(100\) on both sides. Equality of family contents then gives exactly the displayed fiber; without assigning \(100\) to opposite sides, exchanging the two equal-sum subsets gives the same unordered family. For \(P'\), there is no nontrivial subset-sum relation: pair sums are distinct, the total of the first five values is odd, and a triple exceeds every singleton. Both packing sets have the \(203\) partitions of six distinct objects. Thus the displayed profiles follow from the Stirling numbers, with exactly one identification for \(P\).

### 3.3. Completeness of the unbounded enumeration

**Theorem.** The enriched types in the preceding proposition admit a finite enumeration using exact rational linear algebra, without an upper bound on numerical values.

**Proof.** First replace vector-valued colors by positive scalar integers using a sufficiently large-base linear functional. There are only finitely many relevant bounded subset sums, so the functional can preserve every equality and inequality among them.

Fix ordered distinct colors
\[
0<x_0<\cdots<x_{d-1},
\]
their multiplicities, and one abstract top realization \(e\).

For every prospective realization \(h\), enumerate matchings between the classes of \(h\) and \(e\), imposing equality of matched sums. For a prospective proper fiber, use families with equal abstract content and equal numbers of groups, and likewise match their sums.

Every equation is a homogeneous integer row whose coefficients are bounded in absolute value by \(|W|\). There are finitely many such rows, and hence finitely many rational row spaces generated by them.

For each row space \(V\), test exactly whether
\[
V^\perp\cap\{0<x_0<\cdots<x_{d-1}\}
\]
is nonempty. This is a rational linear feasibility problem. In the implementation, write the successive positive differences as \(1+s_i\), \(s_i\ge0\), after scaling, and solve the resulting phase-I problem with exact rational arithmetic.

A feasible space has an integer point with exactly its forced relevant equalities. To construct one, take a positive ordered integer \(q\in V^\perp\), and an integer basis \(b_i\) of \(V^\perp\). For sufficiently large \(K_i\), the vectors
\[
q,\quad K_iq+b_i
\]
are positive and ordered and span \(V^\perp\). Combine them with coefficients \(1,B,B^2,\ldots\), where \(B\) exceeds twice the maximum absolute dot product of a relevant bounded row with one of these vectors. Leading-term domination shows that a relevant row vanishes on the resulting integer point exactly when it belongs to \(V\).

It remains to justify the incremental traversal used by the program. Fix any target pair. Starting from \(V=0\), adjoin systems for its missing realizations. Every intermediate space is contained in the target’s relation space. Its generic witness therefore cannot introduce a realization or a reducedness/sum-freeness violation absent from the target.

Once all target realizations are present, every target family is available. Adjoin systems for all its nontrivial rank-three and rank-four fibers. Again no unwanted relation can be forced, because all adjoined equations hold at the target. The resulting witness has exactly the target enriched type.

This gives a finite path to every possible type. \(\square\)

The implemented reductions preserve this argument:

- Common groups are canceled before matching sums.
- A residual collision of rank at most two is omitted, because no such collision can occur in a sum-free target.
- Individually infeasible matching equations are omitted.
- Exact row reduction identifies equal spaces.
- Within one multiplicity pattern, states with the same relation space and top are reused. At a generic witness, equality of the two tops means their matching equations are already forced by the space, so either base gives the same possible extensions.

There is an additional simplification for ten blocks. Every family is a submultiset of a realization, and
\[
f\approx g
\quad\Longleftrightarrow\quad
\text{there is }h\text{ such that }f+h,\ g+h\text{ are realizations}.
\]
The forward implication follows by appending a complement of \(f\); the reverse follows by cancellation. Thus the realization set already determines every proper fiber in this case, and no separate proper-fiber equations are needed.

### 3.4. The exact obstruction behind Proposition 9.31

**Proposition.** Suppose \(G=u^kv^\varepsilon\), with \(k\in\{3,4\}\), satisfies (C1) and (C2) in a reduced sum-free pair \(P=(W,y)\). Put
\[
P_0=(W-G,\ y-\{\sigma(G)\}).
\]
Then
\[
P\text{ is value-injective}
\quad\Longleftrightarrow\quad
P_0\text{ is value-injective}.
\]
Consequently a non-value-injective example requires
\[
r\ge k+\varepsilon+2.
\]

**Proof.** By (C1), the realizations are exactly \(\{G\}+R\), where \(R\) runs over the realizations of \(P_0\).

Distinct groups of type \(G\) have distinct sums. A collision between \(u^a\) and \(u^bv\) would give \(v=ju\); \(j=1\) contradicts \(u\ne v\), and \(j\ge2\) contradicts sum-freeness. Positivity excludes the remaining possibilities.

By (C2), equivalent families consequently have the same subfamily of type-\(G\) groups. Cancel that common subfamily. In a prescribed packing, the remaining family has the form
\[
a\in D(P_0),
\]
or, when \(\varepsilon=1\), the form \(\{uv\}+a\) with \(a\in D(P_0)\).

In the first case, every equivalent remaining family has the same content contained in \(W-G\) and the same evaluation in \(P_0\). Lemma 1.1 extends it to the remainder top, so it belongs to \(D(P_0)\).

In the second case, if the equivalent family also contains \(uv\), cancel it and use the first case. Otherwise choose one of its groups \(H\) with sum \(u+v\). The unused content contains \(k-1\) copies of \(u\). Merge those copies with \(H\). This forms a class
\[
H+u^{k-1}
\]
of sum \(\sigma(G)\). The other groups and remaining singletons have the remainder evaluation represented by \(a\), and hence merge to the remainder top. We have constructed a realization of \(y\) with a class different from \(G\) containing at least two copies of \(u\), contradicting (C1).

Thus every nontrivial fiber reduces to one in \(P_0\). Conversely, every nontrivial remainder fiber embeds in \(D(P)\).

The remainder rank is \(r-k-\varepsilon+1\). Since ranks at most two are value-injective, noninjectivity requires this rank to be at least three. \(\square\)

The bounds are attained for all four choices:

| \(k\) | \(\varepsilon\) | Minimum rank |
|---:|---:|---:|
| 3 | 0 | 5 |
| 3 | 1 | 6 |
| 4 | 0 | 6 |
| 4 | 1 | 7 |

A uniform witness is
\[
W=\{1^k,10^\varepsilon,100,101^3,102\},
\qquad
y=\{k+10\varepsilon,202,303\}.
\]
The small top entry forces \(G=1^k10^\varepsilon\). The remainder has exactly the realizations
\[
((100,102),(101,101,101)),
\qquad
((100,101,102),(101,101)).
\]
All type-\(G\) sums are separated from the remainder sums. After replacement, the two small top entries force precisely the prescribed replacement classes. Hence (C1), (C2), and (C3) hold, and the remainder supplies noninjectivity.

In rank five, (C3) in fact follows from (C1),(C2). If there are \(m\) other realization classes, then
\[
5\ge k+\varepsilon-1+m,
\]
so \(|y|=m+1\le4\le k+1\), and Proposition 9.1 applies.

For \(\varepsilon=0\), there is also a genuine product splitting
\[
[W,y]\cong U(u^k)\times[W-G,y-\{ku\}].
\]
Condition (P1) follows from (C1). Condition (C2) lets the evaluation recover the pure-power groups separately, and hence recover the remainder evaluation; thus the union map is injective and (P2) holds.

Therefore every non-value-injective rank-five replacement has \(G=u^3\) and splits as
\[
C_3\times\text{a non-value-injective rank-three interval}.
\]
Such a replacement can alternatively be performed by splitting, using the value-injective equivalence of the rank-two chain presentations, and recombining. This accounts for both directions, including after a change of numerical representative.

### 3.5. A small sharpness example and failure of the rank-five version of Proposition 9.32

Take
\[
P=((1,1,1,4,5,5,5,6),(3,10,15)).
\]
Its complete realizations are
\[
\begin{aligned}
&((1,1,1),(4,5,6),(5,5)),\\
&((1,1,1),(4,6),(5,5,5)).
\end{aligned}
\]
The sum \(3\) forces \(1^3\). The remainder top entry \(10\) is realized by \((4,6)\) or \((5,5)\), forcing the displayed complementary class of sum \(15\).

For \(G=1^3\), all three separation conditions hold: its type-group sums are \(2,3\), whereas remainder-group sums are \(9,10,11,15\). The replacement is
\[
Q=((1,1,1,1,4,5,5,5,6),(2,2,10,15)),
\]
with complete realizations
\[
\begin{aligned}
&((1,1),(1,1),(4,5,6),(5,5)),\\
&((1,1),(1,1),(4,6),(5,5,5)).
\end{aligned}
\]
The two entries \(2\) force the two \((1,1)\) classes, proving (C3) directly.

Both intervals are
\[
C_3\times[(4,5,5,5,6),(10,15)],
\]
with rank numbers
\[
(1,5,10,10,6,1),\qquad |D|=36,\qquad |[W,y]|=33.
\]
The remainder has rank numbers \((1,4,5,1)\), obtained directly from its two displayed realizations.

Thus \(P\sim Q\) by a legal replacement, but
\[
|M(P)|=8,\qquad |M(Q)|=7,
\]
so no local gluing exists.

This proves that Proposition 9.31 is sharp and that Proposition 9.32 does not extend to rank five. The rank is minimal. Eight blocks are also minimal for a non-value-injective separated rank-five example: the forced \(u^3\) uses three blocks, and a non-value-injective rank-three remainder requires at least five blocks by Theorem 9.27.

## 4. Census, methods, commands, and verification

### 4.1. Complete unbounded results

“Enriched type” here includes the order of the distinct numerical colors. Isomorphism classes are classes of the actual interval posets.

| \(|W|\) | Base patterns completed | Enriched types | Non-value-injective types | Isomorphism classes | Non-value-injective classes |
|---:|---:|---:|---:|---:|---:|
| 6 | 32 / 32 | 6,661 | 6,629 | 1,216 | 1,205 |
| 7 | 1,312 / 1,312 | 32,228 | 30,916 | 2,395 | 2,335 |
| 10 | 41,642 / 41,642 | 222,331 | 180,689 | 231 | 224 |

These are complete with **no value bound**, subject to the computer-assisted implementation of the proved enumeration.

The value-injective catalogue was separately completed for all five block counts. Its 95,610 base patterns give **136 global isomorphism classes**. The per-block-count numbers are respectively
\[
11,\ 60,\ 67,\ 25,\ 7.
\]
These numbers do not add to 136 because classes occur at different block counts.

### 4.2. Unbounded pilots for eight and nine blocks

| \(|W|\) | Total base patterns | Completely processed prefix | Partially processed next base | Types retained | Classes among retained types |
|---:|---:|---|---:|---:|---:|
| 8 | 12,456 | \([0,41)\) | 41 | 2,832 | 115 |
| 9 | 40,168 | \([0,108)\) | 108 | 1,885 | 57 |

Each pilot had a 120-second enumeration limit. The retained type counts include valid records from the partially processed base.

These pilots were used to allocate the remaining computation to complete six-, seven-, and ten-block enumeration, bounded eight-/nine-block enumeration, and certificate verification. They do **not** prove that an improved implementation could not finish the other unbounded cases within the resource limit.

### 4.3. Exhaustive bounded results

The following ranges contain **every multiset \(W\) of the indicated size with values in \(1,\ldots,10\)** and every reduced sum-free rank-five top \(y\).

| Quantity | \(|W|=8\) | \(|W|=9\) |
|---|---:|---:|
| Bottom multisets \(W\) | 24,310 | 48,620 |
| Intervals \((W,y)\) | 377,878 | 1,110,544 |
| Non-value-injective intervals | 88,994 | 195,835 |
| Intervals with multiple realizations | 79,249 | 195,835 |
| Enriched types | 26,049 | 68,768 |
| Non-value-injective types | 17,033 | 38,778 |
| Isomorphism classes | 1,634 | 1,037 |
| Non-value-injective classes | 1,567 | 1,012 |

An independent occurrence-partition implementation reproduced **every type’s frequency**, as well as every total in this table.

### 4.4. Combined comparison

Combining the unbounded runs, pilots, bounded runs, complete value-injective representatives, and supplementary products gives:

| \(|W|\) | Examined types | Non-value-injective types | Classes | Non-value-injective classes |
|---:|---:|---:|---:|---:|
| 6 | 6,661 | 6,629 | 1,216 | 1,205 |
| 7 | 32,228 | 30,916 | 2,395 | 2,335 |
| 8 | 28,857 | 19,805 | 1,740 | 1,673 |
| 9 | 70,637 | 40,541 | 1,080 | 1,055 |
| 10 | 222,331 | 180,689 | 231 | 224 |

Globally there are:

- **360,714** enriched types;
- **6,615** interval isomorphism classes;
- **6,619** certified-move components;
- exactly the **three** disconnected classes in Section 2;
- **no** class mixing value-injective and non-value-injective presentations;
- **13** non-value-injective classes represented at different block counts.

Of these 13 cross-block classes, ten are the products of \(C_3\) or \(B_2\) with one of the five non-value-injective rank-three types. The supplementary construction supplied two presentations of each product, and all ten classes were connected by certified moves. The other three are the counterexample classes A, B, C.

The largest observed realization count was eight, and the largest observed proper rank-four fiber had four representatives. The bound eight is an observation about this collection, not a proved universal rank-five bound.

### 4.5. Actual isomorphism and move checks

The interval engine constructs the directed cover graph. Color refinement and graph hashes are rejection filters only; an accepted isomorphism is a complete adjacency-preserving bijection.

Local-gluing certificates are independently checked for:

1. every family packing into each group;
2. the complete realization set;
3. both directions of evaluation equivalence.

All binary (P1)/(P2) splittings of a retained representative are found by assigning a nonempty proper subfamily of one realization to the first factor. Every genuine splitting has such an assignment. The program checks (P1) against every realization and checks (P2) by exact cardinalities. Factor ranks lie in \(1,\ldots,4\); actual factor isomorphisms then give equivalences by the supplied lower-rank results.

Forward and inverse replacements are both generated and checked. Thirty auxiliary endpoints were needed during representative classification; all their enriched types were already present in the original combined collection.

The initial reduction attached presentations to **6,668 representatives** by directly verified local gluings. It used **354,168** graph-isomorphism tests and certified **354,046** gluings. The subsequent classification, including auxiliary endpoints, checked:

| Check | Count |
|---|---:|
| Forward candidates | 1,014 |
| Candidates satisfying (C1),(C2) | 43 |
| Legal forward replacements | 43 |
| Such candidates at non-value-injective pairs | 6 |
| Legal inverse replacements | 33 |
| Legal (P1)/(P2) splittings | 357 |
| Additional ordinary interval-isomorphism tests | 86 |

The final certificate forest has:

| Certificate kind | Edges |
|---|---:|
| Local gluing | 354,020 |
| Replacement, with endpoint gluing if needed | 5 |
| Splitting, lower-rank equivalence, recombination | 5 |
| Value-injective normalization equivalence | 65 |
| **Total** | **354,095** |

The last three rows are certificates for chains of allowed moves, not necessarily single elementary steps. Every forest edge was replayed successfully.

The independent occurrence-based audit of the 6,698 main records reconstructed:

| Object | Count |
|---|---:|
| Records | 6,698 |
| Families | 937,197 |
| Interval elements | 851,547 |
| Cover relations | 3,106,007 |

It checked realizations, reducedness, sum-freeness, families, evaluations, cover relations, enriched types, and proper-fiber bounds. A separate occurrence audit also passed for all seven small counterexample representatives.

The unbounded search has not been independently rewritten in its entirety. Its linear algebra was cross-checked on 1,000 row-reduction cases and 420 cone-feasibility cases; two implementations produced exactly the same complete six-block type set.

### 4.6. Commands and coverage

Commands below are relative to the working folder. Enumeration and audit jobs used the wrapper
```sh
nice -n 15 python3 limited.py SCRIPT ARGUMENTS
```

The principal unbounded runs were:

```sh
nice -n 15 python3 limited.py rank5_fast_enum.py 6 0 None 1100
nice -n 15 python3 limited.py rank5_minimal_enum.py 6 0 32 300

nice -n 15 python3 limited.py rank5_minimal_enum.py 7 0 None 1100
nice -n 15 python3 limited.py rank5_minimal_enum.py 7 4 None 1100
nice -n 15 python3 limited.py rank5_minimal_enum.py 7 15 None 1100

nice -n 15 python3 limited.py rank5_minimal_enum.py 10 0 None 1100
nice -n 15 python3 limited.py rank5_minimal_enum.py 10 402 None 1100

nice -n 15 python3 limited.py rank5_minimal_enum.py 8 0 None 120
nice -n 15 python3 limited.py rank5_minimal_enum.py 9 0 None 120
```

The seven-block runs cover the complete base ranges
\[
[0,4),\quad[4,15),\quad[15,1312),
\]
with interrupted active bases restarted. The ten-block runs similarly cover
\[
[0,402),\quad[402,41642).
\]
Partial-run records were retained and deduplicated.

The bounded and supplementary runs were:

```sh
nice -n 15 python3 limited.py rank5_bounded.py 8 10
nice -n 15 python3 limited.py rank5_bounded.py 9 10
nice -n 15 python3 limited.py rank5_vi_catalogue.py
nice -n 15 python3 limited.py rank5_products.py
nice -n 15 python3 limited.py rank5_examples.py
nice -n 15 python3 limited.py counter_examples.py
```

The combined reduction and classification used:

```sh
nice -n 15 python3 limited.py rank5_reduce.py \
  'r5-enum-6-*.json' 'r5-enum-7-*.json' \
  'r5-enum-8-*.json' 'r5-enum-9-*.json' \
  'r5-bounded-*.json' r5-products.json r5-vi-catalogue.json \
  'r5-enum-10-*.json'

nice -n 15 python3 limited.py rank5_classify.py \
  r5-main-classification.json r5-main-input.json

nice -n 15 python3 limited.py rank5_expand.py
nice -n 15 python3 limited.py rank5_report.py r5-classification.json
nice -n 15 python3 limited.py rank5_unresolved.py r5-classification.json
nice -n 15 python3 limited.py counter_link.py
```

The reduction command was resumed from checkpoints until its saved `complete` flag was true.

Final verification commands were:

```sh
nice -n 15 python3 limited.py rank5_forest_check.py
nice -n 15 python3 limited.py rank5_audit.py r5-main-classification.json
nice -n 15 python3 limited.py rank5_audit.py small-counterexamples.json

nice -n 15 python3 limited.py rank5_certificates.py r5-classification.json 0 100000
nice -n 15 python3 limited.py rank5_certificates.py r5-classification.json 100000 200000
nice -n 15 python3 limited.py rank5_certificates.py r5-classification.json 200000 300000
nice -n 15 python3 limited.py rank5_certificates.py r5-classification.json 300000 400000

nice -n 15 python3 limited.py rank5_bounded_audit.py 8 10
nice -n 15 python3 limited.py rank5_bounded_audit.py 9 10
python3 resource_report.py
```

The last certificate range stops at the actual final edge, 354,095.

Useful artifacts are `rank5_minimal_enum.py` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`), `rank5_classify.py` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`), `rank5_certificates.py` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`), `rank5_audit.py` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`), and `unresolved-diagnostics.json` (in the author's working folder; `small-counterexamples.json` is copied to `scripts/general-intervals/codex279/`).

### 4.7. Resource use and limitations

The resource report records:

| Quantity | Result |
|---|---:|
| Recorded computation time | 6,046.673 seconds |
| Allowance for early unmeasured work and short probes | 1,220 seconds |
| Conservative total charged | **7,266.673 seconds = 121.111 minutes** |
| Longest recorded job | **1,094.038 seconds** |
| Largest recorded peak RSS | **3,246,292,992 bytes** |

Computations ran one at a time, using standard-library Python. The recorded totals include unsuccessful and interrupted runs.

The environment rejected the requested `nice` priority change, although it launched the commands; no permission bypass was attempted. An address-space limit was unavailable, so jobs used time limits, a memory watchdog, and measured peak RSS. A checkpoint-loading attempt stopped safely and was repaired by streaming the saved records. These limitations did not leave an unfinished verification.

No external prior-art search was made, and no novelty claim is intended.

## 5. What I would try next

1. **Independently referee the short counterexample proof first.** The nine-block pair \(B_{9a},B_{9b}\) is sufficient to settle the conjecture negatively, without trusting the large census.
2. **Investigate an additional move acting on realization branches.** Here the branches have isomorphic value-injective packing posets, but their normalizations cannot be performed by the existing globally separated replacement rule. Any proposed branchwise move needs explicit compatibility conditions on overlaps and quotient fibers.
3. **Complete the unbounded eight- and nine-block catalogues.** Their class counts remain open. The existing checkpoints and bounded witnesses provide starting data, but the search should be partitioned into smaller independently verifiable pieces.
4. **Develop a compact independent checker for unbounded enumeration coverage.** The present occurrence audits verify witnesses and bounded completeness; an independently written relation-space traversal would strengthen the computer-assisted unbounded counts.
5. **Study what structure beyond \(\mathcal Q\) describes the allowed moves.** The examples show that isomorphic full quotient diagrams do not suffice for equivalence under the current relation.