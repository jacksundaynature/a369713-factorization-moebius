# REQ-276: Attack on Conjecture 9.22

## 1. Summary

**I did not find a counterexample to Conjecture 9.22.** I obtained a terminating decision procedure for \(\sim\), an invariant preserved by all four moves, and an exact criterion for simultaneous replacements.

| Item | Status | Result |
|---|---|---|
| Refutation of Conjecture 9.22 | **OPEN** | No isomorphic pair distinguished by the proved invariants was found. |
| Invariants of all four moves | **PROVED** | The ordered quotient diagram \(D\to D/{\approx}\) is invariant, with Cartesian products for lists. In particular, the product of realization counts is invariant. |
| Deciding \(\sim\) | **PROVED** | There is a finite decision procedure for every input, without assuming the conjecture or confluence. |
| Finding a presentation with the minimum number of blocks | **PROVED** | A global minimum is computable by the finite procedure. |
| Reaching that minimum by inverse replacements, splitting and normalization without backtracking | **OPEN** | The finite procedure does not establish this stronger property. |
| Proposition 9.23’s particular inverse-replacement fork | **PROVED** | Local gluings followed by inverse replacements join its two branches at a seven-block presentation. Step (iv) is unnecessary for this example. |
| Dropping (C3) while retaining (C1) and (C2) | **PROVED impossible for an isomorphic literal replacement** | If (C3) fails, the replacement strictly increases the number of interval elements. |
| Simultaneous replacement criterion | **PROVED** | A batch satisfying the original (C1) and (C2) gives an isomorphic interval exactly when it creates no additional realizations. |
| Repairing the known forks by accepting the literal double replacement | **REFUTED with the supplied examples** | The double replacement has extra realizations and a strictly larger interval. The 26-block example is given explicitly below. |
| Computational obstruction searches | **NUMERICAL only** | No obstruction was found in the exhaustive and random ranges reported in §4. These searches did not compute all \(\sim\)-components. |

References to numbered statements below are to the supplied `paper6.md`, version 12. Conjecture 9.22 is at lines 373–375; Proposition 9.23 is at line 377.

## 2. Counterexample status and explicit obstructions

### 2.1 No counterexample to Conjecture 9.22

Example 9.20 remains connected under the corrected equivalence:
\[
F_1\sim (W,y)\sim F_2.
\]
Its failure of forward confluence is therefore not a counterexample to Conjecture 9.22.

The invariant developed below gives a genuine obstruction to \(\sim\), including paths using splitting, inverse splitting and value-injective normalization. I found no isomorphic pair violating it.

### 2.2 The 26-block example excludes the literal common forward endpoint

Use the supplied data
\[
\begin{aligned}
W=\{&
56^2,59,116,166^3,236^2,285,287,462^2,
802^4,908^2,1026^4,1477,1714,1826\},\\
y={}&\{1828,2405,2572,2743,3364,3986\},\\
G_1={}&1026^3\,908,\qquad G_2=802^3\,166.
\end{aligned}
\]

Let \(F_1,F_2\) be the individual replacements:
\[
\begin{aligned}
F_1&=\bigl(W+\{1026\},\,y-\{3986\}+\{2052,2960\}\bigr),\\
F_2&=\bigl(W+\{802\},\,y-\{2572\}+\{1604,1770\}\bigr).
\end{aligned}
\]

Their literal common forward endpoint would be
\[
F_{12}=
\left(
W+\{802,1026\},
\{1604,1770,1828,2052,2405,2743,2960,3364\}
\right).
\]

It has the additional realization
\[
\begin{aligned}
\{&
\{56,236,285,802,1026\},
\{56,1714\},
\{59,802,1026,1477\},
\{116,462,1026\},\\
&
\{166,166,802,1826\},
\{166,287,462,802,1026\},
\{236,908,908\},
\{802,1026\}
\}.
\end{aligned}
\]

For example, its class \(\{56,1714\}\) has sum \(1770\), the sum prescribed for \(802^2\,166\), but is a different group.

Independent computation gives:

| Presentation | Realizations | Elements in ranks \(1,2,3\) |
|---|---:|---|
| \((W,y)\) | 3 | \(48,953,10770\) |
| \(F_1\) | 3 | \(48,953,10770\) |
| \(F_2\) | 3 | \(48,953,10770\) |
| \(F_{12}\) | 4 | \(66,1365,15035\) |

Command:
```sh
python3 examples.py 26
```

The program also verifies reducedness, sum-freeness, the original (C1) and (C2), and that the realizations of each individual replacement are exactly the prescribed three. Consequently Theorem 5.2 proves
\[
[F_1]\cong[W,y]\cong[F_2].
\]
This positive isomorphism assertion does not rely on rank counts.

The double replacement is not isomorphic to them. Besides its different atom count, the theorem in §3.1 gives a general explanation: an additional realization forces additional interval elements.

Thus a sound weakening cannot repair this fork merely by allowing the blocked remaining replacement, or by declaring the literal double replacement admissible. This does not exclude a different operation that also undoes or changes other parts of the presentation.

### 2.3 Small isomorphic replacements outside (C1)–(C2) are not counterexamples

The mutation search found genuine isomorphic formal replacements violating the hypotheses. Two explicit examples are:

\[
\begin{aligned}
A&=(\{1,2^3,5\},\{6,6\}),\\
A'&=(\{1,2^4,5\},\{4,4,6\}),
\end{aligned}
\]
obtained by formally replacing \(G=2^3\), and
\[
\begin{aligned}
B&=(\{1^4,3^2,5\},\{4,4,7\}),\\
B'&=(\{1^5,3^2,5\},\{2,4,4,6\}),
\end{aligned}
\]
obtained by formally replacing \(G=1^4\,3\).

For \(A\), (C1) holds but (C2) fails because \(2^3\) and \(\{1,5\}\) both sum to \(6\). Its unique realization is
\[
\{\{2,2,2\},\{1,5\}\}.
\]
Both presentations are value-injective, and their abstract realizations are related by the usual pure-power R2 normalization. Thus \(A\sim A'\).

For \(B\), the proposed \(G\) is not a realization class. Its unique realization is
\[
\{\{1,3\},\{1,3\},\{1,1,5\}\}.
\]
Both (C1) and (C2) fail for the proposed \(G\). Nevertheless, the isolated class \(\{1,1,5\}\) admits the value-injective normalization
\[
\{1,1,5\}\longmapsto \{\{1,1\},\{1,5\}\},
\]
which produces the realization of \(B'\). Hence \(B\sim B'\) by (iv), followed if necessary by a local gluing.

The exact poset tests give respectively \(6\) and \(12\) elements on both sides. These are examples of why failure of a separation hypothesis alone does not establish non-connectedness.

## 3. Statements and complete proofs

### 3.1 An exact criterion for simultaneous replacements

Write \(\mathcal R(W,y)\) for the set of realizations, and
\[
\rho(W,y)=|\mathcal R(W,y)|.
\]

**Theorem 1 — simultaneous replacement criterion.**  
Let \(P_0=(W,y)\) be sum-free. Let
\[
G_i=u_i^{k_i}v_i^{\varepsilon_i},
\qquad k_i\in\{3,4\},\quad \varepsilon_i\in\{0,1\},
\]
be distinct groups, each satisfying (C1) and (C2) in \(P_0\). Individual (C3) is not assumed.

For a set \(S\) of these groups, perform all the formal replacements:
\[
\begin{aligned}
W_S&=W+\sum_{i\in S}\{u_i\},\\
y_S&=y-\sum_{i\in S}\{\sigma(G_i)\}
+\sum_{i\in S}\{2u_i,\sigma(G_i)-u_i\}.
\end{aligned}
\]

Call a realization of \((W_S,y_S)\) **standard** if it is obtained from a realization of \((W,y)\) by replacing each selected \(G_i\) by
\[
\{u_i^2,u_i^{k_i-1}v_i^{\varepsilon_i}\}.
\]

Then:

1. Standard realizations are in bijection with \(\mathcal R(W,y)\).
2. The quotient of the families packing into standard realizations is isomorphic to \([W,y]\), when ordered by packing representatives.
3. There is an injection of its underlying set into \([W_S,y_S]\).
4. If there is any nonstandard realization, then
   \[
   |[W_S,y_S]|>|[W,y]|.
   \]
5. Consequently,
   \[
   \boxed{
   [W_S,y_S]\cong[W,y]
   \iff
   \rho(W_S,y_S)=\rho(W,y)
   \iff
   \text{every realization is standard}.
   }
   \]
   When these conditions hold, the resulting pair is sum-free.

#### Proof

**Private groups.** For each \(i\), let
\[
T_i=\{g\subseteq G_i:\ |g|\ge2,\ g\ne u_iv_i\};
\]
the excluded group is absent when \(\varepsilon_i=0\). These are precisely the subgroups of \(G_i\) containing at least two copies of \(u_i\).

By (C1), the only realization class containing two copies of \(u_i\) is \(G_i\). Therefore:

- every member of \(M\) containing two copies of \(u_i\) belongs to \(T_i\);
- a group in \(T_i\) can be contained only in another group in \(T_i\);
- the only possible group outside \(T_i\) contained in a group of \(T_i\) is the pair \(u_iv_i\).

Distinct selected groups have distinct repeated values \(u_i\): otherwise (C1) for either group would fail. Also, the sets \(T_i\) are disjoint.

The sums of different groups in \(T_i\) are distinct. Indeed, a nontrivial equality between such sums would give \(v_i=ju_i\). The case \(j=1\) contradicts \(u_i\ne v_i\), and \(j\ge2\) would make the sum of an allowed group \(u_i^j\) equal to a value in \(W\), contradicting sum-freeness. Condition (C2) further separates these sums from those of all groups outside \(T_i\).

**The local maps.** Here is one finite map whose restrictions supply all four required local isomorphisms. Put
\[
a=u^2,\quad b=u^3,\quad c=u^4,\quad
d=u^2v,\quad e=u^3v,\quad f=u^4v,\quad s=uv.
\]
In the following table, a letter denotes a one-member family, and \(+\) separates members of a family.

| Family below \(f=u^4v\) | Image below \(a+e\) | Lower covers in the source |
|---|---|---|
| \(0\) | \(0\) | none |
| \(a\) | \(a\) | \(0\) |
| \(s\) | \(s\) | \(0\) |
| \(b\) | \(a+a\) | \(a\) |
| \(d\) | \(d\) | \(a,s\) |
| \(a+a\) | \(b\) | \(a\) |
| \(a+s\) | \(a+s\) | \(a,s\) |
| \(c\) | \(a+b\) | \(b,a+a\) |
| \(e\) | \(a+d\) | \(b,d,a+s\) |
| \(b+s\) | \(a+a+s\) | \(b,a+s\) |
| \(a+d\) | \(e\) | \(d,a+a,a+s\) |
| \(f\) | \(a+e\) | \(c,e,b+s,a+d\) |

These are all the families on the two sides. Splitting their groups shows that the lower covers of each image are exactly the images of the listed lower covers. Thus the table is an order isomorphism.

Its restrictions below \(b,c,e\) give respectively
\[
u^3\longleftrightarrow u^2+u^2,\qquad
u^4\longleftrightarrow u^2+u^3,\qquad
u^3v\longleftrightarrow u^2+u^2v.
\]
The maps preserve the presence of the bridge pair \(s\), and satisfy
\[
\phi(z+s)=\phi(z)+s
\]
whenever both source families exist; the inverse has the same property.

**Extension to all realizations.** Decompose a family into its \(T_i\)-parts and its remaining groups. Apply the appropriate local map to each \(T_i\)-part and leave the other groups unchanged.

To verify packing preservation, take a packing witness. Groups in \(T_i\) can go only into target groups in \(T_i\). The only remaining groups that can enter those targets are copies of the bridge pair \(u_iv_i\). Assign those copies according to the witness and use the bridge-equivariance of the local map. All other assignments remain unchanged. Applying the inverse proves order reflection.

The same argument applies to packing into a realization. Thus the map is a bijection, preserving and reflecting packing, between the original family poset and the family poset generated by standard realizations.

The maps for different \(i\) commute: their private group sets are disjoint, and neither changes any bridge multiplicity.

**Compatibility with the quotient.** Every group in a standard family belongs to the original \(M\), so all its sums lie outside the support of \(W\). That support is unchanged when copies of the \(u_i\) are added.

By (C2) and distinctness of the private sums, equality of two value multisets determines each private subfamily separately. After cancelling equal private subfamilies, equality is exactly equality of the residual contents and residual multisets of sums. The local maps are bijective on the private subfamilies and leave the residual families unchanged. They therefore preserve and reflect \(\approx\).

This proves the quotient isomorphism in assertion 2. The same equality argument proves its set map into the full interval is injective. No assertion that this image is an induced subposet is needed.

**An extra realization supplies an extra element.** Consider a nonstandard realization. For every selected \(i\), examine its classes at the special sums
\[
2u_i,\qquad \sigma(G_i)-u_i,
\]
with the prescribed multiplicities.

If every such class belonged to the original \(M\), (C2) and uniqueness of private sums would force them to be exactly
\[
u_i^2,\qquad u_i^{k_i-1}v_i^{\varepsilon_i}.
\]
Removing these classes and reinserting the \(G_i\) would then give an original realization. The supposedly nonstandard realization would be standard.

Hence some special class \(A\) does not belong to the original \(M\). Its sum is outside the support of \(W_S\), since it is also the sum of a private group in the original sum-free presentation. In particular \(|A|\ge2\).

The element
\[
Z_A=(W_S-A)\uplus\{\sigma(A)\}
\]
cannot be represented by a standard family. Such a family would have to contain exactly one group: all its merged values are outside the support of \(W_S\), whereas \(Z_A\) contains exactly one such value. Equality of the unmerged contents would then force that group to be \(A\), contradicting \(A\notin M\).

Thus \(Z_A\) lies outside the injected copy of the original interval, proving strict inequality.

Finally, if every realization is standard, every allowed group is an original allowed group, so sum-freeness persists and the standard-family quotient is the entire target interval. This proves all assertions. \(\square\)

**Corollary 1.1 — (C3) is necessary under (C1) and (C2).**  
For one group satisfying (C1) and (C2),
\[
\boxed{
(C3)
\iff \rho(W',y')=\rho(W,y)
\iff |[W',y']|=|[W,y]|
\iff [W',y']\cong[W,y].
}
\]

Indeed, absence of additional realizations is precisely the realization part of (C3). In that case \(M'\subseteq M\), so its sum-separation clause follows from (C2).

This excludes target 1(a) when only (C3) is allowed to fail.

The batch criterion checks only the final realization set, rather than requiring a legal sequence of intermediate replacements. I have not established that this is a *strict* weakening: no example was found of a safe batch with no legal single-replacement ordering.

### 3.2 An invariant of all four moves

For a pair \(P=(W,y)\), define its **ordered quotient diagram**
\[
\mathcal Q(P)=
\left(D(P),\preceq,\ q_P:D(P)\longrightarrow [W,y]\right),
\qquad q_P(z)=[z].
\]

An isomorphism of diagrams consists of order isomorphisms on the two posets commuting with the displayed maps. For a list, take the Cartesian product of these diagrams.

**Theorem 2.** The isomorphism class of \(\mathcal Q\) is invariant under \(\sim\).

#### Proof

- **(i) Local gluing.** Applying the gluing to each group gives an order isomorphism of the family posets by Definition 1.2(a)–(b). Condition (c) preserves and reflects the quotient relation. This gives an isomorphism of diagrams.

- **(ii) Separated replacement.** The local-family construction in Theorem 1 is an order isomorphism before quotienting and preserves and reflects \(\approx\). Under (C3), standard realizations are all realizations. Hence it gives the required diagram isomorphism. Its inverse handles inverse replacement.

- **(iii) Splitting.** Suppose Proposition 2.6 applies. The two factor group sets are disjoint. Otherwise, for a common group \(g\), merging \(g\) in the first factor or in the second factor would give different product elements with the same union, contradicting (P2) and the bijectivity in Proposition 2.6.

  By (P1), every family in the whole interval is the union of factor families. Disjointness of the group sets makes this decomposition unique. A group from one factor cannot pack into a group of the other: otherwise it would belong to both downward-closed group sets. Thus
  \[
  D(P)\cong D(P_1)\times D(P_2)
  \]
  by union, as ordered sets. Proposition 2.6 identifies the quotient with the product of the quotient posets, and the maps commute.

- **(iv) Value-injective normalization.** For a value-injective member, \(q_P\) is itself an order isomorphism. Both before and after normalization, the diagram is therefore isomorphic to the identity map on its interval. The normalization isomorphism supplies an isomorphism of diagrams.

These properties persist under adding other list members and composing moves. \(\square\)

Useful consequences include:

\[
\boxed{\rho(\mathcal L)=\prod_{P\in\mathcal L}\rho(P)}
\]
and
\[
\boxed{
D_{\mathcal L}(t)=
\prod_{P\in\mathcal L}
\left(\sum_{z\in D(P)}t^{\operatorname{rk}z}\right).
}
\]

The first follows because realizations are exactly the maximal elements of \(D(P)\). The second is its rank-generating polynomial.

More strongly, the quotient diagram preserves the fiber-size function
\[
Z\longmapsto |q_P^{-1}(Z)|
\]
up to an isomorphism of the quotient poset.

These are invariants of the specified moves. I have **not** proved that they are invariants of arbitrary interval isomorphism. Thus an isomorphic pair with different diagrams—or merely different realization counts—would refute Conjecture 9.22.

### 3.3 A finite decision procedure for \(\sim\)

**Theorem 3.** The relation \(\sim\) is decidable on finite lists of reduced sum-free pairs. A representative with the minimum total number of blocks is computable.

#### Proof

**Step 1: rank bounds the number of blocks.**  
Let a reduced sum-free pair have rank
\[
r=|W|-|y|.
\]
No entry of \(y\) belongs to the support of \(W\): reducedness would express that entry as the sum of an allowed group, contradicting sum-freeness. Therefore every class of every realization has at least two elements. Consequently
\[
|W|\ge2|y|,
\qquad |y|\le r,
\qquad |W|\le2r.
\]

For a list of total rank \(r\), the sum of its block counts is likewise at most \(2r\), and there are at most \(r\) positive-rank factors. Every move preserves total rank.

**Step 2: a uniform finite bound on numerical representatives.**  
Put \(N=2r\). For \(N\ge1\), define
\[
B_N=N!\,N^{N-1}.
\]

I claim that any configuration using at most \(N\) blocks can be replaced by positive integer values at most \(B_N\), preserving every bounded additive equality needed here.

Let its distinct values be \(a_1,\ldots,a_d\), with \(d\le N\). Consider all vectors
\[
\delta\in\{-N,\ldots,N\}^d.
\]
Choose a positive linear functional on the ambient vector space that avoids the finitely many hyperplanes corresponding to nonzero vectors \(\sum_i\delta_i a_i\). Its scalar values \(s_i>0\) satisfy
\[
\sum_i\delta_i s_i=0
\iff
\sum_i\delta_i a_i=0
\]
throughout this box.

Record the signs of the nonzero expressions. Consider the rational polyhedron defined by:

- the recorded zero equations;
- each recorded positive or negative expression being at least \(1\), after choosing its sign;
- \(x_i\ge1\).

It is nonempty after scaling \(s\). It has a vertex: minimizing \(\sum_i x_i\) gives a nonempty compact optimal face, which has an extreme point. At a vertex, \(d\) independent active constraints determine the point.

Their coefficients have absolute value at most \(N\), and their right-hand sides are \(0\) or \(1\). Cramer’s rule, followed by multiplication by the absolute determinant, gives positive integers \(b_i\) preserving all the recorded equalities and inequalities, with
\[
b_i\le d!\,N^{d-1}\le B_N.
\]
The bound follows by expanding each numerator determinant: one column has entries \(0\) or \(1\), and the other \(d-1\) columns have entries bounded by \(N\).

All sums of submultisets needed for a presentation with at most \(N\) blocks are covered by this box. Therefore the encoding preserves realizations, \(M\), packing, \(\approx\), reducedness and sum-freeness. The identity on the underlying group labels is a local gluing.

**Step 3: construct a finite move graph.**  
Enumerate all lists of reduced sum-free scalar pairs satisfying:

- total rank \(r\);
- total block count at most \(N\);
- every block value in \(\{1,\ldots,B_N\}\).

There are finitely many such lists. Top entries are sums of blocks, so they also range over a finite set.

Add the edges corresponding to the four permitted moves. Each edge test is finite:

- local gluing is a finite bijection search on \(M\), with finite packing and quotient tests;
- separated replacement is checked by enumerating realizations and groups;
- splitting is checked by enumerating the assignments in (P1) and the finite cardinalities in (P2);
- value-injective normalization is computed from its abstract realization, using a faithful free integer encoding of the normal form.

Different faithful encodings of a value-injective normal form are related by local gluing.

**Step 4: prove that the finite graph loses no paths.**  
For an actual replacement edge, encode both endpoints simultaneously. They have the same distinct block values, and all relevant equations on both sides lie in the box used in Step 2. Thus the encoded replacement is still legal.

For a splitting edge, encode the parent and factors simultaneously. This preserves (P1), quotient cardinalities and hence (P2).

Local-gluing edges transport directly to encoded endpoints. Normalization can be performed after locally gluing the value-injective member to a free encoding; its normal form has a bounded free encoding as well.

The encodings chosen for two adjacent edges might differ at their common vertex. They are related by local gluing, so insert that edge between them. Hence every actual \(\sim\)-path has a path in the finite graph. Conversely, every graph edge is a permitted move or a finite path of permitted moves.

Connectivity in this finite graph therefore decides \(\sim\).

Finally, inspect all vertices in the input’s component and minimize the total block count. Compression preserves block counts, so the minimum is global, not merely a minimum within the chosen numerical range.

A list attaining the minimum can also be combined into one pair without changing its block count: encode its factors in disjoint coordinate sets and apply inverse splitting. Positivity prevents cross-factor realizations, and the union map is bijective. \(\square\)

If empty pairs are admitted as list members, their number can be tracked separately. No positive-rank input generates them through the stated moves.

**Consequences.**

- For each fixed rank, Conjecture 9.22 is a finite decidable assertion.
- A canonical representative of each \(\sim\)-class can be selected from the finite graph.
- This is an existence and termination result, not an efficient implementation.
- It does not prove that a greedy sequence of inverse replacements and normalizations finds a minimum.
- Testing moves only on one arbitrarily chosen numerical representative of a local-gluing class would be insufficient. The graph must retain the bounded witnesses for legal moves.

### 3.4 Proposition 9.23’s fork is repaired by local gluing before further inverse moves

The two presentations in Proposition 9.23 are
\[
\begin{aligned}
A&=(\{3^5,4^3\},\{6,9,12\}),\\
B&=(\{3^4,4^4\},\{8,8,12\}).
\end{aligned}
\]

Relabel their colors \(3\mapsto1\), \(4\mapsto10\), obtaining
\[
\begin{aligned}
\widetilde A&=(\{1^5,10^3\},\{2,3,30\}),\\
\widetilde B&=(\{1^4,10^4\},\{4,20,20\}).
\end{aligned}
\]

These relabelings are local gluings. The source and target realizations have identical abstract group structures and are value-injective. For example, the allowed group sums in \(A\) are \(6,9,8,12\), all distinct; the analogous assertion holds for the other presentations.

Now put
\[
C=(\{1^4,10^3\},\{4,30\}).
\]
Both \(1^4\) and \(10^3\) are separated in \(C\). Their replacements produce \(\widetilde A\) and \(\widetilde B\), respectively. Thus
\[
A\ \mathrel{\sim_{\rm gluing}}\ \widetilde A
\ \mathrel{\sim_{\rm inverse\ replacement}}\ C
\ \mathrel{\sim_{\rm replacement}}\ \widetilde B
\ \mathrel{\sim_{\rm gluing}}\ B.
\]

The realizations are forced directly by the values: a class of sum \(30\) must contain all three tens, and the remaining small targets use only ones. The relevant private sums do not collide. This verifies separation.

Command:
```sh
python3 inverse_repair.py
```

It reports value-injectivity and \(15\) elements for all five presentations, verifies both separations in \(C\), and passes the four indicated actual poset-isomorphism tests.

Thus literal inverse irreducibility is not invariant under local gluing. This particular example does not require step (iv) to repair its fork. The general minimum-reaching question remains open.

### 3.5 What can be said about two initially separated groups

Fix two groups separated in the original presentation, and consider only the four formal presentations
\[
P_\varnothing,\quad P_{\{1\}},\quad P_{\{2\}},\quad P_{\{1,2\}}.
\]

Call a subset safe when its presentation has only standard realizations.

**Proposition 4.**

1. \(\varnothing,\{1\},\{2\}\) are safe.
2. If \(\{1,2\}\) is safe, both replacement orders are legal and reach it.
3. If \(\{1,2\}\) is unsafe, it is not isomorphic to the other three.
4. In either case, all safe presentations in this fixed family lie in one \(\sim\)-class.

**Proof.** The first assertion is separation. After either individual replacement, the other group still satisfies (C1) and (C2): the realization list is standard, and the allowed group set has only decreased. If the double endpoint is safe, Corollary 1.1 supplies its (C3), proving assertion 2. Theorem 1 proves assertion 3. The individual endpoints are connected through the original presentation, proving assertion 4. \(\square\)

This gives a terminating local procedure for the fixed two-group family: enumerate its four states and their safe subsets. It does not describe every state reachable after arbitrary new gluings and replacements.

There is also a common **abstract** endpoint: retain only standard realizations after replacing both groups, and use their family quotient ordered by packing. Theorem 1 makes this endpoint isomorphic to the original interval even when the full numerical interval is larger. The local maps commute, so this construction is independent of replacement order for the fixed carrier.

However, that abstract endpoint is not automatically an ordinary pair whose full realization set is the retained set. Nor is its order asserted to be the induced order from the larger numerical interval. It therefore does not supply a forward normal form within Conjecture 9.22’s present state space.

## 4. Searches, counts and commands

### 4.1 Independent implementation and actual isomorphism tests

All programs use standard-library Python. No author program was imported or executed.

`attack.py` enumerates multiset partitions directly. Its independent meet-in-the-middle routine enumerates realizations with prescribed sums. Families are deduplicated before taking the value quotient.

For interval isomorphism, the program constructs the actual Hasse diagram by merging pairs of entries of each value multiset. Color refinement filters candidates; backtracking constructs a bijection, and the resulting bijection is checked against every directed cover set. Equal rank numbers alone never establish an isomorphism.

`enriched.py` and `random_search.py` additionally compare a deterministic four-round color-refinement invariant of the tagged diagram \(D\to P\). Agreement of this invariant is not a proof that the diagrams are isomorphic.

### 4.2 Exhaustive and random obstruction searches

| Command | Range | Intervals processed | Poset isomorphism classes | Successful comparisons with a class representative |
|---|---|---:|---:|---:|
| `python3 attack.py search 5 3 8 6` | Values \(1\)–\(5\), 3–8 blocks, rank \(\le6\); all reduced sum-free pairs | 7,967 | 755 | 7,212 |
| `nice -n 15 python3 attack.py search 7 8 9 6` | Values \(1\)–\(7\), 8–9 blocks, rank \(\le6\); all reduced sum-free pairs | 148,801 | 6,000 | 142,801 |
| `python3 enriched.py 6 7 9 6` | Values \(1\)–\(6\), 7–9 blocks, rank \(\le6\); at least two realizations | 8,898 | 2,330 | 6,568 |
| `python3 enriched.py 5 8 10 7` | Values \(1\)–\(5\), 8–10 blocks, rank \(\le7\); at least two realizations | 7,264 | 3,477 | 3,787 |
| `python3 random_search.py 10000`, completed by `python3 outlier.py` | Seed 276; values \(11\)–\(20\), 8–12 blocks; generation described below | 9,997 distinct pairs | 3,084 | 6,913 |

No invariant mismatch was found.

The random run made 10,000 draws, with 3 duplicates. It chose a random block multiset and a shuffled partition with:

- two triples and the remaining classes pairs when the block count was even;
- one triple and the remaining classes pairs when it was odd.

All realizations of the resulting top were then enumerated, not merely the generating partition. Since every block value lies between \(11\) and \(20\), every group sum exceeds every block value; sum-freeness is automatic.

One sample exceeded the initial 2,500-element comparison cap. It was subsequently computed by `outlier.py`:
\[
\begin{aligned}
W&=\{11,12,13,14,15^2,16,17^2,18,19,20\},\\
y&=\{29,30,35,46,47\}.
\end{aligned}
\]
It has **2,738 elements, 4,206 raw families and 41 realizations**. Every other retained sample has at most 2,500 elements, so this sample forms an additional isomorphism class without needing comparisons against those smaller posets. The completed random totals above include it.

These ranges overlap; their counts should not be added as counts of distinct presentations.

### 4.3 Formal replacements with failed hypotheses

Command:
```sh
python3 mutations.py 5 3 8 6
```

Range: values \(1\)–\(5\), 3–8 source blocks, source rank at most \(6\). The program tests formal replacements with \(k=3,4\), whenever the required blocks are available and the proposed group sum is a top entry.

Output totals:

- 4,813 formal candidates;
- 504 empty targets;
- 463 targets failing reducedness or sum-freeness;
- 3,846 valid pairs subjected to actual isomorphism testing.

| Source conditions | Valid pairs | Isomorphic | Isomorphic and value-injective | Isomorphic and non-value-injective |
|---|---:|---:|---:|---:|
| (C1), (C2) | 1,577 | 1,577 | 1,568 | 9 |
| (C1), not (C2) | 122 | 72 | 72 | 0 |
| not (C1), (C2) | 895 | 0 | 0 | 0 |
| neither | 1,252 | 39 | 39 | 0 |

No isomorphic pair had different proved invariants. All computed isomorphic exceptions outside (C1)–(C2) were value-injective and hence covered by the value-injective classification and move (iv).

In this search, (C2) was checked against **all** type-\(G\) subgroups of the proposed \(G\), including when \(G\notin M\).

### 4.4 Tests on the four requested examples

Commands:
```sh
python3 examples.py 9.8
python3 examples.py 9.16
python3 examples.py 9.20
python3 examples.py 26
```

Here \(0,1,2,12\) denote the original presentation, either individual replacement, and both replacements.

| Example | Realization counts | Safe subsets |
|---|---|---|
| 9.8 | \(1,2\) for \(0,1\) | \(\varnothing\) only |
| 9.16 | \(1,1,1,2\) for \(0,1,2,12\) | \(\varnothing,\{1\},\{2\}\) |
| 9.20 | \(3,3,3,4\) | \(\varnothing,\{1\},\{2\}\) |
| 26-block example | \(3,3,3,4\) | \(\varnothing,\{1\},\{2\}\) |

All presentations in these computations were reduced and sum-free.

For the two smaller examples, full cardinalities were computed:

| Example and state | Interval elements | Raw families |
|---|---:|---:|
| 9.8, original | 900 | 900 |
| 9.8, replaced | 1,797 | 1,798 |
| 9.16, original or either individual replacement | 9,840 | 9,900 |
| 9.16, double replacement | 29,037 | 29,898 |

For the larger examples:

| Example and state | Elements in ranks \(1,2,3\) |
|---|---|
| 9.20, original or either individual replacement | \(70,2172,39658\) |
| 9.20, double replacement | \(90,2894,51591\) |
| 26-block example, original or either individual replacement | \(48,953,10770\) |
| 26-block example, double replacement | \(66,1365,15035\) |

Full cardinalities of the 30-block and 26-block examples were not computed.

The positive isomorphisms use verified separation and Theorem 5.2. Theorem 1 explains all rejected batches uniformly.

### 4.5 Verification and execution limits

Command:
```sh
python3 sanity.py
```

The checks include:

- all ordered pairs in the four local replacement posets: respectively \(9,49,25,144\) comparisons;
- bridge-equivariance;
- agreement of the two realization enumerators in 1,163 cases;
- Examples 6.2, 9.7 and 9.14;
- rejection of an isomorphism between Examples 6.2 and 9.7 despite their equal rank profiles;
- the 87-element isomorphism of Example 6.1, including its quotient-diagram invariant;
- the \(k=5\) negative control, with \(7\) versus \(8\) elements.

All final checks passed.

The numerical jobs ran sequentially. Recorded elapsed time for the timed numerical runs was **1,077.717 seconds**; the longest job took **444.187 seconds**. Maximum observed resident memory was **2,345,402,368 bytes**.

An initial batch stopped because this Python version does not support `Counter <= Counter`. The comparisons were replaced by explicit multiplicity comparisons, and every affected job was rerun successfully. The broader mutation classification was also rerun with the full quantification of (C2).

The attempt to lower process priority with `nice` was denied; the command nevertheless launched Python at its existing priority. No alternative permission mechanism was attempted.

The finite decision graph of Theorem 3 was **not implemented or exhaustively traversed**. The searches above therefore supply obstruction tests, not a computational proof of Conjecture 9.22 in those ranges.

## 5. What I would try next

1. **Implement the finite move graph using additive relation types.** The explicit integer bound proves termination but is impractical. Relation types should permit a much smaller enumeration. Comparing its connected components with actual poset-isomorphism classes would test the conjecture directly.

2. **Replace quotient-diagram color refinement by exact diagram isomorphism on promising collisions.** A mismatch would be a certified obstruction to all four moves, even if realization counts and fiber-size statistics agree.

3. **Search for safe batches without safe single-replacement orderings.** Theorem 1 gives a direct isomorphism for such a batch, if one exists. Whether the original generators already connect its endpoints is a separate question.

4. **Test inverse descent modulo local gluing.** Proposition 9.23’s obstruction disappears after re-encoding its colors. A meaningful counterexample to minimum-reaching behavior must survive such gluings, as well as splitting and value-injective normalization.

Conjecture 9.22 remains open. The established conclusions are the move invariant, finite decidability, and the exact obstruction to accepting additional realizations in a literal separated-group replacement.