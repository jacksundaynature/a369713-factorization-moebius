# REQ-274 — Realization-preserving isomorphisms and rank four

## 1. Summary

“Preserving realizations” means the following precise condition. If
\[
\Phi:[W,y]\longrightarrow[W',y']
\]
preserves simple elements in both directions, define its induced bijection
\[
\psi:M(W,y)\longrightarrow M(W',y'),
\qquad
\Phi(\langle g\rangle)=\langle\psi(g)\rangle.
\]
Apply \(\psi\) memberwise, retaining multiplicities, to families. The required condition is
\[
\psi_*\mathcal R(W,y)=\mathcal R(W',y'),
\tag{1}
\]
where \(\mathcal R\) is the set of realizations with singleton classes omitted. Thus (1) includes surjectivity and is exactly Definition 1.2(b).

| Target | Status | Result |
|---|---|---|
| Simple-preserving and realization-preserving implies local gluing, classes of size at most three | **PROVED** | Holds in every rank. |
| The same assertion without a bound on class sizes | **PROVED** | Holds for all sum-free intervals. Reducedness is unnecessary. |
| Which local-gluing conditions require proof? | **PROVED** | (a) follows automatically from preservation of simple elements; (b) is assumption (1); (c) follows from the reconstruction argument below. |
| Arbitrary isomorphic terminal factors admit a simple-preserving, realization-preserving isomorphism | **OPEN** | No counterexample found. The first theorem identifies the remaining problem precisely, but does not solve it. |
| Rank at most four, classes of size at most three, with every triple consisting of three distinct values | **PROVED** | Every isomorphism is a local gluing. Terminality is unnecessary. |
| Rank four, all classes of size at most three | **NUMERICAL only** | Exhaustive relation-type computation gives a local gluing between every two isomorphic terminal factors in this class. |
| Non-value-injective terminal classification in rank four | **NUMERICAL only** | **69 types:** 15 of shape \((3,3)\), 47 of shape \((3,2,2)\), and 7 of shape \((2,2,2,2)\). Their groups and local-gluing subgroups are listed below. |
| Simple-element markings determined up to automorphism | **PROVED in the distinct-entry-triple subclass; NUMERICAL only for the full rank-four class** | In the proved subclass, simples have an explicit order-theoretic description. The finite classification finds one orbit of the required markings in every terminal order type. |

The proofs are hand proofs, not Lean formalizations. The finite classifications are reported as computations, separately from the proofs. No claim of novelty is made.

A hypothesis of **forward inclusion only** in (1) is not the statement proved here.

## 2. Counterexamples and a reconstruction pitfall

No counterexample to the realization-preserving criterion or to Conjecture 7.1 was found.

The proof must, however, avoid the following false auxiliary assertion:

> A non-simple element is determined by the lower covers obtained by splitting one fixed representative.

Take
\[
W=\{1^6\},\qquad y=\{6\}.
\]
This interval is reduced and sum-free. The family
\[
B=\{1^3,1^3\}
\]
represents
\[
Y=\{3,3\}.
\]
Splitting a member of this fixed family produces only
\[
L=\{1,2,3\}.
\]
But
\[
X=\{2,4\}
\]
also covers \(L\). Both \(X\) and \(Y\) have rank four, two merged entries, and content \(1^6\).

These assertions are verified directly by the merges
\[
\{1,2,3\}\longrightarrow\{3,3\},
\qquad
\{1,2,3\}\longrightarrow\{2,4\}.
\]
The element \(X\) also has the simple element \(\langle1^4\rangle=\{1,1,4\}\) below it; \(Y\) does not.

Thus the lower-cover uniqueness theorem cannot simply be applied to the covers supplied by a fixed representative. The proof below classifies exactly the extra completions that can arise and then uses preservation of simple elements to exclude them.

## 3. Statements and complete proofs

All sums in this section are vector sums. None of the arguments assumes one-dimensional values.

### 3.1. Condition (a) is automatic, without a size bound

**Lemma 1 — PROVED.** Let \(\Phi\) be an isomorphism between sum-free intervals that preserves simple elements in both directions, and let \(\psi\) be its induced bijection on groups. Then \(\psi\) satisfies Definition 1.2(a).

**Proof.**

Sum-freeness identifies simple elements uniquely with groups. Moreover,
\[
\langle g\rangle\le\langle T\rangle
\quad\Longleftrightarrow\quad
g\subseteq T.
\tag{2}
\]
For the forward implication, use Lemma 1.1 with the prescribed lower representative \(\{g\}\); the upper simple element has the unique representative \(\{T\}\).

Ranks give
\[
|\psi(g)|=|g|.
\tag{3}
\]

Fix \(T\), with \(n=|T|\). The restriction of \(\psi\) is therefore a rank-preserving isomorphism between the posets
\[
S(T)=\{g\subseteq T:|g|\ge2\},
\qquad S(\psi(T)).
\]

For \(n\ge4\), this restriction comes from a bijection of the distinct values occurring in \(T\). Here is a reconstruction proof.

Taking complements in \(T\) identifies the opposite poset of \(S(T)\) with
\[
J(T)=\{h\subseteq T:|h|\le n-2\}.
\]
The atoms of \(J(T)\) are the distinct values of \(T\). An element of \(J(T)\) has a chain as its principal ideal exactly when it is a power of one value. Consequently, the poset identifies the pure powers and their lengths
\[
\min(m_a,n-2),
\]
where \(m_a\) is the multiplicity of \(a\) in \(T\).

These truncated multiplicities determine the actual multiplicities:

- With at least three distinct values, every \(m_a\le n-2\).
- With two distinct values, either both multiplicities are at least two and are recovered directly, or they are \(1,n-1\), which the truncated lengths identify because \(n\ge4\).
- With one distinct value, its multiplicity is \(n\).

Every \(h\in J(T)\) is determined by the largest pure power of each value below it. Thus the isomorphism of \(J(T)\), and hence that of \(S(T)\), is induced by the reconstructed value bijection.

It follows that, for \(n\ge4\), the restriction of \(\psi\) preserves all multiset packing inequalities inside \(T\). For \(n=2,3\), two non-unit groups cannot fit into \(T\), so only single-group containment needs checking; that is (2).

Applying the same argument to \(\psi^{-1}\) proves both implications in (a). ∎

This argument uses **sum-freeness** to identify groups with simple elements and uses **both directions** to obtain the isomorphisms of the group-poset ideals. It does not use reducedness or uniqueness of entries of \(y\).

### 3.2. Two invariants recoverable from the simple marking

Write \(m(Z)\) for the number of merged entries of \(Z\). Sum-freeness makes this well defined.

**Lemma 2 — PROVED.** A simple-preserving isomorphism preserves \(m(Z)\), with no bound on realization-class sizes.

**Proof.**

For \(Z\ne\hat0\), let
\[
k(Z)=1+\max\{\operatorname{rk}\langle g\rangle:\langle g\rangle\le Z\}.
\]
This is the largest size of a group occurring in any representative of \(Z\).

Splitting a group into two parts changes the number of non-singleton groups by \(-1,0,\) or \(1\). Therefore
\[
m(Z)=
\begin{cases}
\displaystyle\max_{U\lessdot Z}m(U)+1,&k(Z)=2,\\[4pt]
\displaystyle\max_{U\lessdot Z}m(U),&k(Z)=3,\\[4pt]
\displaystyle\max_{U\lessdot Z}m(U)-1,&k(Z)\ge4.
\end{cases}
\tag{4}
\]
Indeed, a pair splits into two singletons; a triple can split into a pair and a singleton; and a group of size at least four can split into two non-singleton groups.

Starting with \(m(\hat0)=0\), formula (4) reconstructs \(m\) by induction on rank. A simple-preserving isomorphism preserves \(k\), so it preserves \(m\). ∎

We will also need the following extension of the pair-label argument behind Theorem 9.9.

**Lemma 3 — PROVED.** Under a simple-preserving isomorphism,
\[
\Phi([A])=[\psi_*A]
\tag{5}
\]
for every admissible family \(A\) consisting entirely of pairs, even when the ambient intervals have larger realization classes.

**Proof.**

An element is represented entirely by pairs exactly when no simple triple lies below it. If one representative consists of pairs, sum-freeness fixes its content and number of groups; their average size is two, so every representative consists of pairs. Conversely, any group of size at least three contains a triple.

Thus the pair-only elements form an order ideal preserved by \(\Phi\) in both directions.

Inside this ideal, every upward cover merges two unmerged bottom entries. Label the cover by that pair. The label is unique because it is the difference of the contents.

Two pair families with two members are determined by their contents and sum multisets. To see this, match equal sums between pairs \(p,r\). If \(p=r\), cancel. Otherwise \(p,r\) have disjoint supports: a shared value could be cancelled, forcing equality. They therefore exhaust the common four-element content, and the two families agree after exchange.

Consequently, every rank-two interval in the pair-only ideal is either:

- a three-element chain, when the two added pair labels agree; or
- a diamond, when they differ.

Identify consecutive edges in these chains and opposite edges in these diamonds. These identifications preserve numerical pair labels. Conversely, commuting a pair merge successively to the beginning of a chain connects every edge labelled \(p\) to the bottom edge \(\hat0\lessdot\langle p\rangle\).

The order therefore recovers every edge label as an atom. Multisets of labels on saturated chains to an element are exactly its pair-family representatives: merge a family memberwise in one direction, and use the prescribed-lower-representative clause of Lemma 1.1 in the other.

An isomorphism carries these label multisets through its atom bijection. This proves (5). ∎

### 3.3. The unrestricted coatom-completion lemma

For a family \(B\), a **formal split** means splitting one member into two nonempty parts and omitting singleton parts. It produces a family of rank one less.

The next lemma concerns only the covers obtained from the specified family. It does not assert that these are all lower covers of \([B]\).

**Lemma 4 — PROVED.** Work in a sum-free interval. Let \(B\) have at least two members, at least one of size at least three. Put \(Y=[B]\). Suppose \(X\ne Y\) satisfies
\[
\operatorname{rk}X=\operatorname{rk}Y,\qquad m(X)=|B|,
\]
and \(X\) covers \([B^-]\) for every formal split \(B^-\) of \(B\).

Then one of the following holds. In these formulas, addition denotes union of **families of groups**, and \(t\cdot a^3\) means \(t\) copies of the group \(a^3\).

1. \(B=t\cdot a^3\). If \(C(X)=C(B)\), then
   \[
   X=[(t-2)\cdot a^3+\{a^2,a^4\}].
   \tag{6}
   \]
   Otherwise, for some \(x\ne a\),
   \[
   C(X)=C(B)-\{a\}+\{x\},
   \]
   and
   \[
   X=[(t-1)\cdot a^3+\{a^2x\}]
   \tag{7}
   \]
   or
   \[
   X=[(t-2)\cdot a^3+\{a^2,a^3x\}].
   \tag{8}
   \]
   Expressions with \(t-2\) require \(t\ge2\).

2. For \(t,k\ge1\),
   \[
   B=t\cdot a^3+k\cdot ab,\qquad b\ne a.
   \]
   There is a value \(x\), distinct from both \(a,b\), such that
   \[
   b+x=2a,
   \tag{9}
   \]
   and
   \[
   X=[(t-1)\cdot a^3+(k-1)\cdot ab+\{a^2,abx\}].
   \tag{10}
   \]

**Proof.**

Write \(C=C(B)\), and let \(S\) be the multiset of sums of members of \(B\). Since
\[
\operatorname{rk}Z=|C(Z)|-m(Z),
\]
the assumptions give \(|C(X)|=|C|\).

For every formal split, its content is contained in \(C(X)\). This follows by lifting the cover to \(X\) using that **prescribed lower representative**, which Lemma 1.1 permits.

**First suppose \(C(X)=C\).**

If \(B\) contains a pair \(p\), split that pair into singletons. The lower element has one fewer merged entry, and the content difference to \(X\) is exactly \(p\). The cover must merge precisely those two unmerged entries. Hence \(X=Y\), a contradiction.

Thus every member of \(B\) has size at least three. Let \(S_X\) be the merged-sum multiset of \(X\), and put \(\Delta=S_X-S\ne0\).

Choose a member with sum \(s\), and split off an entry \(e\). The resulting merged sums are
\[
S-\{s\}+\{s-e\}.
\]
To reach \(X\), the unmerged entry \(e\) must be merged with some merged entry \(w\). Therefore
\[
\Delta=-\{s,w\}+\{s-e,w+e\}.
\tag{11}
\]
If a positive term in (11) cancels a negative term, then \(w=s-e\), and both terms cancel, giving \(\Delta=0\). Thus, in the strict case, the negative part is exactly \(\{s,w\}\), and \(w\) is the sum of another whole member of \(B\).

It follows that all member sums belong to one fixed multiset \(\{s,t\}\). For an entry \(e\) of a group with sum \(s\), and an entry \(d\) of a group with sum \(t\), equality of the positive parts gives
\[
\{s-e,t+e\}=\{t-d,s+d\}.
\]
The matching \(s-e=s+d\) would give \(e+d=0\), impossible for nonzero nonnegative vectors. Hence
\[
e-d=s-t.
\]
Fixing either entry shows that all groups with sum \(s\) are monochromatic in a value \(a\), and all groups with sum \(t\) are monochromatic in a value \(b\). Write
\[
s=na,\qquad t=mb,\qquad n,m\ge3.
\]
Then
\[
h:=(n-1)a=(m-1)b,\qquad s=h+a,\quad t=h+b.
\tag{12}
\]
The positive part of \(\Delta\) contains \(h\).

If \(n\ge4\), split \(a^n\) into \(a^2\) and \(a^{n-2}\). The lower element has one additional merged entry, so reaching \(X\) requires merging two merged entries. But \(h\) is absent from this lower element:

- the old sums \(s,t\) are larger than \(h\), as measured by the sum of coordinates;
- neither split piece equals \(h\);
- the two split pieces sum to \(s\), not \(h\);
- a sum involving an old entry cannot equal \(h\).

Thus the required new entry \(h\) cannot be produced. This is a contradiction. Similarly \(m\ge4\) is impossible.

Therefore \(n=m=3\), and (12) gives \(a=b\). Every member of \(B\) is \(a^3\), and (11) replaces two entries \(3a\) by \(2a,4a\). This is (6).

**Now suppose \(C(X)\ne C\).**

No member of \(B\) can have size at least four: splitting such a member into two non-singleton parts gives a lower element with content \(C\), which would force \(C\subseteq C(X)\), and equal cardinalities would give equality.

Thus \(B\) consists of pairs and triples. If two distinct values can be split off triples, the union of the resulting contents is \(C\), again forcing equality. Consequently all triples are \(a^3\), for one value \(a\).

Likewise, every pair must contain \(a\); otherwise its deletion, together with a triple split, again recovers all of \(C\). Therefore
\[
C(X)=C-\{a\}+\{x\},\qquad x\ne a.
\tag{13}
\]

If there are no pairs, splitting a triple leaves merged entries \(2a\) and copies of \(3a\). The cover to \(X\) merges \(x\) with one of these. This gives (7) or (8).

Suppose there is a pair \(ab\). Deleting it gives
\[
S_X=S-\{a+b\}+\{b+x\}.
\tag{14}
\]
Splitting a triple and then merging \(x\) with a merged entry \(w\) gives
\[
S_X=S-\{3a,w\}+\{2a,w+x\}.
\tag{15}
\]
Consequently
\[
\{3a,w,b+x\}=\{a+b,2a,w+x\}.
\tag{16}
\]

Here \(3a\ne2a\), and \(3a\ne a+b\). The latter equality would give \(b=2a\in W\), contradicting **sum-freeness**, since \(a^2\in M\).

Equation (16) therefore forces \(w+x=3a\), followed by
\[
\{w,b+x\}=\{a+b,2a\}.
\]
The possibility \(w=2a\) gives \(x=a\), excluded by (13). Hence
\[
w=a+b,\qquad b+x=2a.
\]
This applies to every pair of \(B\), so all pairs are the same \(ab\). It also gives \(b\ne a\), and \(x=b\) would imply \(b=a\). Thus \(a,b,x\) are distinct.

The content and sum multiset in (14) are precisely those of the family in (10). Its bracket is \(X\); since \(X\) belongs to the interval, that representative is admissible. ∎

### 3.4. The general realization-preserving theorem

**Theorem 5 — PROVED.** Let \((W,y)\) and \((W',y')\) be sum-free, with no bound on realization-class sizes. An order isomorphism
\[
\Phi:[W,y]\longrightarrow[W',y']
\]
is induced by a local gluing if and only if:

1. \(\Phi\) preserves simple elements in both directions; and
2. its induced group bijection satisfies (1).

The inducing local gluing is unique.

**Proof.**

The forward implication follows directly from the definition and Theorem 2.3.

For the converse, Lemma 1 proves condition (a). Condition (b) is (1). Together they give a bijection
\[
\psi_*:D(W,y)\longrightarrow D(W',y')
\tag{17}
\]
preserving group sizes and formal splits.

We prove
\[
\Phi([A])=[\psi_*A]\qquad(A\in D).
\tag{18}
\]

Suppose not, and choose a counterexample of least rank \(r\). By (17), minimality applies in both directions. Put
\[
Z=[A],\qquad B=\psi_*A,\qquad X=\Phi(Z),\qquad Y=[B].
\]
Thus \(X\ne Y\).

The family \(A\) is not simple, by the definition of \(\psi\), and is not a pair family, by Lemma 3. The same holds for \(B\).

Every formal split \(B^-\) corresponds to a formal split \(A^-\). Minimality gives
\[
[B^-]=\Phi([A^-])\lessdot X.
\]
Lemma 2 gives
\[
m(X)=m(Z)=|A|=|B|.
\]
Therefore Lemma 4 applies to \(B,X\).

If \(B=t\cdot a^3\), then \(A=t\cdot u^3\) for some value \(u\). Indeed, a simple triple is monochromatic exactly when it has one atom below it.

Every representative of \(Z=[t\cdot u^3]\) has content \(u^{3t}\) and merged sums \(3u\). Hence its groups all have size three, and the only simple groups below \(Z\) are \(u^2,u^3\). But each strict completion in (6)–(8) has either a group of size four or a non-monochromatic triple below it. This contradicts preservation of simple elements and their ranks and atom incidences.

It remains that \(B\) has pairs, so Lemma 4 gives case (10). In particular, \(X\) has a simple triple \(abx\) with three distinct values below it.

Apply the same argument to \(\Phi^{-1}\), the candidate family \(A\), and the distinct element \(\Phi^{-1}(Y)\). Since \(A\) has pairs, only the second case of Lemma 4 is possible. Thus
\[
A=t'\cdot u^3+k'\cdot uv
\]
for two values \(u,v\).

The content of \(Z=[A]\) therefore uses at most two distinct values. Every simple triple below \(Z\) has at most two atoms below it. Its image cannot be the three-distinct-value triple \(abx\), which has three atoms. This is the final contradiction.

Thus (18) holds for every representative. Since \(\Phi\) is injective,
\[
[A]=[B]
\quad\Longleftrightarrow\quad
[\psi_*A]=[\psi_*B].
\]
This is condition (c). Hence \(\psi\) is a local gluing inducing \(\Phi\).

Uniqueness follows from its forced action on simple elements. ∎

**Hypothesis audit.**

- **Sum-freeness** is used for the group/simple correspondence, invariant contents and merged-sum multisets, merged-entry counts, and the exclusion \(b=2a\) in (16).
- **Both directions of simple preservation** give the group bijection, preserve the marked lower ideals used in Lemmas 2–3, and permit the inverse minimal-counterexample argument.
- **Reducedness is not used** in Theorem 5.
- **No entry is assumed to occur once in \(y\)**. Repeated top entries and repeated classes are allowed throughout.
- The proof uses prescribed **lower** representatives in Lemma 1.1. It never assumes that one fixed upper representative supplies every lower cover.

This is the requested general form of Theorem 9.9. In the all-pair case, Lemma 3 also reconstructs the top realization fiber, so every isomorphism automatically satisfies the two hypotheses.

### 3.5. A proved existence class in rank four

**Theorem 6 — PROVED.** Suppose both intervals are reduced and sum-free, have rank at most four, and every realization class has size two or three.

If they have no monochromatic triples, every simple-preserving isomorphism is a local gluing.

In particular, if every triple consists of three distinct values, **every isomorphism is a local gluing**.

**Proof.**

Consider a simple-preserving isomorphism \(\Phi\).

Its restriction to a principal ideal of rank at most three acts memberwise on every representative. For pair-only ideals this is Lemma 3. For mixed rank-three ideals, remove the unmerged bottom entries and use the established rank-three classification:

- Value-injective ideals are covered by [P5, Lemma 6.11].
- In types A, B, C and E, every simple-preserving isomorphism is local.
- Type D is the only remaining obstruction, and it contains a monochromatic triple.

Thus
\[
\Phi([A])=[\psi_*A]
\tag{19}
\]
for every family of rank at most three.

It remains to recover the top realizations in rank four. Reducedness and sum-freeness exclude singleton realization classes. The possible shapes are
\[
(2,2,2,2),\qquad(3,2,2),\qquad(3,3).
\]
Lemma 2 preserves the number of groups and therefore preserves this shape.

The all-pair case is already settled.

For shape \((3,2,2)\), fix a realization \(\{T,p,q\}\), with \(T\) a triple. Above the prescribed simple element \(\langle T\rangle\), the remaining two merges add pairs. This rank-two interval is a chain or diamond, according as \(p=q\) or \(p\ne q\). Equation (19) identifies the pair labels of its intermediate elements as \(\psi(p),\psi(q)\). Hence
\[
\{\psi(T),\psi(p),\psi(q)\}
\]
is a realization.

For shape \((3,3)\), fix a realization \(\{T,U\}\). Once \(T\) is prescribed, its partner is the complementary triple \(W-T\), namely \(U\). The intermediate elements above \(\langle T\rangle\) are
\[
[\{T,p\}],\qquad p\subseteq U,\quad |p|=2.
\]
Their images, by (19), identify the constituent pair set of the complementary target triple as
\[
\{\psi(p):p\subseteq U,\ |p|=2\}.
\]
This is the constituent pair set of \(\psi(U)\). A triple is determined by that pair set, so the target realization is \(\{\psi(T),\psi(U)\}\).

Apply the same argument to the inverse to obtain equality of realization sets. Theorem 5 finishes the proof.

No top value was assumed unique: prescribing a group permits cancellation of one copy of its sum even when that sum is repeated.

Finally, if every triple has three distinct values, the simple elements are exactly
\[
\{\text{rank-one elements}\}
\;\cup\;
\{\text{rank-two elements with three lower covers}\}.
\tag{20}
\]
A non-simple rank-two element is a two-pair family and has at most two lower covers. Thus (20) is intrinsic, and every isomorphism preserves simples in both directions. ∎

The unrestricted existence problem for terminal factors remains open. Theorem 5 does not make condition (1) automatic, as Example 6.2 already shows.

### 3.6. Why the relation-type search is exhaustive

The following reduction proves that the finite search is not merely a search over bounded numerical values.

**Proposition 7 — PROVED.** For reduced sum-free intervals whose classes have size at most three, the realization set and the entire quotient relation on \(D\) are preserved after replacing the numerical kernel by the span of all matched realization equations.

**Proof.**

Let the distinct bottom values be \(v_1,\ldots,v_d\), with multiplicities \(\lambda\), and let
\[
K=\{z\in\mathbb Q^d:\textstyle\sum z_iv_i=0\}.
\]
Fix a realization \(R_0\), with its classes indexed. For every realization \(R\), include every matching of its classes to those of \(R_0\) having equal numerical sums. Let \(L\) be the span of the resulting content-difference vectors. Then \(L\subseteq K\).

A generic positive vector-valued model with kernel exactly \(L\) has the same realization set: all old realizations remain by construction, and an additional realization would also satisfy the equations in \(K\).

Suppose \(A\approx B\). Sum-freeness gives equal contents and a matching of their group sums. Extend \(A\) to a realization \(R\). Because a class has size at most three, it contains at most one member of \(A\). Replace that member by its matched member of \(B\), retaining the same singleton filler and all unused classes. Equal contents give another partition of \(W\), and equal sums give a realization \(R'\).

For each replaced class, its content difference is exactly the difference of the matched members of \(A,B\). This difference lies in \(L\), by comparing the two matched realizations with the same slot of \(R_0\). Hence \(A\approx B\) also holds in the kernel-\(L\) model. The converse follows from \(L\subseteq K\).

All matchings are included, including permutations of equal-sum top classes. Thus repeated entries of \(y\) are covered. ∎

The programs enumerate spans of these finite equation bundles, reject spaces forcing equal bottom values or lacking a positive realization, and reject forbidden class sizes or failures of sum-freeness. These last two rejections are monotone under adding equations, so pruning them loses no valid descendant.

## 4. Searches and the computed rank-four classification

### 4.1. Scope and implementation

The enumeration covers all multiplicity patterns and all relevant relation spaces for the three rank-four shapes. It is not bounded by coordinate size or dimension.

For every non-value-injective model, the program exhaustively tests Proposition 2.6 splittings. In this class, an eligible separated \(u^3\) satisfying (C1), (C2) already splits off as a value-injective chain, by ANS-273, Proposition 5, with the referee’s surjectivity addition. Thus a non-value-injective indecomposable model is terminal. The defective `crosscheck.py` separated-triple test was not used.

Each terminal model was compared with a stored order-type representative; every successful order comparison was followed by a search for a local gluing.

Independent verification used the supplied referee implementation `core273.py`, which enumerates labelled set partitions and constructs the interval by numerical pair merges. It checked all 69 representatives, all automorphisms, and all local-gluing subgroups.

Group names were verified by explicit isomorphisms with standard permutation groups, rather than inferred from their orders or element-order distributions.

Commands, run in the working folder:

```text
python3 -u relations274.py 33 > relations33.log 2>&1
python3 -u relations_fast274.py 322 > relations322_pruned.log 2>&1
python3 -u relations_fast274.py 2222 > relations2222.log 2>&1
python3 -u verify274.py types_33.json types_322.json types_2222.json > verify274_final.log 2>&1
python3 -u simplify274.py > simplify274.log 2>&1
python3 compare274.py types_33.json types_322.json types_2222.json > compare274_final.log
python3 audit274.py > audit274_final.log
python3 table274.py
```

The audit output was:

| Shape | Base patterns | Visited relation spaces | Valid models | Non-value-injective | Terminal models | Types | Local comparisons | Failed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \((3,3)\) | 21 | 97 | 97 | 71 | 71 | 15 | 56 | 0 |
| \((3,2,2)\) | 85 | 10,090 | 1,148 | 973 | 831 | 47 | 784 | 0 |
| \((2,2,2,2)\) | 79 | 2,726 | 2,726 | 2,443 | 1,993 | 7 | 1,986 | 0 |

“Models” here counts base-and-relation representatives, including repetitions of the same isomorphism type.

Independent verification reported:

```text
COUNTS {'representatives': 69, 'automorphisms': 3760,
        'local_gluings': 3558}
MISMATCHES 0
SECONDS 19.433
RSS 27082752
```

The final automorphism audit was:

| Shape | Types | Automorphisms | Simple-preserving | Also realization-preserving | Local |
|---|---:|---:|---:|---:|---:|
| \((3,3)\) | 15 | 129 | 123 | 123 | 123 |
| \((3,2,2)\) | 47 | 475 | 287 | 279 | 279 |
| \((2,2,2,2)\) | 7 | 3,156 | 3,156 | 3,156 | 3,156 |
| **Total** | **69** | **3,760** | **3,566** | **3,558** | **3,558** |

These are finite computed results.

### 4.2. Reading the classification tables

Each row gives a complete numerical representative \((W,y)\).

- \(v^j\) means multiplicity \(j\), not numerical exponentiation.
- The profile \(a,b,c\) means rank sizes \((1,a,b,c,1)\).
- \(r\) is the number of realizations.
- \(G=\operatorname{Aut}[W,y]\).
- \(L\) is its local-gluing subgroup.
- \(D_8\) has order eight.
- Wreath products use the usual imprimitive action; \(C_2\wr V_4\) uses the regular four-point action of \(V_4=C_2^2\).

The exact Hasse diagrams and permutation generators are retained in [verified_types.json](../codex/REQ-274/verified_types.json). Four shorter scalar representatives were obtained from the independently verified vector models by explicitly checking a local gluing of the complete quotients.

#### Shape \((3,3)\): 15 types

| Type | \(W\) | \(y\) | Profile | \(r\) | \(G\) | \(L\) |
|---|---|---|---|---:|---|---|
| T1 | \(14,21,24,25,27,30\) | \(65,76\) | \(10,21,10\) | 2 | \(C_2\wr V_4\) | \(G\) |
| T2 | \(11,13,14,16,21,23\) | \(48,50\) | \(12,30,12\) | 3 | \(S_3\times C_2\) | \(G\) |
| T3 | \(7,8,10,12,14^2\) | \(29,36\) | \(9,18,9\) | 2 | \(C_2^3\) | \(G\) |
| T4 | \(3,6,11,12^2,13\) | \(27,30\) | \(8,15,8\) | 2 | \(D_8\) | \(G\) |
| T5 | \(6,7,9,10^2,11\) | \(26,27\) | \(10,24,10\) | 3 | \(C_2\) | \(G\) |
| T6 | \(9^2,11,12,15,16\) | \(36^2\) | \(6,11,5\) | 1 | \(D_8\) | \(G\) |
| T7 | \(4,6,7^3,8\) | \(18,21\) | \(7,12,7\) | 2 | \(C_2^2\) | \(G\) |
| T8 | \(1,3,5,7^3\) | \(15^2\) | \(5,8,4\) | 1 | \(C_2\) | \(G\) |
| T9 | \(3,6^2,8^2,10\) | \(19,22\) | \(7,13,7\) | 2 | \(C_2\) | \(G\) |
| T10 | \(4,5^2,6^2,7\) | \(16,17\) | \(8,19,8\) | 3 | \(C_2\) | \(G\) |
| T11 | \(6,7,9^2,10^2\) | \(25,26\) | \(7,16,8\) | 2 | \(C_2\) | \(G\) |
| T12 | \(2,3^4,4\) | \(9^2\) | \(4,5,3\) | 1 | \(C_2\) | \(G\) |
| T13 | \(3^2,4^3,5\) | \(11,12\) | \(5,11,6\) | 2 | \(1\) | \(1\) |
| T14 | \(3,4^2,5^3\) | \(13^2\) | \(4,6,3\) | 1 | \(C_2^2\) | \(C_2\) |
| T15 | \(4^2,5^2,6^2\) | \(14,16\) | \(6,11,6\) | 2 | \(C_2^3\) | \(C_2^2\) |

In particular, a single realization does **not** imply value-injectivity in this shape.

#### Shape \((3,2,2)\): 47 types

| Type | \(W\) | \(y\) | Profile | \(r\) | \(G\) | \(L\) |
|---|---|---|---|---:|---|---|
| U1 | \(25,30,34,37,39,40,82\) | \(64,107,116\) | \(9,16,10\) | 2 | \(C_2^2\wr C_2\) | \(G\) |
| U2 | \(1,3,4,6,10,12,14\) | \(13,16,21\) | \(10,16,9\) | 2 | \(C_2^2\wr C_2\) | \(G\) |
| U3 | \(27,33,38,44,45,46,47\) | \(71,91,118\) | \(9,18,11\) | 3 | \(D_8\) | \(G\) |
| U4 | \(19,24,27,28,29,30,38\) | \(57^2,81\) | \(9,18,10\) | 3 | \(S_4\times C_2\) | \(G\) |
| U5 | \(18,20,21,23,32,34,35\) | \(41,55,87\) | \(12,21,11\) | 3 | \(C_2^2\) | \(G\) |
| U6 | \(17,18,19,23,25,29,31\) | \(48,54,60\) | \(13,24,14\) | 3 | \(D_8\times C_2\) | \(G\) |
| U7 | \(16,18,20,22,23,25,27\) | \(43,45,63\) | \(14,26,13\) | 4 | \(C_2^2\) | \(G\) |
| U8 | \(19,23,24^2,26,27,40\) | \(50,66,67\) | \(8,14,9\) | 2 | \(S_3\times C_2^2\) | \(C_2^3\) |
| U9 | \(18,21,25,26,28^2,29\) | \(47,54,74\) | \(9,14,8\) | 2 | \(S_3\times C_2^2\) | \(C_2^3\) |
| U10 | \(15,21,23,24,28,29^2\) | \(44,52,73\) | \(8,16,10\) | 3 | \(C_2\) | \(G\) |
| U11 | \(5,13,16,24,25^2,39\) | \(29,55,63\) | \(7,12,8\) | 2 | \(S_3\wr C_2\) | \(D_8\) |
| U12 | \(12,13,15^2,21,23,24\) | \(36^2,51\) | \(8,16,9\) | 3 | \(D_8\) | \(G\) |
| U13 | \(16,19,23,25^2,27,28\) | \(44,50,69\) | \(8,16,10\) | 3 | \(D_8\) | \(G\) |
| U14 | \(10,11,13,14^2,15,18\) | \(28,29,38\) | \(11,19,10\) | 3 | \(C_2\) | \(G\) |
| U15 | \(9^2,10,12,13,15,16\) | \(25,28,31\) | \(11,20,12\) | 3 | \(S_3\times C_2^2\) | \(C_2^3\) |
| U16 | \(13,14,15,18,19^2,20\) | \(33,34,51\) | \(11,19,10\) | 3 | \(C_2^2\) | \(G\) |
| U17 | \(7,8,9,10^2,11,12\) | \(19,20,28\) | \(13,24,12\) | 4 | \(C_2\) | \(G\) |
| U18 | \(19,21,25,26^2,28,32\) | \(47,51,79\) | \(9,18,10\) | 3 | \(C_2\) | \(G\) |
| U19 | \(8,10^3,11,13,17\) | \(21,28,30\) | \(6,10,7\) | 2 | \(S_3\times C_2\) | \(C_2^2\) |
| U20 | \(7,8,10,11^3,12\) | \(18,19,33\) | \(8,12,7\) | 2 | \(C_2^3\) | \(G\) |
| U21 | \(7,10^3,11,12,13\) | \(20,23,30\) | \(7,14,9\) | 3 | \(C_2^2\) | \(C_2\) |
| U22 | \(6,8,9^3,10,12\) | \(18^2,27\) | \(7,14,8\) | 3 | \(D_8\) | \(G\) |
| U23 | \(6,7,9,10^3,11\) | \(16,20,27\) | \(8,16,9\) | 3 | \(1\) | \(1\) |
| U24 | \(8,9,12,13^2,14^2\) | \(21,22,40\) | \(8,12,7\) | 2 | \(S_3\wr C_2\) | \(D_8\) |
| U25 | \(3,9^2,14,15^2,16\) | \(18,30,33\) | \(7,14,9\) | 3 | \(C_2\) | \(G\) |
| U26 | \(9^2,11,12^2,13,15\) | \(24^2,33\) | \(7,14,8\) | 3 | \(C_2^2\) | \(G\) |
| U27 | \(6,7,8^2,9^2,10\) | \(15,16,26\) | \(10,17,9\) | 3 | \(C_2\) | \(G\) |
| U28 | \(3,9,11,13^2,17^2\) | \(20,26,37\) | \(7,14,9\) | 3 | \(C_2\) | \(G\) |
| U29 | \(10^2,11,13,14^2,15\) | \(24,28,35\) | \(8,13,8\) | 2 | \(S_3\) | \(C_2\) |
| U30 | \(6,7,8^2,9^2,10\) | \(16,17,24\) | \(10,18,10\) | 3 | \(C_2\) | \(G\) |
| U31 | \(7^2,11,12,21^2,22\) | \(28,33,40\) | \(6,12,8\) | 2 | \(C_2\) | \(G\) |
| U32 | \(13,14^2,16,18,20^2\) | \(34^2,47\) | \(6,10,7\) | 2 | \(C_2^2\) | \(G\) |
| U33 | \(4,5,13,14^2,15^2\) | \(19,28,33\) | \(8,16,9\) | 3 | \(C_2\) | \(G\) |
| U34 | \(4,5,6,7^4\) | \(11,14,18\) | \(5,10,7\) | 2 | \(C_2\) | \(G\) |
| U35 | \(3,5,6^4,7\) | \(12^2,15\) | \(5,8,6\) | 2 | \(C_2\) | \(G\) |
| U36 | \(4,5^2,6^3,7\) | \(10,11,18\) | \(7,11,7\) | 2 | \(C_2\) | \(G\) |
| U37 | \(5,7^3,8^2,9\) | \(14,16,21\) | \(6,12,8\) | 3 | \(C_2\) | \(1\) |
| U38 | \(4,5^2,6^3,7\) | \(11,12,16\) | \(7,14,8\) | 3 | \(C_2\) | \(G\) |
| U39 | \(4,5^2,6^3,7\) | \(10,12,17\) | \(7,14,8\) | 3 | \(1\) | \(1\) |
| U40 | \(6,8,9^2,11^3\) | \(17,20,28\) | \(5,10,7\) | 2 | \(1\) | \(1\) |
| U41 | \(2,3^5,4\) | \(6^2,9\) | \(4,6,5\) | 2 | \(S_3\) | \(C_2\) |
| U42 | \(5,7^2,8^2,9^2\) | \(14,16,23\) | \(6,12,8\) | 3 | \(C_2\) | \(G\) |
| U43 | \(7,9^2,10^2,12^2\) | \(19^2,31\) | \(5,9,6\) | 2 | \(C_2\) | \(G\) |
| U44 | \(3,4^4,5^2\) | \(8,9,12\) | \(4,8,6\) | 2 | \(C_2\) | \(1\) |
| U45 | \(3^2,4^4,5\) | \(8^2,11\) | \(4,7,5\) | 2 | \(1\) | \(1\) |
| U46 | \(1,3^2,5^4\) | \(6,10,11\) | \(4,8,6\) | 2 | \(1\) | \(1\) |
| U47 | \(4^2,5^3,6^2\) | \(10^2,15\) | \(4,8,5\) | 2 | \(C_2\) | \(G\) |

#### Shape \((2,2,2,2)\): 7 types

Here \(L=G\), as also follows from Theorem 9.9.

| Type | \(W\) | \(y\) | Profile | \(r\) | \(G=L\) |
|---|---|---|---|---:|---|
| V1 | \(1,2,3,5,6,8,10,12\) | \(7,11,14,15\) | \(8,12,8\) | 2 | \(S_4\wr C_2\) |
| V2 | \(2,3,4,8,9,10,11,15\) | \(12,14,17,19\) | \(10,18,10\) | 3 | \((S_3\wr C_2)\times C_2\) |
| V3 | \(22,26,27,30,31,34,35,38\) | \(57,60,61,65\) | \(11,18,11\) | 3 | \((S_3\wr C_2)\times S_4\) |
| V4 | \(36,39,41,48,50,51^2,53\) | \(87,89,92,101\) | \(9,18,9\) | 3 | \(S_4\times C_2\) |
| V5 | \(14,15,18^2,19^2,22,23\) | \(36,37^2,38\) | \(7,10,7\) | 2 | \(S_4\times C_2\) |
| V6 | \(8,9,10^2,11^2,12,13\) | \(20,21^2,22\) | \(9,16,9\) | 3 | \(S_3\times C_2^2\) |
| V7 | \(1,5^2,8,10^2,12,14\) | \(13,15^2,22\) | \(6,10,6\) | 2 | \(S_3\times C_2\) |

### 4.3. The proper local-gluing subgroups as embedded subgroups

For each representative, number its admissible pair groups lexicographically by their sorted numerical entries. The following atom permutations generate \(L\).

This specifies the subgroup inside the given automorphism group, rather than just its abstract isomorphism type. Local automorphisms are determined by their atom action: the pair sets determine the simple triples, and the local map then acts memberwise on every family.

| Type | Generators on numbered atoms |
|---|---|
| T14 | \((1\,2)(3\,4)\) |
| T15 | \((1\,2)(3\,4)(5\,6)\), \((2\,6)(1\,5)(3\,4)\) |
| U8 | \((1\,3)\), \((4\,7)\), \((6\,8)\) |
| U9 | \((5\,6)\), \((4\,7)\), \((2\,8)\) |
| U11 | \((1\,5)\), \((5\,6)(2\,4)(1\,3)\) |
| U15 | \((7\,9)\), \((5\,10)\), \((8\,11)\) |
| U19 | \((2\,5)\), \((4\,6)\) |
| U21 | \((2\,3)\) |
| U24 | \((2\,3)\), \((1\,4)\), \((7\,8)(5\,6)(3\,4)(1\,2)\) |
| U29 | \((5\,8)\) |
| U37 | none: \(L=1\) |
| U41 | \((1\,4)\) |
| U44 | none: \(L=1\) |

All other rows have \(L=G\).

### 4.4. Comparisons across shapes and with value-injective factors

The value-injective comparison enumerated all 185 generic base patterns in the three shapes. It found 16 terminal patterns representing 13 order types.

Together with the 69 non-value-injective representatives, the comparison output was:

```text
COUNTS {
  'nonvalue_representatives': 69,
  'value_base_patterns': 185,
  'value_terminal_patterns': 16,
  'value_terminal_types': 13,
  'pairs': 3321,
  'candidate_pairs': 0,
  'isomorphic_pairs': 0,
  'without_local': 0
}
```

Thus all 3,321 pairs of distinct stored representatives were already distinguished by the program’s rank-and-cover-degree signature.

Combined with the successful local comparisons within each enumerated type and the value-injective classification of [P5], this gives the stated **computed** rank-four existence result. In particular, no cross-shape or value-injective/non-value-injective counterexample was found.

### 4.5. Direct tests of the reconstruction lemma

The unrestricted coatom-completion lemma was tested directly, without assuming an automorphism.

Command:

```text
python3 -u coatom_general274.py 8 > coatom_general274.log 2>&1
```

Range: all bottom multisets of sizes 3–8 over \(\{5,6,7,8,9\}\), with top consisting of their total sum. These intervals are sum-free because every sum of at least two bottom values exceeds every bottom value.

For each non-simple family containing a group of size at least three, the program intersected the upper-cover sets of all its formal splits and checked every different completion having the same merged-entry count.

Output:

```text
COUNTS {
  'intervals': 1266,
  'families': 143815,
  'strict_completions': 521,
  'fixed_content': 105,
  'changed_content_with_pairs': 176,
  'changed_content_no_pairs': 240
}
MISMATCHES 0
SECONDS 13.807
RSS 17514496
```

The additional check on all 69 classified representatives was:

```text
python3 lemma274.py > lemma274.log
```

with output:

```text
COUNTS {'intervals': 69, 'strict_coatom_completions': 3,
        'predicted_witnesses': 3}
MISMATCHES 0
```

These computations test Lemma 4; its proof is the argument in §3.3.

### 4.6. Additional unrestricted-class searches and resource record

Commands:

```text
python3 -u general274.py 5 7 > general274.log 2>&1
python3 -u general274.py 8 9 > general274_large.log 2>&1
```

These searches retained reduced sum-free, non-value-injective intervals with at least one group of size at least four, and tested **automorphisms**, not arbitrary pairs of intervals.

| Completed range | Bottoms | Retained intervals | Automorphisms | Simple-preserving | Also realization-preserving | Failures |
|---|---:|---:|---:|---:|---:|---:|
| Values 1–5, 4–7 blocks | 736 | 264 | 338 | 325 | 325 | 0 |
| Values 1–8, 4–8 blocks | 12,705 | 19,048 | 31,757 | 30,505 | 30,485 | 0 |

The second command was stopped during the nine-block range to prioritize direct verification of Lemma 4. **No nine-block count is claimed.** The failure-log audit printed:

```text
PARTIAL_LARGE_SEARCH_FAILURE_LINES 0
```

Two preliminary relation enumerations were interrupted before the faster pruned implementation was used. One initial verification pass stopped because its catalogue of standard group models lacked the larger all-pair groups; the completed verification pass includes them and checked all 69 representatives.

All mathematical computation was sequential, used only the Python standard library, and ran with an 1,100-second deadline and a 3 GiB resident-memory guard. Even charging each of the four runs without a final timing the full deadline keeps the total below 90 minutes. The largest reported peak resident memory among completed runs was **55,705,600 bytes**.

No Lean process, external search, outward write, or investigation of replacement-order dependence was performed. All programs and scratch data were written in the designated working folder. The answer file was not written manually.

Final audit timestamp, read with `TZ=Asia/Tokyo date`: **2026-12-18 13:34:25 JST**.

## 5. What I would try next

1. **Attack the remaining existence statement directly.** By Theorem 5, the task is now exactly to show that the simple-element and realization markings on isomorphic terminal factors lie in the same automorphism orbit.

2. **Replace the rank-four computation by structural proofs.** The 69 types and their exact generators provide a finite target. The 13 types with proper local-gluing subgroups isolate where arbitrary automorphisms can change the required markings.

3. **Formalize the unrestricted reconstruction argument.** The useful components are Lemma 1, the recursive recovery of \(m(Z)\), and Lemma 4. Together they prove the realization-preserving theorem without relying on the rank-four enumeration or on an assumption that one representative supplies every lower cover.