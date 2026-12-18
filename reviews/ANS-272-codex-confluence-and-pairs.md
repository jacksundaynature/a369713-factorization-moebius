# REQ-272 — Confluence of separated replacements and intervals with pair classes

## 1. Summary and status

**Target B is proved in every rank, without requiring product splitting. Target A remains open in general**, but the stopping-rule concern can be eliminated: a separated replacement preserves value-injectivity in both directions.

| Item | Status | Result |
|---|---|---|
| A1: Two different separated groups with the same repeated value \(u\) | **PROVED** | Impossible by (C1). Two occurrences of the same separated group are also impossible. |
| A1: Preservation after replacing another separated group | **PROVED in part** | The other group survives and still satisfies (C1) and (C2). The two numerical replacement formulas commute. Preservation of (C3) remains open in general. |
| A1: Diamond under a size condition | **PROVED** | A strict numerical diamond exists whenever \(\lvert y\rvert\le \max(W_{u_1},W_{u_2})\), where \(W_u\) is the multiplicity of \(u\) in \(W\). |
| A1: Shared side value \(v\), or one repeated value appearing as the other group’s side value | **PROVED in part** | These overlaps do not obstruct preservation of (C1), (C2), or commutation of the numerical formulas. The general remaining issue is still (C3). |
| A2: A separated replacement changes a non-value-injective interval into a value-injective interval | **PROVED impossible** | Value-injectivity is invariant under separated replacement. Thus the proposed intermediate stopping event cannot occur. |
| A2: Compatibility with the value-injective normal form | **PROVED** | If a separated replacement is considered on a value-injective factor, its two realization families have exactly the same formal normal form \(N\). |
| A3: Replacement versus product splitting | **PROVED** | A globally separated replacement descends to its factor and preserves the natural product decomposition. If that factor is value-injective, normalizing either version gives the same result. |
| A3: Independence of the complete procedure | **OPEN** | Termination and the proved compatibility results do not settle the remaining replacement/replacement peaks. |
| A4: Searches with 9–17 blocks | **NUMERICAL only** | No failed diamond was found. A separate run included 188 critical pairs on non-value-injective inputs outside the proved size bound. |
| B: Every isomorphism when all realization classes are pairs | **PROVED** | Every isomorphism is induced by a local gluing, in arbitrary rank. Product splitting is unnecessary. |

All proofs below are hand proofs. I use the permitted results of `paper6.md` and [P5]. I make no novelty claim and performed no literature search.

## 2. Counterexamples

No counterexample to the diamond property, to final choice independence, or to Target B was found.

There is one correction to the premise of Target A2:

> A separated replacement cannot make a non-value-injective interval value-injective.

This is proved in §3.3. Consequently, the requested search subclass consisting of inputs with such a transition is empty. The computations also found no change of value-injectivity, but the conclusion rests on the proof.

Failure of the strict diamond property, if eventually found, would not by itself refute independence of the terminal factor lists: further replacements or splitting might still join the two branches.

## 3. Statements and complete proofs

### 3.1. Preliminary facts about two separated groups

Write
\[
G_i=u_i^{k_i}v_i^{\varepsilon_i},
\qquad
b_i=\sigma(G_i),
\qquad
H_i=\{u_i^2,\;G_i-\{u_i\}\},
\]
where \(k_i\in\{3,4\}\) and \(\varepsilon_i\in\{0,1\}\). When \(\varepsilon_i=0\), the symbol \(v_i\) is omitted.

Here \(H_i\) is a multiset of two classes. In particular, if \(G_i=u_i^3\), it contains two copies of \(u_i^2\).

**Lemma 1 — PROVED.** Suppose \((W,y)\) is sum-free and \(G\) is separated.

1. The value \(b=\sigma(G)\) occurs exactly once in \(y\).
2. Neither \(2u\) nor \(b-u\) occurs in \(y\).
3. Different groups of type \(G\) have different sums.
4. Two distinct separated groups cannot have the same repeated value \(u\).

**Proof.**

For the first assertion, fix a realization containing the prescribed class \(G\), as required by (C1). Any other class \(C\) contains \(u\) at most once.

If \(\sigma(C)=b\) and \(C\) is a singleton, then \(b\in W\), contradicting **sum-freeness**, since \(G\in M\). If \(C\) has at least two elements, it is not of type \(G\), and its sum equals that of \(G\), contradicting (C2). This proves the required uniqueness of the occurrence of \(b\).

The same argument applies to the type-\(G\) groups
\[
u^2,\qquad G-\{u\},
\]
and proves the second assertion.

For the third assertion, equality between two different type-\(G\) sums must have the form
\[
iu+v=i'u.
\]
Thus \(v=ju\) for a positive integer \(j\le k\). The case \(j=1\) contradicts \(u\ne v\). If \(j\ge2\), then \(u^j\in M\) has sum \(v\in W\), contradicting **sum-freeness**.

Finally, if two distinct separated classes had the same repeated value \(u\), every realization would contain both by (C1). Each would be an “other class” containing \(u\) at least three times for the other’s (C1), a contradiction. The same argument excludes two occurrences of one separated class. ∎

These arguments incorporate the multiplicity correction in `ANS-271-referee-note.md`, line 15.

**Lemma 2 — PROVED.** Let \(G_1,G_2\) be distinct separated groups in a sum-free interval. After replacing \(G_1\):

- \(G_2\) remains a class of every realization;
- \(G_2\) satisfies (C1) and (C2);
- the interval remains sum-free;
- the two numerical replacement formulas commute.

Moreover, the multisets of new top values belonging to the two replacements have disjoint supports:
\[
\{2u_1,b_1-u_1\}\cap\{2u_2,b_2-u_2\}=\varnothing.
\]

**Proof.**

By Lemma 1, \(u_1\ne u_2\). The canonical realization description supplied by (C3) for \(G_1\) replaces precisely the class \(G_1\) by \(H_1\); all other classes remain.

In particular, \(G_2\) remains. By (C1) for \(G_2\), the old class \(G_1\) contains \(u_2\) at most once. Each class of \(H_1\) is a submultiset of \(G_1\), so it also contains \(u_2\) at most once. This proves preservation of (C1).

The canonical realization description also gives
\[
M(W_1,y_1)\subseteq M(W,y).
\]
Every type-\(G_2\) group remains present because the class \(G_2\) remains. Thus (C2) for \(G_2\) restricts to the new group set. The same inclusion proves preservation of sum-freeness.

Each new top value for replacement \(i\) is the sum of a type-\(G_i\) group. Such a group for \(i=2\) cannot be of type \(G_1\): it contains \(u_2\) at least twice, whereas \(G_1\) contains \(u_2\) at most once. Hence (C2) for \(G_1\) excludes equality between the two sets of new top values. The same reasoning excludes equality of \(b_2\) with a new top value from replacement 1, and conversely.

Therefore both orders of the numerical formulas give
\[
W_{12}=W\uplus\{u_1,u_2\},
\]
\[
y_{12}
=
\bigl(y-\{b_1,b_2\}\bigr)
\uplus
\{2u_1,b_1-u_1,2u_2,b_2-u_2\}.
\tag{1}
\]
This assertion concerns the numerical formulas; it does not yet assert (C3) for the second replacement. ∎

The proof allows all of the following:

- \(v_1=v_2\);
- \(v_1=u_2\);
- \(v_2=u_1\);
- both \(v_1=u_2\) and \(v_2=u_1\).

Thus sharing values is not itself an obstruction.

The two new top entries of one replacement coincide only for \(G=u^3\), when both equal \(2u\). These are two classes \(u^2\), not two separated groups. For the replacements producing \(u^3\) or \(u^3v\), the accompanying \(u^2\) prevents another replacement in the same repeated value by (C1).

### 3.2. A diamond theorem and the exact remaining obstruction

Let
\[
q=|y|,\qquad n_i=W_{u_i}.
\]
Every original realization has the form
\[
\{G_1,G_2\}\uplus R.
\]
Call a realization of the numerical pair in (1) **canonical** if it has the form
\[
H_1\uplus H_2\uplus R
\tag{2}
\]
for one of these residual realizations \(R\).

**Theorem 3 — PROVED.** Under the hypotheses of Lemma 2:

1. The following are equivalent:
   - \(G_2\) is separated after replacing \(G_1\);
   - \(G_1\) is separated after replacing \(G_2\);
   - every realization of \((W_{12},y_{12})\) is canonical.
2. Every noncanonical realization of \((W_{12},y_{12})\), if one exists, has these properties:
   - neither distinguished class of sums \(2u_i,b_i-u_i\) contains \(u_i\);
   - every class contains \(u_i\) at most once;
   - these statements hold for both \(i=1,2\).
3. Consequently, a strict numerical diamond exists if
   \[
   |y|\le \max(W_{u_1},W_{u_2}).
   \tag{3}
   \]

**Proof.**

For a realization of the double replacement, denote its two distinguished classes for replacement \(i\) by \(A_i,B_i\), with
\[
\sigma(A_i)=2u_i,\qquad \sigma(B_i)=b_i-u_i.
\]
When these sums coincide, distinguish the two occurrences arbitrarily. Lemma 2 ensures that the distinguished occurrences for the two different replacements do not overlap.

Suppose first that \(A_i\uplus B_i\) contains \(u_i\). Merge these two classes and remove one occurrence of \(u_i\). This gives a realization of the interval in which only the other replacement has been performed.

In that single-replacement interval, \(G_i\) still satisfies (C1), by Lemma 2. Also, \(b_i\) occurs exactly once: this follows either from Lemma 1 applied to its preserved (C1), (C2) and sum-freeness, or directly from Lemmas 1–2. Therefore the merged class is specifically \(G_i\), giving
\[
A_i\uplus B_i=G_i\uplus\{u_i\}.
\]

The only submultiset of the right-hand side with sum \(2u_i\) is \(u_i^2\). Indeed, one containing \(v_i\) would require
\[
v_i=(2-j)u_i
\]
for some \(j\ge0\). The possibilities \(v_i=u_i\) and \(v_i=2u_i\) are excluded respectively by the definition and **sum-freeness**, since \(u_i^2\in M\); all other possibilities contradict nonzero nonnegative values.

Hence \(A_i,B_i\) are exactly the prescribed classes \(H_i\). The remaining classes are canonical for the other replacement, by its original (C3). Thus the whole double realization is canonical.

It follows that a noncanonical double realization has no \(u_i\) in either \(A_i\) or \(B_i\), for either \(i\).

Now suppose another class \(C\) of such a realization contains \(u_i^2\). Exchange this submultiset of \(C\) with the entire class \(A_i\). Class sums are preserved. The resulting realization has \(A_i=u_i^2\), so the preceding argument makes it canonical. But \(B_i\) was unchanged—it was neither \(A_i\) nor the donor class, because it contained no \(u_i\)—and still contains no \(u_i\). This contradicts the prescribed form
\[
B_i=u_i^{k_i-1}v_i^{\varepsilon_i}.
\]
Therefore every class contains \(u_i\) at most once. This proves assertion 2.

There are \(q+2\) classes in a double realization. Its \(n_i+1\) copies of \(u_i\) must, in a noncanonical realization, lie in distinct classes outside the two distinguished classes for \(i\). Thus
\[
n_i+1\le q,\qquad i=1,2.
\tag{4}
\]
Condition (3) contradicts (4), so it excludes every noncanonical realization.

Finally, if all double realizations are canonical, their group set is a subset of the original \(M\). The canonical descriptions give the realization clauses of (C3) in both orders, while the sum-separation clauses follow by restricting the original (C2). Lemma 2 already supplies (C1) and (C2). Conversely, (C3) for either second replacement, together with the canonical description of the first replacement, gives exactly (2). This proves assertions 1 and 3. ∎

**What remains OPEN.** I have not excluded noncanonical realizations satisfying assertion 2 and
\[
q\ge W_{u_1}+1,\qquad q\ge W_{u_2}+1.
\]
Nor have I proved that the two branches are joinable by later operations if such a realization exists.

This is a two-replacement obstruction. I have not attempted the separately assigned general question whether (C3) follows from (C1) and (C2).

### 3.3. Separated replacement preserves value-injectivity

**Theorem 4 — PROVED.** If a sum-free interval \((W,y)\) is replaced at a separated group \(G\), producing \((W',y')\), then
\[
(W,y)\text{ is value-injective}
\quad\Longleftrightarrow\quad
(W',y')\text{ is value-injective}.
\tag{5}
\]

Reducedness is not needed.

**Proof.**

Let \(T\) be the set of type-\(G\) groups. By Lemma 1 and (C2), the sum of any group in \(T\) identifies that group uniquely among all groups in \(M\).

By **sum-freeness** and Lemma 2.5 of the paper, equivalent families have equal contents and equal multisets of merged sums. Consequently, if
\[
z\approx z',
\]
then their subfamilies consisting of type-\(G\) groups agree exactly:
\[
z_T=z'_T.
\]
Cancel that common subfamily. If \(z\ne z'\), the remaining families are still distinct and equivalent, and contain no type-\(G\) group. They remain admissible because deleting groups preserves admissibility.

The same argument applies after replacement: (C3) gives \(M'\subseteq M\), hence sum-freeness and the required uniqueness of type-\(G\) sums.

It remains to compare admissible families containing no type-\(G\) group. These families are exactly the same before and after replacement.

To see this, use the canonical realizations
\[
\{G\}\uplus R
\quad\longleftrightarrow\quad
H\uplus R.
\]
A group contained in \(G\) but not of type \(G\) can only be \(uv\), if \(\varepsilon=1\). At most one copy of \(uv\) fits into \(G\). Exactly the same possibilities fit into
\[
H=\{u^2,u^{k-1}v^\varepsilon\}:
\]
one copy of \(uv\) fits into the second class, and none into the first. For \(\varepsilon=0\), there is no such group on either side. All residual classes are unchanged.

Thus the set \(D_0\) of admissible families without type-\(G\) groups is common to the two intervals.

For two families in \(D_0\), equivalence is the same on both sides: after cancelling the bottom multiset, its defining equation is independent of \(W\), as in Definition 1.2(c). Equivalently, under sum-freeness it is equality of contents and merged-sum multisets.

Each interval has a nontrivial equivalence precisely when \(D_0\) has one. This proves (5). ∎

**Consequences for the stopping rule.**

- A step-1 sequence starting at a non-value-injective interval remains non-value-injective throughout.
- Therefore there is no “last replacement that makes the interval value-injective.”
- Splitting can expose value-injective factors of a non-value-injective interval. That is a different event.

For completeness, consider a separated replacement on a value-injective interval, even though step 1 does not prescribe it there. Let \(R,R'\) be the unique realization families before and after replacement, viewed as formal multisets over the colours supplied by the distinct bottom values. Then \(R'\) is obtained from \(R\) by rule R2. Hence
\[
N(R)=N(R')
\tag{6}
\]
by [P5, Proposition 5.5], lines 410–412 of the supplied copy. This is equality of formal normal forms, not merely existence of a gluing.

### 3.4. Replacement versus splitting, and the use of Newman’s lemma

**Proposition 5 — PROVED.** Suppose a reduced sum-free interval has a Proposition 2.6 decomposition
\[
[W,y]\cong\prod_j[W_j,y_j],
\]
and \(G\) is globally separated. Then:

1. \(G\) belongs to one factor and is separated in that factor.
2. Replacing \(G\) globally preserves this natural product decomposition, with precisely that factor replaced.
3. If that factor is value-injective, normalizing it before or after the replacement gives the same formal normal form.

**Proof.**

As in the proof of Theorem 9.3, the factor group sets \(M_j\) partition \(M\). Their disjointness follows from injectivity of the union map in Proposition 2.6: if one group belonged to two factors, merging it in either factor would give distinct factor tuples with the same union.

Thus \(G\in M_i\) for a unique \(i\). Every local realization of factor \(i\) extends to a global realization by adjoining realizations of the other factors. Global (C1) therefore implies local (C1), and local (C2) follows by restriction.

Take any realization of the numerically replaced factor \(i\), and extend it by fixed realizations of the other factors. This is a realization of the globally replaced interval. Global (C3) makes it canonical. The two prescribed replacement classes must lie in factor \(i\): their sums \(2u,b-u\) occur nowhere in the original top, by Lemma 1, and the other factors’ tops were unchanged. This proves the local realization clause of (C3). Its sum-separation clause follows by restriction from the global one. Hence \(G\) is locally separated.

Every global rewritten realization is obtained by replacing \(G\) in an original realization. Its original factor assignment therefore supplies (P1) for the rewritten factor data. Both the global interval and factor \(i\) retain their cardinalities by Theorem 5.2, so the original cardinality equality (P2) remains true. Proposition 2.6 gives the claimed product decomposition.

Reducedness ensures that the factors have no inert singleton classes; sum-freeness passes to them by restriction. If factor \(i\) is value-injective, Theorem 4 and equation (6) prove the last assertion. ∎

The resulting critical-pair accounting is:

| Competing operations | Result |
|---|---|
| Splitting / splitting | Covered by Theorem 9.3: a common numerical refinement exists. |
| Replacement / splitting | Covered by Proposition 5, using \(N(R)=N(R')\) when the affected factor is value-injective. |
| Operations on distinct factors | Commute. |
| Normalization / normalization within value-injective data | Covered by [P5, Proposition 5.5]. |
| Normalization / splitting of value-injective data | Compatible: natural splitting separates group coordinates, and the rules defining \(N\) act within those components. The isolated-\(u^2v\) rule may split a component further, with the same result in either order. |
| Replacement / normalization on the same current factor | Not a competing pair under the stated procedure: replacement requires non-value-injectivity, normalization requires value-injectivity. |
| Replacement / replacement on the same non-value-injective factor | Covered under (3); **open in general**. |

For the normalization/splitting row, this can also be seen directly in the formal model. Two classes in different natural factors cannot share a group, since that would violate injectivity of the product union map. Thus different factors share at most one colour occurrence between any two classes. An R2 condition and an isolation condition are consequently unaffected by classes in the other factors. Applying \(N\) factorwise or globally gives the same family, followed by the same further component splitting.

Proposition 9.4 supplies termination. **Newman’s lemma does not yet supply full confluence**, because the unresolved replacement/replacement peaks have not been proved joinable. If those remaining peaks are shown to join—strict diamonds would suffice—the compatibility results above provide the other required kinds of peaks, with value-injective outputs represented by their formal normal forms.

### 3.5. All-pair realization classes: the theorem in arbitrary rank

**Theorem 6 — PROVED.** Let \((W,y)\) and \((W',y')\) be reduced and sum-free. Suppose every class of every realization has exactly two elements, on both sides. Then every isomorphism
\[
\Phi:[W,y]\longrightarrow[W',y']
\]
is induced by a local gluing.

No rank bound, bound on the number of realizations, or product splitting is required.

The proof reconstructs pair labels from the order structure of the interval.

#### Step 1: Uniqueness for two pairs

**Lemma 6.1.** A multiset of two pairs is determined by its content and its multiset of pair sums.

**Proof.** Suppose
\[
\{p,q\},\qquad \{r,s\}
\]
have equal contents and equal sum multisets. Relabel so that \(\sigma(p)=\sigma(r)\).

If \(p=r\), cancellation of contents gives \(q=s\).

Otherwise \(p,r\) have disjoint supports: if they shared a value, cancelling it from their equal sums would force the remaining values to agree, and hence \(p=r\).

Their union therefore has size four and is contained in the common size-four content. It is the whole content. Thus \(q=r\) and \(s=p\), giving the same multiset of pairs. ∎

#### Step 2: Rank-two subintervals are chains or diamonds

All groups in \(M\) are pairs. Accordingly, every upward cover merges two currently unmerged bottom blocks.

Indeed, merging an already merged entry would create a class containing at least three original blocks. Extending to a realization of \(y\) would contradict the all-pair hypothesis. **Sum-freeness** ensures that merged entries cannot be reinterpreted as unmerged bottom values.

For a cover \(X\lessdot Z\), label its edge by the pair \(p\) merged in that cover. This label is well defined: by Lemma 2.5,
\[
C(Z)-C(X)=p.
\tag{7}
\]

Consider a rank-two subinterval \([X,Z]\). Along any saturated chain in it, two pairs are merged. Their total content is
\[
C(Z)-C(X),
\]
and their sum multiset is the multiset difference between the merged sums of \(Z\) and \(X\). These data do not depend on the chain. Lemma 6.1 therefore determines one multiset \(\{p,q\}\) of new pairs.

If \(p=q\), there is one intermediate element, and the interval is a three-element chain.

If \(p\ne q\), either pair can be merged first. The two resulting intermediate elements are distinct by (7), and there are no other possibilities. The interval is a four-element diamond.

In particular:

- the two edges of a three-element chain have the same pair label;
- opposite edges of a four-element diamond have the same pair label.

#### Step 3: Recover labels intrinsically

Define an equivalence relation on the upward Hasse edges using only the poset:

1. identify opposite edges of every four-element rank-two diamond;
2. identify the two consecutive edges of every three-element rank-two chain;
3. take the equivalence relation generated by these identifications.

The preceding step shows that each equivalence class has a single numerical pair label.

Conversely, every edge labelled \(p\) is equivalent to the bottom edge
\[
\hat0\lessdot\langle p\rangle.
\tag{8}
\]

To prove this, take an edge \(X\lessdot Z\) labelled \(p\). By Lemma 1.1, choose a family representative \(f\) of \(X\) extended by the representative
\[
f\uplus\{p\}
\]
of \(Z\). Since all groups are pairs, no member of \(f\) is merged further.

Merge the members of \(f\) in any order, and merge \(p\) last. Move that last merge successively earlier in the chain. Moving it past a distinct pair uses a rank-two diamond and identifies the two corresponding \(p\)-edges. Moving it past another copy of \(p\) uses a three-element chain. Eventually the \(p\)-edge is the bottom edge (8).

Different pairs give different atoms by **sum-freeness** and Lemma 2.5. Since none of the generating identifications changes a pair label, each edge-equivalence class contains exactly one bottom edge.

Thus the poset itself labels every upward cover by a unique atom.

An isomorphism \(\Phi\) preserves this construction. If \(\psi\) is its induced bijection on atoms, then it sends every edge labelled \(p\) to an edge labelled \(\psi(p)\).

#### Step 4: Recover all representatives and realizations

For an element \(Z\), let \(\mathcal F_Z\) be the set of multisets of intrinsic edge labels occurring on saturated chains from \(\hat0\) to \(Z\).

Then
\[
\mathcal F_Z
=
\{f\in D:[f]=Z\}.
\tag{9}
\]

Every admissible family \(f\) of pairs can be merged one pair at a time, in any order, giving such a chain. Conversely, a saturated chain can be lifted successively using Lemma 1.1. Each cover adds its labelled pair, and no earlier merged pair is merged further. Hence the accumulated label multiset is a representative of its endpoint.

It follows that
\[
\psi(\mathcal F_Z)=\mathcal F_{\Phi(Z)}.
\tag{10}
\]

Taking \(Z=y\), the family representatives are exactly the realizations, because the hypothesis says that every realization consists entirely of pairs. Thus \(\psi\) preserves realizations with their multiplicities.

Taking all \(Z\), equation (10) shows that \(\psi\) preserves admissible families and their equivalence relation:
\[
f\approx g
\quad\Longleftrightarrow\quad
\psi(f)\approx\psi(g).
\tag{11}
\]

#### Step 5: Verify local gluing and recover the given isomorphism

Identify atoms with pair groups using Lemma 2.5. The bijection
\[
\psi:M\longrightarrow M'
\]
satisfies Definition 1.2:

- **(a)** A nonempty family of pair groups fits into a pair precisely when it consists of that pair alone. Every bijection of pair groups preserves this condition.
- **(b)** Realizations are preserved by (10) at the top.
- **(c)** Family equivalence is preserved by (11).

Therefore \(\psi\) is a local gluing.

For any representative \(f\) of \(Z\), equation (10) gives
\[
[\psi(f)]=\Phi(Z).
\]
Hence the local-gluing isomorphism is the original \(\Phi\), not merely some isomorphism with the same source and target. ∎

This proof allows distinct realizations to share pairs and allows the proper part to be connected. It replaces the rank-three argument based on components of the proper part with an intrinsic reconstruction from rank-two subintervals.

## 4. Searches: ranges, counts, commands, and verification

All programs were written in the working folder and use only the Python standard library. They do not import the author’s programs.

The counts below are counts of generated inputs and tested configurations, **not counts of distinct isomorphism classes**. Random generation can repeat numerical inputs.

### 4.1. Independent implementation checks

`exact_search.py` enumerates realizations by exact submultiset sums, constructs the group set, checks (C1) and (C2), and tests (C3) by comparing the complete rewritten realization set with the prescribed canonical set.

Once that realization equality holds, the rewritten group set is a subset of the original one; the sum-separation part of (C3) therefore follows from the checked (C2).

The separate program `verify_core.py` cross-checks this implementation against:

- enumeration of labelled set partitions, subsequently forgetting labels;
- direct pair-merge edges on numerical multisets;
- backward reachability from each proposed top.

Command:

```text
python3 verify_core.py > verify_core.log
```

Range: every bottom multiset of 2–6 positive integers from \(\{1,2,3,4\}\), and every attainable top.

Output:

```text
bottom_multisets: 205
intervals: 4092
sum_free: 2643
separated_rewrites: 425
```

All assertions passed. These include equality of realization sets, equality of the numerical interval elements in the sum-free cases, and preservation of value-injectivity for the separated rewrites.

### 4.2. Main diamond search, 9–17 blocks

Command:

```text
python3 exact_search.py --per-size 3000 --seed 272 > search_3000.log
```

The generator uses:

- scalar values \(1,\ldots,9\);
- nonzero vectors in \(\{0,1,2,3\}^2\);
- scalar values \(11,\ldots,18\).

It seeds two classes of the prescribed replacement shapes, fills the remaining mass with small classes, and in part of the search inserts the collision kernel based on
\[
13+15=2\cdot14.
\]
Every resulting interval is checked from the definitions. No sum-freeness or separation condition is inferred from the intended construction.

For each accepted input with at least two separated groups, the program tests every unordered pair of separated groups, both replacement orders, all double-replacement realizations, and preservation of value-injectivity for every available single replacement.

| Blocks | Generated | Reduced, sum-free | At least two separated groups | Of these, non-value-injective | Critical pairs tested |
|---:|---:|---:|---:|---:|---:|
| 9 | 3,000 | 2,267 | 1,501 | 0 | 1,517 |
| 10 | 3,000 | 2,190 | 1,345 | 0 | 1,355 |
| 11 | 3,000 | 2,039 | 1,033 | 120 | 1,039 |
| 12 | 3,000 | 1,967 | 898 | 218 | 912 |
| 13 | 3,000 | 1,881 | 681 | 302 | 681 |
| 14 | 3,000 | 1,803 | 484 | 293 | 486 |
| 15 | 3,000 | 1,770 | 389 | 240 | 391 |
| 16 | 3,000 | 1,709 | 306 | 195 | 310 |
| 17 | 3,000 | 1,679 | 241 | 140 | 241 |
| **Total** | **27,000** | **17,305** | **6,878** | **1,508** | **6,932** |

Additional output:

```text
diamonds_passed: 6932
shared_value_pairs: 832
single_rewrites: 13783
vi_changed: 0
```

Thus no failure was found. The value-injective inputs test the mathematical replacement property, even though step 1 would not be applied to them in the stated procedure.

The zero counts in the non-value-injective column for 9 and 10 blocks are properties of this sampled run, not impossibility assertions.

### 4.3. Search outside the proved diamond bound

Command:

```text
python3 exact_search.py --per-size 1000 --seed 273 > search_1000_bound.log
```

This uses the same block range and generator, with another seed and additional counters for
\[
|y|>\max(W_{u_1},W_{u_2}).
\]

Output totals:

```text
generated: 9000
reduced_sum_free: 5740
two_separated: 2257
non_value_injective: 498
critical_pairs: 2263
nonvi_critical_pairs: 498
outside_proved_bound: 394
nonvi_outside_proved_bound: 188
diamonds_passed: 2263
shared_value_pairs: 292
single_rewrites: 4517
vi_changed: 0
```

In particular, **188 critical pairs on non-value-injective inputs outside the proved bound passed**. This is numerical evidence only.

### 4.4. Complete branch enumeration on recorded examples

Command:

```text
python3 verify_branches.py > verify_branches.log
```

This program takes the first recorded non-value-injective example for each block count 11–17 from `search_3000.log`. It enumerates all permitted replacement choices, all Proposition 2.6 splits, and the value-injective normal forms.

| Blocks | Distinct terminal lists | Number of terminal factors |
|---:|---:|---:|
| 11 | 1 | 3 |
| 12 | 1 | 3 |
| 13 | 1 | 3 |
| 14 | 1 | 4 |
| 15 | 1 | 3 |
| 16 | 1 | 5 |
| 17 | 1 | 4 |

Output totals:

```text
states: 103
rewrite_choices: 28
multiple_rewrite_states: 7
split_choices: 122
multiple_split_states: 23
```

The terminal lists agree exactly in the program’s representation: numerical data for remaining non-value-injective factors, and formal normal-form families retaining the original colour names for value-injective factors. No isomorphism or gluing search was needed to identify these lists.

This is a check on seven inputs, not a general confluence proof.

### 4.5. Checks of the all-pair reconstruction

Command:

```text
python3 verify_pairs.py > verify_pairs.log
```

Range: 50 generated inputs in each rank \(3,\ldots,8\), with bottom values in \(\{20,\ldots,27\}\), and tops formed by pairing the bottom entries.

Every top value lies between 40 and 54. A singleton is too small and a class of at least three entries is too large, so all realization classes are necessarily pairs.

The program verifies every rank-two subinterval, constructs the intrinsic equivalence relation on Hasse edges, and checks that each edge class has exactly one bottom edge and exactly one numerical pair label.

Output totals:

```text
intervals: 300
realizations: 486
nodes: 37272
covers: 141335
three_element_intervals: 7396
diamonds: 229815
multiple_realizations: 84
shared_pair: 83
```

All assertions passed. The `shared_pair` count records inputs with two distinct realizations sharing a pair. These checks support the proof’s reconstruction mechanism; they are not a substitute for Theorem 6.

## 5. What I would try next

1. **Target the exact double-replacement obstruction.** Search directly for a realization of (1) in which every class contains each \(u_i\) at most once and the two distinguished classes for replacement \(i\) contain no \(u_i\). The necessary inequalities (4) allow many candidates to be discarded before realization enumeration.

2. **Retain joinability as a separate target.** If such a double realization is found while both original replacements satisfy (C3), first verify the strict-diamond failure independently, then enumerate later replacements and splits. A failed strict diamond need not give different terminal factor lists.

3. **Formalize the pair-label reconstruction.** The essential additions are Lemma 6.1, the chain-or-diamond description of rank-two intervals, and the proof that each Hasse-edge equivalence class meets exactly one bottom edge. These give the full all-pair theorem without a rank-by-rank classification.