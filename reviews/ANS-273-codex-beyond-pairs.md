# REQ-273 — Beyond pair classes

The arbitrary-rank structural classification remains **open**. The main proved advances are a complete classification of the non-value-injective rank-three case with triples, an extension of the “only if” statement to all rank-three intervals in the requested class, and a reduction of arbitrary-rank automorphisms to their action in ranks one and two.

There is also a 29-element terminal example whose automorphisms require an exception beyond copies of Theorem 9.5 and Example 9.7 on product factors. It does **not** refute Conjecture 7.1.

## 1. Summary

| Item | Status | Result |
|---|---|---|
| Conjecture 7.1 for rank-three intervals whose realization classes all have size two or three | **PROVED** | The pair case is Theorem 9.9; the remaining non-value-injective case has five numerical patterns and four local-gluing types. |
| Automorphism groups of those non-value-injective five-block intervals | **PROVED** | The groups are \(D_8,C_2,C_2,S_3,C_2^2\), with local-gluing subgroup orders \(8,2,2,2,2\), respectively. |
| Only the stated exceptional product factors are needed | **REFUTED**, in this literal factorwise form | The terminal 29-element example below has automorphism group \((S_3\times S_3)\rtimes C_2\), but only eight local-gluing automorphisms. It contains no interval of the types in Theorem 9.5 or Example 9.7. |
| Arbitrary-rank structural classification for classes of size at most three | **OPEN** | A complete finite reconstruction criterion is proved, but not a structural list of all exceptional mechanisms. |
| Effect of separated replacements in this class | **PROVED** | A candidate \(u^3\) satisfying (C1) and (C2) already splits off as a value-injective three-element chain. Such replacements are unnecessary on the non-value-injective indecomposable factors. |
| Simple-preserving implies local gluing | **REFUTED** | The known example \(W=\{1,3,3,3,5\}\), \(y=\{6,9\}\) already refutes it. |
| Repair retaining (a), (b), and weakening only (c) | **REFUTED** | In that example the bijection forced by the simple-element action fails **(b)**. |
| Simple-preserving, plus preservation of realizations, implies local gluing for classes of size at most three | **NUMERICAL only** | No failure in the searches below. This is a precise remaining conjecture. |
| A counterexample to Conjecture 7.1 itself | **OPEN; none found** | All tested terminal isomorphism types admitted local gluings to their chosen representatives. |

All proofs below are hand proofs, not Lean formalizations. No claim of novelty is made.

## 2. Counterexamples and explicit witnesses

### 2.1. Why weakening only condition (c) cannot repair the simple-preserving statement

This is the \(k=0\) case of Theorem 9.5, included explicitly because it determines which proposed repair is possible.

Let
\[
W=\{1,3,3,3,5\},\qquad y=\{6,9\}.
\]
Its realizations are
\[
\{15,333\},\qquad \{135,33\}.
\]
Here, for example, \(15\) denotes the group \(\{1,5\}\).

Write the atoms as
\[
p=15,\qquad q=13,\qquad r=35,\qquad d=33.
\]
The rank-two elements are the two simple elements
\[
X=\langle135\rangle,\qquad Y=\langle333\rangle
\]
and the three non-simple elements
\[
[\{d,p\}],\quad [\{d,q\}],\quad [\{d,r\}].
\]
Their lower-cover sets are
\[
\mathrm{LC}(X)=\{p,q,r\},\qquad
\mathrm{LC}(Y)=\{d\},\qquad
\mathrm{LC}([\{d,z\}])=\{d,z\}.
\]

Consequently, every permutation of \(p,q,r\), fixing \(d,X,Y\) and permuting the corresponding non-simple elements, is an automorphism. It preserves simple elements in both directions.

Take the transposition \(p\leftrightarrow q\). Any inducing bijection of \(M\) is forced by its action on simple elements. It therefore sends the realization
\[
\{15,333\}
\]
to
\[
\{13,333\},
\]
which is not a realization—or even an admissible family, since it uses four copies of \(3\).

Thus the forced bijection fails condition **(b)**. No weakening of **(c)** while retaining **(b)** can describe this automorphism.

This argument uses sum-freeness to identify simple elements with groups. Reducedness and uniqueness of individual entries of \(y\) are not needed for the obstruction.

### 2.2. A terminal 29-element interval with Boolean-branch automorphisms

Let
\[
W=\{1,2,3,4,4,6,6\},\qquad y=\{5,7,14\}.
\tag{1}
\]

Its complete realization list is
\[
R_A=\{14,34,266\},\qquad
R_B=\{16,23,446\}.
\tag{2}
\]

To verify completeness directly, the class summing to \(5\) must be \(14\) or \(23\). After choosing \(14\), the class summing to \(7\) must be \(34\), leaving \(266\). After choosing \(23\), it must be \(16\), leaving \(446\).

The group set consists of the eight pairs
\[
14,\ 34,\ 26,\ 66,\ 16,\ 23,\ 44,\ 46
\]
and the two triples \(266,446\). Their sums belong to
\[
\{5,7,8,10,12,14\},
\]
which is disjoint from the bottom-value set \(\{1,2,3,4,6\}\). Hence the interval is sum-free. Both realizations consist entirely of non-singleton classes, so it is reduced.

#### Complete description of the poset

For the first realization, introduce four Boolean coordinates
\[
(P,Q,R,S)=(14,34,26,66).
\]
A subset of these coordinates represents the selected pairs, except that selecting both \(R,S\) means selecting the triple \(266\) instead. Applying brackets gives a copy of \(B_4\).

For the second realization use
\[
(P',Q',R',S')=(16,23,44,46),
\]
with simultaneous selection of \(R',S'\) interpreted as \(446\). This gives another copy of \(B_4\).

The two copies have exactly three common elements:

- the bottom \(W\);
- the top \(y\);
- the coatom
  \[
  z=[\{14,34,26\}]
   =[\{16,23,44\}]
   =\{5,6,7,8\}.
  \tag{3}
  \]

For completeness, the coatom values in the two copies are:

| First copy | Second copy |
|---|---|
| \(\{5,6,7,8\}\) | \(\{5,6,7,8\}\) |
| \(\{2,5,7,12\}\) | \(\{4,5,7,10\}\) |
| \(\{3,4,5,14\}\) | \(\{2,3,7,14\}\) |
| \(\{1,4,7,14\}\) | \(\{1,5,6,14\}\) |

There are no coincidences in rank one. In rank two, distinct two-pair families cannot coincide by Lemma 1 below; simple elements cannot coincide with non-simple ones by sum-freeness, and the two simple triples have different contents.

Every cover extends to a chain ending in a realization, so there are no additional covers beyond those supplied by these two Boolean copies. This proves the asserted description.

It follows that the rank sizes are
\[
(1,8,12,7,1),
\]
and the interval has \(16+16-3=29\) elements.

#### Automorphism group

The coatom \(z\) is intrinsic: it has six lower covers, while every other coatom has three.

After deleting the bottom, top, and \(z\), the Hasse diagram has two connected components, corresponding to the two Boolean copies. An automorphism therefore either preserves the copies or exchanges them.

Within either \(B_4\), fixing the distinguished coatom permits arbitrary permutations of its three atoms and fixes the fourth atom. Therefore
\[
\operatorname{Aut}[W,y]\cong
(S_3\times S_3)\rtimes C_2,
\tag{4}
\]
where \(C_2\) exchanges the copies.

The simple rank-two element in the first copy is the edge with coordinates \(\{R,S\}\). Since \(S\) is the unique atom outside the distinguished coatom, preserving that simple element forces \(R\) to be fixed. The same argument applies to \(R'\) in the other copy. Thus
\[
\operatorname{Aut}_{\mathrm{simple}}[W,y]
\cong (C_2\times C_2)\rtimes C_2.
\tag{5}
\]

Every automorphism in (5) is a local gluing: it preserves containment, exchanges or preserves the two realizations, and preserves the complete list of coincidences—bottom, top, and (3). Hence
\[
\operatorname{Aut}_{\mathrm{local}}[W,y]
=\operatorname{Aut}_{\mathrm{simple}}[W,y],
\qquad
|\operatorname{Aut}_{\mathrm{local}}|=8.
\tag{6}
\]

An explicit non-local automorphism exchanges \(P\) and \(R\) in the first Boolean copy and fixes the second copy. It fixes their common elements, so it is well defined. It sends
\[
\langle266\rangle
\longmapsto
[\{14,66\}],
\]
a simple element to a non-simple one.

#### Why this example is terminal

There is no eligible separated group: the only triples are \(266\) and \(446\), neither of the form \(u^3\).

There is also no nontrivial Proposition 2.6 splitting. Here the fact that **each entry of \(y\) occurs once** is essential: a factor must receive a fixed subset of the three numerical top entries. Compare the contents assigned by the two realizations:
\[
\begin{aligned}
\delta_5&=e_1+e_4-e_2-e_3,\\
\delta_7&=e_3+e_4-e_1-e_6,\\
\delta_{14}&=e_2+e_6-2e_4.
\end{aligned}
\]
Their sum is zero, but none is zero. Since there are three entries, no nonempty proper subset has zero sum of differences. Thus no proper subset of the top entries has realization-independent content, contradicting (P1) for any proposed splitting.

Finally, the interval is not value-injective, so step 3 does not apply.

#### What this refutes

This refutes the proposed exception list when interpreted as allowing only the stated exceptional **product factors**. It also rules out an interpretation using copies of the stated examples as intervals:

- every rank-three interval here has 8 or 14 elements;
- therefore there is no 11-element interval of Example 9.7 or the \(k=0\) case of Theorem 9.5;
- the \(k=1\) case of Theorem 9.5 has rank four and 17 elements, whereas the only rank-four interval here is the whole 29-element interval;
- larger \(k\) have rank greater than four.

If “of the kinds” is intended to allow arbitrary extensions through surrounding realizations, that extension operation needs a precise definition. The example identifies a mechanism such a definition must accommodate.

It is **not** a counterexample to Conjecture 7.1: the identity is a local gluing from this terminal interval to itself.

The Boolean description, all covers, and all automorphisms were checked by
```text
python3 verify_witness.py > verify_witness.log
```
with output including:
```text
rank_sizes [(0, 1), (1, 8), (2, 12), (3, 7), (4, 1)]
cover_edges 63
automorphisms 72 simple_preserving 8 local_gluings 8
MISMATCHES 0
```

## 3. Statements and complete proofs

### 3.1. Complete rank-three classification beyond pairs

**Lemma 1 — PROVED.** Two families consisting of two pairs are equal if their contents and multisets of sums are equal.

**Proof.** Write the families as \(\{p,q\}\) and \(\{r,s\}\), and match sums so that \(\sigma(p)=\sigma(r)\).

If \(p=r\), cancellation of contents gives \(q=s\).

Otherwise \(p,r\) have disjoint supports: a common value could be cancelled from their equal sums, forcing equality of the remaining values and hence \(p=r\). Their multiset union consequently has size four and is contained in the common size-four content. It is that whole content. Therefore \(q=r\) and \(s=p\). ∎

The lemma itself does not require reducedness or sum-freeness. Sum-freeness is needed when applying it to equality of numerical interval elements, via Lemma 2.5.

**Theorem 2 — PROVED.** Suppose \((W,y)\) is sum-free, \(|W|=5\), and every realization consists of a pair and a triple.

1. There are at most two realizations.
2. The interval is not value-injective exactly when there are two realizations.
3. In that case there are distinct pairs \(P,Q\) of equal sum, with disjoint supports, and a value \(e\), such that
   \[
   W=P\uplus Q\uplus\{e\},\qquad
   y=\{\sigma(P),\sigma(P)+e\},
   \tag{7}
   \]
   and the realizations are exactly
   \[
   \{P,Q+e\},\qquad \{Q,P+e\}.
   \tag{8}
   \]

**Proof.**

A realization is determined by its pair.

First, two distinct realization pairs cannot have different sums. If they did, their sums would be the two entries of \(y\), so their combined sum would be \(\sigma(W)\).

If the pairs had no common value, their union would use four entries of \(W\), leaving a nonzero value whose sum would have to be zero.

Otherwise their multiset intersection consists of one value \(u\). Let \(L\) be the complement in \(W\) of their multiset union. Then \(|L|=2\), and equality of total sums gives
\[
\sigma(L)=u.
\]
Moreover \(L\) is contained in the complementary triple of either realization. Thus \(L\in M\), contradicting **sum-freeness** because \(u\in W\).

Therefore all realization pairs have the same sum. Distinct equal-sum pairs have disjoint supports, by cancellation as in Lemma 1. Three such pairs would require at least six entries of \(W\). Hence there are at most two.

When there are two, call their pairs \(P,Q\). Their union uses four entries, leaving \(e\), and (7)–(8) follow.

Finally, every rank-two family is either a single triple or two pairs. Simple representatives are unique by sum-freeness. A simple and a non-simple family cannot represent the same element, again by sum-freeness. Two-pair representatives are unique by Lemma 1. Thus a nontrivial coincidence can occur only at the top, where the representatives are precisely the realizations. This proves assertion 2. ∎

Reducedness was not used in this proof; it holds automatically under the stated realization hypothesis.

There are exactly five possibilities for the multiplicity pattern in (7). Different letters in each row denote different values, and \(\sigma(P)=\sigma(Q)\) is imposed.

**Theorem 3 — PROVED.** Under the non-value-injective hypotheses of Theorem 2, the classification is:

| Type | \(P\) | \(Q\) | Extra value \(e\) | Rank sizes | Automorphism group | Simple-preserving order | Local-gluing order |
|---|---|---|---|---|---|---:|---:|
| A | \(ab\) | \(cd\) | a new value \(e\) | \(1,6,7,1\) | \(D_8\), order 8 | 8 | 8 |
| B | \(ab\) | \(cd\) | \(a\) | \(1,5,6,1\) | \(C_2\) | 2 | 2 |
| C | \(aa\) | \(bc\) | a new value \(d\) | \(1,5,6,1\) | \(C_2\) | 2 | 2 |
| D | \(aa\) | \(bc\) | \(a\) | \(1,4,5,1\) | \(S_3\) | 6 | 2 |
| E | \(aa\) | \(bc\) | \(b\) | \(1,4,5,1\) | \(C_2^2\) | 2 | 2 |

Types B and C are related by a local gluing. Apart from this identification, the four resulting types are pairwise non-isomorphic.

Every interval in the table is terminal under steps 1–3. Consequently, every isomorphism between two such intervals is a local-gluing isomorphism composed with an automorphism of type D or E; the other types need no exception.

**Proof.**

The pairs \(P,Q\) have disjoint supports. They cannot both be repeated pairs: \(2a=2b\) would imply \(a=b\). If both pairs are squarefree, the extra value is either new or belongs to one of the pairs, giving A and B. If one pair is repeated, the extra value is either new, its repeated value, or a value in the other pair, giving C, D, and E.

By Theorem 2, the only coincidence of distinct families is the identification of the two realizations at the top. Thus the entire rank-three poset is specified by its atoms and the following rank-two lower-cover sets. Letters in this table are abstract atom names.

| Type | Simple rank-two elements | Non-simple rank-two lower-cover sets | Realizations |
|---|---|---|---|
| A | \(X:\{p,r,s\}\), \(Y:\{q,t,u\}\) | \(pq,pt,pu,qr,qs\) | \(\{p,Y\},\{q,X\}\) |
| B, C | \(X:\{p,r\}\), \(Y:\{q,s,t\}\) | \(pq,qr,ps,pt\) | \(\{q,X\},\{p,Y\}\) |
| D | \(X:\{p,q,r\}\), \(Y:\{d\}\) | \(dp,dq,dr\) | \(\{p,Y\},\{d,X\}\) |
| E | \(X:\{d,r\}\), \(Y:\{p,q\}\) | \(dp,dq,pr\) | \(\{p,X\},\{d,Y\}\) |

Here \(pq\) means the lower-cover set \(\{p,q\}\), not a numerical group.

These tables follow by either leaving the triple intact or replacing it by one of its constituent pair types, independently of retaining the separate pair.

For A, \(p,q\) are the two atoms incident with four rank-two elements. The other atoms form two interchangeable pairs. The automorphism group is
\[
(C_2\times C_2)\rtimes C_2\cong D_8.
\]
Every such automorphism preserves the two simple triples and the realization set.

For B and C, \(p\) is distinguished by incidence degree four and \(q\) by degree three. The atom \(r\) is then distinguished, leaving only \(s\leftrightarrow t\). The displayed marked tables and realization sets are identical, which also gives a local gluing between B and C.

For D, the singleton lower-cover set distinguishes \(d\), while \(p,q,r\) can be permuted arbitrarily. All these permutations preserve simple elements. Preservation of realizations requires \(p\) to be fixed, leaving exactly the two local gluings.

For E, the rank-two incidence graph is \(K_4\) with the edge \(qr\) removed. Its automorphism group independently exchanges the degree-three vertices \(d,p\) and the degree-two vertices \(q,r\), giving \(C_2^2\). The simple matching
\[
\{\{d,r\},\{p,q\}\}
\]
is preserved exactly by the identity and the simultaneous exchange. These two maps preserve the realizations.

For classes of size at most three, condition (a) reduces to preservation of single-group containment: two groups cannot fit into one triple. Thus all the claimed local maps satisfy (a). The realization column verifies (b). Since the only nontrivial equivalence class is the top realization class, it also verifies (c).

The atom counts distinguish A, B/C, and D/E. D has singleton and three-element rank-two lower-cover sets, whereas E has only two-element lower-cover sets. Thus D and E are not isomorphic.

To prove terminality, the two top values in (7) are distinct because \(e\ne0\). **Each therefore occurs once in \(y\).** A nontrivial product splitting would have to assign the smaller top entry to a fixed content, but that content is \(P\) in one realization and \(Q\) in the other. Hence (P1) fails.

The only possible separated class is \(u^3\); in type D it occurs in only one realization, and in the other types it does not occur. Thus step 1 cannot apply. The interval is non-value-injective, so step 3 cannot apply.

Finally, choose a local gluing between two intervals of the same type. Composing any given isomorphism with its inverse leaves an automorphism of the source, whose group has just been classified. ∎

Types D and E are respectively the \(k=0\) family of Theorem 9.5 and the pattern of Example 9.7.

**Corollary 4 — PROVED.** Conjecture 7.1 holds for reduced sum-free intervals of rank three when every realization class has size two or three.

**Proof.**

If a realization has \(p\) pairs and \(t\) triples, then
\[
p+2t=3.
\]
Thus the possibilities are three pairs, with six bottom blocks, or one pair and one triple, with five bottom blocks.

The all-pair comparison is covered by Theorem 9.9. The non-value-injective five-block comparison is covered by Theorem 3. Comparisons between value-injective intervals are covered by [P5].

It remains to exclude isomorphisms crossing these cases.

A value-injective five-block interval has at most
\[
2\,|U(T)|\le 2\cdot5=10
\]
elements. A value-injective three-pair interval has at most \(2^3=8\) elements. The non-value-injective five-block types all have at least 11 elements, so they cannot be isomorphic to these value-injective intervals.

A non-value-injective three-pair interval has disconnected proper part. Indeed, two distinct realizations cannot share a pair: cancelling it would give two equal-content, equal-sum families of two pairs, which are equal by Lemma 1. Moreover every proper nonzero element has its unique pair-family representative. The proper parts contributed by different realizations therefore have no intersections or comparabilities.

By contrast, every five-block interval has connected proper part. For a single realization, its separate pair atom is connected to every different pair atom in its triple through their joint rank-two element. The simple triple is connected to its atoms. For two realizations, connectedness also follows directly from the tables above.

Thus no non-value-injective three-pair interval is isomorphic to a five-block interval. This exhausts the cases. ∎

### 3.2. Separated triples already split off

**Proposition 5 — PROVED.** Suppose every realization class has size two or three. If \(G=u^3\) satisfies (C1) and (C2), then
\[
[W,y]\cong
[u^3,\{3u\}]
\times
[W-u^3,\ y-\{3u\}]
\tag{9}
\]
by Proposition 2.6. The first factor is a value-injective three-element chain.

In particular, a non-value-injective factor indecomposable under Proposition 2.6 admits no separated replacement.

**Proof.**

The only eligible separated group in this class is \(u^3\). By (C1), every realization contains this class, and its other classes contain \(u\) at most once.

First, **\(3u\) occurs once in \(y\)**. Another singleton class of sum \(3u\) would contradict sum-freeness. Another non-singleton class would not be of type \(G\), and its sum would contradict (C2). A second \(u^3\) class is excluded by (C1).

Thus (C1) gives (P1) for the indicated splitting.

The first factor has precisely the states
\[
\{u,u,u\},\qquad \{u,2u\},\qquad \{3u\}.
\]
Neither \(2u\) nor \(3u\) can occur in a state of the second factor. They cannot be unmerged entries, by **sum-freeness**. They cannot be merged entries, by **(C2)**, since every residual class contains \(u\) at most once.

Consequently, the presence of \(2u\), the presence of \(3u\), or the absence of both identifies the first-factor state from a union. Cancelling that state determines the second-factor state. This proves (P2), hence (9).

No use of (C3) was needed. Reducedness was not needed for the product argument. ∎

Therefore, within the requested class, one may split first: the remaining non-value-injective indecomposable factors need no step-1 replacement. This does not address the separately assigned two-replacement problem.

### 3.3. Arbitrary rank: exact reconstruction from ranks one and two

The following is an exact finite description of the automorphism group. It is not a structural enumeration of all possible groups.

**Theorem 6 — PROVED.** Let \(P=[W,y]\) be sum-free with all realization classes of size at most three. Let \(A\) be its atom set.

1. Every automorphism is determined by its action on ranks one and two.
2. Every simple-preserving automorphism is determined by its action on \(A\).
3. The kernel \(K\) of
   \[
   \operatorname{Aut}(P)\longrightarrow\operatorname{Sym}(A)
   \]
   is an elementary abelian \(2\)-group.
4. All isomorphisms between two such intervals are obtained by the finite extension procedure below.

**Proof.**

Every simple element has rank one or two. Thus every element of rank at least three is non-simple. By Theorem 3.3, such an element is uniquely determined by its lower-cover set. Induction proves assertion 1.

For assertion 2, suppose an automorphism fixes every atom and preserves simple elements. Each simple triple is determined, among simple triples, by its constituent pair atoms. Hence every simple rank-two element is fixed. Every non-simple rank-two element is fixed by Theorem 3.3. Assertion 1 then finishes the proof.

For assertion 3, Theorem 3.5 says that a rank-two lower-cover set occurs twice only in one of the pairs
\[
\langle aaa\rangle,\ [\{aa,aa\}],
\qquad
\langle aab\rangle,\ [\{aa,ab\}].
\tag{10}
\]
It never occurs more than twice. An automorphism fixing all atoms can only exchange the members of some of these pairs. Its action on these pairs determines it by assertion 1. Hence
\[
K\hookrightarrow C_2^t,
\tag{11}
\]
where \(t\) is the number of pairs in (10) present in the interval. A subgroup of this group is elementary abelian. Individual exchanges need not extend to automorphisms.

Here is the exact extension procedure.

- Choose a bijection of the atom sets.
- For every atom subset \(S\), choose a bijection between the rank-two elements with lower-cover set \(S\) and those with the corresponding target lower-cover set. These fibers have size at most two.
- Inductively, once rank \(r-1\) has been mapped, require that the resulting map carry
  \[
  \{\mathrm{LC}(Z):\operatorname{rk}Z=r\}
  \]
  exactly onto the corresponding collection in the target.
- For \(r\ge3\), each target lower-cover set identifies a unique element, so this determines the next rank without choices.

A successful construction gives bijections on every rank preserving all cover relations, hence a poset isomorphism. Conversely, every isomorphism supplies exactly these choices and passes every test. ∎

The theorem uses sum-freeness through Theorems 3.3 and 3.5. It does not use reducedness or uniqueness of entries in \(y\).

For simple-preserving maps, require the rank-two bijections to preserve the simple marks. Then there are no choices after the atom bijection.

Moreover, in this class, the group bijection \(\psi\) induced by a simple-preserving isomorphism automatically satisfies **(a)**: single-group containment is detected by the order on simple elements, while two groups cannot fit into a group of size at most three. Such an isomorphism is local exactly when its forced \(\psi\) also satisfies **(b)** and **(c)**. If it does, the induced local-gluing isomorphism is the original map by Corollary 3.4.

This gives a rigorous replacement for the false simple-preserving assertion in the bounded-class setting: use marked rank-two incidence and the higher-rank extension conditions. It does not justify discarding condition (b).

## 4. Searches, counts, commands, and verification

### 4.1. Implementation

The programs use only the Python standard library and do not import the author’s programs.

`explore.py`:

1. enumerates multiset partitions of each bottom;
2. groups them by their numerical top;
3. retains inputs for which **every** realization class has size two or three;
4. checks sum-freeness;
5. enumerates admissible families and their numerical quotient;
6. constructs covers by directly merging two numerical entries;
7. exhaustively enumerates automorphisms by invariant refinement and backtracking;
8. checks whether each automorphism preserves simple elements and is induced by a local gluing.

The local test checks (a), (b), and the induced action on **every admissible representative**. It therefore verifies equivalence preservation, including both directions of (c).

Product splitting is tested exhaustively against (P1) and injectivity of the numerical union map.

Counts below count numerical inputs, not isomorphism classes unless explicitly stated.

### 4.2. Exhaustive automorphism searches

Commands:
```text
python3 explore.py line 6 2 7 line6.json > line6.log
python3 explore.py plane 2 2 7 plane2.json > plane2.log
```

The plane range is the eight nonzero vectors in \(\{0,1,2\}^2\).

| Range | Bottoms | Retained intervals | Non-value-injective | Automorphisms | Simple-preserving | Local gluings |
|---|---:|---:|---:|---:|---:|---:|
| Values \(1,\ldots,6\), 2–7 bottom blocks | 1,709 | 5,281 | 477 | 38,218 | 17,144 | 17,016 |
| Nonzero values in \(\{0,1,2\}^2\), 2–7 bottom blocks | 6,426 | 49,252 | 2,652 | 565,773 | 269,179 | 268,757 |

These are **numerical results only**. In particular, the many non-local automorphisms do not constitute counterexamples to Conjecture 7.1.

### 4.3. Terminal-factor comparisons

Commands:
```text
python3 crosscheck.py line 8 7 > cross8.log
python3 crosscheck.py plane 2 7 > crossplane2.log
python3 crosscheck.py line 8 8 > cross8n8.log
```

The last line search includes and repeats the earlier line range.

After retaining non-value-injective inputs, the program removes inputs admitting a product splitting or an eligible separated replacement. For these bounds, any eligible \(u^3\) satisfying (C1), (C2) also satisfies (C3) by Proposition 9.1.

Each remaining interval is compared with representatives of already encountered isomorphism types. If isomorphic, the program searches for a local-gluing isomorphism.

| Range | Non-value-injective inputs | Terminal inputs | Isomorphism types | Isomorphic to an earlier representative | Without a local gluing |
|---|---:|---:|---:|---:|---:|
| Values \(1,\ldots,8\), 2–7 blocks | 3,301 | 1,788 | 60 | 1,728 | 0 |
| Nonzero values in \(\{0,1,2\}^2\), 2–7 blocks | 2,652 | 1,099 | 49 | 1,050 | 0 |
| Values \(1,\ldots,8\), 2–8 blocks | 11,659 | 6,306 | 385 | 5,921 | 0 |

The last run made 5,932 candidate comparisons; 5,921 were isomorphic. These are comparisons with representatives, not all unordered pairs of inputs.

### 4.4. Testing the strengthened simple-preserving condition

For every non-value-injective input in those searches, all simple-preserving automorphisms were tested for preservation of the realization set.

| Range | Simple-preserving automorphisms | Preserving realizations | Preserving realizations but not local |
|---|---:|---:|---:|
| Values \(1,\ldots,8\), 2–7 blocks | 13,072 | 12,391 | 0 |
| Nonzero values in \(\{0,1,2\}^2\), 2–7 blocks | 11,246 | 10,824 | 0 |
| Values \(1,\ldots,8\), 2–8 blocks | 90,430 | 88,671 | 0 |

This supports, but does not prove:

> **Conjecture.** For sum-free intervals whose realization classes all have size at most three, a simple-preserving isomorphism is induced by a local gluing whenever its induced bijection on \(M\) preserves the realization set.

Condition (a) is automatic here by Theorem 6. The unproved issue is whether (c) follows from the other hypotheses.

### 4.5. Independent verification and the rank-three table

Commands:
```text
python3 verify.py > verify.log
python3 cases.py > cases.log
python3 verify_rank3.py > verify_rank3.log
python3 verify_witness.py > verify_witness.log
```

`verify.py` compares the multiset-partition implementation with a separate enumeration of labelled set partitions. It also compares the interval vertices and covers with backward restriction of the full numerical pair-merge graph.

Range: all bottoms of 2–6 values from \(\{1,2,3,4\}\).

Output:
```text
COUNTS {"automorphisms_checked": 871, "bottoms": 205,
        "intervals": 307, "partitions": 5099}
MISMATCHES 0
```

`verify_rank3.py` checks the five-pattern classification, the complete automorphism counts, and indecomposability on every eligible non-value-injective five-block input in the following ranges:

| Range | A | B | C | D | E |
|---|---:|---:|---:|---:|---:|
| Values \(1,\ldots,8\) | 34 | 53 | 36 | 10 | 20 |
| Nonzero values in \(\{0,1,2\}^2\) | 34 | 35 | 14 | 5 | 10 |

Its remaining output was:
```text
B_TO_C_ISOMORPHISMS 2 ALL_LOCAL True
MISMATCHES 0
```

The independent core check and the 29-element witness check were rerun successfully as `verify_final.log` and `verify_witness_final.log`.

### 4.6. Resource and scope record

The listed completed runs, including reruns, reported a combined runtime of **288.629 seconds**. The largest reported peak resident memory was **54,444,032 bytes**. The longest individual run reported **137.724 seconds**.

The attempted `RLIMIT_AS` cap was rejected with `ValueError`; it was not installed. Subsequent programs used a resident-memory guard and an 1,100-second deadline.

One short diagnostic Python invocation overlapped the plane enumeration. That was a scheduling error against the one-computation-at-a-time instruction; subsequent listed runs were sequential.

No Lean process was run. No outward writes or external literature searches were made. Proposition 9.11 was not investigated. All programs, logs, and scratch data were written inside the designated working folder.

Final verification timestamp, read using `TZ=Asia/Tokyo date`: **2026-12-18 11:29:09 JST**.

## 5. What I would try next

1. **Prove or refute the realization-preserving criterion in §4.4.** This isolates condition (c) as the remaining issue for a given simple-preserving map. The searches tested it exhaustively on the stated inputs, but a proof must handle coincidences involving larger families.

2. **Classify overlaps of realization charts.** The 29-element example consists of two Boolean charts sharing a coatom. Its non-local automorphisms come from permutations inside those charts that move the marked simple edge. A useful next theorem would determine which chart-overlap patterns permit such permutations and which preserve the realization marking.

3. **Separate the existence question from classification of every automorphism.** Conjecture 7.1 needs one local gluing between corresponding terminal factors. It does not require every isomorphism to be local. After Proposition 5, the remaining bounded-class problem is to show that isomorphic non-value-injective indecomposable factors admit an isomorphism with the required simple and realization markings—or to find a pair where this fails.