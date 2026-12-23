# REQ-353 — Referee report on property L

## Verdicts

Line references to `propL.md` refer to the frozen copy specified in the request.

| Item | Verdict | Status |
|---|---|---|
| Theorem 1.1, lines 18–39 | **CORRECT** | **PROVED** |
| Corollary 1.2, lines 41–42 | **CORRECT** | **PROVED** |
| Theorem 2.1, lines 46–63 | **CORRECT** | **PROVED** |
| Corollary 2.2, lines 65–66 | **CORRECT**, with its stated dependencies | **PROVED** |
| Example 3.1, lines 75–87 | **CORRECT** | **COMPUTER-ASSISTED**, independently reproduced |
| Theorem 3.2 and its finite reduction, lines 89–104 | **CORRECT** | **COMPUTER-ASSISTED**, independently reproduced |
| Every reduced L pair of rank at most four satisfies (*) | **YES** | **COMPUTER-ASSISTED**, without a bound on values or dimension |
| Isomorphic intervals of L pairs have isomorphic diagrams | **YES**, by the proof adaptation below | **COMPUTER-ASSISTED**, retaining the earlier inputs of paper 6 |

The last conclusion is a proof sketch adapting the proof of Theorem 9.84, rather than a new enumeration in arbitrary rank. Its dependencies are the previously accepted inputs of version 25, together with the rank-four result established here. Those earlier finite tables were not rerun.

The programs for the independent recomputation were written from the definitions; the author’s programs were not read or reused. No network was used.

## 1. Theorems 1.1 and 2.1

### Theorem 1.1 — CORRECT

**PROVED.** The reducedness assumption is used correctly in lines 23–24. Property L makes the non-singleton content of every realization the same multiset \(C\). If \(W-C\) contained a value \(v\), every realization would have a singleton \(v\), contrary to reducedness. Thus every realization has no singleton class.

The two contradictions in lines 28–34 are valid, including their packing assertions:

- In case (a), exchanging \(g\) with a copy of \(w\) in another class preserves the class sums. The two displayed families have the same value but contents of different cardinalities.
- In case (b), \(T-g\) has at least two entries, so both displayed families belong to \(D\). Their contents are \(T\) and \(T-\{w\}\), while their values coincide.

Consequently every realization class containing \(g\) is exactly \(g+\{w\}\), and the preceding case (a) excludes any further copy of \(w\) elsewhere in \(W\).

For the converse, lines 36–39 correctly exploit the difference in the number of unmerged copies of some value \(w\). Equality of values then requires a member \(g\) on the other side with \(\sigma(g)=w\). Condition (ii) makes \(w\) unique in \(W\) and confines \(g\) to the class \(g+\{w\}\). Any other member of the same family using \(w\) would have to fit into its single remaining position, which is impossible.

Condition (ii) alone proves this converse; including (i) in the characterization is harmless.

Corollary 1.2 follows immediately: the exceptional class \(g+\{w\}\) has sum \(2w\).

### Theorem 2.1 — CORRECT

**PROVED.** Every generator of \(V\) is an actual relation among the original values. Hence the positive integer vector
\[
q_i=\sum_j(v_i)_j
\]
belongs to \(V^\perp\). The construction in lines 55–58 gives nonzero nonnegative integer vector values whose rational relation space is exactly \(V\).

The projection \(\pi(v_i^*)=v_i\) is well defined because
\[
\ker(v_i^*)=V\subseteq\ker(v_i).
\]
It need not preserve the whole nonnegative cone; only its stated action on the finitely many values and their sums is needed.

For an original equality \([z]=[z']\), property L gives equal contents. Matching their sums supplies precisely the relations included in \(V\), so
\[
[z]^*=[z']^*.
\]
Conversely, applying \(\pi\) to a new equality recovers the original equality. The same argument, applied to realizations, shows that the realization sets are identical after replacing the value labels. Thus \(M,D\), packing, and all fibres are unchanged.

Finally, a new equality \(\sigma^*(g)=w^*\) projects to \(\sigma(g)=w\). For such a pair it holds exactly when
\[
c(g)-c(\{w\})\in V.
\]
This proves the claimed equivalence with (*).

The definition in lines 46–47 is important: it includes **every equal-sum cross-pair** of members of two distinct equivalent families, rather than only one selected matching. This feature is also used in the extension argument below.

## 2. Independent recomputation of Example 3.1 and Theorem 3.2

### Realizations and interval data

**COMPUTER-ASSISTED.** Direct enumeration of partitions of
\[
W=\{3,4,9,13,20,21,22,25,26,27\}
\]
with class sums \(44,58,68\) gives exactly:

| | Sum 44 | Sum 58 | Sum 68 |
|---|---|---|---|
| \(R_0\) | \(9,13,22\) | \(3,4,25,26\) | \(20,21,27\) |
| \(R_1\) | \(3,20,21\) | \(9,22,27\) | \(4,13,25,26\) |
| \(R_2\) | \(4,13,27\) | \(3,9,21,25\) | \(20,22,26\) |
| \(R_3\) | \(4,13,27\) | \(3,9,20,26\) | \(21,22,25\) |

Enumerating all refinements of these realizations and then evaluating \(q\) gives:

| Quantity | Independent result |
|---|---:|
| Rank | \(7\) |
| \(|M|\) | \(58\) |
| \(|D|\) | \(1432\) |
| \(|[W,y]|\) | \(1350\) |
| Rank numbers of the interval | \(1,32,193,437,450,202,34,1\) |
| Fibres of size \(1\) | \(1274\) |
| Fibres of size \(2\) | \(71\) |
| Fibres of size \(3\) | \(4\) |
| Fibres of size \(4\) | \(1\) |
| Fibres with unequal contents | \(0\) |

Thus the pair is reduced and has L. Among all \(58\) groups, the only equality \(\sigma(g)\in W\) is
\[
g=\{9,13\},\qquad \sigma(g)=22.
\]
The independently computed space \(V\) has dimension \(6\), and
\[
e_9+e_{13}-e_{22}\in V.
\]

**PROVED, given the displayed realizations.** Comparing the sum-58 classes of \(R_0,R_2\), and the sum-68 classes of \(R_1,R_3\), gives respectively
\[
4+26=9+21,\qquad
4+13+26=21+22.
\]
Subtracting yields \(9+13=22\). This argument is coordinatewise and therefore also applies to vector values.

### Completeness of the finite reduction

**PROVED.** The reduction in lines 91–97 is valid. Here are the details needed to make its scope explicit.

First remove the common singleton content of the putative sum-free target. Its remaining ground multiset has ten entries: the image of \(R_0\) has classes of sizes \(3,4,3\).

Condition (a), with one member, preserves the inclusion order on groups. The longest chain below a group of size \(n\) has \(n-1\) members, so group sizes are preserved.

Each source class of size three or four has respectively three or six different subpairs. A target class of that size has this many different subpairs only if all its entries are distinct. Moreover, the inclusion structure of its subpairs and triples makes the local map induced by a bijection of its entries. For three entries every permutation of the three pairs comes from a vertex permutation; for four entries the triples determine the vertices.

If two source classes intersect in \(s\ge2\) entries, their images intersect in exactly \(s\) values. The forward containment gives at least \(s\); any larger intersection would have a subgroup whose inverse image lies in both source classes, contradicting size preservation. If the source intersection has size at most one, the target intersection also has size at most one.

Use the ordered source positions
\[
(3,4,9,13,20,21,22,25,26,27).
\]
After fixing the image partition of \(R_0\), the shared groups force:

- for \(R_1\), the pairs \(\{20,21\}\), \(\{9,22\}\), and the triple \(\{4,25,26\}\);
- for \(R_2\), the pair \(\{3,25\}\) in its four-entry class;
- for \(R_3\), the pair \(\{3,26\}\) in its four-entry class.

The remaining assignments therefore number
\[
3!=6,\qquad
\binom82\binom63=560,\qquad
\binom82\binom63=560.
\]
These counts do not impose a numerical bound on the target values.

### Exhaustion of targets and local maps

**COMPUTER-ASSISTED.** My separate enumeration reproduced the full chain of counts:

| Stage | Result |
|---|---:|
| Equality patterns among ten target entries, distinct within each \(R_0\) class | \(9754\) |
| Triples of candidate image partitions satisfying all class-intersection conditions | \(12\) |
| Such triples with repeated target values | \(0\) |
| Consistent systems of local class bijections | \(256\) |
| Systems rejected by unequal contents in an original fibre | \(248\) |
| Remaining systems | \(8\) |

The two binary choices swapping the endpoints of the shared pairs \(\{9,22\}\) and \(\{20,21\}\) account for four choices in the initial local maps. Fully normalizing those choices instead gives \(64\) systems, of which \(62\) fail the content test and two remain. Restoring them gives exactly the author’s \(256,248,8\).

### Exact exclusion of the remaining eight systems

For each surviving system I tried all
\[
(3!)^3=216
\]
matchings of the three class sums of \(R_1,R_2,R_3\) with those of \(R_0\).

For **each** of the eight systems:

| Outcome of the top equations | Matchings |
|---|---:|
| Force equality of two target values already known to be distinct | \(192\) |
| Force a target group sum to equal a ground value | \(20\) |
| Require one further original fibre | \(4\) |

The same additional fibre suffices for every remaining case:
\[
\begin{aligned}
A&=\{\{9,20\},\{22,25\},\{3,26\},\{4,27\}\},\\
B&=\{\{9,22\},\{4,25\},\{3,26\},\{20,27\}\}.
\end{aligned}
\]
Both have the same content and sums \(\{29,29,31,47\}\). Cancel the common member \(\{3,26\}\). Every one of the six matchings of the remaining three sums forces one of the two forbidden outcomes above.

All these exclusions are rational row-space calculations. If an equation belongs to the row space, it holds in every coordinate of any vector-valued solution. Thus the computation excludes arbitrary dimensions, not merely scalar or bounded values.

There are \(1888\) recorded obstruction certificates:
\[
8\cdot212+8\cdot4\cdot6=1888.
\]
I replayed every certificate using a separate rational elimination routine.

Only necessary conditions on a local gluing were used. Omitting tests for additional target realizations or additional target equalities enlarges the candidate set and cannot invalidate this non-existence proof.

**Conclusion: Theorem 3.2 is CORRECT.**

## 3. Rank at most four: every reduced L pair satisfies (*)

**COMPUTER-ASSISTED.** This assertion holds for arbitrary nonzero values in \(\mathbb N^c\), with arbitrary multiplicities and arbitrary \(c\).

### A cancellation lemma

**PROVED.** If distinct groups \(A,B\in M\) have the same sum, then after cancelling \(I=A\cap B\), both remaining sides have at least two entries.

Positivity excludes an empty side. Suppose one side is a singleton \(w\), and write the other as \(H\). Then \(\sigma(H)=w\) and \(|H|\ge2\). By Theorem 1.1(ii), \(w\) is unique in \(W\), and every group containing \(H\) is contained in \(H+\{w\}\). Thus
\[
A=H+I\subseteq H+\{w\},\qquad B=\{w\}+I.
\]
Since \(B\) is a group, \(I\ne\varnothing\); but \(I\subseteq\{w\}\) would make \(B\) use two copies of the unique \(w\), a contradiction.

### Reduction by rank

**PROVED.** Below rank four, all nonzero generators of \(V\) have coefficient sum zero.

Indeed, a single group is fixed by its content. A family of two pairs has no different representative with the same content and sums: any changed pair must be disjoint from its match and therefore equals the other pair. At rank three the remaining shapes are \(3+2\) and \(2+2+2\). In shape \(3+2\), matching a pair to a triple makes them disjoint and exhausts the content, again giving identical families. All remaining matches have equal sizes.

But \(c(g)-e_w\) has coefficient sum \(|g|-1>0\). Hence (*) holds in rank at most three.

A counterexample in rank four therefore needs an unequal-size match at the top. There are no singleton classes. If \(m=|y|\), then
\[
|W|=m+4\ge2m+1,
\]
because some class contains \(g+\{w\}\) and has at least three entries. Thus \(m\le3\). The one-class case has no unequal-size top match.

### Two classes: a hand proof

**PROVED.** The only possible shapes are \(4+2\) and \(3+3\). An unequal-size match between distinct realizations must involve both shapes. The cancellation lemma gives disjoint groups \(P,Q\), of sizes two and three, with equal sum. Writing \(u\) for the remaining entry, the realizations are
\[
\{P,Q+u\},\qquad \{Q,P+u\},
\]
and
\[
y=\{s,s+u\},\qquad s=\sigma(P)=\sigma(Q).
\]

These are the only realizations. Every two-entry class must have the smaller sum \(s\) and be disjoint from \(Q\). Two distinct such pairs would be disjoint from one another but would have to fit into the three positions outside \(Q\), which is impossible. Likewise two candidate triples of sum \(s\), disjoint from \(P\), would intersect in at least two entries among the remaining four positions, so the cancellation lemma makes them equal.

There are no nontrivial lower fibres:

- A \(3+2\) fibre extends to the top by attaching its single unused entry to matched groups. The resulting tops have the same shape, hence are the same realization. Their two distinct sums identify the classes, so undoing the attachment gives identical families.
- A \(2+2+2\) fibre extends by merging matched pairs to the unique \(4+2\) top. Cancel its unchanged pair; the remaining two-pair fibre is trivial.

Consequently
\[
V=\langle c(P)-c(Q)\rangle.
\]
A nonzero multiple cannot have negative part supported only on an exceptional value \(w\): that would require \(P\) or \(Q\) to consist entirely of copies of \(w\), whereas \(w\) is unique in \(W\). Thus (*) holds.

### Three classes: complete finite verification

Here \(|W|=7\), all realizations have shape \(3+2+2\), and an exceptional relation has a two-entry group. Label positions so that one realization is
\[
P=((0,1,2),(3,4),(5,6)),\qquad x_0=x_1+x_2,
\]
where \(x_0=w\) is unique.

Every lower generator of \(V\) is a difference of matched top classes:

- A \(3+2\) family extends by adding the pair of its two unused entries.
- A \(2+2+2\) family extends by attaching its unused entry to a matched pair on both sides. The common addition cancels in the difference vector.

If the resulting tops coincided, their unique triples would coincide, leaving a trivial two-pair fibre. Thus this extension loses no nonzero generator.

Use positional indicator rows and put
\[
t=e_{\{1,2\}}-e_{\{0\}}.
\]
The finite systems are:

1. For each ordered assignment \(R\) of the seven positions to three slots of sizes \(3,2,2\), in any order, the system
   \[
   \{e_{R_j}-e_{P_j}:j=1,2,3\}.
   \]
   There are \(3\binom73\binom42=630\) assignments.
2. Every positional equality \(e_i-e_j\).

For actual vector values, call a system true if every row annihilates every coordinate. Let \(A_0\) be the sum of all true systems.

The positional equalities contain the kernel of passage from positions to distinct-value coordinates. All matched top-class differences lift into \(A_0\), even with repeated values or repeated top sums. Therefore a failure of (*) implies
\[
t\in A_0.
\]

The program exhausts spaces starting with \(\langle t\rangle+E\), where \(E\) has a row of nonzero coefficient sum, and closes under adjoining systems. It discards any space containing:

- \(e_i-e_0\), \(i\ne0\), contradicting uniqueness of \(w\);
- a nonempty subset indicator, contradicting positivity;
- a row \(e_H-e_i\), with \(H\subseteq X\), \(|H|\ge2\), \(i\notin H\), and
  \[
  X\ne H\cup\{i\},
  \]
  for an initial realization class \(X\), contradicting Theorem 1.1(ii).

These are necessary exclusions, not assumed sufficient feasibility tests.

For each retained space \(S\), form \(A(S)\), the span of all systems contained in \(S\). Reject it if \(t\notin A(S)\). Otherwise inspect every assignment whose system is contained in \(S\), applying Theorem 1.1(ii) to its classes.

This covers every counterexample: if \(t\in A_0\), some true system is nonhomogeneous; starting there and adjoining all true systems reaches \(A_0\), and no necessary exclusion can discard a subspace of this actual relation space.

The exact output is:

| Quantity | Count |
|---|---:|
| Ordered assignments | \(630\) |
| Distinct nonzero systems, including positional equalities | \(588\) |
| Retained systems | \(189\) |
| Starting spaces | \(59\) |
| Spaces of dimensions \(2,3,4,5,6\) | \(2,61,343,688,232\) |
| Total spaces | \(1326\) |
| Rejected because \(t\notin A(S)\) | \(1142\) |
| Force positions \(1,2\) into a class other than \(\{0,1,2\}\) | \(168\) |
| Force another violation of Theorem 1.1(ii) | \(16\) |
| Survivors | \(0\) |

I reran the enumeration and independently normalized all \(1326\) state bases using SymPy rational elimination.

This decides the question in lines 119–120 affirmatively.

## 4. Extending Theorem 9.84 to property L

**COMPUTER-ASSISTED; proof sketch.** The following adaptation establishes:

> If two pairs have property L and isomorphic intervals, their diagrams \(\mathcal Q\) are isomorphic.

It retains the earlier finite inputs listed after Theorem 9.84. The additional finite input is Section 3 above.

For references below, \(P\) means version 25 of `paper.md`, \(Lf\) means `lifting.md`, \(B\) means `branch.md`, and R13 means `ANS-323-codex-lifting-theorem.md`.

### Reduction, contents, and lower intervals

Reducedness can first be arranged without changing the diagram. Under L all realizations have the same non-singleton content \(C\), hence the same singleton multiset \(W-C\). Remove that multiset from both endpoints. Every realization of the remainder extends by those singleton classes; L then excludes any further singleton. The families, packing, and fibres are unchanged by cancellation.

For a reduced L pair, Theorem 1.1 gives the useful rule
\[
H\subseteq E\in M,\quad \sigma(H)=w\in W,\quad |H|\ge2
\quad\Longrightarrow\quad
E\subseteq H+\{w\},
\tag{1}
\]
with \(w\) unique in \(W\).

In a family containing \(H\) as a member, this unique \(w\) must remain unmerged. Consequently, writing \(S(f)\) for the multiset of member sums,
\[
S(f)\cap C(f)=\varnothing,\qquad y\cap W=\varnothing.
\tag{2}
\]
Thus the counting facts \(Lf\), lines 61–64, remain valid.

The first sentence of the original Lemma 2.5 must **not** simply be retained: a merged value can belong to \(W\). Comparisons must use the content and \(S(f)\), rather than identify merged entries by numerical non-membership in \(W\).

For a lower interval with top \(x=q(f)\), use the pair
\[
(C(f),S(f)).
\]
Its realizations are exactly the representatives of \(x\): adding back \(W-C(f)\), and applying L, excludes singleton classes and any different content. Lemma 1.1 with a prescribed representative identifies its families with the part of \(D\) over the lower interval. Cancellation preserves the equivalence relation. Hence this is a reduced L pair with exactly the restricted diagram.

This is the required replacement for Proposition 9.40, \(P\), line 540. In particular one removes exactly \(W-C(f)\), rather than every numerical entry of \(x\) that happens to lie in \(W\).

### The finite base and Theorem 4.1

By Section 3 and Theorem 2.1, every reduced L pair of rank at most four has a sum-free model preserving group names, packing, realizations, simple elements, and fibres. Thus the required rank-three and rank-four classifications transfer, including the exceptional classes and marks.

The higher-rank lifting argument also uses Theorem 4.1. Its extension requires one further argument at \(n=6\); rank-four transfer alone does not cover that case.

First, for a simple interval \(U(T)\) with L, (*) always holds. If \(H\) sums to \(w\in T\), Theorem 1.1 gives \(T=H+\{w\}\). By the cancellation lemma, a nonzero generator involving \(w\) would have \(w\) plus another entry on one side, while the other side is contained in \(H\), whose sum is \(w\). Positivity makes this impossible. All generators therefore have zero \(w\)-coordinate, whereas \(c(H)-e_w\) does not.

Lemmas 3.1–3.2 survive. In the contradiction of \(P\), line 123, a group \(H\) sums to \(p\), while \(H+\{r\}\) and \(H+\{q\}\) belong to \(M\). Rule (1) gives \(r=p=q\), contradicting \(q\ne r\). Hence the type-A bound in Theorem 4.1 remains valid.

For \(n\le5\), apply the rank-four sum-free models on both sides and the original Theorem 4.1.

For \(n=6\), the constant case uses only the one-atom argument. Otherwise a type-B deletion exists. The rank-four table makes each such deletion have shape \((4,1)\), with image represented by
\[
\{uu,uuuv\}.
\]
Thus \(T\) has shape \((5,1),(4,2)\), or \((4,1,1)\). Each has a deletion outside \((4,1)\), so a type-A deletion also exists. Its simple image coatom forces all representatives of \(Z\) to have two members. Extending the displayed type-B representative by one rank therefore attaches one letter, and the reduced ground content below \(Z\) is
\[
u^5vw.
\]

This pair satisfies (*):

- If \(w=v\), no value is unique, so Theorem 1.1 makes the pair sum-free.
- If \(w=u\), the cancellation lemma permits no nonzero generator.
- If \(u,v,w\) are distinct, every nonzero generator, up to sign, is of the form
  \[
  k e_u-e_v-e_w.
  \]
  At most one \(k\) is possible. Its span cannot contain a relation between a nontrivial group and a single exceptional value.

Both sides consequently have sum-free models, and the original \(n=6\) case applies. The induction for \(n\ge7\) then proceeds as in \(P\), line 196.

### Top lifting and Lemma N

The formal-family arguments in the lifting proof are independent of the numerical values. The numerical uses of sum-freeness in Lemma N can be replaced using (1)–(2).

Every member \(E\) of its formal family belongs to \(M\): it survives a split of another member, and every lower cover belongs to \(D\). Thus rule (1) applies even though the whole formal family need not belong to \(D\).

The replacements in R13 are:

| Lines | Replacement under L |
|---|---|
| 178 | If \(E-w\) sums to \(e\), rule (1) forces \(w=e\). The spare \(e\) outside the content would be a second copy, contradicting uniqueness. |
| 190, 206, 212 | The alleged subgroup summing to a ground value has at least two further entries in \(E\), contradicting (1). |
| 261, 291 | A member \(c^3\) occurs. Its subgroup \(c^2\) cannot sum to a ground value: its actual extra letter is \(c\), not \(2c\). |
| 273, 291 | Every available member sum \(q\) has larger coordinate total than \(c\), so \(q=c\) is impossible by positivity. |
| 287, 301, 307 | The completions put \(vw\) or \(xx\) in \(M\) with sum \(c\), while \(c\) is repeated in \(W\), contradicting Theorem 1.1(ii). |

In \(Lf\), lines 109 and 114, the relevant letters are repeated, so the same uniqueness obstruction applies. At line 173, \(p^3\in M\) excludes \(2p\in W\) by (1).

The remaining top-lifting steps use formal families, content and sum comparisons, the counting facts, and Theorem 4.1 just extended. This gives the L version of Theorem 9.49.

### Unprotected elements and principal lifts

The protection tests in Theorem 9.51 are local through rank four and transfer with the same pair names.

For an unprotected \(t\), each cover has a rank-four reduced L presentation. Its sum-free model gives the absence of attachments. Together with \(c^2xe\notin M\), this forces the two groups of a representative of \(t\) to remain whole classes. Hence \(2c,3c\in y\), and the residual pair is reduced with L; its interval is the upper interval of \(t\).

There is one relation-persistence point that must be explicit. If a residual pair \(p\) has sum \(2c\), consider the two distinct equivalent families
\[
A_t+\{p\},\qquad B_t+\{p\}.
\]
The definition of \(V\) includes the difference between \(p\) in the first and \(cc\) in the second. Thus the sum-free model preserves
\[
\sigma(p)=2c.
\]
The rank-four result (U3) therefore gives \(p=cc\). This also transfers the \(C_5\) identification used at \(B\), line 156.

The formal induction in \(B\), lines 25–119, now gives principal lifts. Lines 123–169 use these literal-member consequences, the \(C_5\) check, and formal additivity. Thus Theorems 9.63–9.64 extend.

### The final twist argument

The remaining numerical exclusions in Theorem 9.82, \(P\), lines 869 and 873, have the following replacements.

- Since \(2c\in y\), equation (2) gives \(2c\notin W\); thus \(K\) has at least two entries.
- A group of sum \(2c\) containing \(c\), other than \(cc\), would contain a subgroup summing to the repeated value \(c\).
- A group of sum \(2c\) containing \(x\), other than \(xe\), would contain a subgroup summing to \(e\), with \(x\ne e\) as an extra letter. This contradicts (1). The case of \(e\) is symmetric.

The other endgame steps use packing, contents and sums, positivity, and the formal-family Lemma 9.81. They therefore establish (M) and (N), including on the lower intervals needed in Theorem 9.83.

Proposition 9.71 makes the exchange twist an automorphism. The packings must be composed as stipulated at \(P\), line 909. Theorems 9.66–9.67 then correct one moved mark without changing the others. After finitely many corrections, the isomorphism preserves all marks and lifts by the extended Theorem 9.49.

This proves the stated extension, with the retained computer-assisted dependencies. A separate audit of this adaptation found no remaining use of sum-freeness requiring another replacement.

The result does not decide whether the particular interval of Example 3.1 has a sum-free presentation. Theorem 3.2 excludes a local gluing to such a presentation; diagram isomorphisms are more general.

## 5. Reproducibility and scope

The following files are in the assigned working folder:

| File | Purpose |
|---|---|
| `referee_core.py` | Realizations, families, fibres, L, and \(V\) |
| `referee_partners.cpp` | All target equality patterns and realization-intersection candidates |
| `referee_gluings.py` | The \(256\) local-map systems, content tests, and top-sum matchings |
| `referee_equations.py` | Additional fibre exclusions |
| `referee_certificate_audit.py` | Separate rational replay of all \(1888\) obstruction certificates and normalization of all \(1326\) low-rank bases |
| `lowrank_check.py` | Complete seven-position subspace enumeration |
| `lowrank_proof.md` | Expanded low-rank reduction |
| `qext_proof.md` | Expanded extension proof with source-line references |

The final verification reran the core computation, local-map computation, additional exclusions, and certificate audit; all exited successfully. Their outputs are in `verification_core.log`, `verification_gluings.log`, `verification_equations.log`, and `verification_audit.log`.

The operating system denied the requested `nice` priority change for the C++ enumeration, but that invocation nevertheless ran to completion and produced the reported counts. No restriction was bypassed.

The ancillary bounded-range claims in frozen lines 68–71, 106–107, and 113–114 were not independently rerun. No novelty claim or external prior-art search is made.