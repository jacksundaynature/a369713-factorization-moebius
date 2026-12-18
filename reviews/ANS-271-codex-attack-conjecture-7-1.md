# REQ-271 — Independent attack on Conjecture 7.1

## 1. Summary and status

**Conjecture 7.1 remains OPEN. I found no counterexample.** The results below separate complete proofs from finite computations.

| Item | Status | Result |
|---|---|---|
| A: Refute “only if” | **NUMERICAL only** | No counterexample in the searches described in §4, including intervals with 8–10 blocks, multiple realizations, and several sum coincidences. |
| A / B2: Dependence on choices in steps 1–3 | **OPEN in general** | All permitted branches tested produced the same terminal factor list. **PROVED:** product splitting alone has a unique terminal decomposition; every sequence of substantive operations terminates. |
| B1: Does (C3) follow from (C1), (C2), and sum-freeness? | **OPEN in general; PROVED under a substantial restriction** | It follows whenever \(\lvert y\rvert\le k+1\), where \(G=u^kv^\varepsilon\). In particular, it follows whenever \(\lvert y\rvert\le4\), or whenever the reduced input has at most ten blocks. A sharper necessary condition for failure is proved below. |
| B3: Can isomorphisms be corrected to preserve simple elements? | **OPEN in general** | A normalized, non-value-injective 11-element interval still has automorphisms exchanging simple and non-simple elements. This refutes the stronger assertion that normalization removes every such automorphism, but **does not refute** the requested correction-by-automorphisms statement. |
| B4: Automorphisms of the kernel and attachments | **PROVED for an infinite family; NUMERICAL for other attachments** | For \(W=\{a,b,c^{2k+3}\}\), \(y=\{(2c)^{k+1},3c\}\), with \(a+b=2c\) and sum-freeness, the automorphism group is \(S_3\). Every permutation of \(ab,ac,bc\) extends. Only its subgroup fixing \(ab\) consists of local gluings. |
| C: Special cases of “only if” | **PROVED** | The preceding infinite family satisfies the conjecture. Also, every isomorphism between rank-three sum-free intervals whose realization classes all have size two is induced by a local gluing. |

A useful consequence of the proof concerning (C3) is that **searches restricted to \(\lvert y\rvert\le4\) cannot reveal its independence**. The additional search in §4 therefore uses five to seven top entries and up to seventeen bottom blocks.

I used the results permitted by the request and the stated normal-form results of [P5]. The proofs below are hand proofs, not Lean formalizations. No novelty claim is made.

## 2. Counterexamples and a distinction concerning B3

No counterexample to Conjecture 7.1, to full choice independence, or to the general implication concerning (C3) was found.

There is, however, an explicit counterexample to the stronger interpretation of B3:

> After steps 1–3, every isomorphism preserves simple elements.

Take
\[
a=1,\qquad b=5,\qquad c=3,
\]
and
\[
W=W'=\{a,a,b,c,c\}=\{1,1,3,3,5\},
\qquad
y=y'=\{6,7\}.
\]
Its two realizations are
\[
\{ab,acc\},\qquad \{aab,cc\}.
\]

This interval is reduced and sum-free. Its ranks have sizes
\[
1,4,5,1,
\]
so it has eleven elements.

Write its atoms as
\[
p=aa,\quad q=ab,\quad r=ac,\quad s=cc.
\]
The five rank-two elements have the following lower covers:

| Element | Simple? | Lower covers |
|---|---:|---|
| \(\langle aab\rangle\) | Yes | \(p,q\) |
| \(\langle acc\rangle\) | Yes | \(r,s\) |
| \([\{ab,ac\}]\) | No | \(q,r\) |
| \([\{ab,cc\}]\) | No | \(q,s\) |
| \([\{aa,cc\}]\) | No | \(p,s\) |

Every rank-two element lies immediately below the top.

Thus the atom–rank-two incidence structure is the graph \(K_4\) with the edge \(pr\) deleted. Its automorphism group is
\[
\operatorname{Aut}[W,y]\cong C_2\times C_2:
\]
one may independently exchange \(p,r\) and \(q,s\).

In particular, exchanging \(q,s\) while fixing \(p,r\) gives an automorphism that exchanges
\[
\langle aab\rangle\longleftrightarrow[\{aa,cc\}],
\qquad
\langle acc\rangle\longleftrightarrow[\{ab,ac\}].
\]

This interval survives steps 1–3 unchanged:

- No group has a value repeated three or four times, so step 1 cannot apply.
- Its size is prime, so Proposition 2.6 cannot split it into two nontrivial factors.
- It is not value-injective, so the value-injective normal form does not apply.

Nevertheless, the identity and the simultaneous exchange
\[
p\leftrightarrow r,\qquad q\leftrightarrow s
\]
preserve simple elements. Hence the bad automorphisms can be corrected by automorphisms.

This example therefore **does not refute B3 as clarified in the request**. It shows why “every isomorphism is good” and “every isomorphism can be corrected to a good one” must be kept separate.

The computation in `kernel_aut.py` independently gives eleven elements, two realizations, four automorphisms, and two simple-preserving automorphisms. The incidence description above is a complete proof of those assertions.

## 3. Statements and complete proofs

### 3.1. A necessary condition for failure of (C3)

**Proposition 1.** Assume sum-freeness, (C1), and (C2) for
\[
G=u^kv^\varepsilon,\qquad k\in\{3,4\},\quad \varepsilon\in\{0,1\}.
\]
Put
\[
m=\lvert y\rvert-1,\qquad r=W_u-k.
\]
If (C3) fails, then
\[
m\ge k+r+1.
\]
Equivalently, every original realization has at least \(k+1\) classes outside \(G\) that contain no \(u\).

Consequently, (C3) follows if
\[
\lvert y\rvert\le k+r+1,
\]
and in particular if \(\lvert y\rvert\le k+1\).

**Proof.** In a realization of the rewritten top, distinguish the two classes \(A,B\) having sums
\[
\sigma(A)=2u,\qquad
\sigma(B)=(k-1)u+\varepsilon v.
\]
The argument also applies when these sums coincide: distinguish the two occurrences arbitrarily.

First suppose \(A\uplus B\) contains \(u\). Remove one occurrence of \(u\) and replace \(A,B\) by their union minus that occurrence. This gives a realization of the original top, because the new class has sum
\[
2u+(k-1)u+\varepsilon v-u=ku+\varepsilon v.
\]
By (C1), this class is \(G\). Therefore
\[
A\uplus B=G\uplus\{u\}.
\]

The only submultiset of \(G\uplus\{u\}\) with sum \(2u\) is \(u^2\). Indeed, a submultiset containing \(v\) would give
\[
v=(2-i)u
\]
for some nonnegative integer \(i\). The possibilities \(v=u\) and \(v=2u\) are excluded respectively by \(v\ne u\) and sum-freeness; all remaining possibilities contradict positivity. Without \(v\), exactly two copies of \(u\) are required.

Thus
\[
A=u^2,\qquad B=u^{k-1}v^\varepsilon.
\]
The other classes contain \(u\) at most once, again by (C1).

It follows that any noncanonical rewritten realization must have **no \(u\) in either \(A\) or \(B\)**.

Now suppose another class \(C\) of such a noncanonical realization contains at least two copies of \(u\). Exchange \(u^2\subseteq C\) with the entire class \(A\). This preserves both class sums. The resulting rewritten realization has distinguished class \(u^2\), so the preceding argument forces its other distinguished class to be
\[
B=u^{k-1}v^\varepsilon.
\]
But \(B\) was unchanged and contains no \(u\), a contradiction.

Hence every other class contains at most one \(u\). All
\[
W_u+1=k+r+1
\]
copies of \(u\) must lie in these \(m\) other classes. Therefore
\[
m\ge k+r+1.
\]

Finally, if every rewritten realization is canonical, its remaining classes are precisely realizations of \(y-\{\sigma(G)\}\) by \(W-G\). Consequently \(M'\subseteq M\), and the sum-separation clause of (C3) follows by restricting (C2). Thus failure of (C3) really does require a noncanonical realization.

In every original realization, exactly \(r\) of the \(m\) remaining classes contain \(u\), since each contains it at most once. The equivalent formulation follows. \(\square\)

**Corollary 1.1.** For a reduced input, failure of (C3) requires
\[
\lvert W\rvert\ge 3k+\varepsilon+2.
\]

**Proof.** In a reduced sum-free interval, every realization class has size at least two. Otherwise a singleton value occurring in \(y\cap W\) could not also be realized by a merged group, contrary to reducedness and sum-freeness.

Therefore
\[
\lvert W\rvert
\ge k+\varepsilon+2m
\ge 3k+\varepsilon+2r+2
\ge 3k+\varepsilon+2.
\]
\(\square\)

The resulting lower bounds are:

| Shape of \(G\) | Necessary minimum \(\lvert W\rvert\) for failure |
|---|---:|
| \(u^3\) | 11 |
| \(u^3v\) | 12 |
| \(u^4\) | 14 |
| \(u^4v\) | 15 |

These are necessary bounds, not assertions that counterexamples exist at those sizes.

### 3.2. Product splitting alone is canonical

**Theorem 2.** Let \((W,y)\) be reduced and sum-free. Any two decompositions obtained by repeatedly applying Proposition 2.6 have a common refinement by further applications of that proposition.

Consequently, splitting by Proposition 2.6 until no further split is possible gives a unique factor list, up to order. Here the factors agree as numerical interval data; local gluing is not needed to identify them.

**Proof.**

Represent a family by its multiplicity vector in \(\mathbb N^M\). Consider the following finite relations on these coordinates:

- \(D\): the admissible families;
- \(R\subseteq D\): the realizations of the top;
- \(E\subseteq D\times D\): the relation \(f\approx h\).

Reducedness and sum-freeness imply that realizations have no singleton classes.

Suppose Proposition 2.6 splits the interval into \(I_1,I_2\), and put
\[
M_i=M(W_i,y_i).
\]
Condition (P1) gives \(M=M_1\cup M_2\).

This union is disjoint. If a group \(g\) belonged to both sets, merging \(g\) in the first factor or in the second factor would give distinct ordered pairs with the same union. That contradicts the bijectivity supplied by Proposition 2.6.

Moreover, each \(M_i\) is closed under taking subgroups of size at least two.

For this coordinate partition,
\[
D=D_1\times D_2,\qquad
R=R_1\times R_2,\qquad
E=E_1\times E_2.                                      \tag{1}
\]
For \(D\) and \(R\), these assertions follow by assigning realization classes using (P1), and conversely combining local realizations. For \(E\), they follow from injectivity of the natural union map: two global elements agree exactly when their two factor elements agree.

We use an elementary fact about Cartesian products. If a relation \(S\) factors over each of two partitions of its coordinates, then it factors over their common refinement. To see this, let \(A\) and \(B\) be blocks of the two partitions and take \(x,z\in S\). First replace the \(A\)-coordinates of \(x\) by those of \(z\). Then insert the \(B\)-coordinates of the resulting point into \(x\). The final point differs from \(x\) only on \(A\cap B\), where it agrees with \(z\). Both operations preserve membership in \(S\). Repeating such replacements proves the assertion.

Apply this fact to \(D,R,E\) for two natural product decompositions. They all factor over the nonempty intersections \(C\) of their group-coordinate blocks.

These refined coordinate factors are actual numerical intervals. Indeed, let \(R_C\) be the projection of \(R\) onto \(C\). Since the projections can be chosen independently, fixing all other projections and varying \(r_C\in R_C\) shows, by cancellation, that both
\[
C(r_C)=W_C,\qquad
\{\sigma(g):g\in r_C\}=y_C
\]
are independent of \(r_C\).

Each nonempty coordinate block has nonempty \(W_C\). A group in that block lies in a realization class; downward closure places that class in the same block.

The projected admissible families are exactly \(D(W_C,y_C)\). This follows by refining the classes in \(R_C\); downward closure keeps all resulting groups in \(C\). Their projected equivalence relation is exactly equality of the corresponding elements of \([W_C,y_C]\). One can verify this by extending both families with empty families in every other coordinate block and cancelling the unused bottom entries.

Thus the refined decomposition satisfies (P1), and the Cartesian factorization of \(D/E\) gives (P2). It is a common refinement by Proposition 2.6.

If two decompositions are terminal, their common refinement cannot split any factor nontrivially. Their coordinate blocks therefore coincide up to order. The formulas defining \(W_C,y_C\) then identify their numerical factors. \(\square\)

This theorem addresses **step 2**, not the interaction of different step-1 rewrites.

### 3.3. Termination of steps 1–3

**Proposition 3.** Every sequence of substantive rewrites and nontrivial splits allowed by steps 1–3 terminates.

**Proof.** For each current factor count its groups, and let \(s\) be the sum of these counts.

A separated rewrite has
\[
M'\subsetneq M.
\]
The inclusion follows from (C3). It is strict because the old group \(G\) is contained neither in the two replacement classes nor in any remaining class, which contains \(u\) at most once.

Product splitting partitions the group set, as proved in Theorem 2. It preserves \(s\) and increases the number of factors.

The rewrites in the value-injective normal form likewise replace classes by proper subgroups already present and remove the rewritten maximal group. Thus every substantive normal-form rewrite decreases the group count.

Every nontrivial reduced factor has at least one group. Hence the lexicographically ordered pair
\[
\bigl(s,\ s-\text{number of factors}\bigr)
\]
is nonnegative and strictly decreases at every substantive operation. \(\square\)

Termination does not establish confluence of the separated rewrites.

### 3.4. An infinite family extending Example 6.2

Let \(a,b,c\) be distinct nonzero vectors satisfying
\[
a+b=2c.
\]
For \(k\ge0\), define
\[
W_k=\{a,b,c^{2k+3}\},
\qquad
y_k=\{(2c)^{k+1},3c\},
\]
and assume sum-freeness. Denote the interval by \(K_k\).

**Theorem 4.** For every such \(K_k\):

1. There are exactly two realizations:
   \[
   R_0=\{ab,ccc,(cc)^k\},\qquad
   R_1=\{abc,(cc)^{k+1}\}.
   \]
2. \(\lvert K_k\rvert=6k+11\).
3. \(\operatorname{Aut}(K_k)\cong S_3\). Every permutation of \(ab,ac,bc\) extends, and every automorphism preserves simple elements.
4. Exactly two automorphisms come from local gluings: those fixing \(ab\).
5. Steps 1–3 leave \(K_k\) unchanged.
6. Within this family, Conjecture 7.1 holds.

**Proof.**

A realization class containing \(a\) but not \(b\) would have sum
\[
a+jc\in\{2c,3c\}.
\]
This would make \(a\) a positive integral multiple of \(c\). The multiple one contradicts distinctness; a multiple at least two contradicts \(a+b=2c\) and positivity of \(b\). Similarly, no realization class contains \(b\) without \(a\).

Thus \(a,b\) lie together, either as \(ab\) or as \(abc\). This gives exactly \(R_0,R_1\).

The group set is
\[
M=\{cc,ab,ac,bc,ccc,abc\}.
\]
Among their sums, the only coincidences are
\[
\sigma(ab)=\sigma(cc)=2c,\qquad
\sigma(abc)=\sigma(ccc)=3c.
\]

Use these names for interval elements:
\[
\begin{aligned}
C_i&=[\{(cc)^i\}], &&0\le i\le k+1,\\
D_j&=[\{ccc,(cc)^j\}], &&0\le j\le k,\\
E_i^p&=[\{p,(cc)^i\}], &&p\in\{ab,ac,bc\},\quad0\le i\le k+1,\\
F_i&=[\{abc,(cc)^i\}], &&0\le i\le k+1.
\end{aligned}
\]
Here \(C_0\) is the bottom.

These are all distinct and exhaust the interval. The additional admissible families involving both \(ab\) and \(ccc\) satisfy precisely
\[
[\{ab,ccc,(cc)^j\}]=F_{j+1},
\qquad 0\le j\le k.
\]
The exhaustion follows by refining \(R_0,R_1\). Distinctness of the displayed representatives follows from their contents and their merged sums, using sum-freeness.

Their lower covers are:
\[
\begin{aligned}
\operatorname{LC}(C_i)&=\{C_{i-1}\} &&(i\ge1),\\
\operatorname{LC}(D_j)&=\{C_{j+1}\}\cup
   \begin{cases}\{D_{j-1}\},&j\ge1,\\ \varnothing,&j=0,\end{cases}\\
\operatorname{LC}(E_i^p)&=\{C_i\}\cup
   \begin{cases}\{E_{i-1}^p\},&i\ge1,\\ \varnothing,&i=0,\end{cases}\\
\operatorname{LC}(F_i)&=\{E_i^{ab},E_i^{ac},E_i^{bc}\}\cup
   \begin{cases}\{F_{i-1},D_{i-1}\},&i\ge1,\\ \varnothing,&i=0.\end{cases}
\end{aligned}                                                    \tag{2}
\]
These formulas follow by splitting a class, including the second representative of \(F_i\) when \(i\ge1\).

The count is therefore
\[
(k+2)+(k+1)+3(k+2)+(k+2)=6k+11.
\]

Every permutation of the three superscripts \(p\) in \(E_i^p\), applied simultaneously for all \(i\), preserves (2). It fixes every \(C_i,D_j,F_i\), so it gives an automorphism.

Conversely, \(C_1=cc\) is distinguished among the atoms: it has four upper covers when \(k=0\), and five when \(k\ge1\); each other atom has two. At rank two, the only possible ambiguity after choosing the atom permutation is between \(D_0=ccc\) and \(C_2\), when \(C_2\) exists. They have respectively two and at least four upper covers, so cannot be exchanged. All higher-rank elements are non-simple and are determined by their lower covers by Theorem 3.3. Thus there are exactly six automorphisms.

Their explicit action shows that all preserve simple elements.

A local gluing must fix \(ccc\): its group-containment down-set differs from that of \(abc\). It consequently fixes \(cc\), and must preserve the unique realization containing \(ccc\). Hence it fixes \(ab\). Both permutations of \(ac,bc\) do satisfy the local-gluing conditions. This gives exactly two.

There is no separated rewrite: the only possible group is \(ccc\), and it is absent from \(R_1\).

Now consider a putative nontrivial Proposition 2.6 split. Assign the entry \(3c\) to the first factor. In \(R_1\), its class contains both \(a,b\), so the first factor's content contains both. In \(R_0\), the class \(ab\), of sum \(2c\), must therefore belong to the first factor as well.

Consequently the second factor, if nontrivial, consists of \(s\ge1\) copies of \(cc\), and the first is \(K_{k-s}\), with \(s\le k\). The second interval has \(s+1\) elements. But
\[
(6(k-s)+11)(s+1)-(6k+11)
   =s\bigl(6(k-s)+5\bigr)>0.
\]
Thus (P2) fails. There is no product split.

The interval is not value-injective, so step 3 introduces no normal-form change.

Finally, two members of this family can be isomorphic only if their \(k\)'s agree, by their cardinalities. For equal \(k\), the correspondence on the six displayed groups preserves containment, realizations, and the displayed family equivalences, and is therefore a local gluing. \(\square\)

This gives a complete answer for the shared-\(cc\) attachment family. It is not a classification of arbitrary attachments.

### 3.5. Rank-three intervals with pair classes

**Theorem 5.** Let \(I=[W,y]\) and \(I'=[W',y']\) be reduced sum-free intervals of rank three. Suppose every class in every realization has size two, on both sides. Then every isomorphism
\[
I\longrightarrow I'
\]
is induced by a local gluing.

In particular, “only if” holds for this class, including its non-value-injective members.

**Proof.**

Every realization consists of three pairs, and every group is a pair.

First, a family of two pairs is uniquely determined by its content and its multiset of sums. Suppose
\[
\{p,q\},\qquad\{r,s\}
\]
have the same content and sums, and choose the names so that \(\sigma(p)=\sigma(r)\). If \(p=r\), cancellation gives \(q=s\). Otherwise \(p,r\) share no value: a shared value could be cancelled from their equal pair sums, forcing equality. Since their combined size is four, they exhaust the common content, and hence \(q=r,\ s=p\).

By sum-freeness, equal interval elements determine equal contents and sums. Therefore every element below the top has a unique family representative.

Two distinct realizations cannot share a pair. Cancelling a shared pair would give two families of two pairs with the same content and sums, which are equal by the preceding argument.

It follows that the proper part \(I\setminus\{\hat0,\hat1\}\) is a disjoint union, one component for each realization. For a realization with pair-multiplicity pattern
\[
(3),\qquad(2,1),\qquad(1,1,1),
\]
the corresponding component is respectively the proper part of
\[
C_4,\qquad C_3\times C_2,\qquad C_2^3.
\]
These are connected and distinguishable: they have respectively two, four, and six elements. Their atom incidences also determine which pair is repeated in the \((2,1)\) case.

An interval isomorphism therefore induces a bijection of the pair groups that maps realizations to realizations with multiplicities.

Condition (a) of local gluing is automatic: a nonempty family of pair groups fits into a pair precisely when it consists of that pair alone. Condition (b) holds by construction. For condition (c), equivalence below the top is equality of families, while all realization families represent the top. The group bijection preserves exactly these equivalence classes.

The induced local-gluing isomorphism agrees with the original isomorphism on atoms. Every rank-two element is non-simple and determined by its lower covers; bottom and top are fixed. Hence the two isomorphisms agree everywhere.

For completeness, a non-value-injective interval in this class has a disconnected proper part, since it has at least two realizations. A nontrivial product of bounded graded posets of total rank three has connected proper part: group the factors as a rank-two factor and a two-element chain, and use the elements \((a,1)\), for atoms \(a\) of the rank-two factor, to connect the two axes. Thus these non-value-injective intervals cannot split by Proposition 2.6. They admit no step-1 rewrite and are already terminal. The value-injective case is also covered by [P5]. \(\square\)

A concrete non-value-injective example is
\[
W=\{11,12,13,14,15,16\},\qquad y=\{25,27,29\}.
\]
Its realizations are exactly
\[
\{\{11,14\},\{12,15\},\{13,16\}\},
\qquad
\{\{12,13\},\{11,16\},\{14,15\}\}.
\]
It is sum-free because every pair sum exceeds every bottom value. Its rank sizes are
\[
1,6,6,1.
\]
Its proper part consists of two copies of the proper part of \(C_2^3\). Thus its automorphism group has order
\[
2(3!)^2=72,
\]
and every automorphism comes from a local gluing.

## 4. Searches, counts, commands, and verification

### 4.1. Independent implementation

The search implementation is `attack.py`. It uses only the Python standard library.

It independently constructs:

- Multiset partitions and exact realization fibers.
- Admissible families and their equivalence classes.
- Interval elements and numerical one-merge cover relations.
- Exact poset isomorphisms.
- Local gluings, checking all three conditions of Definition 1.2.
- All separated rewrites and all Proposition 2.6 splits.
- Terminal outcomes of steps 1–3, with duplicate outcomes removed.

The final normalization routine exhausts step-1 choices, completes product splitting, and then processes the resulting factors. Value-injective factors use the normal form of [P5].

Hashes and color refinement only restrict candidate comparisons. Positive isomorphism and gluing conclusions use exact checks.

No author routine is used by the search programs. The supplied implementation is imported only by `validate.py`, with bytecode writing disabled.

### 4.2. Counterexample searches

Commands below are relative to the working folder. Counts are copied from program output.

| Command | Range | Output |
|---|---|---|
| `python3 search_kernels.py attach` | Two five-block kernels over \(a=(2,0),b=(0,2),c=(1,1)\), with \(d=(0,3)\) available for attachments; one group of size 2–5, two pairs, a pair and a triple, and double-kernel cases | **725** intervals; **276** isomorphism classes; **449** isomorphic-to-representative comparisons; maximum **4** realizations and **397** elements; **0** counterexamples |
| `python3 search_kernels.py random` | Seed 27171; 360 bottom draws with 8, 9, or 10 blocks from \(\{(0,4),(1,3),(2,2),(3,1),(4,0)\}\); up to four sampled tops per draw, with 2–4 entries and multiple realizations | **1,296** distinct inputs; **1,162** tested; **134** skipped for exceeding 450 elements; **886** classes; **276** isomorphic-to-representative comparisons; maximum **8** realizations; **0** counterexamples |
| `python3 search_pairs.py` | Exhaustive bottom multisets of sizes 6, 8, and 10 over the same five vectors; every top obtained by partitioning the bottom into pairs | **1,706** bottoms; **14,697** intervals, including **629** non-value-injective ones; **41** classes; **14,656** isomorphic-to-representative comparisons; maximum **4** realizations and **94** elements; **0** counterexample records |

The attachment run uses both kernel types:
\[
\{a,b,c,c,c\},\quad \{2c,3c\},
\]
and
\[
\{a,a,b,c,c\},\quad \{2c,a+2c\}.
\]

“Isomorphic-to-representative comparisons” counts comparisons against retained class representatives, not every unordered pair of inputs.

### 4.3. Choice-independence searches

The preceding searches enumerated normalization choices rather than taking the first available rewrite or split.

A further targeted run was:

```text
python3 branch_checks.py
```

It attaches
\[
a^{k_a}c^e,\qquad b^{k_b}c^f
\]
to the first kernel, where
\[
k_a,k_b\in\{3,4\},\qquad e,f\in\{0,1\}.
\]

Output:

```text
inputs:                    16
terminal_lists:            16
multiple_rewrite_states:   16
rewrite_states:            48
rewrite_choices:           64
multiple_split_states:      4
split_states:              24
split_choices:             32
```

All branches for each input collapsed to one terminal list.

The inputs have **11–15 blocks**, terminal factors have at most **17 blocks**, and the largest interval has **1,440 elements**.

The exhaustive pair search additionally encountered:

```text
multiple_split_states: 119
split_states:          798
split_choices:        1036
```

It produced one distinct terminal list per input. This is numerical confirmation of product-choice independence, which is proved separately in Theorem 2.

### 4.4. Searches concerning (C3)

**Small exhaustive search**

The executed command was:

```text
nice -n 15 python3 search_c3.py grid
```

`nice` reported that changing priority was not permitted; the computation nevertheless ran. Subsequent runs used ordinary `python3`.

The range was bottom multisets of 8, 9, or 10 integers from \(1,\ldots,6\), with a value occurring at least three times, and reduced tops eligible for a candidate fixed group.

Output:

```text
bottoms:                         6131
candidate_intervals:            26273
sumfree_candidate_intervals:    21773
C1_C2:                          20730
C1_C2_nonVI:                      840
C3_true:                        20730
```

By Corollary 1.1, this range cannot contain a counterexample to (C3).

**Larger targeted search**

```text
python3 search_c3_large.py
```

Seed 271514 was used. Values were
\[
(i,10-i),\qquad 0\le i\le10.
\]
For each of the four shapes \(u^kv^\varepsilon\), the residual realization consisted of \(k+1\) or \(k+2\) pairs, using values different from \(u\). These inputs have **11–17 blocks** and **5–7 top entries**, so they go beyond Proposition 1's automatic range.

Output:

```text
trials:    6000
C1:        2487
C1_C2:     2487
nonVI:      195
```

There were **0 counterexample records**.

**Exploratory cycle construction**

```text
python3 c3_cycle.py
```

This tested a five-cycle exchange construction intended to create an additional rewritten realization.

Output:

```text
trials:   633
not_sf:   358
sf:       275
```

No candidate passed both (C1) and (C2). This run supplied no effective test of their implication to (C3); it is included to make the unsuccessful construction attempt explicit.

### 4.5. Automorphisms with attachments

Command:

```text
python3 kernel_aut.py
```

For \(a=3,b=5,c=4\), the program tested the family \(K_k\) for \(0\le k\le6\). It returned sizes
\[
11,17,23,29,35,41,47
\]
and six automorphisms in every case.

For the following table, attaching a group \(H\) means adding its content to the bottom and its sum to the top of Example 6.2. The last column records which permutations of the original atoms \(ab,ac,bc\) extend.

**The table is numerical except where covered by Theorem 4.**

| Attached group | Interval size | Realizations | \(\lvert\operatorname{Aut}\rvert\) | Extendible permutations |
|---|---:|---:|---:|---|
| \(aa\) | 22 | 2 | 6 | All \(S_3\) |
| \(bb\) | 22 | 2 | 6 | All \(S_3\) |
| \(cc\) | 17 | 2 | 6 | All \(S_3\) |
| \(ab\) | 19 | 2 | 2 | Stabilizer of \(ab\) |
| \(ac\) | 20 | 2 | 2 | Stabilizer of \(ac\) |
| \(bc\) | 20 | 2 | 2 | Stabilizer of \(bc\) |
| \(aab\) | 51 | 3 | 1 | Identity |
| \(acc\) | 43 | 3 | 1 | Identity |
| \(abc\) | 34 | 2 | 2 | Stabilizer of \(ab\) |
| \(ccc\) | 24 | 2 | 2 | Stabilizer of \(ab\) |
| \(aaac\) | 90 | 3 | 1 | Identity |
| \(bbbc\) | 73 | 2 | 2 | Stabilizer of \(bc\) |

Every automorphism in these twelve attachment computations preserved simple elements. The asymmetry between the last two rows is specific to the chosen numerical values and their additional realizations.

### 4.6. Verification and resource limits

Command:

```text
python3 validate.py
```

Final output included:

```text
direct_realization_checks:       75
merge_BFS_checks:                75
author_interval_checks:          75
author_ABC_checks:               11
author_normalization_checks:     11
```

These checks compared:

- Target-constrained realization enumeration against complete multiset-partition enumeration.
- Interval nodes and covers against an independent breadth-first search using numerical pair merges.
- Interval data against the supplied implementation.
- The complete local-gluing relations (a), (b), and (c) on the reduced sum-free sample.
- Normalized factor lists against the supplied implementation.

No disagreement was found.

The final search and validation replay was:

```text
python3 final_checks.py
```

All six subprocesses returned exit code zero. The final logs are:

```text
validation_final.log
kernels_attach_final.log
kernels_random_final.log
pairs_final.log
branches_final.log
kernel_aut_final.log
```

Further commands were:

```text
python3 proof_checks.py
python3 summarize_results.py
```

`proof_checks.py` verified formula (2) for all seven computed \(K_k\), and reproduced the fourteen-element pair example with 72 automorphisms. These checks supplement, rather than replace, the proofs.

All computations were sequential. The longest recorded search took **141.888 seconds**; total recorded computation was below ten minutes. The largest reported peak resident memory was **316,964,864 bytes**.

An attempted operating-system address-space limit was rejected with `ValueError`; it was not enforced. The reported memory figures are measured peaks. No Lean process was run, no outward writes were made, and no external literature search was undertaken.

## 5. What I would try next

1. **Target the newly identified range for (C3).** A failure needs at least \(k+1\) residual classes originally free of \(u\), with all added \(u\)-occurrences redistributed outside the two distinguished rewritten classes. Relation-type enumeration at the lower bounds \(11,12,14,15\) is more focused than further searches with at most four top entries.

2. **Prove or refute a diamond property for separated rewrites.** Product splitting is now separated from the unresolved issue: the main remaining choice problem is whether two simultaneously permitted separated rewrites remain compatible after either is performed.

3. **Extend Theorem 5 to higher-rank pair intervals.** In rank three, the proper part recovers each realization separately. At higher rank, shared groups and identifications among proper families can conceal that decomposition. This gives a precise reconstruction problem involving realization multiplicities and their lower shadows.

4. **Classify attachments to the \(S_3\) kernel by extension constraints.** Theorem 4 supplies one infinite family where the whole \(S_3\) survives. The computed attachments show stabilizers of one atom and the trivial group as well. A useful next theorem would characterize these subgroups from how attached families meet the three sequences \(E_i^{ab},E_i^{ac},E_i^{bc}\).

The general “only if,” unrestricted implication to (C3), full confluence of steps 1–3, and general correction of isomorphisms to preserve simple elements remain unresolved.