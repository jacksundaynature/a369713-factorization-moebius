# Without sum-freeness: property L

2026-12-24. Appendix to [`paper.md`](paper.md) ([P6]), version 26. Written by Anthropic Claude after a note of Claude (Sections 1–3), and a report of OpenAI Codex, [`ANS-353`](../../reviews/ANS-353-codex-propL.md) with its files [`lowrank_proof.md`](../../reviews/ANS-353-lowrank-proof.md) and [`qext_proof.md`](../../reviews/ANS-353-qext-proof.md) (Sections 4, 5), cited as [A22]. Codex refereed the note: all its statements were found correct, and the example and the computation of Section 3 were repeated with its own programs. Claude refereed Section 4 of [A22] ([report](../../reviews/ANS-353-claude-review.md): correct, with points to be written out, which is done here). The two parts are not independent of each other: Section 5 is built on Sections 1 and 2. The present text was confirmed by Codex ([`ANS-353`](../../reviews/ANS-353-codex-propL.md), [`ANS-358`](../../reviews/ANS-358-codex-propertyL.md)): correct, with one repair, Proposition 6.2, which is made here. **Not in Lean; no human has checked it.**

Each statement is marked **PROVED** (by hand, apart from the results it cites) or **COMPUTER-ASSISTED** (some step, here or in a cited result, is a finite computation).

## 0. Results

The main theorem of [P6] (Theorem 9.84) says that isomorphic reduced *sum-free* intervals have isomorphic diagrams. The interval $[W,y]$, the set $M$ of groups, the poset $D$ of families, the equivalence $z\approx z'$ and the diagram $\mathcal Q(W,y)$, that is $q:D\to[W,y]$, $z\mapsto[z]$, are defined for every pair $(W,y)$. Sum-freeness is used through Lemma 2.5 of [P6]: an element determines the content of its representatives. We take this as the hypothesis.

**Property L.** *If $z,z'\in D$ and $[z]=[z']$, then $C(z)=C(z')$.*

| | statement | status |
|---|---|---|
| Theorem 1.1 | L means that $\sigma(g)=w\in W$ happens only if $g+w$ is a whole class and $w$ is simple | PROVED |
| Theorem 2.1 | under a linear condition (∗) the values can be replaced by sum-free ones without changing the diagram | PROVED |
| Theorem 3.2 | a pair with L that no local gluing connects with a sum-free pair | COMPUTER-ASSISTED |
| Theorem 4.1 | every reduced pair with L of rank at most four satisfies (∗) | COMPUTER-ASSISTED |
| Theorem 5.1 | isomorphic intervals of pairs with L have isomorphic diagrams, in every rank | COMPUTER-ASSISTED |
| Proposition 6.1 | without L this fails, in every rank at least two | PROVED |
| Proposition 6.2 | the smallest failure has four elements | PROVED |

**Conventions.** Notation is that of [P6], Sections 1 and 2. Multisets are written additively. A *group* has at least two entries, and a *class* of a realization may have one. $S(f)$ is the multiset of the sums of the members of a family $f$. An entry $w$ of $W$ is *simple* if it has multiplicity one in $W$. Values are nonzero vectors in $\mathbb N^c$, so a proper nonempty part of a multiset has a sum with strictly smaller coordinate total; we call this *positivity*. Since $[z]=(W-C(z))\uplus S(z)$, under L we have $[z]=[z']$ if and only if $C(z)=C(z')$ and $S(z)=S(z')$; we call this *comparison of content and sums*. As $\operatorname{rk}z=|C(z)|-(\text{number of members})$, all representatives of an element then have the same number of members, and "simple" and "non-simple" elements are defined as in [P6].

**Reduced pairs.** A pair is *reduced* if for every value $v$ in $y$ some realization has no singleton class $\lbrace v\rbrace$. (For sum-free pairs this is the definition in [P6], Section 7.) If the condition fails for $v$, one copy of $v$ can be removed from $W$ and from $y$. This changes neither $D$ nor the interval, up to the added entry $v$.

**The first sentence of Lemma 2.5 of [P6] is not available.** It says that the entries of $Z$ that are values in $W$ are exactly the unmerged ones. Under L a merged entry can have a value in $W$. Below, merged and unmerged entries are distinguished by the content and not by their values.

## 1. A characterization of property L

**Theorem 1.1 (PROVED).** Let $(W,y)$ be reduced. Then L holds if and only if

> (R) whenever $g\in M$, $\sigma(g)=w\in W$, and $g$ is contained in a class $T$ of a realization, then $T=g+w$, and $w$ is simple.

In this case no realization has a class with one element.

*Proof.* *L implies that there are no singleton classes.* All realizations represent $y$, so by L their classes with at least two elements have the same content $C$. If $W-C$ contained a value $v$, every realization would have the singleton class $\lbrace v\rbrace$, and $(W,y)$ would not be reduced.

*L implies (R).* Let $R$ be a realization with the class $T\supseteq g$. By positivity $w\notin g$.

(a) Suppose that some copy of $w$ lies in a class $S\ne T$ of $R$ ("different" as a class, not as a multiset). Then $|S|\ge2$. Replacing $T,S$ by $T-g+w$ and $S-w+g$ gives a realization $R'$. The family $\lbrace g,S\rbrace$ packs into $R$, the family $\lbrace S-w+g\rbrace$ packs into $R'$, and both have the value $W-g-S+\lbrace w,\sigma(S)\rbrace$. Their contents have $|g|+|S|$ and $|g|+|S|-1$ entries. This contradicts L.

(b) So all copies of $w$ lie in $T$, and $g+w\subseteq T$. Suppose $T\ne g+w$. Then $T-g$ has at least two entries, the families $\lbrace g,T-g\rbrace$ and $\lbrace T-w\rbrace$ pack into $R$, and both have the value $W-T+\lbrace w,\sigma(T)-w\rbrace$. Their contents $T$ and $T-w$ differ, a contradiction. So $T=g+w$. As $w\notin g$, $w$ is simple.

*(R) implies L.* Let $[z]=[z']$ and $C(z)\ne C(z')$. Then some value $w$ has more unmerged copies for one of the two families, say for $z'$. As $[z]$ and $[z']$ contain $w$ equally often, some $g\in z$ has $\sigma(g)=w$. By (R) $w$ is simple. It is unmerged for $z'$, so it is merged for $z$ and lies in some $h\in z$, $h\ne g$. Let $z$ pack into the realization $R$. The class that contains $g$ is $g+w$. It contains the only copy of $w$, so $h$ is packed into it beside $g$, and $h\subseteq\lbrace w\rbrace$. But $|h|\ge2$. $\square$

**Corollary 1.2 (PROVED).** Let $(W,y)$ be reduced with L.
(1) If $H\subseteq E$ with $H,E\in M$ and $\sigma(H)=w\in W$, then $E\subseteq H+w$, and $w$ is simple.
(2) For every $f\in D$, $S(f)$ and $C(f)$ have no common value. In particular $y$ and $W$ have no common value.
(3) If $(W,y)$ is not sum-free, there is a simple $w\in W$ with $2w\in y$.

*Proof.* (1) Extend $E$ to a class of a realization. (2) Let $g\in f$ and $\sigma(g)=w\in C(f)$. As $w\notin g$, it lies in another member $h$ of $f$. The class containing $g$ is $g+w$ and contains the only copy of $w$, so $h\subseteq\lbrace w\rbrace$, a contradiction. For a realization $f$ the content is $W$. (3) The class $g+w$ has the sum $2w$. $\square$

So L and sum-freeness agree for reduced pairs in which no entry of $y$ is twice a simple entry of $W$; for instance, if no entry of $W$ is simple.

**Lemma 1.3 (cancellation; PROVED).** Let $(W,y)$ be reduced with L, and let $A\ne B$ be groups in $M$ with the same sum. Then $A-A\cap B$ and $B-A\cap B$ have at least two entries each.

*Proof.* Put $I=A\cap B$. By positivity neither side is empty, and two different singletons have different sums. Suppose $B-I=\lbrace w\rbrace$ and $H=A-I$, $|H|\ge2$. Then $\sigma(H)=w$ and $H\subseteq A$, so $A=H+I\subseteq H+w$ by Corollary 1.2 (1), and $I\subseteq\lbrace w\rbrace$. As $B=I+w$ is a group, $I=\lbrace w\rbrace$, and $B$ contains $w$ twice. But $w$ is simple. $\square$

*Check.* For all 93,843 reduced pairs with values 1 to 10 and four to six blocks, Theorem 1.1 agrees with the definition of L.

## 2. Lifting to sum-free values

Let $v_1,\ldots,v_d$ be the different values in $W$, and let $c(g)\in\mathbb Z^d$ be the vector of multiplicities of a multiset $g$ of values. Let $V=V(W,y)\subseteq\mathbb Q^d$ be the span of all vectors
$$c(g)-c(h),\qquad g\in z,\ h\in z',\quad z\ne z'\text{ in }D,\quad [z]=[z'],\quad \sigma(g)=\sigma(h).$$
*All* pairs $g,h$ with equal sums are taken, not only those of one chosen matching of the members of $z$ and $z'$. This is used in Section 5.6.

**Theorem 2.1 (PROVED).** Let $(W,y)$ be reduced with L. There are vector values $v_i^*$ such that the pair $(W^*,y^*)$ obtained by replacing $v_i$ by $v_i^*$ is reduced and has L, the identity on groups is a local gluing, the sets $M$, $D$, the order, the realizations and the fibres of $q$ are unchanged, and the linear relations between the $v_i^*$ are exactly those in $V$. So $\mathcal Q(W,y)\cong\mathcal Q(W^*,y^*)$. The pair $(W^*,y^*)$ is sum-free if and only if

> (∗) $c(g)-c(\lbrace w\rbrace)\notin V$ for all $g\in M$ and $w\in W$ with $\sigma(g)=w$.

*Proof.* Every element of $V$ is a relation between the $v_i$. So the vector $p$ whose entry $p_i$ is the coordinate total of $v_i$ is positive and lies in $V^\perp$. Let $b_1,\ldots,b_r$ be integer vectors that form a basis of $V^\perp$, and put $v_i^*=(p_i,b_{1i}+Np_i,\ldots,b_{ri}+Np_i)$ with a large integer $N$, as in the proof of [P6], Theorem 4.1 (iv). These are nonzero vectors in $\mathbb N^{r+1}$ whose relations are exactly those in $V$. As every relation of the $v_i^*$ is one of the $v_i$, there is a linear map $\pi$ with $\pi(v_i^*)=v_i$. In particular different values stay different.

If $[z]=[z']$, then by L the contents agree, and the sums can be matched such that matched members differ by an element of $V$. So $[z]^*=[z']^*$. Applied to the realizations this shows that they all have the same sums $y^*$. Conversely $\pi$ maps an equality $[z]^*=[z']^*$ to $[z]=[z']$ and a realization of $y^*$ to one of $y$. So realizations, $M$, $D$ and fibres are the same, and this gives (a), (b), (c) of [P6], Definition 1.2 for the identity. There are no singleton classes, so $(W^*,y^*)$ is reduced. If $\sigma^*(g)=w^*$, then $\sigma(g)=w$ by $\pi$. So only the pairs in (∗) matter, and for them $\sigma^*(g)=w^*$ means $c(g)-c(\lbrace w\rbrace)\in V$. $\square$

If (∗) holds, we call $(W^*,y^*)$ a *sum-free model* of $(W,y)$. It has the same letters, multiplicities, groups, families and simple elements.

**Corollary 2.2 (COMPUTER-ASSISTED, through Theorem 9.84).** If two reduced pairs with L satisfy (∗) and have isomorphic intervals, their diagrams are isomorphic.

*Proof.* Replace both by their models and apply [P6], Theorem 9.84. $\square$

*Range.* All 14,075 reduced pairs with values 1 to 10 and four to seven blocks that have L and are not sum-free satisfy (∗).

## 3. A pair with L and no sum-free partner

The condition (∗) can fail.

**Example 3.1 (COMPUTER-ASSISTED: the enumeration).** $W=\lbrace3,4,9,13,20,21,22,25,26,27\rbrace$, $y=\lbrace44,58,68\rbrace$. There are exactly four realizations:

| | sum 44 | sum 58 | sum 68 |
|---|---|---|---|
| $R_0$ | 9, 13, 22 | 3, 4, 25, 26 | 20, 21, 27 |
| $R_1$ | 3, 20, 21 | 9, 22, 27 | 4, 13, 25, 26 |
| $R_2$ | 4, 13, 27 | 3, 9, 21, 25 | 20, 22, 26 |
| $R_3$ | 4, 13, 27 | 3, 9, 20, 26 | 21, 22, 25 |

The pair is reduced and has L. It has rank seven, $|M|=58$, $|D|=1432$, and the interval has 1350 elements (1, 32, 193, 437, 450, 202, 34, 1 by rank). There are 1274, 71, 4, 1 fibres of size 1, 2, 3, 4. The only equality $\sigma(g)\in W$ with $g\in M$ is $9+13=22$, and $\dim V=6$.

This equality is forced (PROVED, given the realizations). The classes with sum 58 of $R_0$ and $R_2$ give $4+26=9+21$, and those with sum 68 of $R_1$ and $R_3$ give $4+13+26=21+22$. Subtracting, $22=9+13$. These relations lie in $V$, so (∗) fails, and no choice of vector values with these realizations and these matchings of the sums is sum-free.

A local gluing could still lead to a pair with other letters, other repetitions of values or another matching.

**Theorem 3.2 (COMPUTER-ASSISTED).** No local gluing leads from the pair of Example 3.1 to a sum-free pair with values in any $\mathbb N^c$.

*Reduction to a finite problem (by hand).* Let $\psi$ be such a gluing to $(W',y')$. All realizations of $y'$ have the same content, and we may remove the other entries. By Definition 1.2 (a) with one member, $\psi$ preserves inclusion of groups. The longest chain of groups below a group of size $n$ has $n-1$ members, so $\psi$ preserves sizes, and $|W'|=10$. A class $T$ of $R_k$ has three or four different entries. So $\psi(T)$ has three or six different subpairs, hence different entries, and $\psi$ is induced on the groups in $T$ by a bijection of the entries (for $|T|=4$ look at the triples). If two classes share $s\ge2$ entries, their images share exactly $s$; if they share at most one, so do their images. Name the entries of $W'$ such that $\psi(R_0)=R_0$ as a partition, and choose the copies of equal values such that the groups shared by $R_0$ and $R_k$ are the same blocks on both sides. Then $\psi(R_1)$, $\psi(R_2)$, $\psi(R_3)$ are among 6, 560 and 560 partitions of the ten blocks.

*Computation.* There are 9,754 ways in which entries of $W'$ can coincide, with different entries in each class of $R_0$. The conditions on intersections leave 12 triples of partitions, all with ten different values, and on these there are 256 systems of bijections of the classes that agree on shared groups. Every equality $[z]=[z']$ of the example must hold for the images, and in a sum-free pair the images have equal contents. For 248 systems some contents differ. For the other 8 the equations between the sums, for every matching, force $\sigma(g)=w$ for a group $g$ of $M'$, or the equality of two of the ten values. All arithmetic is exact linear algebra over $\mathbb Q$. An equation in the span of the others holds in every coordinate, so the dimension of the values does not matter. $\square$

*Independent recomputation.* Codex wrote its own programs from the definitions, without reading ours. It found the same four realizations and all numbers in Example 3.1, and in the theorem the same numbers 9,754, 12, 256, 248 and 8. For each of the 8 systems it tried the 216 matchings of the sums of $R_1,R_2,R_3$ with those of $R_0$: 192 force two values to be equal, 20 force a sum of a group to be an entry, and the remaining 4 are excluded by one further fibre. The 1,888 certificates of these exclusions were replayed with a separate elimination routine [A22, Section 2].

*What is not known.* The theorem excludes local gluings. We do not know whether the *interval* of Example 3.1 has a sum-free presentation. The smallest rank in which we know a failure of (∗) is six (a pair with nine blocks found by random search); for that pair we did not decide whether some other gluing leads to a sum-free pair. Rank five is open.

## 4. Rank at most four

**Theorem 4.1 (COMPUTER-ASSISTED; no bound on the values, their dimension or their multiplicities).** Every reduced pair with L of rank at most four satisfies (∗). So it has a sum-free model.

The proof is that of [A22, Section 3]. The hand part covers everything except the pairs with $|y|=3$ and rank four.

**Rank at most three (PROVED).** *In rank at most three every generator of $V$ has coefficient sum zero, that is, $|g|=|h|$.* An element with a simple representative has only this one, by L. Let $z\ne z'$, $[z]=[z']$, have at least two members, and let $g\in z$, $h\in z'$ have the same sum and different sizes. Then the shape is $3+2$ on both sides, and $g,h$ are a pair and a triple. By Lemma 1.3 they are disjoint, so together they are the whole content of five entries, and $z=z'=\lbrace g,h\rbrace$, a contradiction. (The other shapes, two or three pairs, have only one size. In the same way a fibre of two pairs is trivial: two different pairs with the same sum are disjoint and exhaust the content.) As $c(g)-c(\lbrace w\rbrace)$ has the coefficient sum $|g|-1>0$, (∗) holds.

**Rank four, reduction (PROVED).** By the same computation all generators from proper lower fibres have coefficient sum zero, so a failure needs two realizations with matched classes of different sizes. All classes have at least two entries, and the class $g+w$ has at least three. With $m=|y|$ we get $|W|=m+4\ge2m+1$, so $m\le3$. For $m=1$ there is only one realization.

**Rank four, $|y|=2$ (PROVED).** The shapes are $4+2$ and $3+3$. If two different realizations have the shape $4+2$ and a pair of one is matched with the quadruple of the other, they are disjoint and exhaust $W$, and the realizations are equal. So both shapes occur, and a pair $P$ is matched with a triple $Q$ disjoint from it. If $u$ is the remaining entry and $s=\sigma(P)=\sigma(Q)$, the two realizations are $\lbrace P,Q+u\rbrace$ and $\lbrace Q,P+u\rbrace$, and $y=\lbrace s,s+u\rbrace$.

*There are no others.* Let $P'$ be the pair of a realization of shape $4+2$. If $\sigma(P')=s+u$, then $P'$ is disjoint from $P+u$ by Lemma 1.3, so $P'\subseteq Q$, against positivity. So $\sigma(P')=s$, and $P'$ is disjoint from $Q$, that is $P'\subseteq P+u$. If $P'\ne P$, the two pairs are disjoint by Lemma 1.3, which is impossible in three positions. In the same way the triple with the sum $s$ of a realization of shape $3+3$ is contained in $Q+u$, so it shares at least two entries with $Q$ and equals $Q$ by Lemma 1.3.

*Lower fibres are trivial.* Let $f,f'$ be equivalent of shape $3+2$, with one unused entry. By rank three, matched members have equal sizes. Attach the unused entry to matched members, such that both results have the value $y$. The results are realizations of the same shape, hence equal. Their two sums are different, so the attachments were made to the same class, and $f=f'$. For the shape $2+2+2$, merge two pairs of $f$ and the matched pairs of $f'$ such that both results have the value $y$. Both are the realization of shape $4+2$. So $f$ and $f'$ share a pair, and the other two pairs have the same content and sums. So they are equal.

Hence $V$ is spanned by $c(P)-c(Q)$. If a multiple of this vector were $c(g)-c(\lbrace w\rbrace)$, then $P$ or $Q$ would consist of copies of $w$ only, but $w$ is simple.

**Rank four, $|y|=3$ (COMPUTER-ASSISTED).** All realizations have the shape $3+2+2$, and $|W|=7$. Every generator of $V$ from a lower fibre is a difference of matched classes of realizations: for the shape $3+2$ add the pair of the two unused entries on both sides, for $2+2+2$ attach the unused entry to matched pairs. If the resulting realizations coincided, their triples would, and what is left is a fibre of two pairs, which is trivial.

Number the seven positions such that one realization is $P=(\lbrace0,1,2\rbrace,\lbrace3,4\rbrace,\lbrace5,6\rbrace)$ and the exceptional equality is $x_0=x_1+x_2$. Write $e_H\in\mathbb Q^7$ for the indicator of a set of positions, and $t=e_{\lbrace1,2\rbrace}-e_{\lbrace0\rbrace}$. Consider two kinds of systems: for each assignment $R$ of the positions to three slots of sizes 3, 2, 2 in any order (630 assignments) the three rows $e_{R_j}-e_{P_j}$; and each single row $e_i-e_j$. Call a system *true* if its rows vanish on the given values, and let $A_0$ be the span of all true systems. Then $V$, read on positions, lies in $A_0$. So a failure of (∗) implies $t\in A_0$.

The program starts with the spaces $\langle t\rangle+E$, where $E$ is a system with a row of nonzero coefficient sum, and adds systems repeatedly. It drops a space if it contains one of the following rows, none of which can vanish on the values:
- $e_i-e_0$ with $i\ne0$ (the entry $x_0$ is simple);
- $e_H$ with $H\ne\varnothing$ (positivity);
- $e_H-e_i$ with $H\subseteq X$, $|H|\ge2$, $i\notin H$ and $X\ne H\cup\lbrace i\rbrace$ for a class $X$ of $P$ (Theorem 1.1).

If $t\in A_0$, some true system has a row with nonzero coefficient sum; starting there and adding all true systems, one reaches $A_0$ and is never stopped. For each space $S$ reached, let $A(S)$ be the span of all systems contained in $S$. If $S=A_0$, then $t\in A(S)$ and the assignments whose systems lie in $S$ are realizations, so they satisfy Theorem 1.1.

| | number |
|---|---|
| different nonzero systems | 588 |
| not excluded together with $t$ | 189 |
| starting spaces | 59 |
| spaces reached, of dimension 2, 3, 4, 5, 6 | 2, 61, 343, 688, 232 (together 1,326) |
| excluded by $t\notin A(S)$ | 1,142 |
| excluded because positions 1, 2 lie in a class other than $\lbrace0,1,2\rbrace$ | 168 |
| excluded by another violation of Theorem 1.1 | 16 |
| left | 0 |

The arithmetic is exact. Codex recomputed the normal forms of all 1,326 spaces with a second elimination routine. $\square$

**Second proof (COMPUTER-ASSISTED).** Independently, Claude decided the same question by another search ([note](../../reviews/rank4L-note.md)). It runs over the patterns of letters for a realization with a class $g+w$ (94 patterns: 2 in rank two, 12 in rank three, 80 in rank four) and over the spaces of relations generated by further realizations and further equalities in fibres. It ends with 832 spaces, and (∗) holds in all of them. The search is able to find failures: without the use of L it finds 13 in rank three. All 12,224 cases that come from pairs with values 1 to 10 and at most seven blocks occur in it. For $|y|=1$ this note proves (∗) by hand in every rank (Lemma 5.3 below).

**Corollary 4.2 (COMPUTER-ASSISTED).** The classification results of [P6] in rank at most four (Theorems 9.27 and 9.30, Propositions 9.32 and 9.43) hold for reduced pairs with L: isomorphic intervals have isomorphic diagrams, non-value-injective ones with isomorphic intervals are connected by a local gluing, and an isomorphism lifts if and only if it preserves the marks of the elements of type $\Delta$.

*Proof.* Pass to the models. The model has the same families, fibres, packing and letters. A local gluing between the models is one between the pairs, because Definition 1.2 (c) is a statement about $\approx$. $\square$

An element of type $\Delta$ has the same representatives as in [P6]: $\lbrace ccc,xe\rbrace$ and $\lbrace cc,cxe\rbrace$ with three different values, and comparing the sums gives $x+e=2c$ also for the original values.

## 5. Isomorphic intervals have isomorphic diagrams

**Theorem 5.1 (COMPUTER-ASSISTED; every rank).** Let $(W,y)$ and $(W',y')$ have property L and $[W,y]\cong[W',y']$. Then the diagrams $\mathcal Q(W,y)$ and $\mathcal Q(W',y')$ are isomorphic.

In particular, for pairs with L the interval determines the number of realizations. By Section 3 the theorem does not follow by passing to sum-free models.

The proof is the proof of Theorem 9.84 with L in place of sum-freeness. We go through its steps and give a replacement wherever sum-freeness is used otherwise than as comparison of content and sums. The theorem depends on Theorem 4.1 and on all results listed after Theorem 9.84 in [P6], several of which are computer-assisted. Their finite tables were not computed again. [L] is [`lifting.md`](lifting.md), [B] is [`branch.md`](branch.md), [R13] is [`ANS-323`](../../reviews/ANS-323-codex-lifting-theorem.md).

*Reduction to reduced pairs.* By L all realizations have the same content, hence the same singleton classes. Remove these from $W$ and $y$. The families, packing and equivalence do not change, so L and the diagram are preserved. If a realization of the new pair had a singleton class, adding the removed entries would give a realization of $y$ with a different content. So the new pair has no singleton classes and is reduced. From now on all pairs are reduced.

### 5.1 Lower intervals (Proposition 9.40, Theorem 9.41)

**Proposition 5.2 (PROVED).** Let $x=q(f)$, $C=C(f)$, $s=S(f)$. Then $(C,s)$ is a reduced pair with L. Its realizations are the representatives of $x$, and its diagram is the part of $\mathcal Q(W,y)$ over $[W,x]$.

Here exactly the entries $W-C(f)$ are removed. In [P6] one removes the entries of $x$ that are values of $W$. This would be wrong here, because a merged entry of $x$ can have such a value.

*Proof.* $C$ and $s$ depend only on $x$, by L. A partition of $C$ into classes with the sums $s$ gives, with the entries of $W-C$ added, a family with the value $x$, which lies in $D$. By L it has the content $C$, so the partition has no singleton class; also $C$ and $s$ have no common value (Corollary 1.2 (2)). Conversely every representative of $x$ is such a partition. By [P6], Lemma 1.1 a family $h\in D$ has $[h]\le x$ if and only if it packs into a representative of $x$. Adding $W-C$ does not change equality of values, so L and the fibres are inherited. $\square$

Theorem 9.41 follows as in [P6]. A family with one member is determined by its value. For two or more members the proof uses [P6], Theorem 3.3 only for formal families, in which the entries are replaced by independent vectors.

### 5.2 One group against several (Lemmas 3.1, 3.2, Theorem 4.1, Corollary 4.2)

**Lemma 5.3 (PROVED).** If $U(T)=[T,\lbrace\sigma(T)\rbrace]$ has L, then (∗) holds for it.

*Proof.* Let $\sigma(H)=w\in T$. Then $T=H+w$ and $w$ is simple. Let $A,B$ be the two sides of a nonzero generator of $V$ after cancellation, and suppose $w\in A$. By Lemma 1.3, $A$ has a further entry, so $\sigma(A)$ has a larger coordinate total than $w$. But $B\subseteq H$, so its total is at most that of $w$. This contradicts $\sigma(A)=\sigma(B)$. So all elements of $V$ have the $w$-coordinate zero, and $c(H)-c(\lbrace w\rbrace)$ has not. $\square$

*Lemma 3.1* of [P6] counts members and entries, and is unchanged. *Lemma 3.2:* at the end of its proof, $H=G_1\cap G_2$ has at least two entries and the sum $p\in W$, and $G_1=H+r$, $G_2=H+q$ with $q\ne r$ are in $M$. By Corollary 1.2 (1), $r=p=q$, a contradiction.

**Theorem 5.4 (COMPUTER-ASSISTED).** Theorem 4.1 and Corollary 4.2 of [P6] hold with L in place of sum-freeness.

*Proof.* Let $|T|=n$, and let $U(T)\cong{\downarrow}Z$ with $Z$ not simple. Parts (i) and (ii) of the proof in [P6] use Lemma 3.2 and comparison of content and sums.

*$n\le5$.* Both intervals have rank at most four, so both pairs have models (Theorem 4.1), and the theorem for sum-free pairs applies.

*$n=6$.* Now the rank is five. The case $T=a^6$ is (ii). Otherwise $T$ has at least two values, and by (i) one of them, $w_0$, is of type B. By the case $n=5$, $T-w_0$ has the shape $(4,1)$, and the image of $\langle T-w_0\rangle$ is represented by $\lbrace uu,uuuv\rbrace$ with $u\ne v$. So $T$ has the shape $(5,1)$, $(4,2)$ or $(4,1,1)$. Each of these has a value whose removal gives another shape, namely $(5)$, $(3,2)$, $(3,1,1)$. This value is not of type B, so it is of type A, and $Z$ has a simple lower cover. By Lemma 3.1 all representatives of $Z$ have two members. A representative of $Z$ above $\lbrace uu,uuuv\rbrace$ has the same number of members, so it arises by attaching one value $w$. The content of $Z$ is $u^5vw$. The pair of ${\downarrow}Z$ satisfies (∗):
- If $w=v$, no entry is simple, and the pair is sum-free.
- If $w=u$, the sides of a nonzero generator of $V$ would be disjoint multisets with at least two entries each (Lemma 1.3), taken from $u^6v$. This is impossible, so $V=0$.
- If $u,v,w$ are different, a nonzero generator is $\pm(k\,c(u)-c(v)-c(w))$ with $k\ge2$. Only one $k$ is possible. A multiple of this vector has the same sign at $v$ and at $w$, both nonzero, and the opposite sign at $u$. A vector $c(g)-c(\lbrace v\rbrace)$ or $c(g)-c(\lbrace w\rbrace)$ with $|g|\ge2$ does not have this form, and $u$ is not simple.

By Lemma 5.3 both sides have models. By [P6], Theorem 4.1, there is no isomorphism for $n=6$, a contradiction.

*$n\ge7$.* As in [P6]: by induction no value is of type B, so $T=a^n$ by (i), and (ii) applies. $\square$

*Remark.* Theorems 3.3 and 3.5 of [P6] for the intervals themselves also hold for L, if merged and unmerged entries are distinguished by tags. They are not used in the chain below, so we do not give the proof here ([A22], `qext_proof.md`, Section 2).

### 5.3 The families that are not in $D'$ (Lemma N)

**Lemma 5.5 (PROVED).** Lemma N of [L] ([R13], Section 3), with its ten rows and the realizations listed for the rows N4 and N7–N10, holds for reduced pairs with L of rank at least five.

*Proof.* Let $F$ be the formal family, with at least two members, all lower covers in $D$, and $F\notin D$. Every member $E$ of $F$ is a member of a lower cover, obtained by splitting another member. So $E\in M$, and Corollary 1.2 (1) applies to all groups contained in $E$, although $F$ is not in $D$. The boundary observation (a family $f\in D$ of rank $r-1$ leaves at most two entries, and two entries left merge with each other) uses only that $y$ and $W$ have no common value. The case $C(F)=W$ uses nothing else. The other uses of sum-freeness are the following.

| case in [R13] | use | replacement |
|---|---|---|
| II, no cancellation in (3.2) | $\sigma(E-w)=e\in W$ | $E\subseteq(E-w)+e$, so $w=e$. The entry $e$ is left over in $W-C(F)$, so $W$ contains $e$ twice; but $e$ is simple |
| II, $\sigma(E-u-v)=e$ | the group $E-u-v$ | if it had two entries or more, $E$ would have two further entries $u,v$ |
| II, $c^{h-1}$ with sum $e$, $c^{m-2}$ with sum $v\ne c$, both in $c^m$ | sums of copies of $c$ | $E=c^m$ has at least two further entries |
| III, $x=2c$ (or $v,w=2c$) | $c^2\in M$ has the sum $x\in W$ | in all these places $c^3$ is a member. So $c^3=c^2+x$ and $x=c$, a contradiction |
| III, $q=c$ for a merged entry $q$ | $q\in W$ | every member contains $c$ and a further entry, so $q\ne c$ by positivity |
| III, two pair types $cv,cw$ and a triple, $c=v+w$ | $vw\in M$ | $c$ is not simple in $W=C(F)-c$, because $C(F)$ contains $c$ at least five times |
| III, $c=2x$, the group $ccxx$ | $xx\in M$ | $c$ is not simple in $W=C(F)-c$, because a member $c^3$ and a member $cx$ occur |

All other steps are identities of multisets of sums, positivity, and the boundary observation. $\square$

### 5.4 Lifting at the top (Theorem 9.49)

Lemma A and Theorem C of [L] are about formal families. In Theorem B, the facts (F1), (F2), (U) use that $y$ and $W$ have no common value. The case $|y|=1$ and Corollary 4.2 are covered by Theorem 5.4. In the rows of Lemma N a sum is compared with an entry of $W$ in three places only:
- *Row N4, step 2:* $b=(u-2)a$ or $a=(v-1)b$ would be the sum of a group. But $W=a^{2k}b^k$ with $k\ge3$ has no simple entry.
- *Row N5, step 2:* the same with $W=g_0^r$, $r\ge5$.
- *Row N10, (a):* $v=2p$. Here $p^3\in M$, so $p^3=p^2+v$ and $v=p$, a contradiction.

The rest of the proof uses formal families and comparison of content and sums. With Proposition 5.2, Theorem 9.41 and Corollary 4.2 above, the induction gives:

**Theorem 5.6 (COMPUTER-ASSISTED).** An isomorphism of intervals of reduced pairs with L lifts to the diagrams if and only if it preserves the marks of all elements of type $\Delta$.

### 5.5 Protected marks (Theorem 9.51)

Conditions (a) and (b) are about lower intervals of rank at most four, where the pairs have models with the same families. So Theorem 9.51 holds for L, and *protected* and *unprotected* elements are defined as in [P6].

### 5.6 Unprotected elements (Proposition 9.60)

Let $t$ be unprotected with core $c^3xe$, $A_t=\lbrace ccc,xe\rbrace$, $B_t=\lbrace cc,cxe\rbrace$, $W_0=W-c^3xe$. We need the following part of Proposition 9.60.

**Proposition 5.7 (COMPUTER-ASSISTED).** (U1) $c^2xe\notin M$. (U2) No entry of $W_0$ can be attached to a class of a representative of $t$ below $y$; if both groups of a representative of $t$ pack into different classes of a realization, they are whole classes. (U3) If $\lbrace u,v\rbrace$ is a pair of entries of $W_0$ that can be merged alongside $t$, and $u+v=2c$, then $u=v=c$. Moreover $2c,3c\in y$; with $y_0=y-\lbrace2c,3c\rbrace$ the pair $(W_0,y_0)$ is reduced with L, and $[t,\hat1]\cong[W_0,y_0]$. For a pair $p$ of $M(W_0,y_0)$, the element represented by $A_t+p$ has a lower interval of type $C_5$ if and only if $p=cc$.

*Proof.* (U1) holds because $t$ does not satisfy 9.51 (a).

Let $u$ be a cover of $t$. The reduced pair of $[\hat0,u]$ has rank four and L, and $t$ is unprotected in it: $c^2xe$ is not in its $M$, and by failure of 9.51 (b) the interval $[\hat0,u]$ is of one of the five exceptional classes. Both parts of the definition are needed here. The pair has a sum-free model, to which [P6], Proposition 9.60 applies.

(U2) An attachment of an entry of $W_0$ to a class of $A_t$ or $B_t$ below $y$ gives a family of rank four that represents a cover of $t$. It is also a family of the model, where there is none. If a realization contained the two groups of a representative of $t$ in different classes, one of them larger than the group, there would be such an attachment. If both were in one class, $c^2xe$ would be in $M$, against (U1).

So every realization above $t$ is $A_t\uplus R_0$ or $B_t\uplus R_0$, and $2c,3c\in y$. A singleton class of a realization of $(W_0,y_0)$ would give one of $(W,y)$, and equivalent families $z,z'$ of $(W_0,y_0)$ give equivalent families $A_t\uplus z$, $A_t\uplus z'$. So $(W_0,y_0)$ is reduced with L. The map $[z]\mapsto[A_t\uplus z]$ is the isomorphism onto $[t,\hat1]$: a chain from $t$ to $\hat1$ leaves both groups alone.

(U3) Let $p=\lbrace u,v\rbrace$ with $\sigma(p)=2c$. This is a relation between values, and it is not clear a priori that it holds in the model. Take the cover $u_p=q(A_t+p)$ of $t$ and the reduced pair of $[\hat0,u_p]$. The families $A_t+p$ and $B_t+p$ belong to it, and they are different and equivalent. The member $p$ of the first and the member $cc$ of the second have the same sum, so $c(p)-c(cc)$ is one of the generators of the space $V$ of this pair of rank four. Therefore $\sigma^*(p)=2c^*$ in its model, and (U3) for the model gives $p=cc$.

The last statement holds in the model, and it names only letters. $\square$

The table in [P6] that gives the types $C_1,\ldots,C_4$ by the value of $u+v$ is not used below.

### 5.7 Lifting one branch, and coordinates (Theorems 9.63, 9.64)

*Theorem 9.63.* [B], Section 2 is about the diagrams in rank at most four and transfers by Corollary 4.2. Sections 3–6 use formal families, Theorems 5.6, 9.51 and Lemma 5.5, the shapes (R1), (R2) of [L], and comparison of content and sums. In Section 5 two candidates for $F$ are excluded by the counting fact (F2) and by a comparison of sums. In Section 6, $\langle ppp\rangle$ is the only family with its value, by comparison of content.

*Theorem 9.64.* $E$ is well defined by comparison of content and sums. Lemma 4 of [B] uses (U1) and (U2), Lemma 5 replaces $\lbrace ddd,uv\rbrace$ by $\lbrace dd,duv\rbrace$, and Lemma 6 compares a residual pair $\lbrace u,v\rbrace$, $u\ne v$, with $2c$; this is (U3). In (E3), the statement on $C_5$ is that of Proposition 5.7, and $q'(\lbrace ppp,pp\rbrace)\ne q'(\langle p^4\rangle)$ because the numbers of members differ. The rest is additivity of formal families. $\square$

### 5.8 The last steps (9.66–9.68, 9.71, 9.76–9.83)

The proofs of 9.66, 9.67, 9.68, 9.71, 9.76–9.80 and 9.83 use packing, Proposition 5.7, Theorems 9.63 and 9.64, positivity, and comparison of content and sums. In particular they exchange groups with equal sums between the classes of a realization. This gives realizations again, and no class of a realization is a singleton by Theorem 1.1. Lemma 9.81 ([`tw.md`](tw.md)) is about formal families. Theorem 9.82 uses sum-freeness in two places.

- *$K$ has at least two entries*, where $cK$ is a class and $\sigma(K)=2c$. Indeed $2c\in y$ by Proposition 5.7, and $y$ and $W$ have no common value.
- *$J$ and $K$ contain none of $c,x,e$*, where $J$ and $cK$ are classes, $\sigma(J)=\sigma(K)=2c$ and $J,K\notin\lbrace cc,xe\rbrace$. Let $G$ be $J$ or $K$. If $c\in G$, then $G-c$ has the sum $c$. It is not the entry $c$, since $G\ne cc$. So it is a group, and $c$ would be simple, but $c$ occurs three times in $W$. If $x\in G$, then $G-x$ has the sum $e$. It is not the entry $e$, since $G\ne xe$. So it is a group, and $G\subseteq(G-x)+e$ by Corollary 1.2 (1). This gives $x=e$, a contradiction. The case $e\in G$ is the same.

In Theorem 9.83, Theorem 9.82 is applied to the lower interval $[\hat0,u]$, which is the interval of a reduced pair with L by Proposition 5.2.

*Proof of Theorem 5.1.* Let $\beta:[W,y]\to[W',y']$ be an isomorphism. If it moves the mark of $t$, then $t$ is unprotected, and by Theorem 9.83 the conditions (M) and (N) hold for $t$ and $b=\beta^{-1}(m'(\beta t))$. By Proposition 9.71 the exchange twist of $m(t)$ and $b$ is an automorphism; as in [P6], the packings are chosen as compositions. By Theorems 9.66 and 9.67, composing $\beta$ with it corrects the mark of $t$ and moves no other. After finitely many steps no mark is moved, and the isomorphism lifts by Theorem 5.6. $\square$

**What is not claimed.** Only the statements named above are extended. We make no statement for L about the other results of Section 9 of [P6], in particular Theorems 9.45–9.47, 9.52, 9.54, 9.61, Corollary 9.85 and Proposition 9.86. The enumerations of types in ranks five to seven list sum-free types only.

### 5.9 Direct tests

These are checks and not part of the proof. They use pairs with L that violate (∗), to which Corollary 2.2 does not apply. They are samples from a random search and not complete lists.

| | without an element of type $\Delta$ whose mark moves | with an element of type $\Delta$ |
|---|---|---|
| examples | 16 with different values (ranks six to eight), 445 with repeated values; repetitions possible | 46 (rank nine: 40, rank ten: 6); 8,184 to 18,436 elements |
| automorphisms | all lift | 664 tested, at most 24 for each example: 312 move no mark and lift; 352 move the mark, and after the exchange twist all lift |
| comparisons with other presentations of the interval | 698, all lift | 20, of which 12 move the mark; all lift, if necessary after the twist |

In 33 of the 46 examples some realization is beside $t$. They have 20 different triples ($|D|$, size of the interval, number of realizations). The other 13 have 11 times as many elements as the pair they were built from, as a product with $\Delta$ would have. All 46 examples have exactly one element of type $\Delta$, so the correction of several marks was not tested here.

## 6. Without property L

**Proposition 6.1 (PROVED).** For every $r\ge2$ there are reduced pairs with isomorphic intervals of rank $r$ and with non-isomorphic diagrams, such that one of the pairs is sum-free.

*Proof.* Let $r=2$ and
$$(W_1,y_1)=(\lbrace1,1,3\rbrace,\lbrace5\rbrace),\qquad (W_2,y_2)=(\lbrace1,1,1,2\rbrace,\lbrace2,3\rbrace).$$
The first pair is sum-free and has one realization, $\lbrace113\rbrace$. The second is reduced and has two realizations, $\lbrace11,12\rbrace$ and $\lbrace111\rbrace$; the second of them has the singleton class $\lbrace2\rbrace$. The intervals are
$$\lbrace1,1,3\rbrace<\lbrace2,3\rbrace,\lbrace1,4\rbrace<\lbrace5\rbrace,\qquad\lbrace1,1,1,2\rbrace<\lbrace1,2,2\rbrace,\lbrace1,1,3\rbrace<\lbrace2,3\rbrace .$$
Both are diamonds with four elements. But
$$D_1=\lbrace\varnothing,\lbrace11\rbrace,\lbrace13\rbrace,\lbrace113\rbrace\rbrace,\qquad D_2=\lbrace\varnothing,\lbrace11\rbrace,\lbrace12\rbrace,\lbrace11,12\rbrace,\lbrace111\rbrace\rbrace$$
have four and five elements. In the second pair $[\lbrace11,12\rbrace]=[\lbrace111\rbrace]=\lbrace2,3\rbrace$, with the contents $\lbrace1,1,1,2\rbrace$ and $\lbrace1,1,1\rbrace$. So L fails.

For $r=2+k$ add to both pairs $k$ pairs $\lbrace a_i,a_i\rbrace$ to $W$ and $2a_i$ to $y$, where each $a_i$ is a unit vector in a new coordinate. In every realization $\lbrace a_i,a_i\rbrace$ is a class. So the intervals and the posets $D$ are the products of the old ones with $k$ chains of two elements. The intervals stay isomorphic, and $|D|$ is $4\cdot2^k$ and $5\cdot2^k$. $\square$

**Proposition 6.2 (PROVED).** Let $(W,y)$ be any pair whose interval has at most one atom. Then $q:D\to[W,y]$ is an isomorphism of posets. So two pairs with isomorphic intervals of at most three elements have isomorphic diagrams, and the diamond in Proposition 6.1 is a smallest possible example.

*Proof* [ANS-358, Section 6]. If there is no atom, $D=\lbrace\varnothing\rbrace$. Let there be one atom.

*All pairs in $M$ are equal.* Let $A,B\in M$ be pairs. They represent the only atom, so $[\lbrace A\rbrace]=[\lbrace B\rbrace]$, that is $\lbrace\sigma(A)\rbrace\uplus B=\lbrace\sigma(B)\rbrace\uplus A$. If $\sigma(A)\ne\sigma(B)$, then $\sigma(A)$ is an entry of $A$, against positivity. So $\sigma(A)=\sigma(B)$, and cancelling gives $A=B$.

*$q$ is injective.* Let the common pair be $ab$ with $a\ne b$. A group of three or more entries would contain two different pairs or a pair of equal entries. So every family consists of copies of $ab$, and different numbers of copies give different ranks. Now let the common pair be $cc$. Then every group in $M$ consists of copies of $c$. Let $[z]=[z']$. Cancelling $W$ gives $S(z)\uplus C(z')=S(z')\uplus C(z)$. The entries of $S(z)$ and $S(z')$ are multiples $jc$ with $j\ge2$, so they are different from $c$, and $C(z)$, $C(z')$ consist of copies of $c$. Counting the entries $c$ gives $C(z)=C(z')$, hence $S(z)=S(z')$. As $jc$ determines the group $c^j$, $z=z'$.

So $q$ is bijective, and by [P6], Lemma 1.1 it is an isomorphism of posets. An interval with two or three elements is a chain and has one atom. $\square$

**The role of L.** Theorem 5.1 and Proposition 6.1 show that "the interval determines the diagram" holds between any two pairs with L, and that L cannot be dropped, not even for one of the two pairs. In this sense property L, and not sum-freeness, is the natural hypothesis. We do not claim more: L is a sufficient condition, and we have not proved that a pair with L and a pair without L never have isomorphic diagrams, or that no larger class of pairs has the property.

*Range (COMPUTER-ASSISTED observation).* There are 128,746 reduced pairs with values 1 to 8 and at most seven blocks, 80,719 of them not sum-free, in 21,566 isomorphism classes of intervals. In 94 of these classes the diagrams are not all isomorphic, and every such class contains a pair without L. In all 32 classes that contain both a pair with L and one without L, the diagrams differ. Two pairs without L can also have isomorphic intervals and different diagrams, even with equal $|D|$: for $(\lbrace1^5,2\rbrace,\lbrace2,2,3\rbrace)$ and $(\lbrace2^4,4^2\rbrace,\lbrace4,6,6\rbrace)$ both intervals have the ranks 1, 2, 2, 1, and $|D|=8$. In the classes that were compared completely, at most two pairs were taken for each value of the invariants; pairs with $|D|>300$ were compared only by invariants.

## 7. Programs

The programs are in [`v26/`](../../scripts/general-intervals/v26/README.md).

Claude (Sections 1–3, second proof in Section 4, tests in 5.9 and 6): `pairs.py`, `ivl.py`, `qiso.py`, `lift.py`, `range10.py` (Sections 1, 2, 6); `allpartner2.cpp`, `allcompat.cpp`, `chk3s.py` (Theorem 3.2); `rank4L.py`, `rank4cov.py`, `rank4ctl.py` (Section 4); `ex33.py`, `ex33m.py`, `mark353.py`, `mark353s.py`, `pair353.py`, `mark353ctl.py` (5.9); `chkprop6.py` (Section 6). Codex: `referee_core.py`, `referee_partners.cpp`, `referee_gluings.py`, `referee_equations.py`, `referee_certificate_audit.py` (Section 3), `lowrank_check.py` (Section 4), `check_appendix.py` (checks of Sections 3, 4, 5.6 and 6 for ANS-358).
