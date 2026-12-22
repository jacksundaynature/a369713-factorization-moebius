# Presentations of isomorphic intervals, and moves between them (supplement to paper 6, version 22)

This file supplements Section 9 of [paper.md](paper.md) (Definition 9.55 to Remark 9.59). Its sections are numbered 18 to 23, as in the working notes that the referee read; references such as Theorem 9.49 are to paper.md.

**Status.** Everything here was produced by AI systems. Statements, proofs and programs are by Anthropic Claude; the referee was a system of a different model family (OpenAI Codex). No human has checked any of it, and nothing in these sections is formalized in Lean. Every item carries one of these labels:

- **[refereed]**: the statement and its proof were checked by the referee and found correct, if necessary after a repair that is included here;
- **[refereed as a method]**: the referee checked what the computation decides, and some cases independently, but did not repeat the complete computation;
- **[not refereed]**: checked only by the author.

**Notation** is that of the paper: pairs $(W,y)$, groups, the set $M$, realizations, families, $D$, $\preceq$, $\approx$ (Section 1), the diagram $\mathcal Q\colon D\to[W,y]$ (Theorem 9.25), marks (after Proposition 9.43). All pairs are reduced and sum-free. Groups are written as words; a dot separates entries with several digits. An element $t$ of rank three is *of type $\Delta$* if $t=[\lbrace ccc,xe\rbrace]=[\lbrace cc,cxe\rbrace]$. The *type* of a pair consists of the multiplicities of the values, the set of realizations and the fibres of $D\to[W,y]$, up to renaming the values. The moves (i) local gluing, (ii) replacement at a separated group, (iii) splitting, (iv) exchange of a value-injective member are those of Conjecture 9.22; move (B) is that of Theorem 9.37. Conditions (C1)–(C3) are those for replacements. Statement (A) is that of Remark 9.48: if two intervals are isomorphic, some isomorphism preserves the marks.

## 18. Presentations of one interval in ranks six, seven and eight

**Method [not refereed].** Types with the same value of an isomorphism invariant of the interval were put into one set, and all pairs of types in a set were compared, for the sets whose interval has an element of type $\Delta$. A pair is counted in the first column that applies: *gluing* (a local gluing, decided by the criterion of Theorem 9.46 with complete search); *replacement* (joined by local gluings and replacements in both directions); *exchange* (in addition, a value-injective factor of a splitting is exchanged); *none*.

| rank | types compared | sets | types in them | gluing | replacement | exchange | none |
|---|---|---|---|---|---|---|---|
| 6 | complete list | 4,390 | 18,004 | 111,691 | 913 | 9,050 | 0 |
| 7 | 313,028 types | 12,186 | 81,983 | 2,219,044 | 56,331 | 472,220 | 8 |
| 8 | 280,613 types | 3,910 | 23,462 | 164,216 | 44,867 | 33,120 | 0 |

The row for rank six uses the complete list of types of Theorem 9.54 (computer-assisted). The lists for ranks seven and eight are not complete: in rank seven they are all types with values at most 7 and some families built around an element of type $\Delta$, in rank eight all types with values at most 6. Nothing is claimed outside these ranges. In rank seven the replacements led to 154 types outside the list, which were followed as well.

**Example 18.1 (rank seven, 266 elements) [refereed].** The 8 pairs in the last column come from one set. A representative is

- $A$: $W=\lbrace1,2^2,3,5^4,6^2,8,9^2\rbrace$, $y=\lbrace4,7,10,12,15,18\rbrace$, with the realizations $R_1=\lbrace22,69,16,39,55,558\rbrace$, $R_2=\lbrace66,99,13,25,55,258\rbrace$, $R_3=\lbrace66,99,13,25,28,555\rbrace$;
- $B$: $W=\lbrace1,3,8^4,9^2,12,13^2,15\rbrace$, $y=\lbrace16,19,21,24,27\rbrace$, with the realizations $R_1=\lbrace1{\cdot}13{\cdot}13,\ 9{\cdot}12,\ 9{\cdot}15,\ 88,\ 388\rbrace$, $R_2=\lbrace199,\ 12{\cdot}15,\ 8{\cdot}13,\ 88,\ 3{\cdot}8{\cdot}13\rbrace$, $R_3=\lbrace199,\ 12{\cdot}15,\ 8{\cdot}13,\ 3{\cdot}13,\ 888\rbrace$.

Both intervals have $1,11,39,72,78,49,15,1$ elements in the ranks and one element of type $\Delta$, with $c=5$ and mark $\langle28\rangle$ in $A$, $c=8$ and mark $\langle3{\cdot}13\rangle$ in $B$. There are exactly 144 isomorphisms, and all of them preserve the mark. Two different pairs are exchanged for one triple $aab$, at two places at once: $\lbrace22,69\rbrace\leftrightarrow1{\cdot}13{\cdot}13$ in $R_1$, and $\lbrace66,99\rbrace\leftrightarrow199$ in $R_2$ and $R_3$.

**Proposition 18.2 [refereed].** Start with the list that consists of the single pair $A$. No sequence of the moves (i)–(iv) and (B) leads to $B$.

*Proof.* Throughout the local-gluing class of $A$ there are three realizations and no class common to all of them. So no replacement applies in either direction, by (C1) and (C3). A nontrivial splitting would factor the number 3 of realizations; one factor would have a unique realization, whose classes would occur in every realization of the pair, a contradiction. The pair is not value-injective, since it has more than one realization. Move (B) does not apply, because two of the realizations have groups in common. An inverse splitting cannot occur in a list with one member. So every presentation that is reached lies in the local-gluing class of $A$. A local gluing is a bijection between the sets of groups, but $|M(A)|=14$ and $|M(B)|=16$. $\square$

This does not say what happens when further factors are added to the list.

**Marks [not refereed].** The moves (i)–(iv) preserve the isomorphism class of the diagram (Theorem 9.25), so two presentations joined by them have an isomorphism that preserves the marks (Theorem 9.49). Hence in the ranges of the table every pair of presentations has such an isomorphism; for the 8 pairs in the last column see Example 18.1 and Theorem 19.3.

## 19. The exchange move (B′)

Two groups *overlap* if they have a common subgroup (with at least two elements).

**Definition 19.1 [refereed].** A *unit* of $(W,y)$ is a nonempty submultiset $U$ of the classes of some realization such that

- (U1) for every realization $R$, either $U\subseteq R$ and no class of $R-U$ overlaps a class of $U$, or no class of $R$ overlaps a class of $U$;
- (U2) for $f\in D$ let $f|_U$ be the family of the members of $f$ that are contained in a class of $U$. If $f\approx g$ and $f,g$ are not realizations, then $f|_U=g|_U$, or both $f|_U$ and $g|_U$ are in $\lbrace\varnothing,U\rbrace$.

A *system of units* is a list $U_1,\ldots,U_s$ of units such that classes of different units do not overlap. $M^K$ is the set of the groups in $M$ that are contained in no class of a unit, and $f^K$ is the family of the members of $f$ in $M^K$. So $f=f^K+\sum_jf|_{U_j}$.

**Definition 19.2 (move (B′)) [refereed].** Let $U_1,\ldots,U_s$ and $U'_1,\ldots,U'_s$ be systems of units of $(W,y)$ and $(W',y')$. The pairs are related by (B′) if there are order isomorphisms $a_j\colon\lbrace f\preceq U_j\rbrace\to\lbrace f\preceq U'_j\rbrace$ and a bijection $\psi\colon M^K\to M'^K$ with

- (a) for $T,D_1,\ldots,D_r\in M^K$: $\sum D_i\subseteq T$ if and only if $\sum\psi(D_i)\subseteq\psi(T)$;
- (b) $R\mapsto\psi(R^K)+\sum_{U_j\subseteq R}U'_j$ is a bijection between the sets of realizations;
- (c) for $f,g\in D$ that are not realizations and have all $f|_{U_j},g|_{U_j}$ in $\lbrace\varnothing,U_j\rbrace$: $f\approx g$ if and only if $\alpha(f)\approx\alpha(g)$, where $\alpha(f)=\psi(f^K)+\sum_ja_j(f|_{U_j})$.

All conditions are finite: $D$ is finite, and in (a) only families with at most $\max(|T|,|\psi(T)|)/2$ members can satisfy either containment.

**Theorem 19.3 [refereed].** Under (B′), $\alpha\colon D\to D'$ is an order isomorphism, and $f\approx g$ if and only if $\alpha(f)\approx\alpha(g)$. So the diagrams are isomorphic, and the intervals are isomorphic by an isomorphism that preserves all marks.

*Proof.* 1. Let $f\in D$, $f\preceq R$. If a member $h$ of $f$ is contained in a class of $U_j$, the class of $R$ into which $h$ is packed overlaps $U_j$; so by (U1) $U_j\subseteq R$, and this class belongs to $U_j$. If $h\in M^K$, it is packed into a class of $R^K=R-\sum_{U_j\subseteq R}U_j$. Hence $f\mapsto(f^K,(f|_{U_j})_j)$ identifies $\lbrace f\preceq R\rbrace$ with the product of $\lbrace f\preceq R^K\rbrace$ and the $\lbrace f\preceq U_j\rbrace$ with $U_j\subseteq R$, and the components do not depend on $R$.

2. The order of $D$ is componentwise. Let $f\preceq g\preceq R$, and let $h\in f$ be packed into $h'\in g$, and $h'$ into the class $E$ of $R$. If $h$ is contained in a class of $U_j$, then $E$ overlaps $U_j$, so $E\in U_j$ and $h'$ belongs to $g|_{U_j}$. If $h\in M^K$, then $h'\in M^K$. The converse is clear.

3. By (a), $\psi$ is an order isomorphism from $\lbrace f\preceq R^K\rbrace$ to $\lbrace f\preceq\psi(R^K)\rbrace$. With (b) and step 1 for both pairs, $\alpha$ maps $\lbrace f\preceq R\rbrace$ isomorphically onto $\lbrace f\preceq R'\rbrace$, where $R'$ is the image of $R$. The components do not depend on $R$, so $\alpha$ is a bijection $D\to D'$, and by step 2 an order isomorphism.

4. A family $f\in D$ with $[f]=y$ is a realization. So if one of two equivalent families is a realization, both are, and realizations correspond to realizations by step 3. Let $f\approx g$ not be realizations. By (U2), for each $j$ either $f|_{U_j}=g|_{U_j}$ or both are in $\lbrace\varnothing,U_j\rbrace$. Let $h$ be the sum of the $f|_{U_j}$ over the $j$ with $f|_{U_j}=g|_{U_j}$, and $f'=f-h$, $g'=g-h$. Removing or adding a common subfamily preserves equivalence, so $f'\approx g'$. All unit components of $f',g'$ are in $\lbrace\varnothing,U_j\rbrace$, and $\alpha(f)=\alpha(f')+\alpha(h)$, $\alpha(g)=\alpha(g')+\alpha(h)$, since $h$ uses other units. Neither $f'$ nor $g'$ is a realization: if $f'$ were one, its maximality and $f'\preceq f$ would force $f'=f$, contradicting the assumption that $f$ is not a realization; the same holds for $g'$. So $\alpha(f')\approx\alpha(g')$ by (c), and adding $\alpha(h)$ gives $\alpha(f)\approx\alpha(g)$. Conversely, if $\alpha(f)\approx\alpha(g)$ and these are not realizations, apply (U2) to the units $U'_j$, remove the equal components, and use $a_j^{-1}(\varnothing)=\varnothing$ and $a_j^{-1}(U'_j)=U_j$. The preimages satisfy the hypotheses of (c), which is then read backwards.

5. So $\alpha$ induces an isomorphism of the intervals that lifts to the diagrams, and such an isomorphism preserves the marks (Theorem 9.49). $\square$

**The exchanges [not refereed].** For two different pairs $p,q$ the posets $\lbrace f\preceq\lbrace p,q\rbrace\rbrace$ and $\lbrace f\preceq\lbrace aab\rbrace\rbrace$ are both Boolean of rank two; $\lbrace f\preceq\lbrace p,p\rbrace\rbrace$ and $\lbrace f\preceq\lbrace aaa\rbrace\rbrace$ are both chains with three elements. So these may be exchanged when they are units and (a)–(c) hold.

**Remark 19.4 (what the move contains) [refereed].** Without units, (B′) is a local gluing. If whole realizations are units, it contains Proposition 9.36 and move (B). A value-injective factor of a splitting is a unit, so (B′) contains its exchange. We do not claim that (U1) and (U2) are necessary for an exchange.

**Proposition 19.5 (elements of type $\Delta$ are not touched) [refereed].** Let $t=[\lbrace ccc,xe\rbrace]=[\lbrace cc,cxe\rbrace]$ be of type $\Delta$ and $U$ a unit. None of the groups $cc,cx,ce,xe,ccc,cxe$ is contained in a class of $U$.

*Proof.* Put $f=\lbrace ccc,xe\rbrace$ and $g=\lbrace cc,cxe\rbrace$; they have no common member. Let $f\preceq R$, $g\preceq S$.

*Rank at least four.* Then $f,g$ are not realizations, so by (U2) $f|_U=g|_U=\varnothing$ or both are in $\lbrace\varnothing,U\rbrace$. Suppose $f|_U=U$. If $ccc\in U$, then $cc$ is contained in a class of $U$, so $g|_U=U$, but $ccc$ is not a member of $g$. Otherwise $U=\lbrace xe\rbrace$; the class of $S$ that contains $cxe$ overlaps $xe$, so by (U1) it is in $U$ and equals $xe$, which is impossible. Suppose $g|_U=U$. If $cc\in U$, the class of $R$ that contains $ccc$ overlaps $cc$, so it is in $U$, but no member of $g$ contains $ccc$. Otherwise $U=\lbrace cxe\rbrace$; then $xe$ is a member of $f|_U$, so $f|_U=U$, but $cxe$ is not a member of $f$. So both are $\varnothing$, that is, $ccc,xe,cc,cxe$ are contained in no class of $U$. If $cx$ or $ce$ were contained in a class of $U$, the class of $S$ that contains $cxe$ would overlap $U$, hence be in $U$, and $cxe$ would be contained in a class of $U$.

*Rank three.* Then $f$ and $g$ are realizations with no common class. If any of the six groups is contained in a class of $U$, (U1) forces one of $ccc,xe,cc,cxe$ to belong to $U$. Each of these overlaps a class of the other realization. Applying (U1) again forces the nonempty unit to be contained in both $f$ and $g$, a contradiction. $\square$

So under (B′) the elements of type $\Delta$ and their marks lie in the part $M^K$, on which $\alpha$ is given by $\psi$.

**Certificate for Example 18.1 [refereed].** The units are $\lbrace22,69\rbrace\leftrightarrow\lbrace1{\cdot}13{\cdot}13\rbrace$ with $22\mapsto13{\cdot}13$, $69\mapsto1{\cdot}13$, and $\lbrace66,99\rbrace\leftrightarrow\lbrace199\rbrace$ with $66\mapsto99$, $99\mapsto19$; and $\psi$ is

| group of $A$ | $13$ | $16$ | $25$ | $28$ | $39$ | $55$ | $58$ | $258$ | $555$ | $558$ |
|---|---|---|---|---|---|---|---|---|---|---|
| group of $B$ | $12{\cdot}15$ | $9{\cdot}12$ | $8{\cdot}13$ | $3{\cdot}13$ | $9{\cdot}15$ | $88$ | $38$ | $3{\cdot}8{\cdot}13$ | $888$ | $388$ |

Here $|D|=|D'|=284$. The referee checked all conditions with an independent program, and the preservation of $\preceq$ and $\approx$ for all 80,656 ordered pairs of families.

**A larger search in rank seven [not refereed].** Random types with an element of type $\Delta$ and no class common to all realizations were added to the list of Section 18, which gave 367,021 types. Among the 15,717 sets with an element of type $\Delta$ and at least two types (92,759 types), 329 pairs of types in 18 sets are not joined by (i)–(iv). They come from 20 pairs of local-gluing classes. All 20 are joined by (B′), each with two exchanges; the map $\alpha$ was checked on all families, covers and fibres. The same search in rank eight (321,195 types, 4,461 sets) gave no pair that (i)–(iv) do not join; the random types rarely share an interval, so this says little. No counterexample to statement (A) was found in these ranges.

## 20. Connectivity in ranks five and six

**Question.** Are two pairs with isomorphic intervals always connected by the moves (i)–(iv) and (B′)? Move (B) is a special case of (B′). If the lists of types used below are complete, the answer is yes in rank five; in rank six it is no, by the following example, which does not depend on the lists.

**Example 20.3 (rank six, 117 elements) [refereed].**

- $A_1$: $W=\lbrace1,2^2,3^3,7,9,10^2,11\rbrace$, $y=\lbrace4,8,13,16,20\rbrace$, with the two realizations $\lbrace13,\ 233,\ 2{\cdot}11,\ 79,\ 10{\cdot}10\rbrace$ and $\lbrace17,\ 22,\ 3{\cdot}3{\cdot}10,\ 3{\cdot}10,\ 9{\cdot}11\rbrace$; $|M|=12$.
- $B_1$: $W=\lbrace1^3,4,6,7^2,11^2,17\rbrace$, $y=\lbrace10,15,18,23\rbrace$, with the two realizations $\lbrace1117,\ 4{\cdot}11,\ 6{\cdot}17,\ 7{\cdot}11\rbrace$ and $\lbrace177,\ 1{\cdot}11{\cdot}11,\ 1{\cdot}17,\ 46\rbrace$; $|M|=15$.

The intervals are isomorphic, with $1,10,27,37,29,12,1$ elements in the ranks, and $|D|=118$ for both. This was computed by two programs written independently from the definitions, one by the author and one by the referee. There is no element of type $\Delta$, since $M(A_1)$ contains no group $aaa$; so by Corollary 9.50(b) the diagrams are isomorphic, and the example does not contradict Conjecture 9.39.

**Proposition 20.4 [refereed].** Start with the list that consists of the single pair $B_1$. No sequence of the moves (i)–(iv) and (B′) leads to $A_1$.

*Proof.* Consider the following property of a pair: (P) no class lies in all realizations, there are exactly two realizations $R,S$, and there are classes $C\in R$ and $E\in S$ that overlap, with $|C|=4$. The pair $B_1$ has it: $C=1117$ and $E=177$ overlap in $17$, and the two realizations have no common class. We show that a pair with (P) is only led to pairs with (P).

A replacement in either direction needs a class that lies in every realization. A splitting would give a factor with exactly one realization, since 2 is prime, and its classes would lie in every realization. A pair with two realizations is not value-injective. An inverse splitting needs a list with at least two members (Section 23, (1)). So only (i) and (B′) apply, and (i) is the case of (B′) without units. Let (B′) be given by units $U_j$ and $\psi$.

The groups $C$ and $E$ lie in $M^K$. Indeed, suppose that $C$ is contained in a class of a unit $U$. Then $C$ overlaps that class, so $U\subseteq R$ and $C\in U$ by (U1); then $E$ overlaps $C\in U$, so $U\subseteq S$ and $C\in S$. This contradicts that $R$ and $S$ have no common class. The argument for $E$ is the same.

So $\psi(C)$ and $\psi(E)$ are classes of the images $R'$ and $S'$ of $R$ and $S$. They overlap, because $\psi$ preserves containment of groups (a common subgroup of $C$ and $E$ is in $M^K$, since otherwise (U1) would put $C$ into a unit). A chain of maximal length from the empty family to $\lbrace T\rbrace$ has length $|T|-1$, and $\alpha$ is an order isomorphism, so $|\psi(C)|=4$. A class common to $R'$ and $S'$ would be the image of a class common to $R$ and $S$, or would belong to a unit $U'_j$ contained in both; then $U_j$ would be contained in $R$ and $S$. Both are impossible. So the new pair has (P).

Every group in $M(A_1)$ has at most three elements, so $A_1$ does not have (P). $\square$

### 20.5 Exhaustive computations [refereed as a method]

**Input.** The complete lists of types were used: 15,926 types in rank five (Theorem 9.45) and 14,892,232 types in rank six, with no bound on the values. They are the results of the computer-assisted Theorems 9.45 and 9.54 of paper.md, and everything below depends on them. The referee of this section did not check them; the list in rank six was refereed separately (Theorem 9.54).

**Method.** All types with the same value of an isomorphism invariant of the interval were compared; isomorphisms of intervals were decided by complete search. Local gluings were decided by the criterion of Theorem 9.46. Replacements were applied in both directions, with (C1)–(C3) tested, and never led to a type outside the lists. For splittings it is enough to exchange value-injective factors (Section 23, (2)). For the sets that were still not connected, the exchanges $\lbrace p,q\rbrace\leftrightarrow aab$ and $\lbrace p,p\rbrace\leftrightarrow aaa$ with at most three units were tried first, and then all units and all systems of units. Whenever a local gluing or a (B′) was found, $\alpha$ was constructed on all families and checked to be a bijection $D\to D'$ that preserves all covers and all fibres.

| | rank five | rank six |
|---|---|---|
| types | 15,926 | 14,892,232 |
| isomorphism classes of intervals | 8,231 | 13,602,917 |
| sets of at least two types with equal invariant | 1,488 | 322,303 |
| types in them | 9,185 | 1,611,920 |
| of these sets, with non-isomorphic intervals | 2 | 295 |
| sets with isomorphic pairs not connected by (i)–(iv) | 3 | 195 |
| connected after adding (B′) | 3 | 177 |
| still not connected | 0 | **18** |
| applications of (B′) checked on all families | 4 | 196 |
| local gluings checked on all families | 6,668 | 1,282,864 |
| failures of these checks | 0 | 0 |

- In rank five all presentations of an interval are connected by (i)–(iv) and (B′). In rank six this fails for exactly 18 isomorphism classes of intervals, each of which has two classes of presentations.
- In the 18 cases the number of realizations is 2 (once, Example 20.3) or 3 (17 times), and no class lies in all realizations. The referee recomputed three of the 17 cases independently: the intervals and the diagrams are isomorphic, and there is no element of type $\Delta$.
- Intervals with an element of type $\Delta$: there are 53 sets in rank five and 4,390 in rank six (18,004 types). In all of them the presentations are already connected by (i)–(iv). In rank seven this is false (Example 18.1). None of the 18 exceptions has an element of type $\Delta$. These are facts about the computed ranks; we do not state a conjecture.

**Positive controls [not refereed].** The seven pairs of Theorem 9.33 lie in exactly the three sets in rank five that (i)–(iv) do not connect, and (B′) connects them, as move (B) must. The two sets with non-isomorphic intervals account for the difference between the 8,229 values of the invariant and the 8,231 classes of Theorem 9.45. Example 6.1 is found as a replacement that is not a local gluing.

**Limits.** The program that constructs the intervals is derived from the one used for the enumeration in rank six, so the two are not independent. Programs written independently from the definitions exist only for Examples 18.1 and 20.3 and for the three cases recomputed by the referee.

## 21. The 18 intervals that are not connected

**Table [not refereed].** One column for each interval; every one has two classes of presentations up to local gluing.

| elements | 117 | 213 | 214 | 214 | 219 | 219 | 219 | 227 | 229 | 230 | 230 | 232 | 236 | 239 | 250 | 252 | 255 | 272 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| realizations | 2 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 |
| types | 28 | 4 | 2 | 5 | 4 | 6 | 10 | 9 | 4 | 6 | 14 | 3 | 5 | 4 | 5 | 6 | 2 | 3 |
| pairs of types in different classes | 171 | 3 | 1 | 6 | 4 | 8 | 24 | 14 | 4 | 5 | 45 | 2 | 6 | 4 | 4 | 9 | 1 | 2 |

In total there are 313 pairs of types in different classes.

**The isomorphisms of the diagrams [not refereed].** All isomorphisms between the diagrams of one representative of each class were enumerated, by a program written from the definitions.

- None of them maps every group (as a family with one member) to a group. In the 17 cases with three realizations the least number of groups, on both sides together, that are not mapped to groups is 4: two groups of the form $aab$ on each side, each mapped to a family of two pairs. In Example 20.3 it is 3, all on the side of $B_1$.
- None of them is additive, in either direction ($\alpha(f)$ is not always the sum of the images of the members of $f$).

**Isomorphisms of branches [refereed].** An isomorphism of the diagrams is the same as a bijection of the realizations with isomorphisms of the corresponding branches that are compatible with all intersections and with $\approx$; the precise meaning is given in Section 23, (3). So a move defined in this way is sound, but the question whether it connects all presentations is Conjecture 9.39 again. The same holds for a bijection of the pairs (the atoms of $D$) that maps the atom sets of $D$ onto those of $D'$ and preserves $\approx$, when $D$ is atomistic, that is, every element is determined by the atoms below it and the order is inclusion. By computation [not refereed] this is so on both sides in 11 of the 18 cases, and not in the other 7, among them Example 20.3.

## 22. An observation: isomorphisms of diagrams described by expansion of groups

**Status [not refereed].** This section classifies some isomorphisms of diagrams by their form. It does not give a local move: conditions (O) and (R) below refer to all of $D$, and no local criterion for them was found.

**Definition 22.1.** Let $a,b$ be different values. A group of the form $aab$, $aaa$ or $aaab$ is *expandable*, with the *expansion* $\varepsilon(aab)=\lbrace aa,ab\rbrace$, $\varepsilon(aaa)=\lbrace aa,aa\rbrace$, $\varepsilon(aaab)=\lbrace aa,aab\rbrace$. For a set $X\subseteq M$ of expandable groups and a family $f$, the family $e_X(f)$ is obtained by replacing members in $X$ by their expansions as long as there are such members. The members of $e_X(f)$ are in $M-X$.

**Definition 22.2.** An isomorphism of the diagrams of $(W,y)$ and $(W',y')$, with the map $\alpha\colon D\to D'$, *has the form (B″)* if there are sets $X\subseteq M$ and $X'\subseteq M'$ of expandable groups and a bijection $\psi\colon M-X\to M'-X'$ such that

- (E) $e_X$ is injective on $D$, and $e_{X'}$ is injective on $D'$;
- (F) $e_{X'}(\alpha(f))=\psi(e_X(f))$ for all $f\in D$.

By (E) and (F), $\alpha$ is determined by $(X,X',\psi)$. Conversely, data $(X,X',\psi)$ with (E) define an isomorphism of the diagrams exactly if (F) defines a bijection $\alpha\colon D\to D'$ with

- (O) $f\preceq g$ if and only if $\alpha(f)\preceq\alpha(g)$, and
- (R) $f\approx g$ if and only if $\alpha(f)\approx\alpha(g)$.

So two pairs related in this way have isomorphic intervals, by an isomorphism that preserves the marks (Theorem 9.49); this is immediate from the definition. With $X=X'=\varnothing$ the form (B″) is that of a local gluing.

**The possible sets $X$.** Let $\alpha$ have the form (B″). If $g\in M-X$, then $e_{X'}(\alpha(\lbrace g\rbrace))=\lbrace\psi(g)\rbrace$, so $\alpha(\lbrace g\rbrace)=\lbrace\psi(g)\rbrace$, because every expansion has two members. So $X$ contains the set $X_0$ of all groups that $\alpha$ does not map to groups, and $X'$ contains the corresponding set for $\alpha^{-1}$. Any further member of $X$ is an expandable group that $\alpha$ maps to an expandable group, and this image is in $X'$. So for a given $\alpha$ there are finitely many cases, and $X$ determines $X'$ and $\psi$.

**Computations** (complete enumeration of the isomorphisms of the diagrams between one representative of each class, by a program written from the definitions).

- For each of the 18 intervals of Section 21 there is an isomorphism of the diagrams of the form (B″). In the 17 cases with three realizations every isomorphism has this form, with $X=X_0$. In Example 20.3 there are 1,440 isomorphisms $D(A_1)\to D(B_1)$. Of these, 720 have the form: 576 with $X_0=\lbrace233\rbrace$, $X'_0=\lbrace111,\,177,\,1{\cdot}11{\cdot}11,\,1117\rbrace$ and 144 with $X_0=\varnothing$, $X'_0=\lbrace111,\,1{\cdot}11{\cdot}11,\,1117\rbrace$. For the other 720, condition (E) fails for every $X$.
- The four applications of (B′) in rank five (Section 20) also give pairs with an isomorphism of the form (B″).
- *Control: the form is a restriction.* If $\varepsilon(aaab)$ is replaced by $\lbrace aab,ab\rbrace$, none of the 1,440 isomorphisms in Example 20.3 has the resulting form, for any choice of $X$.
- *Control for the enumeration.* For each of the 297 sets in ranks five and six that contain non-isomorphic intervals, two such representatives were tested; they have no isomorphism of diagrams, as it must be.

So, if the lists of types are complete, any two presentations of an interval of rank at most six are connected by the moves (i)–(iv), (B′) and isomorphisms of the form (B″). Since (B″) is a condition on isomorphisms of the whole diagram, this is a description of the 18 exceptions and not a proof that local moves suffice. Rank seven and higher were not tested.

## 23. Supplements to Sections 20 and 21

**Status.** The referee found the statements of Sections 20 and 21 correct and asked for the following three clarifications. The arguments in (1) and (3), the encoding in (2) and the reduction to one pair of representatives in (2) follow the report of the referee; the text as it stands here is **[not refereed]**. No statement of Sections 20 and 21 changes.

**(1) Proposition 20.4: the reached list is always a single pair.** The moves act on lists of pairs. An inverse splitting needs a list with at least two members, so, starting from the single pair $B_1$, it cannot occur before a splitting has occurred. By the proof of Proposition 20.4, a splitting is impossible for a pair with (P). The same holds for (iv) and its inverse, which need a value-injective member of the list. By induction on the number of moves, every list that is reached from $B_1$ consists of a single pair, and this pair has (P).

**(2) Section 20.5: splittings, and the limit in the search.**

*Splittings.* Let $(W,y)$ split into $(W_1,y_1)$ and $(W_2,y_2)$. Put the values of the two factors into disjoint sets of coordinates: replace every entry $a$ of $W_1$ and $y_1$ by the vector $(a,0)$, and every entry $b$ of $W_2$ and $y_2$ by $(0,b)$. The union of the two pairs encodes both factors: a sum $(a,b)$ determines $a$ and $b$. So its groups are those of the two factors, its realizations are the unions of a realization of each factor, its families are the pairs $(f_1,f_2)$, and $(f_1,f_2)\approx(g_1,g_2)$ if and only if $f_1\approx g_1$ and $f_2\approx g_2$. By Proposition 9.32 the pair $(W,y)$ is a local gluing of this encoded pair. A local gluing, a replacement or a (B′) that acts on one factor extends to the encoded pair by the identity on the groups of the other factor; the map of families is $\alpha\times\mathrm{id}$. Hence splittings give no connections beyond those of (i), (ii) and (B′), except that value-injective factors can be exchanged by (iv). These exchanges must be included separately, and they were.

*The limit.* For given systems of units on the two sides, the program lists the isomorphisms of the intervals that respect the units, and it checks the map $\alpha$ for at most 5,000 of them. So in general a negative answer of this step is not the result of a complete search. The table is not affected. A positive answer is a map $\alpha$ that was checked on all families, covers and fibres. The only negative answers that are used are those for the 18 remaining sets. There all units and all systems of units were listed, and no pair of systems had an isomorphism of the intervals respecting the units; so there were 0 candidates, and the limit was never reached.

*Why one pair of representatives is enough in the 18 cases.* The number of realizations is 2 or 3, hence prime, and no class lies in all realizations. Both properties are preserved by (i) and (B′): $\alpha$ maps the realizations bijectively, and a class common to all realizations of the new pair would come from such a class of the old pair or from a unit contained in all realizations. As in the proof of Proposition 20.4, replacements, splittings and (iv) are therefore excluded for every pair that is reached. Each of the 18 sets consists of two classes up to local gluing, and a (B′) composed with local gluings on both sides is again a (B′). So, if the list of types is complete, it is enough to exclude a (B′) between one representative of each class.

**(3) Section 21: "compatible with all intersections".** For a realization $R$ let $D_{\preceq R}$ be the set of families $f\preceq R$ (the branch of $R$). Let $R\mapsto R'$ be a bijection of the realizations, and let $\beta_R:D_{\preceq R}\to D'_{\preceq R'}$ be order isomorphisms. They are *compatible with all intersections* if for all $R,S$

- $\beta_R=\beta_S$ on $D_{\preceq R}\cap D_{\preceq S}$, and
- $\beta_R(D_{\preceq R}\cap D_{\preceq S})=D'_{\preceq R'}\cap D'_{\preceq S'}$.

The second condition is needed: the first one alone does not make the glued map injective. Together they say that the maps $\beta_R$ and also the inverse maps $\beta_R^{-1}$ agree on overlaps. So both glue, and they give mutually inverse order-preserving maps between $D$ and $D'$, since every family lies in a branch and a branch contains every family below any of its members. If in addition $f\approx g$ if and only if $\alpha(f)\approx\alpha(g)$ for all families, including families from different branches, then the glued map $\alpha$ is an isomorphism of the diagrams. Conversely, every isomorphism of the diagrams restricts to such maps $\beta_R$. This is the precise form of the equivalence stated in Section 21.
