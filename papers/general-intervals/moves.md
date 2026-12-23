# Presentations of isomorphic intervals, and moves between them (supplement to paper 6, version 22)

This file supplements Section 9 of [paper.md](paper.md) (Definition 9.55 to Remark 9.59). Its sections are numbered 18 to 23, as in the working notes that the referee read; references such as Theorem 9.49 are to paper.md. Sections 24 to 31 (version 26: the moves (N\*) and (R), and what is open on Question 9.35) were added at the end; they have their own introduction and status. Section 32 (version 27: the move (R+)) was added after them, also with its own status, and so was Section 33 (version 28: moves (R) that expand on one side), Section 34 (version 29: expansions on both sides, and flips), Section 35 (version 30: criteria for single moves (B′) and (R)), Section 36 (version 31: one-sided moves with shapes T4a and T3b), Section 37 (version 31: a pair that needs a move (R)) and Section 38 (version 32: the moves (R) and (R+) do not suffice, and a further move (L)).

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

## Expansion moves between presentations (supplement to paper 6, version 26; Question 9.35)

This file continues [moves.md](moves.md); its sections are numbered 24 to 31. References such as Theorem 9.84 are to [paper.md](paper.md), and references such as Definition 19.1 are to moves.md. [P5] is the companion paper on lower and upper intervals, `papers/intervals/paper.md`.

**Status.** Everything here was produced by AI systems. Statements, proofs and programs are by Anthropic Claude, except Lemma 26.4, the invariant in Remark 26.7, and the corrected condition, the proof of Theorem 29.3 and the counterexample in Section 29, which are due to the referee. The referee was a system of a different model family (OpenAI Codex), in three reports: [`ANS-352`](../../reviews/ANS-352-codex-moves25.md), [`ANS-354`](../../reviews/ANS-354-codex-moves25b.md) and, for Section 29, [`ANS-356`](../../reviews/ANS-356-codex-moveG.md). No human has checked any of it, and nothing in this file is formalized in Lean. The labels are those of moves.md:

- **[refereed]**: statement and proof, or the computation, were checked by the referee and found correct. Computations with this label were repeated by the referee with independent programs.
- **[not refereed]**: checked only by the author.

The referee read a version that proved the results first for the move (N) and then extended them to (N\*). Here they are proved once, for (N\*). The arguments are the same; Section 31 gives the correspondence.

**Notation** is that of the paper: pairs $(W,y)$, always reduced and sum-free, groups (with at least two elements), the set $M$ of groups, realizations, families, $D$, $\preceq$, $\approx$. For a family $f$, ${\downarrow}f$ is the set of the families that pack into $f$. For a realization $R$ this is the *branch* of $R$. If the distinct values of $W$ are regarded as colours, a group is a monomial, and ${\downarrow}f$ is a lower interval of the poset $\mathcal U$ of [P5]. The families with one member are the *simple* elements $\langle g\rangle$. $\mu(u)$ is the multiplicity of $u$ in $W$. Two groups *overlap* if they have at least two elements in common. An *isomorphism of diagrams* is an order isomorphism $\alpha\colon D\to D'$ with $f\approx g\iff\alpha(f)\approx\alpha(g)$. "Local gluing" is move (i), Definition 1.2.

## 24. Results

By Theorem 9.84, two presentations of one interval have isomorphic diagrams. Question 9.35 asks for local moves that connect them. The moves (i)–(iv) and (B′) are not sufficient in rank six: 18 intervals remain (Section 21). This file adds one move.

- **The move (N\*)** (Definition 25.3) rewrites certain groups $uuv$, $uuu$, $uuuv$ as the families $\lbrace uu,uv\rbrace$, $\lbrace uu,uu\rbrace$, $\lbrace uu,uuv\rbrace$, in all branches at the same time, and is a bijection of all other groups. (N) is the special case with a simple condition on multiplicities.
- **It preserves the diagram** (Theorem 25.7), in every rank.
- **Converse** (Theorem 26.2, Corollary 26.5). Whether an isomorphism of diagrams is a move (N\*) is decided by the groups that it does not map to groups. An isomorphism that maps groups to groups in both directions is a local gluing.
- **Rank six** (Section 27, computer-assisted). A single move (N) joins the two classes of presentations of each of the 18 intervals. So, if the list of types in rank six is complete (Theorem 9.54) and the computations of Section 20.5 are correct, the moves (i)–(iv), (B′) and (N) connect all presentations of every interval of rank at most six.
- **Rank seven** (Section 28, computer-assisted). A single move (N\*) joins each of the 20 pairs found in Section 19 and each of 13 further pairs from a sample. One of the 13 is joined by (N) but by no single move (B′).
- **A common form of (N\*) and (B′)** (Section 29): the move (R). The first version of its main theorem was wrong; the referee found the error and corrected it.
- **Open** (Section 30): whether these moves are sufficient in every rank.

## 25. The move (N\*)

**Definition 25.1 (expandable groups).** A group $g$ is *expandable* if it has one of the following shapes. The element $u$ is its *apex*, and $\varepsilon(g)$ is its *expansion*.

| shape | $g$ | $\varepsilon(g)$ | rewriting in [P5, Definition 1.0′] |
|---|---|---|---|
| T2 | $uuv$, $v\ne u$ | $\lbrace uu,uv\rbrace$ | step (2) |
| T3a | $uuu$ | $\lbrace uu,uu\rbrace$ | step (1), $k=3$, $\varepsilon=0$ |
| T3b | $uuuv$, $v\ne u$ | $\lbrace uu,uuv\rbrace$ | step (1), $k=3$, $\varepsilon=1$ |

For a set $X$ of expandable groups and a family $f$, the family $e_X(f)$ is obtained from $f$ by replacing every member $g\in X$ by the two members of $\varepsilon(g)$. The replacement is not repeated.

**Definition 25.2 (admissible sets).** A set $X\subseteq M$ of expandable groups is *admissible\** if every $g\in X$, with apex $u$, satisfies:

- (A) if $g$ is a class of a realization $R$, then every other member of the multiset $R$ contains $u$ at most once and, if $g$ has shape T2, does not overlap $g$;
- (B) $\varepsilon(g)\notin D$;
- (N2) if $g$ is contained in a class $C$ of a realization, then $C\in X$, and either $C=g$, or $g=uuu$ and $C=uuuv$ for some $v$;
- (N3) if $g=uuuv$, then $uuu\in X$.

It is *admissible* if it satisfies (N2), (N3) and

- (N1) $\mu(u)=2$ for $g$ of shape T2, and $\mu(u)=3$ for $g$ of shape T3a or T3b.

(N1) implies (A) and (B), so admissible sets are admissible\*. Indeed, under (N1) all copies of $u$ lie in $g$. So another class of $R$ does not contain $u$, and it has at most the element $v$ in common with $g=uuv$. The two members of $\varepsilon(g)$ together contain $\mu(u)+1$ copies of $u$, so they are not disjoint parts of $W$.

**Definition 25.3 (moves (N\*) and (N)).** Let $X\subseteq M$ and $X'\subseteq M'$ be admissible\* for $(W,y)$ and $(W',y')$. The pairs are *related by (N\*)* if there is a bijection $\psi\colon M\setminus X\to M'\setminus X'$ such that

- (a) for $T,D_1,\dots,D_r\in M\setminus X$: $\sum D_i\subseteq T$ if and only if $\sum\psi(D_i)\subseteq\psi(T)$;
- (b) there is a bijection $R\mapsto R'$ between the sets of realizations with $\psi(e_X(R))=e_{X'}(R')$, where $\psi$ is applied to every member;
- (c) for $f,g\in D$ that are not realizations: $f\approx g$ if and only if $\alpha(f)\approx\alpha(g)$, where $\alpha=c_{X'}\circ\psi\circ e_X$ and $c_{X'}$ is the decoding of Lemma 25.4. (By Proposition 25.6, $\alpha$ is defined on $D$.)

If $X$ and $X'$ are admissible, this is a *move (N)*. For $X=X'=\varnothing$ it is a local gluing. The definition is symmetric, with $\psi^{-1}$ in the other direction.

**Lemma 25.4 (decoding) [refereed].** Let $X$ satisfy (B) and let $f\in D$. If $g\in X$ and $\varepsilon(g)$ is a sub-multiset of $e_X(f)$, then its two members come from one member of $f$, and this member is $g$. Hence the map $c_X$ that replaces every sub-multiset $\varepsilon(g)$, $g\in X$, by $g$ is well defined on $e_X(D)$, and $c_X(e_X(f))=f$. In particular $e_X$ is injective on $D$.

*Proof.* Every member of $e_X(f)$ comes from a member of $f$, its *source*, and is a subgroup of it. Let $\varepsilon(g)=\lbrace p,q\rbrace$ be a sub-multiset of $e_X(f)$. If $p$ and $q$ had different sources $s_1,s_2$ (different members of the multiset $f$), then $\lbrace p,q\rbrace\preceq\lbrace s_1,s_2\rbrace\preceq f$, so $\varepsilon(g)\in D$, against (B). So they have one source $s$. A member outside $X$ contributes only itself, so $s\in X$ and $\varepsilon(s)=\varepsilon(g)$. An expandable group is determined by its expansion, so $s=g$. Therefore the sub-multisets of the form $\varepsilon(g)$, $g\in X$, are exactly the expansions of the members of $f\cap X$. They are disjoint, since otherwise some $\varepsilon(g)$ would have members with different sources. Replacing them gives $f$. $\square$

**Lemma 25.5 (one branch) [refereed].** Let $X$ be admissible\* and $R$ a realization.

1. If $f\preceq R$ and $h\in f\cap X$, then $h$ is a class of $R$, or $h=uuu$ and the class of $R$ that contains it is some $uuuv\in X$. No member of $X$ is contained in a class of $R$ outside $X$.
2. Every subgroup $h$ of a member of $e_X(R)$ lies in $M\setminus X$, and $\langle h\rangle\preceq R$.
3. $e_X$ is an order isomorphism from ${\downarrow}R$ onto ${\downarrow}e_X(R)$.

*Proof.* *Part 1* is (N2).

*Part 2.* The members of $e_X(R)$ are subgroups of classes of $R$, so $\langle h\rangle\preceq R$. A subgroup of a class outside $X$ is not in $X$, by part 1. The subgroups of members of $\varepsilon(g)$, $g\in R\cap X$, are pairs, which are not expandable, and for $g=uuuv$ also $uuv$. If $uuv$ were in $X$, then $\varepsilon(uuv)=\lbrace uu,uv\rbrace$, which packs into $uuuv$, would be in $D$, against (B).

*Part 3.* Let $g_1,\dots,g_s$ be the members of $R$ in $X$, with apexes $u_1,\dots,u_s$. By (A), $g_i$ contains $u_j$ at most once for $i\ne j$. Let $R_0=R$, and let $R_j$ be $R_{j-1}$ with $g_j$ replaced by the members of $\varepsilon(g_j)$. So $R_s=e_X(R)$. Every member of $R_{j-1}$ other than $g_j$ is a subgroup of a class of $R$ other than $g_j$, so (A) holds for $g_j$ in $R_{j-1}$ too. Let $E_j$ be the map that replaces, in a family, every member $g_j$ by $\varepsilon(g_j)$ and, if $g_j=u_j^3v_j$, also every member $u_j^3$ by $\lbrace u_ju_j,u_ju_j\rbrace$. We show that $E_j$ is an order isomorphism ${\downarrow}R_{j-1}\to{\downarrow}R_j$.

- *Shape T2.* No other member of $R_{j-1}$ overlaps $g_j$, and the same holds for the two members of $\varepsilon(g_j)$ in $R_j$. By [P5, Theorem 2.2] both branches are products over components, with the same factors apart from that of $g_j$. On this factor the map is ${\downarrow}\langle uuv\rangle\to{\downarrow}\langle uu,uv\rangle$, an isomorphism of Boolean lattices with four elements [P5, Lemma 5.3].
- *Shapes T3a and T3b.* The other members contain $u_j$ at most once. This is the hypothesis of rule R2 [P5, Theorem 5.2] with $k=3$. The isomorphism constructed there acts as follows. On the members that divide $g_j$ and no other member it is an isomorphism $\Phi_0\colon{\downarrow}\langle g_j\rangle\to{\downarrow}\varepsilon(g_j)$. It fixes all other members, and for T3b also the copies of $u_jv_j$, the only group that can be contained both in $g_j$ and in another member. Here $\Phi_0$ is given by replacing members:
  - for $uuu$, the chain $\varnothing<\langle uu\rangle<\langle uuu\rangle$ goes to $\varnothing<\langle uu\rangle<\langle uu,uu\rangle$;
  - for $uuuv$, ${\downarrow}\langle uuuv\rangle$ has the elements $\varnothing$; $\langle uu\rangle,\langle uv\rangle$; $\langle uuu\rangle,\langle uuv\rangle,\langle uu,uv\rangle$; $\langle uuuv\rangle$. The top covers the three elements of rank two, $\langle uuu\rangle$ covers only $\langle uu\rangle$, and the other two cover both atoms. The replacements $\langle uuu\rangle\mapsto\langle uu,uu\rangle$, $\langle uuuv\rangle\mapsto\langle uu,uuv\rangle$ give ${\downarrow}\langle uu,uuv\rangle$ with the same covers.

  The map $\Phi_0$ commutes with adding $\langle uv\rangle$, which concerns only $\varnothing\mapsto\langle uv\rangle$ and $\langle uu\rangle\mapsto\langle uu,uv\rangle$. A member $u_j^3$ or $u_j^3v_j$ is contained in no member of $R_{j-1}$ other than $g_j$. So the isomorphism is $E_j$.

It remains to show $E_s\circ\dots\circ E_1=e_X$ on ${\downarrow}R$. Let $f\preceq R$. By part 1, a member of $f$ in $X$ is some $g_i$, or $u_i^3$ with $g_i=u_i^3v_i$. It is expanded by $E_i$. For $j\ne i$, $E_j$ changes only members that contain $u_j$ at least twice, and all subgroups of $g_i$ contain $u_j$ at most once. So $E_j$ changes neither this member nor its expansion. The members of $f$ outside $X$ are not changed by any $E_j$, because $g_j\in X$ and, by (N3), $u_j^3\in X$ if $g_j=u_j^3v_j$. $\square$

**Proposition 25.6 [refereed].** Let $X,X'$ be admissible\*, and let $\psi$ satisfy (a) and (b). Then $\alpha=c_{X'}\circ\psi\circ e_X$ is defined on $D$, it is an order isomorphism $D\to D'$, and $\alpha(R)=R'$ for every realization $R$.

*Proof.* Let $k,l$ be families with members in $M\setminus X$. By (a), applied to every member of $l$, $k\preceq l$ if and only if $\psi(k)\preceq\psi(l)$. Fix $R$. By Lemma 25.5 (2) on both sides, the elements of ${\downarrow}e_X(R)$ and ${\downarrow}e_{X'}(R')$ have their members in $M\setminus X$ and $M'\setminus X'$. So, by (b), $\psi$ is an order isomorphism ${\downarrow}e_X(R)\to{\downarrow}e_{X'}(R')$. With Lemma 25.5 (3) on both sides, $\alpha_R:=(e_{X'}|_{{\downarrow}R'})^{-1}\circ\psi\circ e_X|_{{\downarrow}R}$ is an order isomorphism ${\downarrow}R\to{\downarrow}R'$ with $\alpha_R(R)=R'$. By Lemma 25.4 the inverse of $e_{X'}$ is $c_{X'}$, for every branch. So $\alpha_R=\alpha$ on ${\downarrow}R$, and these maps agree on intersections of branches.

Every family lies in a branch, so $\alpha$ is defined on $D$, and it is onto $D'$ because every realization of $(W',y')$ is some $R'$. It is injective, because $e_X$, $\psi$ and $c_{X'}$ on $e_{X'}(D')$ are. If $f\preceq g$, choose $R$ with $g\preceq R$; then $\alpha(f)=\alpha_R(f)\preceq\alpha_R(g)=\alpha(g)$. The same argument for the inverse $c_X\circ\psi^{-1}\circ e_{X'}$ shows that $\alpha^{-1}$ preserves the order. $\square$

**Theorem 25.7 (the move preserves the diagram) [refereed].** If $(W,y)$ and $(W',y')$ are related by (N\*), then $\alpha$ is an isomorphism of diagrams. So the intervals are isomorphic, by an isomorphism that preserves all marks.

*Proof.* By Proposition 25.6 it remains to consider $\approx$. A family $f\in D$ with $[f]=y$ is a realization. So if one of two equivalent families is a realization, both are, and $\alpha$ maps realizations to realizations in both directions. For other families use (c). The induced isomorphism of intervals lifts to the diagrams, so it preserves the marks (Theorem 9.49). $\square$

**Remark 25.8 (comparison with (B′) and with Section 22) [not refereed].** On a branch, the move rewrites the classes in $X$ by steps of the normal form of [P5], applies a gluing, and rewrites back. In (B′) no class outside a unit may overlap a class of the unit, unless the whole unit is present (condition (U1)). In (N\*) the pairs $uu$, $uv$ of an expanded class may occur in other branches as subgroups of other classes, because $\psi$ is defined on them everywhere. On the other hand, (B′) allows arbitrary isomorphisms on its units, and (N\*) only expansions. Neither move contains the other. The 18 intervals of Section 27 are joined by (N) and not by (B′). An isomorphism with $\langle u^4\rangle\mapsto\langle u^2,u^3\rangle$ can be a move (B′), but not (N\*), since $u^4$ is not expandable. The expansions are those of the observation in Section 22. There the condition was one on the whole diagram; here it is replaced by conditions on groups and realizations, except for (c).

## 26. The converse, and how to decide the move

**Lemma 26.1 [refereed].** Let $x,y\in\mathcal U$, let $\Theta\colon{\downarrow}x\to{\downarrow}y$ be an isomorphism, and let $\psi$ be a bijection from the groups contained in members of $x$ to those contained in members of $y$, with $\Theta\langle h\rangle=\langle\psi(h)\rangle$ for all $h$. Then $\Theta(z)=\psi(z)$, member by member, for all $z$.

*Proof.* Induction on the rank of $z$; rank zero and simple elements are clear. $\Theta$ and $\Theta^{-1}$ map simple elements to simple elements, so $\Theta$ maps non-simple elements to non-simple ones. By [P5, Lemma 3.1] the lower covers of $w$ are the families $w-E+s$, where $E$ is a member of $w$ and $s$ runs through a set $\mathrm{Spl}(E)$ of families, and $\mathrm{Spl}(E)$ is the set of the lower covers of $\langle E\rangle$. Let $z$ be non-simple. For a member $E$ of $z$, the lower covers of $\langle E\rangle$ have smaller rank than $z$. By induction $\psi$ maps them onto the lower covers of $\langle\psi(E)\rangle$, so $\psi(\mathrm{Spl}(E))=\mathrm{Spl}(\psi(E))$. Hence, by induction, the lower covers of $\Theta(z)$ are the families $\psi(z)-\psi(E)+\psi(s)$, which are the lower covers of $\psi(z)$. Both $\Theta(z)$ and $\psi(z)$ are non-simple, and different non-simple elements have different sets of lower covers [P5, Lemma 3.2]. So they are equal. $\square$

**Theorem 26.2 (characterization) [refereed].** Let $\alpha\colon D\to D'$ be an isomorphism of diagrams. Let $X_0$ be the set of the groups $g\in M$ for which $\alpha\langle g\rangle$ is not simple, and $X_0'$ the same set for $\alpha^{-1}$. If $X_0$ and $X_0'$ are admissible\*, then $\alpha$ is the map of the move (N\*) given by $X_0$, $X_0'$ and $\psi(g)=h$ for $\alpha\langle g\rangle=\langle h\rangle$.

*Proof.* Write $X,X'$ for $X_0,X_0'$. If $\alpha\langle g\rangle=\langle h\rangle$, then $\alpha^{-1}\langle h\rangle$ is simple. So $\psi\colon M\setminus X\to M'\setminus X'$ is a bijection. The realizations are the maximal elements of $D$, so $R':=\alpha(R)$ is a realization. By Lemma 25.5 (3) on both sides, $\Theta:=e_{X'}\circ\alpha\circ(e_X|_{{\downarrow}R})^{-1}$ is an isomorphism ${\downarrow}e_X(R)\to{\downarrow}e_{X'}(R')$. For a simple element $\langle h\rangle$ of ${\downarrow}e_X(R)$, Lemma 25.5 (2) gives $h\in M\setminus X$ and $\langle h\rangle\preceq R$, so $\Theta\langle h\rangle=\langle\psi(h)\rangle$. The same holds for $\Theta^{-1}$. By Lemma 26.1, $\Theta=\psi$ member by member, so $\alpha=c_{X'}\circ\psi\circ e_X$ on ${\downarrow}R$, for every $R$.

(b) follows from $\psi(e_X(R))=\Theta(e_X(R))=e_{X'}(R')$.

(a): Let $T\in M\setminus X$ be contained in the class $C$ of $R$. If $C\notin X$, then $C$ is a member of $e_X(R)$. If $C\in X$, then $T$ is one of $uu,uv$ (for $C=uuv$), $uu$ (for $uuu$), or $uu,uv,uuv$ (for $uuuv$, since $uuu\in X$ by (N3)). Each of these is contained in a member of $\varepsilon(C)$. In both cases $\langle T\rangle\in{\downarrow}e_X(R)$. A family $k$ of groups in $M\setminus X$ satisfies $\sum k\subseteq T$ if and only if $k\preceq\langle T\rangle$. Since $\Theta=\psi$ is an order isomorphism, this implies $\psi(k)\preceq\langle\psi(T)\rangle$. The converse follows from $\Theta^{-1}=\psi^{-1}$.

(c) holds because $\alpha$ preserves $\approx$. $\square$

**Corollary 26.3 [refereed].** An isomorphism of diagrams that maps every group to a group, and whose inverse does the same, is induced by a local gluing.

**Lemma 26.4 (canonical sets) [refereed; due to ANS-352 for (N)].** Let a move (N\*) be given by $(Y,Y',\varphi)$, with map $\alpha$, and let $X_0,X_0'$ be as in Theorem 26.2. Then $X_0\subseteq Y$ and $X_0'\subseteq Y'$, and $X_0,X_0'$ are admissible\*. If $Y,Y'$ are admissible, so are $X_0,X_0'$.

*Proof.* By symmetry we treat $X_0$. If $g\notin Y$, then $\varphi(e_Y\langle g\rangle)=\langle\varphi(g)\rangle$ is simple, and decoding does not increase the number of members, so $\alpha\langle g\rangle$ is simple. Hence $X_0\subseteq Y$. Conditions (A), (B), (N1) concern single groups and do not mention the rest of the set, so $X_0$ inherits them.

*(N2).* Let $g\in X_0$ be contained in a class $C$ of a realization. By (N2) for $Y$, $C\in Y$, and $C=g$, or $g=uuu$ and $C=uuuv$. In the second case we have to show $C\in X_0$. Suppose $\alpha\langle C\rangle=\langle H\rangle$. Then $e_{Y'}\langle H\rangle=\varphi(e_Y\langle C\rangle)$ has two members, so $H\in Y'$. Since $\langle H\rangle$ has rank three, $H=tttw$ has shape T3b. In ${\downarrow}\langle uuuv\rangle$ the element $\langle uuu\rangle$ is the only one of rank two with only one atom below it, and similarly for $\langle ttt\rangle$. So $\alpha\langle uuu\rangle=\langle ttt\rangle$ is simple, against $g\in X_0$.

*(N3)* holds for the set $X_0$ of every isomorphism of diagrams. Let $uuuv\in X_0$ and suppose $\alpha\langle uuu\rangle=\langle H\rangle$. The lower interval of $\langle H\rangle$ is a chain with three elements, so $H=ttt$. The image of $\langle uuuv\rangle$ is not simple and covers $\langle ttt\rangle$, so it is $\langle ttt,p\rangle$ with a pair $p$. Its lower interval has 5 elements if $p=tt$, and 6 otherwise. But the lower interval of $\langle uuuv\rangle$ has 7. $\square$

**Corollary 26.5 (decision) [refereed].** An isomorphism $\alpha$ of diagrams is the map of a move (N\*) if and only if $X_0$ and $X_0'$ are admissible\*, and the map of a move (N) if and only if they are admissible.

So, for two given presentations, a finite computation decides whether a single move joins them: list the isomorphisms of the diagrams, and test $X_0,X_0'$ for each. The data $(X_0,X_0',\psi)$ are determined by $\alpha$, but other data may give the same map. For $W=\lbrace1,1,10\rbrace$, $y=\lbrace12\rbrace$, the identity is given by $X=X'=\varnothing$ and by $X=X'=\lbrace1{\cdot}1{\cdot}10\rbrace$.

**Remark 26.6 (the role of (N2)).** A group that is rewritten in one branch may be a proper subgroup of a class in another branch. Then (N2) fails, and the lemmas above do not apply.

**Remark 26.7 (an invariant) [refereed].** Consider the following property of a list of presentations: some presentation in it has realizations $R,S$ and classes $C\in R$, $E\in S$ with $\lvert C\rvert,\lvert E\rvert\ge5$, $C\notin S$, $E\notin R$ and $\lvert C\cap E\rvert\ge2$. It is invariant under (i)–(iv), (B′) and (N) (ANS-352, Section 5.2), and also under (N\*). For (N\*): groups with at least 5 elements are not in $X$, and $\psi$ maps them to groups of the same size, since ranks are preserved. The maps $e_X$ and $c_{X'}$ neither create nor remove such groups, so by (b) corresponding realizations contain corresponding ones. A pair contained in $C$ and in $E$ is not expandable, and by (a) its image is contained in $\psi(C)$ and in $\psi(E)$. So two presentations with isomorphic diagrams, exactly one of which has the property, would show that these moves are not sufficient. No such example is known.

## 27. Rank six

**Method.** For each of the 18 intervals of Section 21, the classes of presentations up to local gluing were found again from the complete list of types (Theorem 9.54), by a program written from the definitions. It examined the types with the numbers of elements and realizations that occur in the table of Section 21. Exactly 18 intervals had more than one class, each had two, and the class sizes agreed with the table. For one representative of each class, all isomorphisms of the diagrams were listed, and Corollary 26.5 was applied. For every isomorphism that satisfies the condition, (a), (b), (c) and $\alpha=c_{X'}\psi e_X$ were also checked directly on all of $D$.

**Result 27.1 (computer-assisted) [refereed].** For each of the 18 intervals a single move (N) joins the two representatives. In the 17 intervals with three realizations, every isomorphism of the diagrams is a move (N); there are 3,532 of them. In the interval with 117 elements (Proposition 9.58), 144 of the 1,440 isomorphisms are moves (N) and 720 are moves (N\*). The other 720 violate (N2).

The intervals are listed by their numbers of elements.

| elements | isomorphisms | moves (N) | $(\lvert X_0\rvert,\lvert X_0'\rvert)$ |
|---|---|---|---|
| 117 | 1,440 | 144 | (0,3) |
| 213, 214, 230, 230 | 16, 96, 192, 192 | all | (2,2), (3,3) |
| 214, 219, 219 | 96, 1,152, 1,152 | all | (2,2), (3,3), (4,4) |
| 219, 227, 229, 232, 236, 239, 250, 252, 255, 272 | 4, 4, 12, 96, 16, 24, 192, 96, 96, 96 | all | (2,2) |

No single move (B′) joins the representatives (Section 21). So (N) is not contained in (B′).

**Consequence 27.2 (computer-assisted, conditional).** If the list of types in rank six is complete (Theorem 9.54) and the computations of Section 20.5 are correct, then the moves (i)–(iv), (B′) and (N) connect any two presentations of an interval of rank at most six.

**The interval with 117 elements.** Representatives are $W=\lbrace2,5^2,8^3,11,14^2,17,19\rbrace$, $y=\lbrace10,21,22,28,30\rbrace$ and $W'=\lbrace16^3,33^2,36,37^2,45,54\rbrace$, $y'=\lbrace70,81,82,90\rbrace$. One move (N) has $X=\varnothing$ and $X'=\lbrace16{\cdot}16{\cdot}16,\ 16{\cdot}16{\cdot}16{\cdot}33,\ 16{\cdot}37{\cdot}37\rbrace$. It rewrites the class $16{\cdot}16{\cdot}16{\cdot}33$ of one realization and the class $16{\cdot}37{\cdot}37$ of the other.

**The other 17 intervals.** For an isomorphism with the smallest $\lvert X_0\rvert+\lvert X_0'\rvert$, both groups of $X_0$ are classes $uuv$ of one realization $R$, and both groups of $X_0'$ are classes of $R'$. The other two classes of $R$ and of $R'$ are pairs. After the expansion, $R$ and $R'$ consist of six different pairs each, and $\psi$ matches them. So the change takes place in one branch, which is a Boolean lattice with $2^6$ elements. In the other two branches no class is expanded.

**Table 27.3 [refereed].** One isomorphism for each of the 17 intervals. The expanded classes are listed first.

| elements | $R$ | $R'$ | $\psi$ on the pairs of the expanded classes of $R$ |
| --- | --- | --- | --- |
| 213 | 17·17·53, 18·18·32, 13·54, 15·51 | 17·63·63, 65·68·68, 60·90, 75·78 | 17·17→68·68, 17·53→75·78, 18·18→63·63, 18·32→65·68 |
| 214 | 5·5·170, 24·71·71, 38·156, 123·123 | 1857·1857·12898, 2313·2313·9217, 945·11986, 8761·15667 | 5·5→1857·1857, 5·170→2313·9217, 71·71→2313·2313, 24·71→945·11986 |
| 214 | 27·27·29, 35·40·40, 32·35, 48·51 | 7·7·34, 10·25·25, 10·22, 16·38 | 27·27→7·34, 27·29→10·22, 40·40→7·7, 35·40→10·25 |
| 219 | 20·47·47, 25·25·32, 35·35, 38·54 | 2·99·99, 26·74·74, 51·51, 75·75 | 47·47→99·99, 20·47→26·74, 25·25→74·74, 25·32→2·99 |
| 219 | 11·11·53, 12·25·25, 9·51, 10·24 | 8·8·22, 13·13·19, 18·23, 19·25 | 11·11→8·8, 11·53→13·19, 25·25→13·13, 12·25→19·25 |
| 219 | 2·22·22, 10·10·30, 6·21, 7·25 | 19·19·31, 21·21·35, 27·45, 32·34 | 22·22→19·19, 2·22→21·35, 10·10→21·21, 10·30→19·31 |
| 227 | 46·46·110, 66·104·104, 98·98, 130·130 | 75·75·91, 84·127·127, 114·120, 143·143 | 46·46→75·75, 46·110→84·127, 104·104→114·120, 66·104→127·127 |
| 229 | 57·66·66, 81·81·96, 84·120, 108·108 | 4·4·48, 6·14·14, 12·46, 30·30 | 66·66→14·14, 57·66→4·48, 81·81→4·4, 81·96→6·14 |
| 230 | 4·27·27, 37·44·44, 14·78, 21·84 | 1207·1207·1916, 2646·2646·5777, 1684·4338, 3376·4815 | 27·27→3376·4815, 4·27→1207·1916, 44·44→1207·1207, 37·44→2646·5777 |
| 230 | 6·23·23, 16·16·17, 11·20, 15·25 | 29·29·36, 37·37·41, 33·57, 53·53 | 23·23→53·53, 6·23→29·36, 16·16→29·29, 16·17→37·41 |
| 232 | 1·22·22, 8·8·11, 6·24, 15·21 | 3350·3791·3791, 4201·4201·8410, 2112·5880, 5052·8820 | 22·22→4201·4201, 1·22→2112·5880, 8·8→3791·3791, 8·11→4201·8410 |
| 236 | 32·32·200, 108·108·110, 154·156, 170·170 | 43·43·135, 54·54·78, 70·143, 116·116 | 32·32→54·54, 32·200→43·135, 108·108→43·43, 108·110→54·78 |
| 239 | 3·64·64, 74·74·84, 30·111, 57·57 | 846·846·2399, 1831·1831·3945, 2260·4223, 2538·4084 | 64·64→846·846, 3·64→1831·3945, 74·74→1831·1831, 74·84→2538·4084 |
| 250 | 5·35·35, 18·24·24, 15·44, 22·46 | 8·47·47, 19·19·22, 12·54, 33·48 | 35·35→47·47, 5·35→19·19, 24·24→33·48, 18·24→12·54 |
| 252 | 26·55·55, 33·47·47, 42·60, 72·76 | 8089·8089·47004, 11324·11324·24264, 17794·51858, 38823·45388 | 55·55→17794·51858, 26·55→8089·8089, 47·47→11324·11324, 33·47→8089·47004 |
| 255 | 2010·2010·12812, 5997·5997·11244, 1601·6406, 10426·15231 | 3613·3613·11208, 5201·5201·10426, 3210·5604, 9620·15224 | 2010·2010→3613·11208, 2010·12812→5201·5201, 5997·5997→3613·3613, 5997·11244→5201·10426 |
| 272 | 2·20·20, 8·8·36, 9·19, 32·33 | 26·26·61, 42·62·62, 34·54, 45·51 | 20·20→45·51, 2·20→26·26, 8·8→34·54, 8·36→26·61 |

## 28. Rank seven

**28.1 The 20 pairs of Section 19.** These are the 20 pairs of classes up to local gluing in rank seven that the moves (i)–(iv) did not join in the search of Section 19. Pair 16 is Example 18.1. The pairs 18–20 come from three classes of presentations of one interval.

**Result 28.1 (computer-assisted) [refereed].** None of the 20 pairs is joined by a local gluing. A single move (N) joins 17 of them, all except 3, 12 and 13. A single move (N\*) joins all 20, and every one of the 22,008 isomorphisms of the diagrams is a move (N\*). In the pairs 3, 12, 13 some expanded group $uuv$ has $\mu(u)=3$, so (N1) fails.

The last column gives $X_0$ ; $X_0'$ for one isomorphism. The two presentations of each pair are in the data file of the programs.

| pair | elements | $\lvert D\rvert$ | realizations | isomorphisms | moves (N) | $X_0$ ; $X_0'$ |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 213 | 233 | 3 | 12 | all | – ; 7·10·10, 9·9·9 |
| 2 | 330 | 348 | 3 | 1,152 | all | – ; 4·20·20, 11·11·20 |
| 3 | 309 | 331 | 3 | 1,152 | 0 | – ; 11·11·16, 11·12·12 |
| 4 | 301 | 333 | 4 | 192 | all | – ; 8·8·11, 11·11·11 |
| 5 | 332 | 350 | 3 | 6,912 | all | – ; 8·18·18, 12·12·18 |
| 6 | 244 | 262 | 3 | 1,440 | all | – ; 3·3·22, 12·22·22 |
| 7 | 254 | 268 | 3 | 240 | all | – ; 8·8·11, 11·11·11 |
| 8 | 345 | 381 | 4 | 4,608 | all | – ; 2·22·22, 13·13·20 |
| 9 | 298 | 318 | 3 | 2,880 | all | – ; 13·22·22, 15·21·21 |
| 10 | 288 | 302 | 3 | 576 | all | – ; 4·16·16, 12·12·12 |
| 11 | 284 | 302 | 3 | 1,152 | all | 15·15·18, 15·21·21 ; – |
| 12 | 300 | 333 | 4 | 12 | 0 | – ; 8·19·19, 13·13·20 |
| 13 | 356 | 395 | 4 | 12 | 0 | – ; 5·5·6, 6·6·9 |
| 14 | 233 | 253 | 3 | 144 | all | – ; 8·8·9, 9·9·11 |
| 15 | 254 | 274 | 3 | 12 | all | – ; 6·6·9, 6·11·11 |
| 16 (Example 18.1) | 266 | 284 | 3 | 144 | all | – ; 1·9·9, 1·13·13 |
| 17 | 249 | 269 | 3 | 1,152 | all | – ; 3·3·11, 9·11·11 |
| 18 | 220 | 238 | 3 | 72 | all | – ; 8·11·11, 10·10·10 |
| 19 | 220 | 238 | 3 | 72 | all | 1·1·14 ; 3·3·3 |
| 20 | 220 | 238 | 3 | 72 | all | 6·6·11, 8·11·11 ; – |

A single move (B′) also joins each of these 20 pairs, as stated in Section 19. We confirmed this with a new program **[not refereed]**.

**28.2 A sample.** The list of types of rank seven with an unprotected element of type $\Delta$ (Theorem 9.61) contains 821,612 sets of types with the same value of an invariant of the interval. About 2.9% of the sets, chosen at random, were split into classes up to local gluing. The number is approximate, because one of three runs was stopped by a time limit. In 13 of these sets there were two classes, and in the others one.

**Result 28.2 (computer-assisted) [not refereed, except the set 1].** In each of the 13 sets a single move (N\*) joins the two classes, and every isomorphism of the diagrams between the representatives is a move (N\*). A single move (N) joins 7 of them, and a single move (B′) joins 12.

"Common classes" is the number of classes that lie in all realizations, for the two sides.

| set | $\lvert D\rvert$ | realizations | common classes | isomorphisms | moves (N) | single (B′) |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 558 | 4 | 0, 0 | 48 | all | no |
| 2 | 414 | 4 | 0, 0 | 1,440 | all | yes |
| 3 | 273 | 4 | 1, 1 | 1 | all | yes |
| 4 | 384 | 4 | 2, 1 | 4 | all | yes |
| 5 | 240 | 3 | 1, 2 | 2 | all | yes |
| 6 | 264 | 4 | 1, 1 | 2 | all | yes |
| 7 | 416 | 4 | 2, 1 | 48 | 16 | yes |
| 8 | 460 | 5 | 2, 1 | 2 | 0 | yes |
| 9 | 240 | 3 | 3, 2 | 4 | 0 | yes |
| 10 | 412 | 5 | 2, 1 | 4 | 0 | yes |
| 11 | 432 | 4 | 2, 1 | 8 | 0 | yes |
| 12 | 240 | 4 | 1, 1 | 1 | 0 | yes |
| 13 | 174 | 2 | 2, 2 | 2 | 0 | yes |

**The set 1 (528 elements) [refereed].** Representatives are $W=\lbrace32,35^2,73^2,76,152^3,190,266,272\rbrace$, $y=\lbrace108,298,304,342,456\rbrace$ and $W'=\lbrace20,26^2,35^2,40,41^3,42,51,72\rbrace$, $y'=\lbrace61,82,92,112,123\rbrace$. All 48 isomorphisms are moves (N), for example with $X=\lbrace35{\cdot}35{\cdot}272,\ 73{\cdot}73{\cdot}152\rbrace$ and $X'=\lbrace26{\cdot}26{\cdot}40,\ 35{\cdot}35{\cdot}42\rbrace$. No single move (B′) joins the representatives. The following argument is from ANS-354. The group $g=35{\cdot}35{\cdot}272$ is a class of one realization. Another realization contains $35{\cdot}73{\cdot}76{\cdot}272$, which overlaps $g$, but does not contain $g$. If $g$ were contained in a class of a unit $U$, then (U1) for the first realization would give $g\in U$, and (U1) for the second would give $g$ as a class of the second. So $g$ lies in no class of a unit, and a move (B′) would map $\langle g\rangle$ to a simple element. None of the 48 isomorphisms does this. This excludes a single move. Chains of the moves (i)–(iv) and (B′) were not examined.

In all pairs of this section, (N) and (B′) together are sufficient: no pair needs (N\*). Nothing is claimed about the rest of the list, or about types of rank seven outside it.

**28.3 Random tests [not refereed].** Lemmas 25.4 and 25.5 were tested on 3,693 admissible\* sets of random pairs, 1,138 of them not admissible, without a failure. When (A) or (B) was dropped (2,683 sets), and when (N2) was dropped (996 sets), the conclusion failed in every case. Among isomorphisms of random diagrams, 100,051 had admissible\* sets $X_0,X_0'$, not both empty, and all of them were expansions as in Definition 25.3. Of 12,689 isomorphisms with expandable groups for which (A), (B) or (N2) fails, none had the form $c_{X'}\psi e_X$. This suggests that the conditions are also necessary for this form; we have not proved it.

In 130 random pairs of presentations (at most 10 elements in $W$, at least two realizations) with isomorphic diagrams and not joined by a local gluing, 124 are joined by a single move (N\*). In the other 6 a group $uuuu$ is exchanged for two groups, and a single move (B′) joins them.

## 29. A common form of (N\*) and (B′)

The referee read a working note on this section (`moveG.md`, ANS-356). The theorem on the combined move was **wrong in the first version**. The definition below contains the referee's correction; see Remark 29.4.

**A further shape.** Rule R2 of [P5] with $k=4$ rewrites $u^4$ as $\lbrace u^2,u^3\rbrace$. One can add to Definition 25.1

| shape | $g$ | $\varepsilon(g)$ | rewriting in [P5, Definition 1.0′] |
|---|---|---|---|
| T4a | $uuuu$ | $\lbrace uu,uuu\rbrace$ | step (1), $k=4$, $\varepsilon=0$ |

with conditions (A), (B), (N2) as in Definition 25.2; for T4a, (A) says that every other member of $R$ contains $u$ at most once.

**Proposition 29.1 [refereed].** The results of Sections 25 and 26 on (N\*) remain true if groups of shape T4a are allowed.

*What changes in the proofs.* The elements below $\langle u^4\rangle$ are $\varnothing,\langle u^2\rangle,\langle u^3\rangle,\langle u^2,u^2\rangle,\langle u^4\rangle$, and those below $\langle u^2,u^3\rangle$ are the same with $\langle u^2,u^3\rangle$ in place of $\langle u^4\rangle$. So replacing the member $u^4$ is an order isomorphism that fixes all other elements. By (A), no other member of $R$ contains $u^2$, so it extends by the identity to ${\downarrow}R$. The family $\lbrace u^2,u^3\rbrace$ determines $u^4$ and is not the expansion of a group of another shape. The groups $u^2$ and $u^3$ are not in $X$: $u^2$ is not expandable, and $u^3\in X$ below the class $u^4$ would contradict (N2). In the converse (Corollary 26.5), the simple image of a class $u^3v$ could now have shape T4a. This is impossible, because there are 7 elements below $\langle u^3v\rangle$ and 5 below $\langle t^4\rangle$. The referee found that this last case was missing and supplied the argument. $\square$

The group $u^4v$ cannot be added in this way **[refereed]**: the only isomorphism ${\downarrow}\langle u^4v\rangle\to{\downarrow}\langle u^2,u^3v\rangle$ maps $\langle u^2,u^2v\rangle$ to $\langle u^3v\rangle$, so it does not only replace the top member [P5, Theorem 5.2].

**Definition 29.2 (move (R)).** Let $X,X'$ be admissible\*, with T4a allowed. The families $e_X(R)$, with the families $e_X(D)$ below them and the equivalence carried over from $D$ (that is, $e_X(f)\approx e_X(g)$ if and only if $f\approx g$), form the *rewritten system* of $X$. Systems of units, core groups and $k^K$ are defined for it as in Definition 19.1, with the members of $e_X(R)$ in place of the classes of $R$. A move (R) consists of $X$, $X'$, systems of units $U_j$, $U'_j$ of the two rewritten systems, order isomorphisms $a_j\colon{\downarrow}U_j\to{\downarrow}U'_j$ and a bijection $\psi$ of the core groups, such that (a) and (b) of Definition 19.2 hold for the rewritten systems and, with $\Phi(k)=\psi(k^K)+\sum_ja_j(k|_{U_j})$,

- ($\mathrm c_{\mathrm{full}}$) $k\approx l\iff\Phi(k)\approx'\Phi(l)$ for **all** $k,l\in e_X(D)$ that are not rewritten realizations.

Its map is $\alpha=c_{X'}\circ\Phi\circ e_X$. Without units it is a move (N\*). With $X=X'=\varnothing$ it is a move (B′): there, (c) of Definition 19.2 implies ($\mathrm c_{\mathrm{full}}$) by the proof of Theorem 19.3.

**Theorem 29.3 (corrected by the referee, ANS-356).** The map of a move (R) is an isomorphism of diagrams. So it induces an isomorphism of the intervals that preserves all marks.

*Proof.* Steps 1–3 of the proof of Theorem 19.3 use only packing, overlap, (U1), (a) and (b). So they hold for the rewritten systems: $\Phi$ is an order isomorphism $e_X(D)\to e_{X'}(D')$ that maps rewritten realizations to rewritten realizations. The realizations form one equivalence class, and no other family is equivalent to a realization; this carries over to the rewritten systems. For all other pairs of families, ($\mathrm c_{\mathrm{full}}$) says that $\Phi$ preserves and reflects the equivalence. The maps $e_X$ and $e_{X'}$ are order isomorphisms by Lemmas 25.4, 25.5 and Proposition 29.1, and they respect the equivalences by definition. The marks are preserved by Theorem 9.49. $\square$

**Remark 29.4 (the error in the first version) [refereed].** The first version required (c) of Definition 19.2 only, that is, the condition in ($\mathrm c_{\mathrm{full}}$) only for families whose restriction to each unit is $\varnothing$ or the whole unit. This is not enough. The proof of Theorem 19.3 removes common subfamilies from equivalent families, and this can fail for the equivalence carried over by $e_X$. The referee's counterexample is $W=\lbrace27,30^2,33^2,37^2\rbrace$, $y=\lbrace60,74,93\rbrace$ on both sides, with
$$X=X'=\lbrace30{\cdot}30{\cdot}33,\ 27{\cdot}33{\cdot}33\rbrace .$$
The rewritten realizations are $\lbrace p,q,s,r\rbrace$ and $\lbrace p,q,t,r\rbrace$ with $p=27{\cdot}33$, $q=30^2$, $r=37^2$, $s=30{\cdot}33$, $t=33^2$. The family $\lbrace p,r\rbrace$ is a unit. Exchange $p$ and $r$, and fix $q,s,t$. All conditions of the first version hold. But $\lbrace p,q,s\rbrace\approx\lbrace p,q,t\rbrace$, while the images $\lbrace r,q,s\rbrace$ and $\lbrace r,q,t\rbrace$ are not equivalent.

**Example 29.5 (an isomorphism that is a move (R), but neither (N\*) nor (B′)) [refereed].** Let
$$W=\lbrace27,30^2,33^2,37^4\rbrace,\ y=\lbrace60,93,148\rbrace,\qquad W'=\lbrace1^5,6,8^2,10^2\rbrace,\ y'=\lbrace2,3,16,26\rbrace .$$
Take $X=\lbrace27{\cdot}33{\cdot}33,\ 30{\cdot}30{\cdot}33,\ 37^4\rbrace$, $X'=\lbrace6{\cdot}10{\cdot}10,\ 8{\cdot}8{\cdot}10\rbrace$, and the units $\lbrace37^2,37^3\rbrace$ and $\lbrace1^2,1^3\rbrace$. Let $\psi$ map $27{\cdot}33\mapsto6{\cdot}10$, $30^2\mapsto8^2$, $30{\cdot}33\mapsto10^2$, $33^2\mapsto8{\cdot}10$, and let $a$ map $\langle37^2\rangle\mapsto\langle1^2\rangle$, $\langle37^3\rangle\mapsto\langle1^2,1^2\rangle$, $\langle37^2,37^2\rangle\mapsto\langle1^3\rangle$. This is a move (R). It is not a move (N\*): $37^3$ is mapped to a family with two members, so it would have to be expanded, but it lies below the class $37^4$, against (N2). It is not a move (B′): $27{\cdot}33{\cdot}33$ is also mapped to a family with two members, so it would have to lie in a unit, but this class overlaps the class $27{\cdot}33$ of the other realization, against (U1). Another isomorphism between the same two diagrams is a single move (N\*), with T4a allowed (4 of the 8 isomorphisms; none without T4a).

**Example 29.6 (computer-assisted) [not refereed].** Multiply the values of the representatives $W=\lbrace13,15,17^2,18^2,32,51,53,54\rbrace$, $y=\lbrace66,67,68,87\rbrace$ and $W'=\lbrace17,60,63^2,65,68^2,75,78,90\rbrace$, $y'=\lbrace143,150,153,201\rbrace$ of the interval with 213 elements by 1000. Add $1,1,1,1,10$ to $W$ and $14$ to $y$, and add $1,1,1,1,1,10$ to $W'$ and $2,13$ to $y'$. The diagrams of the new pairs have 16 isomorphisms. All of them are moves (R) in the sense of Definition 29.2 (($\mathrm c_{\mathrm{full}}$) was tested directly), and none is a move (N\*) or (B′). The two pairs are still joined by a chain, (N) on one part and (B′) on the other, because the added part is independent of the rest.

## 30. What is open

1. **Sufficiency in every rank.** Question 9.35 is not answered. We do not know whether the moves (i)–(iv), (B′) and (N\*) connect all presentations with isomorphic diagrams, and we have no counterexample. The same is true with (R) in place of (B′) and (N\*). (Version 31: these moves do not suffice, for chains of reduced sum-free presentations; see Theorem 37.4. The question with (R) and (R+) is open.) (Version 32: they do not suffice either; see Theorem 38.5.) By Theorem 26.2, only isomorphisms for which $X_0$ or $X_0'$ is not admissible\* remain to be treated. On each branch an isomorphism is known: by [P5, Theorem 1.2] it is, after passing to normal forms, a gluing composed with automorphisms of nine kinds of small components. It is not known how to choose the normal forms consistently in all branches.
2. **Whether (R) connects more presentations.** We know no two presentations that are joined by a move (R) but by no chain of (i)–(iv), (B′) and (N\*). A move (R) can be divided into a move (N\*) and a move (B′) only if a suitable intermediate pair $(W'',y'')$ exists, and we do not know when it does. (Version 28: by Theorem 33.20, such a move (R) expands on both sides, or expands a group of shape T3b or T4a.) (Version 31: there are such presentations, if all pairs in a chain are reduced and sum-free; see Theorem 37.4.)
3. **What (N\*), as defined in Section 25, does not cover.**
   - Isomorphisms for which (N2) fails, such as 720 of the 1,440 in the case with 117 elements. In the rank-seven comparison of item 5, all but one pair admit a single move (N\*) or (B′) **[not refereed]**; Example 29.6 gives a further failure of connection by either single move, but its presentations are joined by a chain. The exceptional rank-seven pair **[not refereed]** is $W=\lbrace5,18^4,31^6\rbrace$, $y=\lbrace36,54,62,111\rbrace$ and $W'=\lbrace5,18^4,31^5\rbrace$, $y'=\lbrace36,54,142\rbrace$. Here the diagrams have only one isomorphism. The two pairs are joined by a replacement (ii) at the class $18{\cdot}31^4$, which lies in all realizations. (Version 27: see Example 32.6.)
   - Rule R2 with $k=4$, that is, groups $u^4$ and $u^4v$. If such a class belongs to a unit, (B′) applies. For $u^4$ see also Section 29.
   - The automorphisms of the exceptional components of [P5, Theorem 1.2]. (Version 29: see 34.17–34.22 for one family of them, the flips below a class $u^3v$.)
4. **A possible strategy (ANS-352, Section 5.4; conjectural).** Let $\delta(\alpha)=\lvert X_0\rvert+\lvert X_0'\rvert$. If $\delta(\alpha)=0$, then $\alpha$ is a local gluing (Corollary 26.3). It would be enough to show that, whenever $\delta(\alpha)>0$, finitely many moves change one presentation so that $\delta$ decreases. The groups cannot be corrected one at a time: the smallest value of $\delta$ between the two classes is 4 for the 17 intervals of Table 27.3, and 3 for the interval with 117 elements. If the list of types is complete, there are no other classes of presentations of these intervals.
5. **Rank seven.** Section 28.2 covers about 2.9% of the list. The whole list was compared afterwards **[not refereed]**: among the types with an unprotected element of type $\Delta$ there are 482 pairs of classes up to local gluing with isomorphic diagrams. Of these, 481 are joined by a single move (N\*) or (B′), and one, the exception in item 3, by a replacement (ii). Types of rank seven without such an element were not compared. (Version 27: see Remark 32.8 for what the referee checked.)
6. **Dependence.** Consequence 27.2 depends on Theorem 9.54 and Section 20.5. The use of these results for Question 9.35 depends on Theorem 9.84.

## 31. Sources and programs

**Correspondence with the refereed text** (`moves25b.md`, read for ANS-354).

| here | refereed text |
|---|---|
| Definitions 25.1–25.3 | Definitions 2.1–2.3, 6.1, Remark 6.2 |
| Lemma 25.4 | Lemma 6.3 (for (N): Lemma 3.1) |
| Lemma 25.5 | Lemma 6.4 with Lemma 3.2 |
| Proposition 25.6, Theorem 25.7 | Proposition 3.3, Theorem 3.4, extended by Theorem 6.5 |
| Lemma 26.1, Theorem 26.2, Corollary 26.3 | Lemma 4.1, Theorem 4.2, Corollary 4.3, extended by Theorem 6.5 |
| Lemma 26.4, Corollary 26.5 | Lemma 4.4, Corollary 4.5, Proposition 6.6 |
| Remark 26.7 | Remark 6.7 |
| Section 27 | Section 5 |
| Section 28 | Sections 7 and 6.4 |
| Section 29 (except Example 29.6) | `moveG.md`, Proposition 1.3, Remark 1.4, Section 2, Example 4.1, as corrected in ANS-356 |

**What the referee repeated.** With independent programs: the 36 representatives of Section 27 and all 120 presentations in their classes; all isomorphisms of Result 27.1; all isomorphisms of Result 28.1; the set 1 of Section 28.2, including its units. Not repeated: the search over the complete list in rank six, the other 12 sets of Section 28.2, the random tests, and the moves (B′) for the 20 pairs.

**A corrected error.** In the first version read by the referee, 13 of the 120 presentations in rank six were not reduced and sum-free. The program that chose the integers did not test this. ANS-352 found the error. All of them were replaced, and the programs now reject such pairs. The numbers in Section 27 refer to the corrected presentations.

**Programs.** `lib.py` (diagrams and their isomorphisms), `moveN.py` (Definitions 25.1–25.3, the sets $X_0,X_0'$), `strict.py`, `fix18.py`, `fix13.py`, `recls.py` (representatives in ranks six and seven, classes in rank six), `runpairs.py` (Results 27.1, 28.1, 28.2), `sixpairs.py` (the form of the change in the 17 intervals), `units.py`, `nob.py` (moves (B′)), `randtest.py`, `pairtest2.py`, `u4.py` (Section 28.3), `combo.py`, `cfull.py` (Section 29).

## A common member $u^4v$: the move (R+) (supplement to paper 6, version 27; Question 9.35)

**Status.** Everything here was produced by AI systems. Statements, proofs and programs are by Anthropic Claude. The referee was a system of a different model family (OpenAI Codex), in report [`ANS-361`](../../reviews/ANS-361-codex-moveG-rplus.md); the text of this section was confirmed in [`ANS-363`](../../reviews/ANS-363-codex-moves32.md). Due to the referee are: the repair of the remark after Definition 32.1, the proof that the examples are not moves (R) (Example 32.6), and the independent recomputation of Examples 32.6 and 32.7. No human has checked any of it, and nothing here is formalized in Lean. The labels are those of moves.md. References such as Definition 29.2 are to Sections 24–31; general-intervals Definition 5.1 and Theorem 5.2 are the replacement (ii).

## 32. A common member $u^4v$

The move (R) of Definition 29.2 does not contain the replacement (ii) with $k=4$, $\varepsilon=1$. Such a replacement exchanges a class $u^4v$ that lies in every realization for the classes $u^2,u^3v$. Other classes may share one $u$ and $v$ with $u^4v$. (U1) forbids this in a unit, and $u^4v$ is not expandable. The following move adds this case.

**Definition 32.1 (common member, common pair) [refereed].** Let $X$ be admissible\* for $(W,y)$. A *common member* of the rewritten system of $X$ is a group $G=u^4v$, $u\ne v$, such that

- (G1) $G$ is a member of $e_X(R)$ for every realization $R$;
- (G2) every other member of every $e_X(R)$ contains $u$ at most once.

A subgroup of $G$ is *of type $G$* if it contains $u$ at least twice. The other subgroup with at least two elements is $uv$. A *common pair* of the rewritten system of $X'$ for $(W',y')$ is $H'=\lbrace u'^2,u'^3v'\rbrace$, $u'\ne v'$, with both members in every $e_{X'}(R')$, all other members containing $u'$ at most once, and $u'^3v'\notin X'$. Groups of type $H'$ are the subgroups of $u'^2$ or $u'^3v'$ that contain $u'$ at least twice.

By (N2), no subgroup of $G$ lies in $X$, and no subgroup of $u'^3v'$ lies in $X'$. A common member can itself be a unit: an example is $W=\lbrace1,10^4\rbrace$, $y=\lbrace41\rbrace$ (ANS-361). The units in the next definition are chosen so that this does not happen; see the remark after it.

**Definition 32.2 (move (R+)) [refereed].** The data are as in Definition 29.2, together with a common member $G=u^4v$ and a common pair $H'=\lbrace u'^2,u'^3v'\rbrace$. Let $\Phi_0\colon{\downarrow}\lbrace G\rbrace\to{\downarrow}H'$ be the isomorphism of step 4 of general-intervals Theorem 5.2, with $u,v$ renamed $u',v'$. It is the only isomorphism. It maps families with a member $uv$ onto families with a member $u'v'$, and $\Phi_0(a+uv)=\Phi_0(a)+u'v'$. *Kernel groups* are the groups of the rewritten system that are neither of type $G$ nor contained in a member of a unit; on the other side, likewise with $H'$. The conditions are:

- $\psi$ is a bijection of the kernel groups with $\psi(uv)=u'v'$, satisfying (a) of Definition 19.2;
- (b) $R\mapsto\psi(e_X(R)^K)+H'+\sum_{U_j\subseteq e_X(R)}U'_j$ is a bijection onto the rewritten realizations of the other side, where $e_X(R)^K$ is $e_X(R)$ without $G$ and without the members of units;
- ($\mathrm c_{\mathrm{full}}$) of Definition 29.2 holds for
$$\Phi(k)=\Phi_0(k_G)+m\cdot u'v'+\psi(k_K)+\sum_ja_j(k|_{U_j}),$$
where $k_G$ is the family of the members of $k$ of type $G$, $m$ is the number of members $uv$, and $k_K$ is the family of the other kernel members.

The map is $\alpha=c_{X'}\circ\Phi\circ e_X$.

*Remark on units.* The condition $\psi(uv)=u'v'$ makes $uv$ and $u'v'$ kernel groups, so they lie in no member of a unit. Suppose a member of a unit overlapped $G$. Since $G$ lies in every rewritten realization, (U1) would put $G$ into the unit, and $uv$ would lie in a member of a unit. On the other side, a unit overlapping $u'^2$ or $u'^3v'$ would contain both, and then $u'v'$ would lie in a member of a unit. So no member of a unit overlaps $G$ or a member of $H'$. (This argument is the referee's. The first version derived the statement from (U1) alone, which is false.)

**Lemma 32.3 (decomposition) [refereed].** Let $k\preceq e_X(R)$. In a packing of $k$ into $e_X(R)$:

- members of type $G$ go into $G$;
- members contained in a member of a unit $U_j$ go into $U_j$, and $U_j\subseteq e_X(R)$;
- members $uv$ go into $G$ or into members of $e_X(R)^K$;
- all other members go into members of $e_X(R)^K$.

So $k\preceq e_X(R)$ if and only if $m=m_1+m_2$ with $k_G+m_1\cdot uv\preceq\lbrace G\rbrace$, $m_2\cdot uv+k_K\preceq e_X(R)^K$, $k|_{U_j}\preceq U_j$ for $U_j\subseteq e_X(R)$, and $k|_{U_j}=\varnothing$ otherwise. The same holds on the other side with $H'$.

*Proof.* A group containing $u$ twice lies only in $G$, by (G2). Members in units are handled as in Step 1 of the proof of Theorem 19.3; they cannot go into $G$ by the remark on units. $uv$ is a kernel group, so it lies in no member of a unit. A kernel group other than $uv$ is neither a subgroup of $G$ nor of a member of a unit. On the other side, groups of type $H'$ contain $u'$ twice, and $u'v'\subseteq u'^3v'$. $\square$

**Theorem 32.4 [refereed].** For a move (R+), $\Phi$ is an order isomorphism of the rewritten systems that maps rewritten realizations to rewritten realizations. Hence $\alpha$ is an isomorphism of diagrams, and the intervals are isomorphic by an isomorphism that preserves all marks.

*Proof.* *$\Phi$ is defined.* The members of $e_X(R)^K$ are kernel groups: they contain $u$ at most once, and by (U1) none lies in a member of a unit. Let $k\preceq e_X(R)$, split as in Lemma 32.3. Then $\Phi_0(k_G)+m_1u'v'=\Phi_0(k_G+m_1uv)\preceq H'$. By (a), $\psi(m_2uv+k_K)\preceq\psi(e_X(R)^K)$, and $a_j(k|_{U_j})\preceq U'_j$. By (b), $\Phi(k)\preceq e_{X'}(R')$. The value does not depend on how $m$ is split, because $\Phi_0(a+uv)=\Phi_0(a)+u'v'$.

*Order.* Let $k\preceq l$, and pack $k$ into $l$. Members of type $G$ go into members of type $G$. Members in units stay in the same unit. Other kernel members go into kernel members, because the subgroups of type-$G$ groups are of type $G$ or $uv$. Of the $m$ members $uv$, $\alpha$ go into type-$G$ members and $\beta$ into kernel members. Then $k_G+\alpha\,uv\preceq l_G$ gives $\Phi_0(k_G)+\alpha\,u'v'\preceq\Phi_0(l_G)$. By (a), $\beta\,uv+k_K\preceq m_l\,uv+l_K$ gives the corresponding relation of the images. With the $a_j$, this gives $\Phi(k)\preceq\Phi(l)$.

*Inverse.* $\Phi_0$ maps the families without $uv$ onto the families without $u'v'$, so the decomposition on the other side recovers the parts of $\Phi(k)$. The map built from $\Phi_0^{-1},\psi^{-1},a_j^{-1}$ is inverse to $\Phi$ and preserves the order by the same argument.

*Equivalence and marks.* The rewritten realizations form one class, and no other family is equivalent to one. For all other pairs, ($\mathrm c_{\mathrm{full}}$) applies. $e_X$ and $c_{X'}$ are order isomorphisms that respect the equivalences (Lemmas 25.4, 25.5, Proposition 29.1). Marks: Theorem 9.49. $\square$

**Proposition 32.5 [refereed].** Let $G=u^4v$ be separated in $(W,y)$ (general-intervals Definition 5.1), and let $(W',y')$ be the result of the replacement. With $X=X'=\varnothing$, no units, the common member $G$, the common pair $H'=\lbrace u^2,u^3v\rbrace$ and $\psi=\mathrm{id}$, this is a move (R+). Its map is the isomorphism of Theorem 5.2.

*Proof.* (G1) and (G2) are (C1), and the conditions on $H'$ are (C3). The realizations are $\lbrace G\rbrace+R$ and $H'+R$ with the same $R$. So both kernels consist of the groups in the classes of the $R$, together with $uv$, and $\psi=\mathrm{id}$ satisfies (a) and (b). $\Phi$ is the map of step 5 of Theorem 5.2. That map is well defined on equivalence classes and injective on them, which is ($\mathrm c_{\mathrm{full}}$). $\square$

**Example 32.6 (a move (R+) that is not a move (R)) [refereed; computer-assisted, with a proof of the obstruction].** Let
$$P=(\lbrace5,18^4,31^5\rbrace,\ \lbrace36,54,142\rbrace),\qquad Q=(\lbrace5,18^4,31^6\rbrace,\ \lbrace36,54,62,111\rbrace).$$
The realizations of $P$ are $\lbrace5{\cdot}18{\cdot}31,\ 18^2,\ G\rbrace$ and $\lbrace5{\cdot}31,\ 18^3,\ G\rbrace$ with $G=18{\cdot}31^4$; those of $Q$ have $\lbrace31^2,\ 18{\cdot}31^3\rbrace$ in place of $G$. Both diagrams have 138 families, both intervals 126 elements, and there is exactly one isomorphism of the diagrams. It is a replacement (ii) at $G$, so by Proposition 32.5 it is a move (R+). It is not a move (N\*), since $G$ is not expandable.

It is not a move (R), and in particular not (B′). No unit of any admissible\* rewriting of $P$ contains $31^3$ in a member. By (U1), such a unit would contain the common class $G$, hence also $5{\cdot}18{\cdot}31$, which overlaps $G$ but lies in only one realization. Rewritings change none of these groups. So in a move (R), $\langle31^3\rangle$ would go to a simple element, whereas the isomorphism maps it to $\langle31^2,31^2\rangle$.

The pair is one of the 482 pairs of classes found in the comparison of the complete list in rank seven (types with an unprotected element of type $\Delta$). In that comparison every other pair is joined by a single move (N\*) or (B′); see Remark 32.8.

**Example 32.7 [refereed; computer-assisted].** Multiply the two representatives of the interval with 213 elements of Section 27 (Table 27.3), $W=\lbrace13,15,17^2,18^2,32,51,53,54\rbrace$, $y=\lbrace66,67,68,87\rbrace$ and $W'=\lbrace17,60,63^2,65,68^2,75,78,90\rbrace$, $y'=\lbrace143,150,153,201\rbrace$, by 1000. Add $P$ to the first and $Q$ to the second. Both diagrams have 29,946 families, both intervals 26,838 elements, and both pairs 6 realizations. There are 16 isomorphisms. Each is a move (R+), with the expansions of a move (N) on the first part, the common member $G$, and no units. None is a move (N\*), since $G$ is not expandable. None is a move (R), by the argument of Example 32.6. The two pairs are also joined by a chain, (N) on one part and (ii) on the other, because the parts are independent.

**Remark 32.8 (rank seven) [partly refereed].** For the complete list of types of rank seven with an unprotected element of type $\Delta$, all 821,612 sets of types with equal interval invariant were split into classes up to local gluing. 470 sets have more than one class. 11 of them have non-isomorphic diagrams (equal hash of the interval only). In the remaining 482 pairs of classes, 481 are joined by a single move (N\*) or (B′), and the last is Example 32.6. So in this list no chain is needed. The referee audited the saved records and recomputed 27 of the 482 pairs and the 11 excluded pairs with independent programs. The complete comparison and the completeness of the list in rank seven were not repeated by the referee.

**Open.** Several common members, or common members together with units of the same apex, are not written out. Whether the other separated replacements ($k=3$, or $k=4$ with $\varepsilon=0$) are always moves (N\*) is not known. Whether (R+) and (i)–(iv) connect all presentations with isomorphic diagrams is Question 9.35. (Version 32: they do not; see Theorem 38.5. For several classes $u^4v$, and for classes $u^4v$ in some realizations only, see the move (L) in 38.9.)

**Programs.** [`v27/`](../../scripts/general-intervals/v27/README.md): `rplus/rplus.py` (test of (R+) for a given isomorphism), `rplus/commonG.py`, `rplus/rplus_ex.py` (Example 32.7), `rplus/repl2.py` (replacement (ii) with (C1)–(C3)), `rplus/r7stage2.py`, `rplus/r7sum.py` and the saved records in `census/` (Remark 32.8). The referee's programs are in `referee/`.

## Moves (R) that expand on one side (supplement to paper 6, version 28; Question 9.35)

**Status.** Everything here was produced by AI systems. No human has checked any of it, and nothing here is formalized in Lean. Unless stated otherwise, statements, proofs and programs are by Anthropic Claude, and the referee was a system of a different model family (OpenAI Codex), in reports [`ANS-364`](../../reviews/ANS-364-codex-moveH.md), [`ANS-365`](../../reviews/ANS-365-codex-moveI.md), [`ANS-367`](../../reviews/ANS-367-codex-moveJ.md) and [`ANS-368`](../../reviews/ANS-368-codex-moveK.md). Due to Codex are: Example 33.4, which refutes an earlier statement; the case $X=\lbrace g\rbrace$ of shape T2 in Proposition 33.14 (ANS-364, Section 9); Theorem 33.13 ([`ANS-366`](../../reviews/ANS-366-codex-condSS.md)); part 1 of Proposition 33.15 and Examples 33.16 (ANS-367, Sections 7 and 6). Theorem 33.13 was refereed by a separate instance of Claude ([`ANS-366-claude-review`](../../reviews/ANS-366-claude-review.md)). The text of this section was confirmed in [`ANS-369`](../../reviews/ANS-369-codex-moves33.md). The files moveH.md and moveJ.md named below are working notes that are not included; the reports discuss them. The label [refereed, ANS-36x] names the report in which the statement and a proof were checked. The proofs were rearranged for this section; where the arrangement differs from the text that was checked, this is said. The labels are those of moves.md.

## 33. Moves (R) that expand on one side

Item 2 of Section 30 asks whether moves (R) connect presentations that no chain of the other moves connects. This section treats moves (R) that expand groups on one side only, that is, with $X'=\varnothing$. The main result is Theorem 33.20: if all expanded groups have shape T2 or T3a, then the move is a single move (B′).

### Conventions and three lemmas

**33.1 Conventions.** The values in $W$ are positive integers. All pairs are reduced and sum-free. Then every class of a realization has at least two elements, and no entry of $y$ is a value in $W$. A *group* is a submultiset of $W$ with at least two elements, and a *pair* is a group with exactly two. Groups are written as words; different letters are different values. Two groups *overlap* if they have at least two elements in common, so a group overlaps itself. $C(f)$ is the content of a family $f$. By general-intervals Lemma 2.5, $f\approx f'$ if and only if $C(f)=C(f')$ and the multisets of sums of the members agree. We call this fact (E).

A move (R) is as in Definition 29.2, from $A=(W,y)$ to $B=(W',y')$, with sets $X,X'$, units $U_j,U'_j$ and the bijection $R\mapsto R'$ of (b). The *members* of $e_X(R)$ are the classes of $R$ not in $X$ and the groups in the expansions $\varepsilon(g)$ of the classes $g\in X$ of $R$. *Kernel groups* are the core groups of Definition 29.2: the groups of the rewritten system that lie in no member of a unit. $T-H$ is the difference of multisets. Conditions (A), (B), (N2), (N3) are those of Definition 25.2, with T4a allowed as in Section 29. Two facts are read off from the shapes.

- (O) If $G$ has a shape and $S\subseteq G$ is a group, then $S$ overlaps a member of $\varepsilon(G)$.
- (S) If $C+x$ has a shape, $C$ is a group and $x$ is one element, then $\varepsilon(C+x)=\lbrace C,e\rbrace$ with a pair $e$, except for $C=aaa$, $C+x=aaab$.

**Lemma 33.2 [refereed, ANS-364].** (1) Every member of $e_X(R)$ is a kernel group or a member of a unit contained in $e_X(R)$. (2) If $\lbrace P\rbrace$ is a unit and $P$ is a pair, then its image is $\lbrace P'\rbrace$ with a pair $P'$. (3) If a kernel group $T$ is a pair and a member of some $e_X(R)$, then $\psi(T)$ is a pair.

*Proof.* (1) If a member $m$ lies in a member $E$ of a unit $U$, then $m$ overlaps $E$. By (U1), $U\subseteq e_X(R)$ and $m\in U$. (2) ${\downarrow}\lbrace P\rbrace$ has two elements, $\varnothing$ and $\lbrace P\rbrace$. Every other nonempty family except a single pair has a larger lower set. (3) Let $S\subseteq\psi(T)$ be a group. If $S$ lay in a member $E'$ of a unit, $\psi(T)$ would overlap $E'$ and be a member of a unit by (1). So $S$ is a kernel group, $S=\psi(S_0)$, and $S_0\subseteq T$ by (a). Since $T$ is a pair, $S_0=T$ and $S=\psi(T)$. $\square$

**Lemma 33.3 (balance) [refereed, ANS-364].** For a move (R) and every realization $R$,
$$\lvert X\cap R\rvert-\lvert X'\cap R'\rvert+\sum_{U_j\subseteq e_X(R)}\bigl(\lvert U'_j\rvert-\lvert U_j\rvert\bigr)=\lvert y'\rvert-\lvert y\rvert .$$
So the left-hand side does not depend on $R$. For a move (R+), $1$ is added to the left-hand side.

*Proof.* Each class of $R$ in $X$ is replaced by two members, so $\lvert e_X(R)\rvert=\lvert y\rvert+\lvert X\cap R\rvert$, and likewise on the other side. Count the members on both sides of (b); $\psi$ maps members to members one to one. In (R+) the common member $G$ is replaced by the two members of $H'$. $\square$

**Example 33.4 (only the total is constant) [refereed, ANS-364, ANS-365].** An earlier version claimed more: if a unit changes the number of members and does not lie in every realization, then every realization without it contains another change of the same size. This is false. Let $W=\lbrace3,12^2,15,16^2,21,22,23\rbrace$ and $y=\lbrace24,35,38,43\rbrace$ on both sides. The realizations are
$$R=\lbrace3{\cdot}16{\cdot}16,\ 12{\cdot}12,\ 15{\cdot}23,\ 21{\cdot}22\rbrace,\qquad S=\lbrace3{\cdot}21,\ 12{\cdot}15{\cdot}16,\ 12{\cdot}23,\ 16{\cdot}22\rbrace .$$
The units $\lbrace3{\cdot}16{\cdot}16\rbrace$ and $\lbrace12{\cdot}12,\ 15{\cdot}23\rbrace$ are exchanged by $3{\cdot}16\leftrightarrow12{\cdot}12$, $16{\cdot}16\leftrightarrow15{\cdot}23$, and all kernel groups are fixed. This is a move (B′). On $R$ the changes are $+1$ and $-1$; on $S$ there is none. The diagram has 13 groups and 71 families.

**Lemma 33.5 (exchange) [refereed, ANS-364].** Let $R,S$ be realizations of $(W,y)$, $D$ a class of $S$, $C$ a class of $R$ and $D\subsetneq C$. Then some class $C'\ne C$ of $R$ has $\sigma(C')=\sigma(D)$, and
$$R-\lbrace C,C'\rbrace+\lbrace D,\ C'+(C-D)\rbrace$$
is a realization. It is different from $R$ unless $D$ is a class of $R$.

*Proof.* $\sigma(D)$ is an entry of $y$, so it is the sum of a class $C'$ of $R$, and $C'\ne C$ because $\sigma(D)<\sigma(C)$. The two new classes have the content of $C+C'$ and the sums $\sigma(C')$ and $\sigma(C)$. The result is $R$ only if $\lbrace D,C'+(C-D)\rbrace=\lbrace C,C'\rbrace$, that is, $D=C'$. $\square$

### Members of an expansion that are classes elsewhere

In this part $X'$ is arbitrary.

**Proposition 33.6 [refereed, ANS-364 for T2, ANS-365 for all shapes].** Let $g\in X$ have shape T2, T3a, T3b or T4a and be a class of a realization $R_2$. Let $\varepsilon(g)=\lbrace h,\bar h\rbrace$, let $h$ be a class of some realization, and put $z=g-h$. By Lemma 33.5 there is a class $C''\ne g$ of $R_2$ with $\sigma(C'')=\sigma(h)$, and
$$R_4=R_2-\lbrace g,C''\rbrace+\lbrace h,\ C''+z\rbrace$$
is a realization. Then:

1. $\lvert X'\cap R'_4\rvert-\lvert X'\cap R'_2\rvert=-1-[C''\in X]+[C''+z\in X]\in\lbrace-1,0\rbrace$. If $\lvert z\rvert=2$, the value is $-1$.
2. $R'_2$ and $R'_4$ are not both free of classes in $X'$.
3. If the value in 1 is $0$, then $e_{X'}(R'_2)=Z+P$ and $e_{X'}(R'_4)=Z+Q$ with pairs $P\ne Q$, and $X'\cap R'_2\ne X'\cap R'_4$.

*Proof.* *Setting.* By (A), $h$ is not a class of $R_2$: for T2 it overlaps $g$, and for the other shapes it contains the apex twice. So $R_4\ne R_2$. Also $h\notin X$: a pair has no shape, and $uuv\subsetneq uuuv$, $uuu\subsetneq uuuu$ are excluded by (N2). For the same reasons $C''$ does not contain the apex of $g$ twice, and for T2 it does not overlap $g$. Write
$$e_X(R_2)=K+\lbrace h,\bar h\rbrace+E_2,\qquad e_X(R_4)=K+\lbrace h\rbrace+E_4,$$
where $K$ comes from the common classes, and $E_2$, $E_4$ come from $C''$ and $C''+z$.

*Case $\lvert z\rvert=1$.* Here $\bar h$ is a pair. If $C''\in X$, then (N2) for $C''\subsetneq C''+z$ gives $C''=www$ and $C''+z=wwwx\in X$.

*Units.* Let a unit $U$ lie in $e_X(R_2)$ and not in $e_X(R_4)$. By (U1) no member of $U$ overlaps, or occurs in, $e_X(R_4)$. Every member of $E_2$ lies in $C''+z$, so it overlaps $C''+z$ or, by (O), a member of $\varepsilon(C''+z)$. Members of $K+\lbrace h\rbrace$ occur in $e_X(R_4)$. Hence the only member of $U$ is the remaining copy of $\bar h$, and $U=\lbrace\bar h\rbrace$. (For T3a, $\bar h=h$ occurs in $e_X(R_4)$, and there is no such unit.) Now let $U$ lie in $e_X(R_4)$ and not in $e_X(R_2)$. Its members belong to $E_4$ and overlap no member of $e_X(R_2)$. If $C''+z\notin X$, then $C''\notin X$, and $C''+z$ overlaps $C''\in e_X(R_2)$. If $C''=www\in X$, both members $ww,wwx$ of $E_4$ overlap $ww\in E_2$. So $C''\notin X$ and $C''+z\in X$. The exception in (S) does not occur, by (N3). So $E_4=\lbrace C'',e\rbrace$ with a pair $e$, and $U=\lbrace e\rbrace$. This proves:

- (D) A unit that lies in exactly one of the two families is $\lbrace\bar h\rbrace$ or $\lbrace e\rbrace$. A member whose number of copies in the two families is different lies in no unit common to both, because by (U1) such a unit contains all copies in both families. So it is a kernel group or the only member of a unit $\lbrace\bar h\rbrace$ or $\lbrace e\rbrace$.

*Item 1.* Subtract the equations of Lemma 33.3 for $R_2$ and $R_4$. Common units cancel, and the units in (D) contribute $0$ by Lemma 33.2 (2). So the difference in 1 equals $\lvert X\cap R_4\rvert-\lvert X\cap R_2\rvert$, which is the stated number, and $C''\in X$ implies $C''+z\in X$.

*Item 3.* If the value is $0$, then $C''\notin X$ and $C''+z\in X$, so with $K_0=K+\lbrace h,C''\rbrace$
$$e_X(R_2)=K_0+\lbrace\bar h\rbrace,\qquad e_X(R_4)=K_0+\lbrace e\rbrace .$$
If $e=\bar h$, then (b) gives $e_{X'}(R'_2)=e_{X'}(R'_4)$, hence $R'_2=R'_4$ by Lemma 25.4, and $R_2=R_4$, which is false. So $e\ne\bar h$, and (D) applies to $\bar h$ and $e$. Let $P,Q$ be their images under $\psi$ or under the maps of the units. They are pairs by Lemma 33.2. By (b), $e_{X'}(R'_2)=Z+P$ and $e_{X'}(R'_4)=Z+Q$, and $P\ne Q$ as before. The content of $e_{X'}(S')$ is $W'$ plus one apex for each class of $S'$ in $X'$. Since $P\ne Q$, the multisets of these apices are different for $R'_2$ and $R'_4$. So $X'\cap R'_2\ne X'\cap R'_4$.

*Item 2.* If the value is $-1$, $R'_2$ contains a class in $X'$. If it is $0$, item 3 applies.

*Case $\lvert z\rvert=2$.* This is T3b with $h=uu$, $\bar h=uuv$, $z=uv$, or T4a with $h=uu$, $\bar h=uuu$, $z=uu$. In both, $\sigma(C'')=2u$, and $C''$ contains $u$ at most once. A shape of $C''+z$ would be $aaaa$ or $aaab$. For T3b, $aaaa$ is impossible, and $aaab$ gives $C''=uu$ or $C''=vv$; the first contains $u$ twice, and the second has sum $2u$ only if $u=v$. For T4a, $aaaa$ gives $C''=uu$, and $aaab$ gives $C''=ub$, whose sum is $2u$ only if $b=u$. So $C''+z\notin X$, and then $C''\notin X$ by (N2). Therefore
$$e_X(R_2)=K+\lbrace h,\bar h,C''\rbrace,\qquad e_X(R_4)=K+\lbrace h,\ C''+z\rbrace .$$
Both $\bar h$ and $C''$ overlap $C''+z$, so every unit lies in both families or in neither. Lemma 33.3 gives the value $-1$, and 2 follows. $\square$

**Corollary 33.7 [refereed, ANS-364, ANS-365].** If $X'=\varnothing$, no member of an expansion $\varepsilon(g)$, where $g\in X$ is a class of a realization, is a class of a realization.

This closes a construction that we had tried for a pair that needs (R): $X=\lbrace ppq\rbrace$, $X'=\varnothing$, and a member of $\varepsilon(ppq)$ that is a class of another realization. A first version of the statement (moveH.md, Proposition 2.7) assumed that no units occur in $R_2$ and $R_4$, and had a proof by cases.

**Definition 33.8.** Let $S,T$ be realizations. A *crossing from $S$ to $T$* is a class $g\in X$ of $S$ that is not a class of $T$, such that some member of $\varepsilon(g)$ is a member of $e_X(T)$. It is of *class type* if that member is a class of $T$, and of *shared type* if it belongs to $\varepsilon(g'')$ for a class $g''\in X$ of $T$.

**Lemma 33.9 (propagation) [refereed, ANS-365].** In the situation of Proposition 33.6 there is a crossing, for $X'$, from $R'_2$ to $R'_4$ or from $R'_4$ to $R'_2$.

*Proof.* By (A) a class in $X'$ occurs only once in a realization. Let $A_2$ be the set of classes of $R'_2$ in $X'$ that are not classes of $R'_4$, and define $A_4$ with the roles exchanged. Suppose there is no crossing. Then the expansions of the classes in $A_2$ lie in the multiset difference $\Delta_2=e_{X'}(R'_2)-e_{X'}(R'_4)$, so $\lvert\Delta_2\rvert\ge2\lvert A_2\rvert$. Likewise $\lvert\Delta_4\rvert\ge2\lvert A_4\rvert$ for $\Delta_4=e_{X'}(R'_4)-e_{X'}(R'_2)$.

*Value $0$.* Then $\lvert\Delta_2\rvert=\lvert\Delta_4\rvert=1$, so $A_2=A_4=\varnothing$, against item 3.

*Value $-1$.* The differences on the side of $A$ are
$$e_X(R_2)-e_X(R_4)=\lbrace\bar h,C''\rbrace\ \text{or}\ \lbrace\bar h,ww\rbrace,\qquad e_X(R_4)-e_X(R_2)=\lbrace C''+z\rbrace\ \text{or}\ \lbrace wwx\rbrace ,$$
where the second forms belong to $C''=www\in X$. By (D), or because no unit distinguishes the families if $\lvert z\rvert=2$, each of these members is a kernel group or the only member of the unit $\lbrace\bar h\rbrace$. So (b) gives $e_{X'}(R'_2)=Z+\lbrace P_1,P_2\rbrace$ and $e_{X'}(R'_4)=Z+\lbrace Q\rbrace$. By item 1, $\lvert A_2\rvert=\lvert A_4\rvert+1$. With $\lvert\Delta_2\rvert\le2$ and $\lvert\Delta_4\rvert\le1$ this gives $A_4=\varnothing$, $A_2=\lbrace g'\rbrace$ and $\varepsilon(g')=\lbrace P_1,P_2\rbrace$. Let $N_2,N_4$ be the families of the classes of $R'_2,R'_4$ that are not in $X'$. Cancelling the expansions of the common classes in $X'$ gives $N_4=N_2+\lbrace Q\rbrace$. So $R'_4$ is obtained from $R'_2$ by replacing $g'$ by $Q$. Both are partitions of $W'$, so $Q=g'$. But $g'\in X'$ and $Q\in N_4$, a contradiction. $\square$

**Example 33.10 [refereed, ANS-365].** A small pair with a crossing is $W=\lbrace3^2,5^2,7\rbrace$, $y=\lbrace10,13\rbrace$, with the realizations $\lbrace3{\cdot}5{\cdot}5,\ 3{\cdot}7\rbrace$ and $\lbrace5{\cdot}5,\ 3{\cdot}3{\cdot}7\rbrace$. Its diagram has four automorphisms. All are moves (N\*), two of them with $X=X'=\lbrace3{\cdot}5{\cdot}5,\ 3{\cdot}3{\cdot}7\rbrace$. Minimality was not checked.

### One-sided moves: every member has one source

From here on $X'=\varnothing$, so $e_{X'}(R')=R'$ and $\alpha=\Phi\circ e_X$. The set $X$ may contain all four shapes unless a restriction is stated.

**Lemma 33.11 (deletion of a common member) [refereed, [Claude review of ANS-366](../../reviews/ANS-366-claude-review.md), ANS-367].** Let $X'=\varnothing$, and let $k$ be a member of $e_X(R)$ and of $e_X(S)$. Let $f_1,f_2\in D$ be families that are not realizations, with $e_X(f_1)=e_X(R)-\lbrace k\rbrace$ and $e_X(f_2)=e_X(S)-\lbrace k\rbrace$. Then $f_1\approx f_2$.

*Proof.* If $k$ is a kernel group, then $\alpha(f_1)=R'-\lbrace\psi(k)\rbrace$ and $\alpha(f_2)=S'-\lbrace\psi(k)\rbrace$. Both have the content $W'-\psi(k)$ and the sums $y'-\lbrace\sigma(\psi(k))\rbrace$. By (E) they are equivalent.

Otherwise $k$ lies in a member of a unit $U$. This unit is the same for $R$ and $S$, because members of different units do not overlap. By (U1), $U$ lies in $e_X(R)$ and in $e_X(S)$, every copy of $k$ in these families belongs to $U$, and the restriction of each family to $U$ is $U$. Put $V=a_U(U-\lbrace k\rbrace)$, with $V=\varnothing$ if $U=\lbrace k\rbrace$. The kernel parts and the other units are not changed by the deletion. So $\alpha(f_1)=R'-U'+V$ and $\alpha(f_2)=S'-U'+V$. Again contents and sums agree, and the families are equivalent.

By ($\mathrm c_{\mathrm{full}}$), $e_X(f_1)$ and $e_X(f_2)$ are equivalent in the rewritten system, that is, $f_1\approx f_2$. $\square$

In the second case the restriction to $U$ is in general neither $\varnothing$ nor $U$. So condition (c) of Definition 19.2 would not be enough here; compare Remark 29.4.

The *source* of a member $m$ of $e_X(R)$ is the class $s$ of $R$ it comes from: $s=m\notin X$, or $s\in X$ and $\varepsilon(s)=\lbrace m,m^\*\rbrace$.

**Lemma 33.12 (unique sources) [refereed, ANS-367].** Let $X'=\varnothing$. If $m$ is a member of $e_X(R)$ with source $s$ and a member of $e_X(S)$ with source $s'$, then $s=s'$.

*Proof.* If $s=m$, put $f_1=R-\lbrace m\rbrace$. If $s\in X$, put $f_1=R-\lbrace s\rbrace+\lbrace m^\*\rbrace$. In the second case $m^\*\notin X$, because $m^\*$ is a pair, or $uuv\subsetneq uuuv$, or $uuu\subsetneq uuuu$, and the last two are excluded by (N2). So $e_X(f_1)=e_X(R)-\lbrace m\rbrace$ in both cases. $f_1$ is not a realization, since it leaves elements of $W$ single. Define $f_2$ in the same way from $S$ and $s'$. By Lemma 33.11, $f_1\approx f_2$, so contents and sums agree by (E).

The elements missing in $C(f_1)$ form $m$ if $s=m$, and $s-m^\*$ if $s\in X$. The latter has $\lvert m\rvert-1$ elements. So $s=m$ if and only if $s'=m$. Let $s,s'\in X$. Then $s-m^\*=s'-m'^\*=:\delta$, and the sums give $\lbrace\sigma(s),\sigma(m'^\*)\rbrace=\lbrace\sigma(s'),\sigma(m^\*)\rbrace$. Since $\sigma(m^\*)<\sigma(s)$, it follows that $\sigma(s)=\sigma(s')$ and $\sigma(m^\*)=\sigma(m'^\*)$. The possible sources are:

| $m$ | $s$ | $m^\*$ | $\delta$ |
|---|---|---|---|
| $aa$ | $aab,\ aaa,\ aaaa,\ aaab$ | $ab,\ aa,\ aaa,\ aab$ | $a$ |
| $ab$, $a\ne b$ | $aab,\ bba$ | $aa,\ bb$ | $b,\ a$ |
| $aab$, $a\ne b$ | $aaab$ | $aa$ | $ab$ |
| $aaa$ | $aaaa$ | $aa$ | $aa$ |

For $m=ab$, $\delta$ determines $s$. For $m=aab$ and $m=aaa$ there is only one $s$. Let $m=aa$ and $s\ne s'$. Equal sums of the complements $m^\*,m'^\*$ give, for the complements

- $ab,ab'$ or $aab,aab'$: $b=b'$, so $s=s'$;
- $ab,aa$ or $aaa,aab$: $b=a$;
- $aa,aaa$: $a=0$; $aa,aab$: $b=0$;
- $ab,aaa$: $b=2a=\sigma(aa)$ with $aa\subseteq aaaa\in M$;
- $ab,aab'$: $b=a+b'=\sigma(ab')$ with $ab'\subseteq aaab'\in M$.

The last two contradict sum-freeness, because $b\in W$. The others contradict $a\ne b$, positivity or $s\ne s'$. $\square$

**Theorem 33.13 (condition (\*\*)) [proved in ANS-366; refereed, [Claude review of ANS-366](../../reviews/ANS-366-claude-review.md)].** Let $X'=\varnothing$ and let all $g\in X$ have shape T2 or T3a. Then

- (\*\*) no two different groups in $X$ overlap.

*Proof.* Every $g\in X$ is a class of a realization. Indeed $g$ lies in a class $C$ of some realization, and by (N2) $C=g$, or $g=uuu$ and $C=uuuv\in X$. The latter has shape T3b, which is excluded. Suppose that $g\ne g'$ in $X$ overlap. Every pair contained in a group of shape T2 or T3a is a member of its expansion. So $\varepsilon(g)=\lbrace k,a\rbrace$ and $\varepsilon(g')=\lbrace k,b\rbrace$ with a common pair $k$; for T3a, $a=k$ or $b=k$. Choose realizations $R\ni g$ and $S\ni g'$, and put
$$f_1=R-\lbrace g\rbrace+\lbrace a\rbrace,\qquad f_2=S-\lbrace g'\rbrace+\lbrace b\rbrace .$$
Pairs are not in $X$, so $e_X(f_1)=e_X(R)-\lbrace k\rbrace$ and $e_X(f_2)=e_X(S)-\lbrace k\rbrace$. Each of $f_1,f_2$ leaves one element of $W$ single. So it is not a realization, because no entry of $y$ is a value in $W$. By Lemma 33.11, $f_1\approx f_2$. Write $g=a+x$, $g'=b+x'$, $s=\sigma(g)$, $t=\sigma(g')$. The represented partitions are $y-\lbrace s\rbrace+\lbrace\sigma(a),x\rbrace$ and $y-\lbrace t\rbrace+\lbrace\sigma(b),x'\rbrace$. They are equal, so
$$\lbrace\sigma(a),x,t\rbrace=\lbrace\sigma(b),x',s\rbrace .$$
Here $s\ne\sigma(a)$ and $s\ne x$, because $s=\sigma(a)+x$ and both terms are nonzero. So $s=t$. Since $g=k+r$ and $g'=k+r'$ with single elements $r,r'$, it follows that $r=r'$ and $g=g'$, a contradiction. $\square$

Lemma 33.12 gives a second proof, because a common member $k$ would have the two sources $g$ and $g'$. Lemma 33.12 and Theorem 33.13 were found independently, with the same deletion argument. For all four shapes, Lemma 33.12 shows that two different groups in $X$ *that are classes of realizations* have no common member of their expansions. Without the words in italics this is false, by Example 33.16 (1).

### Overlaps with an expanded class

For $g\in X$ we consider the condition

- (\*) no class $C\ne g$ of any realization overlaps $g$.

**Proposition 33.14 [refereed, ANS-367].** Let $X'=\varnothing$ and let all $g\in X$ have shape T2 or T3a. Then (\*) holds for every $g\in X$.

*Proof.* Let $g$ be a class of $R_2$, and let a class $C\ne g$ of a realization $R_0$ overlap $g$. By (\*\*), $C\notin X$, so $C$ is a member of $e_X(R_0)$. By (A), $g$ is not a class of $R_0$. By Lemma 33.12, the source of each member of $\varepsilon(g)$ is always $g$, so

(1) no member of $\varepsilon(g)$ is a member of $e_X(R_0)$.

$C$ contains a member $h$ of $\varepsilon(g)=\lbrace h,\bar h\rbrace$, and $h\subsetneq C$ by (1).

*$C$ and $h$ are kernel groups.* If $C$ were a member of a unit $U$, then $h\in e_X(R_2)$ overlaps $C$, so $U\subseteq e_X(R_2)$ by (U1). Then $C$ is a member of $e_X(R_2)$ with at least three elements. It is not in an expansion, since these consist of pairs, so it is a class of $R_2$ that overlaps $g$, against (A). If $h$ were a member of a unit, then $C\in e_X(R_0)$ overlaps $h$ and would lie in the same unit. Now use Lemma 33.2 (1).

*Exchange in $B$.* Put $T=\psi(C)$ and $H=\psi(h)$. By (a), $H\subsetneq T$. $T$ is a class of $R'_0$, and $H$ is a class of $R'_2$. $H$ is not a class of $R'_0$, because otherwise $h\in e_X(R_0)$ by (b), against (1). By Lemma 33.5 there are a class $D\ne T$ of $R'_0$ and a realization
$$S'=R'_0-\lbrace T,D\rbrace+\lbrace H,E\rbrace,\qquad E=D+(T-H)\supsetneq D .$$
$R'_0$ and $S'$ contain the same units. A unit in only one of them contains no class of the other, so its members are among $T,D$, or among $H,E$. But $T,H$ are kernel groups, and $D,E$ overlap each other. $D$ and $E$ are kernel groups as well: a unit containing one of them lies in both realizations and, by (U1), contains all its copies in both, but the numbers of copies differ. Let $S$ be the realization of $A$ that corresponds to $S'$, and $d=\psi^{-1}(D)$, $e'=\psi^{-1}(E)$. Then $d\subsetneq e'$ by (a), and

(2) $e_X(S)=e_X(R_0)-\lbrace C,d\rbrace+\lbrace h,e'\rbrace .$

*End.* The source of $h$ in $S$ is $g$. So $g$ is a class of $S$, and $e_X(S)$ contains $\varepsilon(g)=\lbrace h,\bar h\rbrace$; for T3a these are two copies of $uu$. By (1), $e_X(R_0)$ contains neither $h$ nor $\bar h$. So $\bar h=e'$ by (2). But $e'$ is not a pair, since $d\subsetneq e'$, and $\bar h$ is a pair. $\square$

The refereed text (moveJ.md, Proposition J.1) proves that (\*) for all $g\in X$ is equivalent to (\*\*), without Lemma 33.12. The proof above uses the shorter steps of its Remark (1), which ANS-367 confirms. For $X=\lbrace g\rbrace$ of shape T2 the result was first proved in ANS-364, Section 9, and for T3a in moveI.md, Proposition I.5 (ANS-365).

**Proposition 33.15 (sets with T4a).** Let $X'=\varnothing$.

1. [refereed: proof by Codex (ANS-367), checked by Claude] If all four shapes are allowed in $X$, then (\*) holds for every $g=uuuu\in X$.
2. [refereed, ANS-368] If $X$ contains only the shapes T2, T3a and T4a, then (\*) holds for every $g\in X$.

Neither part contains the other: part 1 allows T3b in $X$, and part 2 covers the groups of shape T2 and T3a in a set that also contains T4a.

*Proof.* Let $g$ be as in 1 or 2. By (N2), $g$ is a class of some realization $R_2$. Let a class $C\ne g$ of $R_0$ overlap $g$. By (A), $g\notin R_0$. $C$ contains a pair $h\in\varepsilon(g)$, and $h=uu$ if $g=uuu$ or $g=uuuu$. Let $\bar h$ be the other member of $\varepsilon(g)$. By Lemma 33.12, the source of $h$ and of $\bar h$ is always $g$, so $h,\bar h\notin e_X(R_0)$.

If $C\in X$, then $h\in\varepsilon(C)$. In 1 this holds because $C$ contains $u$ twice, so $u$ is its apex. In 2 it holds because every pair contained in a group of shape T2, T3a or T4a belongs to its expansion. By Lemma 33.12, $C=g$, a contradiction. So $C\notin X$, $C\in e_X(R_0)$ and $h\subsetneq C$.

If $C$ were a member of a unit $U$, then $U\subseteq e_X(R_2)$ by (U1), because $h\in e_X(R_2)$ overlaps $C$. By Lemma 33.12 the source of $C$ in $R_2$ is $C$. So $C$ would be a class of $R_2$ that overlaps $g$, and that contains $u$ twice if $g=uuu$ or $g=uuuu$, against (A). As in the previous proof, $h$ is also a kernel group, and the exchange in $B$ gives (2) of that proof with $d\subsetneq e'$. The source of $h$ in $S$ is $g$. So $g$ is a class of $S$, and $e_X(S)$ contains $\lbrace h,\bar h\rbrace$. Since $h,\bar h\notin e_X(R_0)$, it follows that $\bar h=e'$. So $\bar h$ is not a pair. This leaves $g=uuuu$, $h=uu$ and $\bar h=e'=uuu$. Then $d=uu=h$, against $h\notin e_X(R_0)$. $\square$

**Examples 33.16 (T3b) [refereed: found by Codex (ANS-367), recomputed by Claude; the second again in ANS-368].** For shape T3b, (\*) is false in general, and (\*\*) is false for sets $X$ with a group of shape T3b. In both examples $X=\lbrace111,1114\rbrace$, $X'=\varnothing$, there are no units, and $\psi$ is the identity.

1. $A=(\lbrace1^3,4\rbrace,\lbrace7\rbrace)$ and $B=(\lbrace1^4,4\rbrace,\lbrace2,6\rbrace)$, each with one realization, $\lbrace1114\rbrace$ and $\lbrace11,114\rbrace$, and 7 families. Here $111$ and $1114$ overlap, and their expansions $\lbrace11,11\rbrace$ and $\lbrace11,114\rbrace$ share $11$. By (N3), every $X$ with a group $uuuv$ contains such a pair.
2. $A=(\lbrace1^4,4^2\rbrace,\lbrace5,7\rbrace)$ and $B=(\lbrace1^5,4^2\rbrace,\lbrace2,5,6\rbrace)$, each with one realization, $\lbrace1114,14\rbrace$ and $\lbrace11,114,14\rbrace$, and 12 families. Here the class $1114$ of shape T3b overlaps the class $14$ of the same realization, which (A) permits.

Both are moves (N\*). So (\*) fails for T3b even for groups that are classes of a realization.

### The move is a single move (B′)

**Lemma 33.17 (a union of units is a unit) [refereed, ANS-368].** Let $V$ be a nonempty submultiset of the classes of a realization of $(W,y)$ that satisfies (U1). Suppose $V$ is the disjoint union of blocks $B_1,\ldots,B_n$, classes in different blocks do not overlap, and each block is

- a *unit block*: $B_i$ satisfies (U2); or
- a *pair block*: $B_i$ consists of $n_i\ge1$ copies of one pair $P_i$.

Then $V$ satisfies (U2), so it is a unit.

*Proof.* A member of a family that lies in a class of $V$ belongs to exactly one block, so $f|_V=\sum_if|_{B_i}$. For a pair block, $f|_{B_i}$ consists of $j$ copies of $P_i$, $0\le j\le n_i$.

*Reduction.* Let $f\approx h$, both not realizations. Let $r$ consist of the restrictions $f|_{B_i}=h|_{B_i}$ for the unit blocks where they agree, and of the common copies of $P_i$ for the pair blocks. Write $f=r+f_1$ and $h=r+h_1$. By (E), $f_1\approx h_1$. By (U2) for the unit blocks, in every block at least one of $f_1|_{B_i},h_1|_{B_i}$ is empty, and for a unit block the other is $\varnothing$ or $B_i$.

*Claim: $f_1|_V$ is $\varnothing$ or $V$.* Suppose not, and fix a packing of $f_1$ into a realization $R$. A member of $f_1|_V$ lies in a class of $R$ that overlaps $V$. By (U1), $R=V+Z$, and no class of $Z$ overlaps $V$. The members of $f_1|_{B_i}$ are exactly the members packed into classes of $B_i$. So the classes of a unit block with $f_1|_{B_i}=B_i$ are filled completely; those of a block with $f_1|_{B_i}=\varnothing$ consist of single elements; and in a pair block with $j$ copies, $n_i-j$ classes consist of single elements. Since $f_1|_V\ne V$, some class $Q$ of $V$ consists of single elements. By (E) there is a bijection from the members of $f_1$ to those of $h_1$ that preserves sums, and the single elements are the same. Replace in $R$ every member of $f_1$ by its partner, and keep the single elements in their classes. The result $T$ is a realization with the class $Q$, so $V\subseteq T$ by (U1).

Choose a block with $f_1|_{B_i}\ne\varnothing$ and a class $E$ in it, and let $n_E$ be the multiplicity of $E$ in $V$. All these copies lie in $B_i$, and $T$ has at least $n_E$ classes $E$. None of them contains a member of $h_1$, since $h_1|_{B_i}=\varnothing$. So they consist of single elements and are classes of $R$ that consist of single elements. $R$ has no copy of $E$ in $Z$. So there are $0$ such classes for a unit block, and $n_i-j<n_i=n_E$ for a pair block, a contradiction.

*End.* By symmetry $h_1|_V$ is $\varnothing$ or $V$. If both are empty, then $f|_V=r|_V=h|_V$. If $f_1|_V=V$, then $h_1|_V=\varnothing$, because one of the two is empty in every block. Moreover $r|_V=\varnothing$, since in a packing of $f$ the members $f_1|_V$ fill the classes of $V$. So $f|_V=V$ and $h|_V=\varnothing$. The case $h_1|_V=V$ is the same. $\square$

In particular, a set $\lbrace P,Q\rbrace$ of two pairs, possibly equal, that lies in a realization and satisfies (U1) is a unit. This case was refereed separately in ANS-365.

**Corollary 33.18 [refereed, ANS-368].** If two units of $(W,y)$ do not overlap and occur in exactly the same realizations, then their union is a unit.

*Proof.* A realization with a class that overlaps one of the two units contains both. They have no common class, so it contains their sum, and by (U1) for each of them no other class overlaps it. So the union satisfies (U1), and Lemma 33.17 applies with two unit blocks. $\square$

**Example 33.19 [refereed, ANS-365].** For a single class of shape T2, (U1) does not imply (U2). Let $W=\lbrace4,7^2,10^2,24^2,27\rbrace$, $y=\lbrace14,44,55\rbrace$ and $U=\lbrace10{\cdot}10{\cdot}24\rbrace$. There are two realizations, 16 groups and 79 families, and (U1) holds. The families $\lbrace4{\cdot}10,\ 7{\cdot}24,\ 7{\cdot}27\rbrace$ and $\lbrace4{\cdot}27,\ 7{\cdot}7,\ 10{\cdot}24\rbrace$ are equivalent, and their restrictions to $U$ are $\varnothing$ and $\lbrace10{\cdot}24\rbrace$.

**Theorem 33.20 [refereed, ANS-368].** Let $\alpha$ be a move (R) with $X'=\varnothing$ in which all $g\in X$ have shape T2 or T3a. Then $\alpha$ itself is a single move (B′). There is no restriction on the number of groups in $X$ or on the units. By symmetry, the same holds with the two sides exchanged.

*The units.* Take the graph whose vertices are the $g\in X$ and the units $U_j$ of $\alpha$, and join $g$ and $U_j$ if $U_j$ contains a member of $\varepsilon(g)$. For a connected component $\kappa$ that contains some $g\in X$, let $\tilde U_\kappa$ consist of the $g\in\kappa$ and of the members of the $U_j\in\kappa$ that lie in no expansion. Let $\tilde V_\kappa$ be the sum of the $U'_j$, $U_j\in\kappa$, and of the $\psi(p)$ for the members $p$ (with multiplicity) of the $\varepsilon(g)$, $g\in\kappa$, that are kernel groups. So $\alpha(\tilde U_\kappa)=\tilde V_\kappa$. The units of the move (B′) are the $\tilde U_\kappa\leftrightarrow\tilde V_\kappa$ and those $U_j\leftrightarrow U'_j$ that contain no member of an expansion.

*Proof.* As in the proof of Theorem 33.13, every $g\in X$ is a class of a realization. (\*) holds by Proposition 33.14.

*Step 1 (occurrence).* Let $U_j$ contain $m\in\varepsilon(g)$. If $g$ is a class of $S$, then $m\in e_X(S)$, and $U_j\subseteq e_X(S)$ by (U1). If $U_j\subseteq e_X(S)$, then $m\in e_X(S)$, and $g$ is a class of $S$ by Lemma 33.12. So all vertices of $\kappa$ occur in the same realizations.

*Step 2 ((U1) in $A$).* Let a class $C$ of $S$ overlap a class $E$ of $\tilde U_\kappa$. If $E=g\in X$, then $C=g$ by (\*). Otherwise $E\notin X$ is a member of some $U_j\in\kappa$ and a class of a realization. Then $C\notin X$ by (\*), so $C\in e_X(S)$, and $C\in U_j$ by (U1). $C$ lies in no expansion, by Lemma 33.12. So a vertex of $\kappa$ occurs in $S$, hence all do, $\tilde U_\kappa\subseteq S$, and $C$ belongs to $\tilde U_\kappa$. A further copy of $C$ outside $\tilde U_\kappa$ is excluded by (A) or by (U1) for $U_j$.

*Step 3 ((U1) in $B$).* Let a class $T$ of $S'$ overlap a class of $\tilde V_\kappa$. If this is a member of $U'_j$, then $T\in U'_j\subseteq S'$ by (U1). If it is $\psi(p)$ with $p\in\varepsilon(g)$, then $\psi(p)$ is a pair by Lemma 33.2, so $\psi(p)\subseteq T$, and $T$ is not a member of a unit. So $T=\psi(C)$ with a member $C\supseteq p$ of $e_X(S)$. By (\*), the source of $C$ is $g$, so $C=p$ and $T=\psi(p)$. In both cases a vertex of $\kappa$ occurs in $S$, so $\tilde V_\kappa\subseteq S'$. A further copy of $T$ outside $\tilde V_\kappa$ would be a further member of $U'_j$, or come from a further copy of $p$, with source $g$. Neither exists.

*Step 4 ((U2) in $B$).* $\tilde V_\kappa$ is the disjoint union of units $U'_j$ of $B$ and of pair blocks, each consisting of the copies of one $\psi(p)$; there are two copies if $g$ has shape T3a. Different $g$ have no common $p$, by (\*\*). Classes in different blocks do not overlap: units by definition, a unit and $\psi(p)$ because $\psi(p)$ is a kernel group, and two different pairs trivially. Lemma 33.17 gives (U2).

*Step 5 (restrictions).* For $f\in D$ we have $\alpha(f)|_{\tilde V_\kappa}=\alpha(f|_{\tilde U_\kappa})$. The members of $f|_{\tilde U_\kappa}$ have images in classes of $\tilde V_\kappa$. Let $m$ be another member of $f$. If $m\in X$, then no member of $\varepsilon(m)$ lies in a $U_j\in\kappa$, since otherwise $m\in\kappa$, and none is a $p$, by (\*\*). If $m\notin X$, then $m$ lies in no $g\in\kappa$ and in no member of a $U_j\in\kappa$. So the image of $m$ consists of images of other kernel groups or lies in classes of other units $U'_i$, and none of these is contained in a class of $\tilde V_\kappa$. Therefore $\alpha$ restricts to an order isomorphism $a_\kappa\colon{\downarrow}\tilde U_\kappa\to{\downarrow}\tilde V_\kappa$.

*Step 6 ((U2) in $A$).* Let $f\approx h$ be not realizations. By Theorem 29.3 the same holds for $\alpha(f)$ and $\alpha(h)$. By Steps 4 and 5, $a_\kappa(f|_{\tilde U_\kappa})$ and $a_\kappa(h|_{\tilde U_\kappa})$ are equal, or both are in $\lbrace\varnothing,\tilde V_\kappa\rbrace$. Applying $a_\kappa^{-1}$ gives (U2) for $\tilde U_\kappa$.

*Step 7 (the remaining conditions).* A unit $U_j$ without a member of an expansion consists of classes not in $X$, which overlap no $g\in X$ by (\*). So $e_X(f)|_{U_j}=f|_{U_j}$, and $U_j$ is a unit of $A$. $U'_j$ is a unit of $B$ because $X'=\varnothing$. Classes of different new units do not overlap, by (\*) and as in Step 4. The groups in no class of a new unit are the old kernel groups without the $p$, and in $B$ without the $\psi(p)$. So $\psi$ restricts to a bijection, and (a) and (b) are inherited. The formula of Definition 19.2 is $\alpha$, by Step 5, and (c) holds by Theorem 29.3. $\square$

A weaker form was refereed in ANS-365 and ANS-367. It assumes (K): each member of $\varepsilon(g)$ is a kernel group or, for shape T2, the only member of a unit. Then the components $\kappa$ with a $g\in X$ are the $\lbrace g\rbrace$ with their one-member units, and $\tilde U_\kappa=\lbrace g\rbrace$.

**33.21 Consequences.** A pair of presentations that is joined by a move (R) but by no chain of the other moves cannot come from a move as in Theorem 33.20. It needs expansions on both sides, or shapes T3b or T4a. In particular, the following design is impossible for every number of realizations: $X=\lbrace ppq\rbrace$, $X'=\varnothing$, a unit $\lbrace u^4v\rbrace$ in one realization, and a class of that realization that overlaps $ppq$ (Proposition 33.14). A first version (moveH.md, Proposition 2.3; ANS-364) excluded it only for exactly two realizations and under an assumption on the number of classes that are not common. (Version 31: for expansions on one side only, shape T4a is excluded as well, by Theorem 36.3; shape T3b remains.) (Version 31: a pair of this kind exists, for chains of reduced sum-free presentations. Its move expands on one side only, with shapes T3a and T3b; see Theorem 37.4.)

### Computations and open questions

**33.22 Computations [not refereed, except where stated].** They support the statements above and are not used in the proofs. The referee checked the fixed examples 33.4, 33.10, 33.16 and 33.19 with independent programs. For the counts, the methods or logs of `testJ2.py`, `testK.py`, `testK3.py` and `testK4.py` were audited, but no count below was repeated. Where a time limit is mentioned, the run ended there and does not cover all pairs. For Lemma 33.17 the referee made a separate exhaustive check: in all 2,107 reduced sum-free pairs with values at most 4 and $2\le\lvert W\rvert\le8$, all 5,341 sets $V$ that satisfy the hypotheses satisfy (U2); all of them are common to all realizations (ANS-368, Section 7).

- *Proposition 33.6 and Lemma 33.9.* In two runs, 3,594 and 1,429 random small pairs with 6,662 and 1,826 automorphisms that are moves (N\*) contained 456 and 52 crossings of class type. There was no violation. All these crossings have shape T2 and the value $0$ in item 1. So the shapes T3a, T3b, T4a and the value $-1$ were not tested, and only moves from a pair to itself were.
- *Lemma 33.17.* Among 3,150 random pairs, 109 sets of two pairs satisfied (U1), 36 of them not common to all realizations. All satisfied (U2). For single classes of shape T2 or T3a with (U1), (U2) failed in 29 of 139 cases.
- *Lemma 33.12.* For all 482 pairs of the comparison in rank seven (Remark 32.8), at most 6 isomorphisms per pair were taken, in both directions. Among the moves (N\*) found, 1,835 have $X\ne\varnothing=X'$: 1,312 with shape T2 only, 276 with T3a, 218 with T2 and T3a, 21 with T3a and T3b, and 8 with T4a. In all of them every member had a unique source. The overlap condition was tested only for expanded groups that are classes of a realization and do not have shape T3b, and there it held. In the 21 cases with T3b the full condition (\*) fails, by (N3). Among 822 moves with $X\ne\varnothing\ne X'$, sources were not unique in 50, and the tested overlap condition failed in 312.
- *Theorem 33.20.* For 276 of these 482 pairs (the run stopped at its time limit), at most 6 isomorphisms each, 1,243 isomorphisms have $X\ne\varnothing=X'$ and only shapes T2 and T3a. All are moves (B′) with the units $\lbrace g\rbrace$, $g\in X$. In all 475 of them with $\lvert X\rvert=1$, the group $g$ is common to all realizations.
- *Lemma 33.17, two blocks.* Pairs in rank seven, in random order with a time limit; 951 pairs were reached. Only unions of two blocks were formed, and equal unions $V$ in one pair were counted once. All 5,095 that satisfy (U1) satisfied (U2); 4,932 of them are not common to all realizations, and 1,496 contain a class with more than two elements. All blocks that occurred are units.
- *Theorem 33.20 with units that violate (K).* 471 comparisons in rank seven, at most two isomorphisms each, both directions, gave 747 moves (N\*) with $X'=\varnothing$; the shape filter admits T4a. From the rewritten systems 4,213 units were kept that contain a member of an expansion. Units contained in a single expansion were partly skipped by the filter, so these are not all units that violate (K). For all of them $\tilde U_\kappa$ and $\tilde V_\kappa$ are units. This includes 2,668 units that contain only a part of an expansion.
- *Theorem 33.20 with a changed map.* From the same list, with at most one isomorphism per pair, both directions, and a limited number of units, moves were selected and followed by the exchange of two pairs of such a unit. One trial was skipped, because one of the two pairs lies in another member of the unit. In the 564 accepted trials, which need not be different maps, the map was a bijection of the families that respects realizations and equivalence, the new units were units on both sides, and the formula of (B′) gave the map on all families. The order was not compared directly.

**Open.**

1. *Expansions on both sides.* For $X\ne\varnothing\ne X'$, (\*) and the uniqueness of sources can fail (33.22). By Proposition 33.6, crossings of class type occur only here. Lemma 33.9 carries a crossing to the other side, but we know no quantity that decreases, and crossings of shared type are not analyzed. (Version 29: 34.6.)
2. *Shape T4a in Theorem 33.20.* Allow shapes T2, T3a and T4a in $X$, with $X'=\varnothing$. (\*) holds (Proposition 33.15). If every expansion $\lbrace uu,uuu\rbrace$ of a group of shape T4a in $X$ has a member in a unit, then both members lie in that unit, and the proof extends (ANS-368, Section 4.2). The gap is the case in which $uu$ and $uuu$ are kernel groups. Their images $tt,ttt$ overlap, so they are not two blocks, and (U2) for $\lbrace tt,ttt\rbrace$ is not proved. (Version 30: without units the conclusion holds, Theorem 35.15. With units it remains open.) (Version 31: settled by Theorem 36.3.)
3. *Shape T3b.* The question whether (\*) holds is settled: it is false (Examples 33.16). So the proof of Theorem 33.20 does not apply. These examples do not show that the conclusion of the theorem fails for T3b. (Version 30: the conclusion is false for T3b, Example 35.14.)
4. Items 1 and 2 of Section 30 remain open. (Version 31: for item 2 see Theorem 37.4.)

**Programs.** [`v28/`](../../scripts/general-intervals/v28/README.md), in `author/`: `testI.py`, `testI2.py` (33.10, crossings), `testU2.py`, `testU2lib.py` (Lemma 33.17, Theorem 33.20), `testJ2.py` (Lemma 33.12), `testK.py`, `testK3.py`, `testK4.py` (Lemma 33.17, Theorem 33.20), `ex33.py` (the fixed examples 33.4, 33.10, 33.16 and 33.19). They use `lib.py`, `moveN.py` and `combo.py` of Section 31. The programs of the referees are in `referee/` and `review366/`.

## Expansions on both sides, and flips (supplement to paper 6, version 29; Question 9.35)

**Status.** Everything here was produced by AI systems. No human has checked any of it, and nothing here is formalized in Lean. Unless stated otherwise, statements, proofs and programs are by Anthropic Claude, and the referee was a system of a different model family (OpenAI Codex), in reports [`ANS-370`](../../reviews/ANS-370-codex-moveL.md), [`ANS-371`](../../reviews/ANS-371-codex-moveM.md) and [`ANS-372`](../../reviews/ANS-372-codex-moveN.md). Due to Codex are: Example 34.11 (ANS-370, Section 7.2), and the two explanations in the proof of Proposition 34.5 that are marked there (ANS-370, Section 4). The label [refereed, ANS-37x] names the report in which the statement and a proof were checked. The text of this section was confirmed in [`ANS-373`](../../reviews/ANS-373-codex-moves34.md), which also refereed Observation 34.21, reproduced the example in Open, item 1, and corrected the last item of 34.23. The labels are those of moves.md.

## 34. Expansions on both sides, and flips

Section 33 treats moves (R) that expand groups on one side only. Here both sets $X$ and $X'$ may be nonempty. There are three groups of results.

- The sources of members, and with them the crossings of Definition 33.8, correspond on the two sides (34.2–34.7).
- For moves without units and with shapes T2 and T3a, there are two sufficient conditions for a single move (B′): an intermediate pair (Theorem 34.8), and the absence of partial matches (Theorem 34.12). Without such a condition the conclusion is false for the given map (Example 34.10).
- There are automorphisms of diagrams that are no moves (R) or (R+). We describe one family, the flips below a class $uuuv$ (34.17–34.22). That such isomorphisms exist is not new: see Section 30, item 3, and 34.21.

Question 9.35 remains open. No pair of presentations is known that needs a move (R). (Version 31: such a pair is given in Example 37.3, for chains of reduced sum-free presentations; see Theorem 37.4. Question 9.35 remains open.)

**34.1 Conventions.** Those of 33.1. $\alpha\colon A\to B$ is a move (R), $A=(W,y)$, $B=(W',y')$, with sets $X,X'$, units $U_j,U'_j$ and kernel bijection $\psi$, and $\Phi$ is the map of Definition 29.2, so $\alpha=c_{X'}\circ\Phi\circ e_X$. For a realization $R$ of $A$, $R'$ is the corresponding realization of $B$. By (b), $\Phi(e_X(R))=e_{X'}(R')$. The *source* of a member $m$ of $e_X(R)$ is the class $s$ of $R$ it comes from: $s=m\notin X$, or $s\in X$ and $\varepsilon(s)=\lbrace m,m^\*\rbrace$. (\*) is the condition of Section 33 that no class $C\ne g$ of any realization overlaps $g$.

### Sources correspond

In 34.2–34.7 all four shapes are allowed, and $X,X'$ and the units are arbitrary.

**Lemma 34.2 [refereed, ANS-370].**

1. All copies of a member $m$ in $e_X(R)$ have the same source, as a group.
2. Let $m$ be a member of $e_X(R)$ with source $s$ and of $e_X(S)$ with source $s'$. There are families $f_R,f_S\in D$, not realizations, with $e_X(f_R)=e_X(R)-\lbrace m\rbrace$ and $e_X(f_S)=e_X(S)-\lbrace m\rbrace$. Moreover $f_R\approx f_S$ if and only if $s=s'$.

*Proof.* 1. Suppose two classes $s_1\ne s_2$ of $R$ are sources of $m$. They are not both outside $X$, so let $s_1\in X$, with apex $u$. Then $m\in\varepsilon(s_1)$ and $m\subseteq s_2$. Either $m$ contains $u$ twice, or $s_1$ has shape T2 and $s_2$ overlaps it. Both are against (A).

2. If $s=m$ put $f_R=R-\lbrace m\rbrace$, otherwise $f_R=R-\lbrace s\rbrace+\lbrace m^\*\rbrace$; define $f_S$ in the same way. As in the proof of Lemma 33.12, $m^\*\notin X$ and $e_X(f_R)=e_X(R)-\lbrace m\rbrace$. That proof also shows that $f_R\approx f_S$ implies $s=s'$; this part does not use $X'=\varnothing$. Conversely, if $s=s'$, then $f_R$ and $f_S$ have the same content and the same sums, because $R$ and $S$ have. By (E) they are equivalent. $\square$

**Proposition 34.3 [refereed, ANS-370].** Let $k$ be a member of $e_X(R)$ and of $e_X(S)$. Suppose that $k$ is a kernel group, with $K=\psi(k)$, or that $k$ is a pair and $\lbrace k\rbrace$ is a unit, with image $\lbrace K\rbrace$. Then $k$ has the same source in $R$ and $S$ if and only if $K$ has the same source in $R'$ and $S'$.

*Proof.* By (b), $K$ is a member of $e_{X'}(R')$ and of $e_{X'}(S')$, and $\Phi(e_X(R)-\lbrace k\rbrace)=e_{X'}(R')-\lbrace K\rbrace$, similarly for $S$. Take $f_R,f_S$ from Lemma 34.2 for $k$ in $A$, and $f'_{R'},f'_{S'}$ for $K$ in $B$. Then $\alpha(f_R)=f'_{R'}$ and $\alpha(f_S)=f'_{S'}$. By ($\mathrm c_{\mathrm{full}}$), $f_R\approx f_S$ if and only if $f'_{R'}\approx f'_{S'}$. Apply Lemma 34.2 (2) on both sides. $\square$

**Corollary 34.4 [refereed, ANS-370].** Let $g\in X$ be a class of $S$ and not of $T$, and let $k\in\varepsilon(g)$ be a member of $e_X(T)$ (a crossing, of class type or of shared type). Suppose $k$ is as in Proposition 34.3. Then $K$ is the common member of a crossing for $X'$, from $S'$ to $T'$ or from $T'$ to $S'$.

*Proof.* The sources of $k$ in $S$ and $T$ are different: $g$ is the source in $S$ by Lemma 34.2 (1), and $g\notin T$. So $K$ has different sources $t$ in $S'$ and $t'$ in $T'$. They are not both $K$. Say $t\ne K$, so $t\in X'$ and $K\in\varepsilon(t)$. If $t$ were a class of $T'$, it would be a source of $K$ in $T'$, so $t=t'$ by Lemma 34.2 (1). So $t\notin T'$, and $t$ gives a crossing from $S'$ to $T'$ with the member $K$. The other case is the same with $S'$ and $T'$ exchanged. $\square$

**Proposition 34.5 (units) [refereed, ANS-370].** Let $U$ be a unit of $\alpha$ that lies in $e_X(R)$ and in $e_X(S)$, with image $U'$. Then every member of $U$ has the same source in $R$ and $S$ if and only if every member of $U'$ has the same source in $R'$ and $S'$. The map $a_U\colon{\downarrow}U\to{\downarrow}U'$ need not act member by member.

*Proof.* The inverse of $\alpha$ is a move (R), so one direction is enough. Assume that the members of $U'$ have the same sources in $R'$ and $S'$. Let $m\in U$, with sources $s$ in $R$ and $s'$ in $S$, and let $f_R,f_S$ be the families of Lemma 34.2. Put $V=a_U(U-\lbrace m\rbrace)$. Then
$$\Phi(e_X(f_R))=e_{X'}(R')-U'+V,\qquad\Phi(e_X(f_S))=e_{X'}(S')-U'+V .$$
Let $T$ be the multiset of the occurrences of classes of $R'$ that are sources of members of $U'$, each occurrence counted once. By (U1), $U'$ contains all copies of its members in $e_{X'}(R')$. So for a source not in $X'$ the number of occurrences is its multiplicity in $U'$, and a source in $X'$ occurs once, by (A), also when it gives two equal members (this count was made explicit in ANS-370). Hence $T$ is determined by $U'$ and the sources of its members, and it is the same for $S'$. So is the family $P=e_{X'}(T)-U'+V$, and
$$e_{X'}(R')-U'+V=e_{X'}(R'-T)+P .$$
Since $V\preceq U'$, every member of $V$ is contained in a member of $U'$ and so in a class of $T$ (ANS-370). The same holds for the other members of $P$. Suppose that $\varepsilon(g')$, $g'\in X'$, is a submultiset of this family with one member in $e_{X'}(R'-T)$ and the other in $P$. The first is contained in a class of $R'-T$ and the second in a class of $T$, so $\varepsilon(g')\in D'$, against (B). So decoding acts on the two parts separately, and $\alpha(f_R)=(R'-T)+p$ with $p=c_{X'}(P)$. In the same way $\alpha(f_S)=(S'-T)+p$. Both have the content $W'-C(T)+C(p)$, and both have the sums of $y'$, without those of $T$ and with those of $p$. By (E) they are equivalent. Since $\alpha$ reflects the equivalence of families that are not realizations, $f_R\approx f_S$, and $s=s'$ by Lemma 34.2 (2). $\square$

**Corollary 34.6 [refereed, ANS-370].** Every crossing for $X$ between $S$ and $T$ gives a crossing for $X'$ between $S'$ and $T'$. If its member $k$ is a kernel group, the new crossing has the member $\psi(k)$. If $k$ belongs to a unit $U$, the new crossing has a member in $U'$.

*Proof.* The first case is Corollary 34.4. By Lemma 33.2 (1) only the second case remains. There $U$ lies in $e_X(S)$ and $e_X(T)$ by (U1), and $k$ has different sources. By Proposition 34.5 some $K\in U'$ has different sources in $S'$ and $T'$. Continue as in the proof of Corollary 34.4. $\square$

**34.7 Remarks [refereed, ANS-370].** (1) If $X'=\varnothing$, there is no crossing for $X'$. So Corollary 34.6 contains Lemma 33.12. It also covers crossings of shared type, which Section 33 left open (Open, item 1), and it is sharper than Lemma 33.9, which gives some crossing and starts only from class type.
(2) Going from $A$ to $B$ and back leads to the same member $k$ if $k$ is a kernel group or if $\lbrace k\rbrace$ is a unit and $k$ a pair. For larger units it stays within $U$ and $U'$, but it may lead to another member of $U$. In neither case does this alternation alone supply a quantity that decreases.

### Intermediate pairs

Can a move (N\*) with $X\ne\varnothing\ne X'$ be divided into two moves that expand on one side only, first $X$ and then, backwards, $X'$? If this is possible with shapes T2 and T3a, the move is already a single move (B′).

A *one-sided expansion* $\beta\colon A\to C$ with the set $X$ is here a move (N\*) with the sets $X$ and $\varnothing$, so without units.

**Theorem 34.8 [refereed, ANS-371].** Let $\beta\colon A\to C$ and $\gamma\colon B\to C$ be one-sided expansions with the sets $X$ and $X'$, all of shape T2 or T3a. Then $\alpha=\gamma^{-1}\beta\colon A\to B$ itself is a single move (B′).

*Proof.* For $g\in X$ put $E_g=\beta(\lbrace g\rbrace)$, and for $g'\in X'$ put $F_{g'}=\gamma(\lbrace g'\rbrace)$. By Theorem 33.20 for $\beta$ and $\gamma$, these are units of $C$, and $\lbrace g\rbrace$, $\lbrace g'\rbrace$ are units of $A$ and $B$. $E_g$ and $F_{g'}$ consist of two pairs (Lemma 33.2).

*Units of $C$.* Join two of these units if they have a common pair. Two units in one connected component $\kappa$ occur in the same realizations of $C$, by (U1). By (U1), a unit that contains a pair $P$ contains all copies of $P$ in each realization in which $P$ is a class. So the multiplicity $n_P$ of $P$ is the same in all these units. Let $V_\kappa$ consist of $n_P$ copies of $P$ for every pair $P$ in a unit of $\kappa$. Two pairs overlap only if they are equal. So $V_\kappa$ satisfies (U1), it is a union of pair blocks, and it is a unit by Lemma 33.17. Classes of different $V_\kappa$ do not overlap.

*Units of $A$.* Put $U_\kappa=\beta^{-1}(V_\kappa)$. It consists of the $g\in X$ with $E_g\in\kappa$, and of the pairs $p=\psi_\beta^{-1}(P)$ for the $P$ in $V_\kappa$ that lie in no $E_g$. If a realization $S''$ of $C$ contains $V_\kappa$, the rest $S''-V_\kappa$ contains no member of an $E_g$ with $E_g\in\kappa$, so the corresponding realization $S$ of $A$ contains $U_\kappa$.

(U1): Let a class $G$ of $S$ overlap a class $E$ of $U_\kappa$. If $E=g\in X$, then $G=g$ by Proposition 33.14. Let $E=p$ be a pair; then $p\subseteq G$. If $G\in X$, then $p\in\varepsilon(G)$, against Corollary 33.7, because $p$ is a class of a realization. So $G\notin X$, and $\psi_\beta(G)\supseteq P$ is a class of $\beta(S)$. By (U1) for $V_\kappa$, $\psi_\beta(G)=P$, so $G=p$. In all cases $V_\kappa\subseteq\beta(S)$ and $U_\kappa\subseteq S$. No class outside $U_\kappa$ overlaps it: by the same argument it would be a further copy of $g$, against (A), or a further copy of $p$, against the multiplicity $n_P$.

(U2): We have $\beta(f)|_{V_\kappa}=\beta(f|_{U_\kappa})$ for $f\in D$. Indeed, let $m$ be a member of $f$, and let its image have a member contained in a pair $P$ of $V_\kappa$, so equal to $P$. Put $p=\psi_\beta^{-1}(P)$. If $m\in X$, then $p\in\varepsilon(m)$, so $P\in E_m$, $E_m\in\kappa$ and $m\in U_\kappa$. If $m\notin X$, then $m=p$, which is contained in a class of $U_\kappa$. Conversely, the members of $f|_{U_\kappa}$ have images in classes of $V_\kappa$. So $\beta$ restricts to an isomorphism ${\downarrow}U_\kappa\to{\downarrow}V_\kappa$, and (U2) for $V_\kappa$ gives (U2) for $U_\kappa$, because $\beta$ preserves the equivalence and the realizations.

In the same way $U'_\kappa=\gamma^{-1}(V_\kappa)$ is a unit of $B$. Classes of $U_\kappa$ and $U_\lambda$, $\kappa\ne\lambda$, do not overlap: a common group would contain a pair $q$ with $\psi_\beta(q)$ in classes of $V_\kappa$ and of $V_\lambda$. (Every pair contained in a $g$ is in $\varepsilon(g)$.)

*The move.* The units are $U_\kappa\leftrightarrow U'_\kappa$, with the restrictions of $\alpha$. A group $q$ of $A$ in no class of a $U_\kappa$ is not in $X$, and $\psi_\beta(q)$ is contained in no class of a $V_\kappa$. Hence $\psi_\beta(q)=\psi_\gamma(q')$ for a group $q'\notin X'$ of $B$ in no class of a $U'_\kappa$, and $\alpha(\lbrace q\rbrace)=\lbrace q'\rbrace$. The map $q\mapsto q'$ is a bijection of the kernel groups and satisfies (a), because $\psi_\beta$ and $\psi_\gamma$ do. $\beta$ and $\gamma$ act member by member, so $\alpha$ is given by the formula of Definition 19.2. This gives (b). (c) holds because $\alpha$ is an isomorphism of diagrams. $\square$

**Corollary 34.9 (when there is no such $C$) [refereed, ANS-371].** Let $\alpha\colon A\to B$ be a move (N\*) with sets $X,X'$ of shapes T2 and T3a. If one of the following holds, there is no $C$ with one-sided expansions $\beta\colon A\to C$ (set $X$) and $\gamma\colon B\to C$ (set $X'$) such that $\alpha=\gamma^{-1}\beta$.

1. There is a crossing for $X$ (equivalently, by Corollary 34.6, for $X'$).
2. (\*) fails for some $g\in X$ or some $g'\in X'$.
3. Some $\lbrace g\rbrace$, $g\in X$, is not a unit of $A$, or some $\lbrace g'\rbrace$, $g'\in X'$, is not a unit of $B$.
4. The rewritten system of $X$ is not cancellative: there are $k+r\approx l+r$ in it, not rewritten realizations, with $k\not\approx l$.
5. $\alpha$ is not a single move (B′).

*Proof.* 1, 2, 3 and 5 contradict Lemma 33.12, Proposition 33.14, Theorem 33.20 and Theorem 34.8. For 4: in $C$ the families $\psi_\beta(k)+\psi_\beta(r)$ and $\psi_\beta(l)+\psi_\beta(r)$ are equivalent, so by (E) $\psi_\beta(k)\approx\psi_\beta(l)$. They lie below families that are not realizations, so they are not realizations. By ($\mathrm c_{\mathrm{full}}$), $k\approx l$, a contradiction. $\square$

**Example 34.10 (no crossing, (\*) on both sides, and no single (B′)) [refereed, ANS-371].** Let $W=\lbrace2^3,7^2,12\rbrace$ and $y=\lbrace16,16\rbrace$. The only realization is $\lbrace2{\cdot}2{\cdot}12,\ 2{\cdot}7{\cdot}7\rbrace$, and there are 6 groups and 16 families. Exchange $2{\cdot}2$ and $2{\cdot}7$ in the rewritten system of $X=X'=\lbrace2{\cdot}2{\cdot}12,\ 2{\cdot}7{\cdot}7\rbrace$, and fix $2{\cdot}12$ and $7{\cdot}7$. This is a move (N\*) from the pair to itself. There is only one realization, so there is no crossing, and (\*) holds for both classes. But
$$\lbrace2{\cdot}12,\ 2{\cdot}7{\cdot}7\rbrace\approx\lbrace2{\cdot}2{\cdot}12,\ 7{\cdot}7\rbrace ,$$
with the sums $14,16$ and the single element $2$. So neither $\lbrace2{\cdot}2{\cdot}12\rbrace$ nor the whole realization satisfies (U2), and $2{\cdot}2{\cdot}12$ lies in no unit. Its image $\lbrace2{\cdot}7,2{\cdot}12\rbrace$ has two members, so the map is not a move (B′). In the rewritten system the equivalence reads $\lbrace2{\cdot}12,7{\cdot}7\rbrace+\lbrace2{\cdot}7\rbrace\approx\lbrace2{\cdot}12,7{\cdot}7\rbrace+\lbrace2{\cdot}2\rbrace$, although $\lbrace2{\cdot}7\rbrace\not\approx\lbrace2{\cdot}2\rbrace$. So 3, 4 and 5 of Corollary 34.9 hold, and 1 and 2 do not.

So for expansions on both sides, uniqueness of sources and (\*) do not give the conclusion of Theorem 33.20. This is a statement about the given map only: the two presentations are equal here.

**Example 34.11 (unique sources do not give an intermediate pair) [proved by Codex, ANS-370].** Let $W=\lbrace1,3,5^2,7,11\rbrace$ and $y=\lbrace13,19\rbrace$, with the realizations $\lbrace3{\cdot}5{\cdot}5,\ 1{\cdot}7{\cdot}11\rbrace$ and $\lbrace1{\cdot}5{\cdot}7,\ 3{\cdot}5{\cdot}11\rbrace$, and $X=\lbrace3{\cdot}5{\cdot}5\rbrace$. Both members of the expansion have the source $3{\cdot}5{\cdot}5$ wherever they occur. But expanding gives three classes in the first realization and two in the second. So the rewritten families are not the realizations of one pair. Also, $3{\cdot}5{\cdot}5$ overlaps the class $3{\cdot}5{\cdot}11$ of the second realization, so (\*) fails.

### Expansions on both sides without partial matches

Let $\alpha$ be a move (N\*) with sets $X,X'$ of shapes T2 and T3a. Consider the condition

- (Q) no member of an expansion $\varepsilon(g)$, $g\in X$, is mapped by $\psi$ to a member of an expansion $\varepsilon(g')$, $g'\in X'$.

(Q) is symmetric in the two sides. Example 34.10 violates it: there $\psi(2{\cdot}2)=2{\cdot}7$, and both are members of expansions.

**Theorem 34.12 [refereed, ANS-372].** Let $\alpha\colon A\to B$ be a move (N\*) (so without units) with $X,X'$ of shapes T2 and T3a that satisfies (Q). Then:

1. every member of every $e_X(R)$ has the same source in all realizations in which it occurs, and likewise for $X'$;
2. (\*) holds for every $g\in X$ and every $g'\in X'$;
3. $\alpha$ itself is a single move (B′), with the units $\lbrace g\rbrace\leftrightarrow\psi(\varepsilon(g))$ for $g\in X$ and $\psi^{-1}(\varepsilon(g'))\leftrightarrow\lbrace g'\rbrace$ for $g'\in X'$.

*Proof.* There are no units, so every group of a rewritten system is a kernel group. By (N2) and the shapes, every $g\in X$ is a class of a realization, and likewise for $X'$.

*1.* Let $k$ be a member of $e_X(R)$ and $e_X(S)$ with different sources. They are not both $k$, so $k$ is a member of an expansion for $X$. By Proposition 34.3, $\psi(k)$ has different sources in $R'$ and $S'$, so $\psi(k)$ is a member of an expansion for $X'$. This contradicts (Q). The other side is the same. In particular two different groups in $X$ have no common member of their expansions. Since every pair contained in a group of shape T2 or T3a belongs to its expansion, they do not overlap.

*2.* Let $g\in X$ be a class of $R_2$, and let a class $C\ne g$ of $R_0$ overlap $g$. By (A), $g\notin R_0$. By 1, the members of $\varepsilon(g)$ have the source $g$ wherever they occur, so

(1) no member of $\varepsilon(g)$ is a member of $e_X(R_0)$.

$C\notin X$ by 1, so $C$ is a member of $e_X(R_0)$, and $C$ contains a member $h$ of $\varepsilon(g)=\lbrace h,\bar h\rbrace$. By (1), $h\subsetneq C$. Put $T=\psi(C)$ and $H=\psi(h)$. By (a), $H\subsetneq T$, and $H$ is a pair (Lemma 33.2). $T$ is a member of $e_{X'}(R'_0)$; it is not a member of an expansion, because those are pairs. So $T$ is a class of $R'_0$. $H$ is a member of $e_{X'}(R'_2)$, and by (Q) it is not a member of an expansion, so $H$ is a class of $R'_2$. $H$ is not a member of $e_{X'}(R'_0)$, by (1) and (b). By Lemma 33.5 there are a class $D\ne T$ of $R'_0$ and the realization
$$S'=R'_0-\lbrace T,D\rbrace+\lbrace H,E\rbrace,\qquad E=D+(T-H)\supsetneq D .$$
Write $\hat D$ for $\lbrace D\rbrace$ if $D\notin X'$ and for $\varepsilon(D)$ otherwise, and $\hat E$ likewise. Then $e_{X'}(S')=e_{X'}(R'_0)-\lbrace T\rbrace-\hat D+\lbrace H\rbrace+\hat E$, and by (b)
$$e_X(S)=e_X(R_0)-\lbrace C\rbrace-\psi^{-1}(\hat D)+\lbrace h\rbrace+\psi^{-1}(\hat E).$$
The source of $h$ in $S$ is $g$, by 1. So $g\in S$, and $e_X(S)$ contains $\varepsilon(g)$; for T3a, two copies of $uu$. By (1), $e_X(R_0)$ contains neither $h$ nor $\bar h$. So $\bar h$ is a member of $\psi^{-1}(\hat E)$. If $E\notin X'$, then $\psi^{-1}(\hat E)=\lbrace\psi^{-1}(E)\rbrace$, and $E$ is not a pair, since $\lvert E\rvert=\lvert D\rvert+\lvert T\rvert-2\ge3$. So $\psi^{-1}(E)$ is not a pair (Lemma 33.2 for $\psi^{-1}$), while $\bar h$ is. If $E\in X'$, then $\psi(\bar h)\in\varepsilon(E)$, against (Q). The other side is the same.

*3.* For $g\in X$ put $V_g=\psi(\varepsilon(g))$; for $g'\in X'$ put $W_{g'}=\psi^{-1}(\varepsilon(g'))$. These are two pairs each.

*$V_g$ is a unit of $B$.* Let $S$ be a realization with $g\in S$. Then $V_g$ consists of members of $e_{X'}(S')$, which by (Q) are classes of $S'$. Let a class $T$ of a realization $S'$ overlap a member $P$ of $V_g$, so $P\subseteq T$. Since $P$ is a class of a realization, $T\in X'$ would contradict 2 for $T$ (a pair is not in $X'$). So $T$ is a member of $e_{X'}(S')$, $T=\psi(C)$ with a member $C\supseteq p=\psi^{-1}(P)$ of $e_X(S)$, and by 2 for $g$ the source of $C$ is $g$. So $C=p$, $T=P$ and $g\in S$. Multiplicities are as in the proof of Theorem 33.20. So $V_g$ satisfies (U1), and it is a unit by Lemma 33.17. Its preimage $\lbrace g\rbrace$ satisfies (U1) by 2 and (A). There is an isomorphism $a_g\colon{\downarrow}\lbrace g\rbrace\to{\downarrow}V_g$ with $\alpha(f)|_{V_g}=a_g(f|_{\lbrace g\rbrace})$: a member of $\alpha(f)$ equal to a pair of $V_g$ comes from a member of $e_X(f)$ equal to a member of $\varepsilon(g)$, which comes from $g$ or is that pair itself; in the second case its source class in a realization is $g$ by 1, so it is contained in $g$. (Decoding by $c_{X'}$ does not touch it, by (Q).) As in Theorem 33.20, Step 6, (U2) for $V_g$ gives (U2) for $\lbrace g\rbrace$.

*$W_{g'}$ and $\lbrace g'\rbrace$.* The same, with the two sides exchanged ($\alpha^{-1}$ is a move (N\*) with (Q)).

*Different units do not overlap.* On the side of $A$: $g$ and $g_1$ in $X$ by 1; $g$ and a pair $w\in W_{g'}$, which is a class of a realization, by 2; pairs of $W_{g'}$ and $W_{g''}$, $g'\ne g''$, because a common pair $w$ would give $\psi(w)\in\varepsilon(g')\cap\varepsilon(g'')$, against 1 for $X'$. On the side of $B$ likewise.

*The move.* The groups of $A$ in no class of a new unit are the groups of the rewritten system of $X$ other than the members of the $\varepsilon(g)$ and the pairs of the $W_{g'}$; on the side of $B$, the groups other than the pairs of the $V_g$ and the members of the $\varepsilon(g')$. So $\psi$ restricts to a bijection of these kernel groups, and (a) is inherited. For a family $f$, $\alpha(f)=c_{X'}(\psi(e_X(f)))$. The members $g\in X$ of $f$ give $V_g$; a member $w$ of $W_{g'}$ gives $\psi(w)\in\varepsilon(g')$, and $c_{X'}$ merges the two images into $g'$ exactly when $f$ contains all of $W_{g'}$ (Lemma 25.4); other members are mapped by $\psi$. This is the formula of Definition 19.2 with the maps $a_g$, the maps ${\downarrow}W_{g'}\to{\downarrow}\lbrace g'\rbrace$, and $\psi$. So (b) holds, and (c) holds because $\alpha$ is an isomorphism of diagrams. $\square$

**34.13 What (Q) excludes [refereed, ANS-372].** If $\psi(\varepsilon(g))=\varepsilon(g')$, then $\alpha\langle g\rangle=\langle g'\rangle$ is simple. So $g$ is not in the canonical set $X_0$ of Theorem 26.2. With canonical sets, a failure of (Q) is therefore a *partial match*: some member of $\varepsilon(g)$, but not all of $\varepsilon(g)$, is mapped into $\varepsilon(g')$. Thus a move (N\*) with shapes T2 and T3a and without partial matches is a single move (B′). (Q) is not necessary for this (34.23).

### Balance when units are not in every realization

**Observation 34.14 [refereed, ANS-371].** For a move (R), put $\delta(R)=\sum_{U_j\subseteq e_X(R)}(\lvert U'_j\rvert-\lvert U_j\rvert)$. By Lemma 33.3,
$$\delta(R)=\lvert y'\rvert-\lvert y\rvert-\lvert X\cap R\rvert+\lvert X'\cap R'\rvert .$$
So $\delta$ depends on $R$ exactly when $\lvert X\cap R\rvert-\lvert X'\cap R'\rvert$ does, and Lemma 33.3 does not forbid this. In a move (N\*), $\delta=0$.

This concerns the division of a move (R) into a move (N\*) and a move (B′). Suppose there is an intermediate pair $C$ with entries $y_C$, the correspondence of realizations is kept, and the (B′) part uses exactly the units $U_j$. If (B′) is the first step, then $\delta(R)=\lvert y_C\rvert-\lvert y\rvert$; if it is the second, $\delta(R)=\lvert y'\rvert-\lvert y_C\rvert$. In both cases $\delta$ must be constant.

**Construction 34.15 [refereed, ANS-371].** Let $\alpha$ be a move (N\*) with sets $X,X'$. Let $h\in X$ be such that $\lbrace h\rbrace$ is a unit of the rewritten system of $X\setminus\lbrace h\rbrace$, $\alpha(\lbrace h\rbrace)$ is a unit of the rewritten system of $X'$, and $h$ is not in every realization. Take the same map $\alpha$, the sets $X\setminus\lbrace h\rbrace$ and $X'$, and the unit $\lbrace h\rbrace\mapsto\alpha(\lbrace h\rbrace)$. The image has two members: none of them is expanded, so $\alpha(\lbrace h\rbrace)=\psi(\varepsilon(h))$. *If the other conditions of Definition 29.2 hold*, this is a move (R) with $\delta(R)=1$ for $h\in R$ and $\delta(R)=0$ otherwise. ($\mathrm c_{\mathrm{full}}$) holds in any case, because the map is the isomorphism $\alpha$.

**Example 34.16 [computation; reproduced independently in ANS-371].** $W=\lbrace10,36^2,49^3,75^3,88^3\rbrace$, $y=\lbrace98,124^2,147,225\rbrace$ and $W'=\lbrace51^3,56^2,92^3,97^2,133,138^2\rbrace$, $y'=\lbrace148^2,184,194^2,276\rbrace$, with three realizations and 201 families each. Some isomorphism is a move (N\*) with $X=\lbrace36{\cdot}36{\cdot}75,\ 49{\cdot}88{\cdot}88,\ 75{\cdot}75{\cdot}75\rbrace$ and $X'=\lbrace51{\cdot}51{\cdot}92\rbrace$. The same map is a move (R) with $X=\lbrace36{\cdot}36{\cdot}75,\ 49{\cdot}88{\cdot}88\rbrace$, the same $X'$, and the unit $\lbrace75{\cdot}75{\cdot}75\rbrace\mapsto\lbrace56{\cdot}138,\ 56{\cdot}138\rbrace$, which lies in two of the three realizations. So $\delta$ takes the values $1,0,1$.

So $\delta$ can depend on $R$, but this says nothing about the need for (R): the map is a move (N\*), and $\delta$ depends on the chosen data and not only on the map.

### Flips: automorphisms that are no move

**34.17 The flip below a class $uuuv$ [refereed, ANS-372].** Let $G=uuuv$, $u\ne v$, be a class of some realization of $(W,y)$. Below $G$, the families $\lbrace uuv\rbrace$ and $\lbrace uu,uv\rbrace$ have the same position: both cover $\lbrace uu\rbrace$ and $\lbrace uv\rbrace$ and are covered by $\lbrace G\rbrace$. This local symmetry is not new; it can be read off from the description of ${\downarrow}\langle uuuv\rangle$ in Section 25, and it is the non-trivial automorphism of the single-block poset $V_{(3,1)}$ in [P5]. The question here is when it extends to the whole diagram. Assume

- (T1) every class of a realization that contains $uv$ is equal to $G$;
- (T2) if $G$ is a class of $R$, every other class of $R$ contains $u$ at most once.

For $f\in D$ let $\tau(f)$ be obtained by replacing the member $uuv$ by $uu,uv$, or the members $uu,uv$ by $uuv$; if $f$ contains neither, $\tau(f)=f$. We call $\tau$ the *flip* at $G$. It is well defined. If $f$ has a member that contains $uv$ and $f\preceq R$, then $G\in R$ by (T1), only once by (T2), and all members of $f$ that contain $uv$ or contain $u$ twice are packed into $G$. They form one of the families $\lbrace uv\rbrace$, $\lbrace uu,uv\rbrace$, $\lbrace uuv\rbrace$, $\lbrace G\rbrace$.

**Proposition 34.18 [refereed, ANS-372].** Assume (T1) and (T2).

1. $\tau$ is an order automorphism of $D$ with $\tau^2=1$. It fixes every realization.
2. $\tau$ is an automorphism of the diagram if and only if
 - (T3) for equivalent $f,h\in D$ that are not realizations, $uuv\in f$ if and only if $uuv\in h$, and $\lbrace uu,uv\rbrace\subseteq f$ if and only if $\lbrace uu,uv\rbrace\subseteq h$.

*Proof.* 1. $\tau(f)\preceq R$ if $f\preceq R$, and $\tau^2=1$ is clear. Let $f\preceq h$, with a fixed packing. If no member of $h$ contains $uv$, the same holds for $f$, and both are fixed. Otherwise write $h=h_G+h_0$, where $h_G$ consists of the members contained in $G$. Members of $h_0$ are packed into classes other than $G$, so they do not contain $uu$ by (T2), or $uv$ by (T1). Let $f_1$ be the part of $f$ that is packed into $h_G$. Then $f_1\preceq h_G$, all members of $f$ that contain $uu$ or $uv$ belong to $f_1$, and $\tau$ acts on $f_1$ and $h_G$ only. The families below $\lbrace G\rbrace$ are $\varnothing$, $\lbrace uu\rbrace$, $\lbrace uv\rbrace$, $\lbrace uuu\rbrace$, $\lbrace uuv\rbrace$, $\lbrace uu,uv\rbrace$, $\lbrace G\rbrace$, and exchanging the fifth and the sixth preserves the order. So $\tau(f)\preceq\tau(h)$. By (T1), neither $uv$ nor $uuv$ is a class of a realization, so realizations are fixed.

2. The step $\lbrace uuv\rbrace\mapsto\lbrace uu,uv\rbrace$ adds one $u$ to the content, and in the multiset of sums it replaces $\sigma(uuv)$ by $\sigma(uu),\sigma(uv)$. If (T3) holds, equivalent $f,h$ are changed in the same way, so $\tau(f)\approx\tau(h)$ by (E); since $\tau^2=1$, the equivalence is also reflected. Conversely, let $\tau$ preserve the equivalence, and let $f\approx h$ be not realizations. The contents of $f$ and $h$ agree, and so do those of $\tau(f)$ and $\tau(h)$. The content changes by $+u$, $-u$ or $0$, in the cases $uuv\in f$, $\lbrace uu,uv\rbrace\subseteq f$, and neither. So the same case holds for $f$ and $h$. $\square$

(T3) does not follow from (T1) and (T2) [refereed, ANS-372]. Let $W=\lbrace7^4,15^2,16\rbrace$, $y=\lbrace37^2\rbrace$ and $G=7{\cdot}7{\cdot}7{\cdot}16$, with one realization $\lbrace7{\cdot}7{\cdot}7{\cdot}16,\ 7{\cdot}15{\cdot}15\rbrace$ and 28 families. The families $\lbrace7{\cdot}7{\cdot}16,\ 7{\cdot}15{\cdot}15\rbrace$ and $\lbrace7{\cdot}7{\cdot}7{\cdot}16,\ 15{\cdot}15\rbrace$ are equivalent, and only the first contains $uuv=7{\cdot}7{\cdot}16$.

**Proposition 34.19 (when the flip is no move) [refereed, ANS-372].** Assume (T1)–(T3), and let some realization $R_1$ without the class $G$ have a class that contains $u$ twice. Then $\tau$ is not a move (R), for any sets $X,X'$ and units, and not a move (R+).

*Proof.* Suppose $\tau$ is a move (R). $\tau\langle uuv\rangle=\langle uu,uv\rangle$ is not simple. By (N2) and $uuv\subsetneq G$, $uuv\notin X$. A kernel group outside $X$ has a simple image, since $c_{X'}$ does not change a family with one member. So $uuv$ lies in a member $E$ of a unit $U$ of the rewritten system. The source of $E$ contains $uv$, so it is $G$ by (T1). Hence $E=G$ or, if $G\in X$, $E=uuv\in\varepsilon(G)$. In both cases $uu\subseteq E$. Let $C$ be a class of $R_1$ with $uu\subseteq C$. If $C\notin X$, then $C$ is a member of $e_X(R_1)$ that overlaps $E$. If $C\in X$, its apex is $u$, because $C$ contains $u$ twice, and $uu\in\varepsilon(C)$ overlaps $E$. By (U1), $U\subseteq e_X(R_1)$, so $E\in e_X(R_1)$. The source of $E$ in $R_1$ contains $uv$, so it is $G$, a contradiction.

For (R+) (Section 32), the same argument applies unless $uuv$ is contained in the common member $\bar u^4\bar v$, or, for the inverse move, in a member of the common pair $\lbrace\bar u^2,\bar u^3\bar v\rbrace$. In the first case a class $\bar u^4\bar v$ would contain $uv$, against (T1). In the second case $uuv\subseteq\bar u^3\bar v$, which is $G$ by (T1) and lies in every rewritten realization, against $R_1$. $\square$

If $\lbrace G\rbrace$ is a unit, $\tau$ is a move (B′) with this unit.

**Example 34.20 [computation; reproduced independently in ANS-372].** $W=\lbrace2^3,3^5\rbrace$, $y=\lbrace6^2,9\rbrace$ has the two realizations $\lbrace2{\cdot}2{\cdot}2{\cdot}3,\ 3{\cdot}3,\ 3{\cdot}3\rbrace$ and $\lbrace2{\cdot}2{\cdot}2,\ 3{\cdot}3,\ 3{\cdot}3{\cdot}3\rbrace$ and 27 families. With $G=2{\cdot}2{\cdot}2{\cdot}3$, (T1)–(T3) hold, and the second realization contains $2$ three times in one class. So the flip that exchanges $\lbrace2{\cdot}2{\cdot}3\rbrace$ and $\lbrace2{\cdot}2,\ 2{\cdot}3\rbrace$ is an automorphism of the diagram that is no move (R) or (R+).

**Observation 34.21 (relation to [P5]) [refereed, ANS-373].** Let $G$ be a class of the realization $R$. By [P5, Theorem 2.2], ${\downarrow}R$ is the product of the posets ${\downarrow}K$ over the components $K$ of $R$, where two classes are adjacent if they have at least two elements in common.

1. Let $G=uuuv$ satisfy (T1) and (T2). Then $\lbrace G\rbrace$ is a component of $R$. On ${\downarrow}R$ the flip acts as the non-trivial automorphism of ${\downarrow}\langle G\rangle\cong V_{(3,1)}$ and as the identity on the other factors. After rule R2 of [P5] the component is $\langle u^2v,u^2\rangle$, one of the nine kinds in [P5, Theorem 1.2].
2. Let $G=uuuu$, and let every other class of $R$ contain $u$ at most once. Then $\lbrace G\rbrace$ is a component of $R$, and the exchange of a member $uuu$ with two members $uu,uu$ is on ${\downarrow}R$ the non-trivial automorphism of ${\downarrow}\langle G\rangle\cong V_{(4)}$ and the identity on the other factors. After rule R2 the component is $\langle u^3,u^2\rangle$, another of the nine kinds.

*Proof.* 1. A class of $R$ other than $G$ contains $u$ at most once by (T2), and does not contain $uv$ by (T1). So it has at most one element in common with $G$. On ${\downarrow}\langle G\rangle$ the flip exchanges $\langle uuv\rangle$ and $\langle uu,uv\rangle$ and fixes the other five elements, and members packed into other classes contain neither $uu$ nor $uv$. $V_{(3,1)}$ has two automorphisms [P5, proof of Proposition 3.7]. No other class contains $u^2$, so rule R2 replaces $G$ by $\lbrace u^2,u^2v\rbrace$. 2. The same, with the elements $\varnothing,\langle u^2\rangle,\langle u^3\rangle,\langle u^2,u^2\rangle,\langle u^4\rangle$ below $G$; $V_{(4)}$ also has two automorphisms. $\square$

So a flip carries out an automorphism of an exceptional component of [P5] in all branches that contain $G$ at once. That such automorphisms, and isomorphisms for which (N2) fails, are not covered by (N\*) is already stated in Section 30, item 3. New here are only the global condition (T3) and Proposition 34.19.

**34.22 Nine maps between presentations of rank seven [computation; reproduced independently in ANS-372].** In the search of 34.23, nine isomorphisms between the presentations of the following four pairs were not recognized as a single move.

| | $W$, $y$ | $W'$, $y'$ | families | isomorphisms | not (N\*) |
|---|---|---|---|---|---|
| 1 | $\lbrace30^2,34^5,51^3,72,180\rbrace$, $\lbrace64,102^2,153,214\rbrace$ | $\lbrace6^3,10^3,15^3,24,60\rbrace$, $\lbrace30^2,45,72\rbrace$ | 208 | 8 | 4 |
| 2 | $\lbrace30,48^2,72,73^3,108,111^3,114\rbrace$, $\lbrace96,102,219,222,333\rbrace$ | $\lbrace16,20^3,21,44^3,72^3\rbrace$, $\lbrace60,88,132,165\rbrace$ | 208 | 4 | 2 |
| 3 | $\lbrace24^3,29^4,43^3,57\rbrace$, $\lbrace72,86,87,129\rbrace$ | $\lbrace43^5,48^3,81^3,114\rbrace$, $\lbrace91^2,129,162,243\rbrace$ | 156 | 2 | 1 |
| 4 | $\lbrace5^4,8^3,12^3,19\rbrace$, $\lbrace15,24^2,36\rbrace$ | $\lbrace48^2,74^3,108,111^5,114\rbrace$, $\lbrace159^2,222^2,333\rbrace$ | 156 | 4 | 2 |

None of the nine maps is a move (R): for each of them all 32 pairs $(X,X')$ of admissible\* sets, with all four shapes and not only subsets of $X_0,X_0'$, were tried, and each time some group or family that must lie in one unit lies in none. Each of the eight presentations has exactly one flip that satisfies (T1)–(T3), and each of the nine maps is a move (N\*) composed with a flip. In all four pairs other isomorphisms are single moves (N\*). So these pairs need no further move, and a flip, as an automorphism of one diagram, does not help to join two pairs.

### Computations and open questions

**34.23 Computations [not refereed, except where stated].** They are not used in the proofs. The referee recomputed Examples 34.10, 34.16 and 34.20, the failure of (T3) in 34.18, and 34.22 with independent programs. For the counts below the programs and logs were audited in ANS-370, ANS-371 and ANS-372, unless stated otherwise; the counts were not repeated. "Census" means the 482 comparisons in rank seven of Remark 32.8. All runs had a time limit of about one minute.

- *Proposition 34.3.* Moves (N\*) with $X\ne\varnothing\ne X'$, comparing the sources of every common member in every two realizations. Census, at most 6 isomorphisms per pair, one direction: 411 moves, 3,454 members with the same source on both sides, 46 with different sources on both sides, none on one side only. Automorphisms of 7,216 random small pairs, at most 12 each: 1,303 moves, 495, 2,324, none. The census moves have shapes T2 and T3a, the random ones T2 only. There are no units in these moves, so Proposition 34.5 was not tested here. The referee checked it on one example with 192 families and a unit map that does not act member by member.
- *Two-sided moves (N\*) in general.* Census, at most 3 isomorphisms per pair, one direction (207 moves), and automorphisms of 32,473 random small pairs, at most 250 families, at most 8 automorphisms each. The table is for shapes T2 and T3a. The first column only says whether the rewritten system passes a cancellation test in which the largest common part of two equivalent families is removed. An answer "no" has a witness; an answer "yes" does not prove condition 4 of Corollary 34.9 to fail.

| passes the test | unique sources | (\*) | single (B′) | census | random |
|---|---|---|---|---|---|
| no | no | no | no | 11 | 152 |
| yes | no | no | no | 0 | 89 |
| yes | yes | no | no | 71 | 18 |
| no | yes | yes | no | 0 | 48 |
| yes | yes | yes | no | 41 | 5 |
| yes | yes | yes | yes | 84 | 28,296 |

 Almost all random moves in the last row have one realization. A further 227 random moves have shapes T3a and T3b; there (\*) fails and the map is a single (B′). The negative answers for (B′) are conclusive for the given map: all units were enumerated, and some group or family that must lie in one unit lies in none.
- *Theorem 34.12.* In the 207 census moves, 55 satisfy (Q), and all of these are single moves (B′); 29 violate (Q) and are single moves (B′). In another run on random small pairs (31,873 pairs) there were 28,284 moves, including 223 with shapes T3a and T3b. Exactly 500 satisfy (Q), all of them single moves (B′). Among those with shapes T2 and T3a, 27,270 violate (Q) and are single moves (B′); with the 223 others the number is 27,493.
- *Construction 34.15.* In filtered attempts on the census (at most 2 isomorphisms per pair, both directions, shapes T2 and T3a, not all pairs reached) it succeeded each time: 654 times for one-sided and 157 times for two-sided moves.
- *Search for isomorphisms that are no single move.* The logs of four runs contain 468 comparisons of pairs of the census, not all 482; they do not identify the pairs, so repetitions are not excluded. At most 30 isomorphisms per pair were taken, in the order of the search (the limit was reached 219 times), in one direction. Of 8,012 maps, 7,984 are single moves (N\*), 18 are not (N\*) but single moves (B′), and none was recognized as a move (R) without being one of these. The other 10 are the map of Example 32.6, a move (R+), and the nine maps of 34.22. The program tried only the largest admissible\* subsets of $X_0$ and $X_0'$; only for the nine maps were all sets tried. (Version 30: replaced by 35.16, item 6.)
- *Condition (T3).* In the 951 presentations of the census, (T1) and (T2) hold for 15 classes $uuuv$. (T3) holds for 13 and fails for 2. For 5 of the 13, $\lbrace G\rbrace$ is a unit; the other 8 are those of 34.22. Among 52,558 random small pairs built with a class $uuuv$ there were 21,532 cases with (T1) and (T2), and (T3) failed in 154 of them.
- *The exchange below $uuuu$ [counts audited from the logs in ANS-373, not repeated; the exception reproduced independently there].* Let $\tau_4$ exchange a member $uuu$ with two members $uu,uu$. The conditions tested were: every class that contains $u$ at least three times is $G=uuuu$; if $G\in R$, every other class of $R$ contains $u$ at most once; every realization has at most one class that contains $u$ at least twice. In the 951 census presentations and 40,941 random small pairs built with a class $uuuu$ there were 34,080 cases. In all of them $\tau_4$ was an order automorphism of $D$ that fixes the realizations. It preserved the equivalence in 33,901 cases and not in 179. In all but one of the 33,901, $\lbrace G\rbrace$ is a unit, so $\tau_4$ is a move (B′). The exception is $W=\lbrace8,9^4,11,14^3,15^2\rbrace$, $y=\lbrace23,29,36,39\rbrace$, with 204 families; there $\tau_4$ is no move (R) for any admissible\* sets. (R+) was not tested.
- *Automorphisms of random small pairs with a class $uuuv$ or $uuuu$ [counts audited from the logs in ANS-373, not repeated].* At most 8 automorphisms per pair, at most 120 families, at most 12 admissible\* sets. Presentations with more than 12 admissible\* sets were skipped; all admissible\* sets were tried for each retained presentation. There were four runs, with about 10,000 pairs. Of the 20,239 sampled automorphism instances, the program recognized 15,427 as single moves (N\*), 1,072 as moves (R) after the (N\*) test failed, and 3,468 after composition with the tested products of flips ($\tau$ and $\tau_4$). The remaining 272 were not recognized by this procedure. This does not prove that they belong to none of these kinds. A second program with the same random seeds reached 10,572 pairs and listed 292 automorphisms that were not recognized by the same procedure; the same limitation applies to them. In 280 of them, for some $u$, the map exchanges $\langle uuu\rangle$ and $\langle uu,uu\rangle$, and both $u^5$ and $u^4$ are classes of realizations. The other 12 (three presentations) map $\langle uuv\rangle$ and $\langle uuw\rangle$ to families with two members, where $uuv$ and $uuw$ are classes of one realization, and another realization has the class $u^4$.

**Open.**

1. *Theorem 34.12 with units.* For moves (R) with units, Proposition 34.5 replaces Proposition 34.3. But (Q) must be stated for members of units, and the closures $\tilde U_\kappa$ of Theorem 33.20 must be formed on both sides; this is not done. Units that do not act member by member have to be allowed, as in Example 29.5. A small example [computation; reproduced independently in ANS-373] is $W=\lbrace3^2,4^2,5^5\rbrace$, $y=\lbrace8,11,20\rbrace$, with the realizations $\lbrace3{\cdot}3{\cdot}5,\ 4{\cdot}4,\ 5^4\rbrace$ and $\lbrace3{\cdot}4{\cdot}4,\ 3{\cdot}5,\ 5^4\rbrace$ and 60 families. One automorphism fixes both realizations, exchanges $4{\cdot}4$ and $3{\cdot}5$, and maps $\langle5^3\rangle$ to $\langle5^2,5^2\rangle$. It is a move (R) with $X=X'=\lbrace3{\cdot}3{\cdot}5,\ 3{\cdot}4{\cdot}4\rbrace$ and the unit $\lbrace5^4\rbrace$, on which it acts as the automorphism of $V_{(4)}$ in 34.21. It is neither a move (N\*) nor a single move (B′). The kernel map violates (Q), since $4{\cdot}4$ and $3{\cdot}5$ are both members of expansions. So this is not a counterexample to a version with units. (Version 30: see Theorem 35.11.)
2. *Partial matches.* Many moves (N\*) that violate (Q) are single moves (B′), and many are not (34.23). A condition that decides this is not known. (Version 30: see Theorem 35.7, and Theorem 35.4 for arbitrary isomorphisms.)
3. *Flips that cannot be removed.* If $\alpha\colon A\to B$ acts below $G$ like a flip composed with a move, but (T3) fails for the flip, then $\alpha$ cannot be corrected by the flip, and the pair $A,B$ might need a new move. No such pair was found in the search of 34.23.
4. *The exchange below $uuuu$.* A statement like Propositions 34.18 and 34.19 for $\tau_4$ is not proved.
5. *Other automorphisms.* The 272 (in the second list 292) automorphisms in the last item of 34.23 are not explained by a proof. Their form suggests that they are again automorphisms of exceptional components of [P5, Theorem 1.2] in several branches: $\langle u^5\rangle$ and, for $u^4$, $\langle u^3,u^2\rangle$ in the 280 cases, and $\langle u^2v,u^2w\rangle$ in the other 12. This has not been proved.
6. *Shapes T3b and T4a* in Theorems 34.8 and 34.12, and Theorem 34.8 for one-sided moves with units, are not treated.
7. Items 1 and 2 of Section 30 remain open.

**Programs.** [`v29/`](../../scripts/general-intervals/v29/README.md), in `author/`: `testL.py` (34.3), `testM.py` (34.10, 34.12, table), `testN.py` (34.15, 34.16), `testO.py` (search), `testP.py`, `testP2.py` (34.22), `testT.py` (34.18, 34.20), `testF4.py` ($\tau_4$), `testR.py`, `testR2.py` (automorphisms), `exV.py` (the example in Open, item 1). They use `lib.py`, `moveN.py` and `combo.py` of Section 31. The referee's programs are in `referee/`.

## Criteria for single moves (B′) and (R) (supplement to paper 6, version 30; Question 9.35)

**Status.** Everything here was produced by AI systems. No human has checked any of it, and nothing here is formalized in Lean. Unless stated otherwise, statements, proofs and programs are by Anthropic Claude, and the referee was a system of a different model family (OpenAI Codex), in reports [`ANS-374`](../../reviews/ANS-374-codex-moveO.md), [`ANS-375`](../../reviews/ANS-375-codex-moveP.md) and [`ANS-376`](../../reviews/ANS-376-codex-moveQ.md). Due to Codex are: the proof of Lemma 35.2 given here, the example in 35.6 and Example 35.9(2) (ANS-376, Section 2; ANS-375, Section 5), Example 35.13 (ANS-374, Section 6), and the details in the proofs of 35.7 and 35.11 that are marked there. The label [refereed, ANS-37x] names the report in which the statement and a proof were checked. The text of this section was confirmed in [`ANS-377`](../../reviews/ANS-377-codex-moves35.md), with corrections of wording, which are made. The labels are those of moves.md.

## 35. Criteria for single moves (B′) and (R)

Sections 33 and 34 give sufficient conditions for a move (R) to be a single move (B′). Here is a criterion.

- An arbitrary isomorphism of diagrams is a single move (B′) if and only if two conditions hold for the components of a graph (Theorem 35.4). The components give the smallest units, so units need not be searched. The same criterion, applied to the rewritten systems, decides whether the isomorphism is a move (R) with given sets $X,X'$ (Theorem 35.5).
- For moves (N\*) with shapes T2 and T3a the components can be described explicitly (Theorem 35.7). This answers item 2 of the open questions of Section 34 for the given map.
- For moves (R) with units and expansions on both sides, there is a sufficient condition that generalizes Theorems 33.20 and 34.12 (Theorem 35.11), and one of its two hypotheses cannot be dropped (Example 35.12).
- The conclusion of Theorem 33.20 is false for shape T3b (Example 35.14), and it holds for shape T4a if there are no units (Theorem 35.15). See the open questions 2 and 3 of Section 33.

Question 9.35 remains open. No pair of presentations is known that needs a move (R). (Version 31: such a pair is given in Example 37.3, for chains of reduced sum-free presentations; see Theorem 37.4. Question 9.35 remains open.)

**35.1 Conventions.** Those of 33.1 and 34.1. $A=(W,y)$ and $B=(W',y')$ are reduced and sum-free, $D,D'$ are their sets of families and $M,M'$ their sets of groups. "$\alpha$ is a single move (B′)" means that the given map $\alpha$ itself is the map of one move (B′), not only that some move (B′) joins $A$ and $B$.

**Lemma 35.2 [refereed, ANS-375, ANS-376].** A nonempty submultiset of a unit that satisfies (U1) is a unit.

*Proof.* Let $V\subseteq U$, where $U$ is a unit and $V\ne\varnothing$ satisfies (U1). By (U1) no class of $U-V$ overlaps a class of $V$, so $U|_V=V$. Also $(f|_U)|_V=f|_V$ for every family $f$. Let $f\approx h$ be not realizations. By (U2) for $U$, $f|_U=h|_U$, or both are $\varnothing$ or $U$. So $f|_V=h|_V$, or both are $\varnothing$ or $V$. $\square$

### The pair graph

**35.3 Definition.** Let $\alpha\colon D\to D'$ be an isomorphism of diagrams. The atoms of $D$ are the families $\langle p\rangle$ with a pair $p$, so $\alpha$ gives a bijection $\pi$ of the pairs in $M$ and in $M'$. The *pair graph* of $\alpha$ is the bipartite graph whose vertices are the groups that are classes of some realization of $A$, on one side, and of $B$, on the other. A class $E$ of $A$ and a class $F$ of $B$ are joined if $\pi(p)\subseteq F$ for some pair $p\subseteq E$. For a connected component $\kappa$ let $V_\kappa(R)$ be the multiset of the classes of $R$ that belong to $\kappa$, and define $V'_\kappa(R')$ in the same way.

- (1) If two classes of realizations of $A$ overlap, they are in the same component: a common pair $p$ gives $\pi(p)\subseteq F$ for some class $F$, which is joined to both. The same holds in $B$.

A group $g$ is *bad* if $\alpha\langle g\rangle$, or $\alpha^{-1}\langle g\rangle$ for $g\in M'$, is not simple. By (1), all classes that contain a given bad group are in one component. A component is *bad* if some class in it contains a bad group.

**Theorem 35.4 [refereed, ANS-376].** $\alpha$ is a single move (B′) if and only if every bad component $\kappa$ satisfies

1. (occurrence) $V_\kappa(R)$ is the same multiset $V_\kappa$ for all realizations $R$ of $A$ for which it is not empty;
2. $V_\kappa$ satisfies (U2) in $A$.

Then $V'_\kappa(\alpha(R))=\alpha(V_\kappa)=:V'_\kappa$ for these $R$, the pairs $V_\kappa\leftrightarrow V'_\kappa$ of the bad components are a system of units for $\alpha$, and in every system of units for $\alpha$ each $V_\kappa$ is contained in one of the units.

*Proof.* *Restrictions.* Let $\kappa$ be any component, $R$ a realization, $R'=\alpha(R)$, $V=V_\kappa(R)$ and $V'=V'_\kappa(R')$. By (1), no class of $V$ overlaps a class of $R-V$. So ${\downarrow}R={\downarrow}V\times{\downarrow}(R-V)$ by [P5, Theorem 2.2], and every pair below $R$ lies below exactly one of the factors. So ${\downarrow}V$ consists of the $f\preceq R$ all of whose pairs (the pairs contained in members of $f$) are contained in classes of $V$, since every member of $f$ contains a pair, and for $f\preceq R$, $f|_V$ is the largest such family below $f$. The same holds for $V'$. A pair $p$ below $R$ is contained in a class of $V$ if and only if $\pi(p)$ is contained in a class of $V'$, by the definition of the graph. So $\alpha$ maps ${\downarrow}V$ onto ${\downarrow}V'$, and

- (2) $\alpha(V)=V'$ and $\alpha(f)|_{V'}=\alpha(f|_V)$ for $f\preceq R$.

In particular occurrence for $V_\kappa$ in $A$ gives occurrence in $B$.

*Sufficiency.* Let 1 and 2 hold for the bad components. If a class $C$ of $R$ overlaps a class of $V_\kappa$, then $C\in\kappa$ by (1), so $V_\kappa(R)\ne\varnothing$, and $V_\kappa(R)=V_\kappa$ contains all classes of $R$ in $\kappa$. This is (U1). So $V_\kappa$ is a unit. $V'_\kappa$ satisfies (U1) in the same way, and (U2) because of (2): equivalent families of $B$ that are not realizations have equivalent preimages, to which (U2) for $V_\kappa$ applies. (If $f\in D$ is below no realization that contains $V_\kappa$, then $f|_{V_\kappa}=\varnothing$ by (U1), and the same holds for $\alpha(f)$.) Classes in different components do not overlap, by (1). Let $M^K$ and $M'^K$ be the sets of groups in no class of a $V_\kappa$ or $V'_\kappa$, $\kappa$ bad. They contain no bad group. For $q\in M^K$ let $\alpha\langle q\rangle=\langle\psi(q)\rangle$; the pairs of $q$ are in components that are not bad, so $\psi(q)\in M'^K$. With the inverse, $\psi\colon M^K\to M'^K$ is a bijection. Let $R^K$ be the family of the classes of $R$ in no bad component. All groups contained in its classes are in $M^K$. By (2) for all bad components, $\alpha$ maps ${\downarrow}R^K$ onto ${\downarrow}R'^K$, and by Lemma 26.1 it acts there as $\psi$, member by member. With the product decomposition, $\alpha(f)=\psi(f^K)+\sum_\kappa\alpha(f|_{V_\kappa})$ for all $f\preceq R$. This is the formula of Definition 19.2, and it gives (b). (a): if $T\in M^K$ is contained in a class of $R^K$, then $\sum D_i\subseteq T$ means $\lbrace D_1,\ldots,D_r\rbrace\preceq\langle T\rangle$, and $\alpha$ acts as $\psi$ on ${\downarrow}\langle T\rangle$; the converse uses $\alpha^{-1}$. (c) holds because $\alpha$ is an isomorphism of diagrams.

*Necessity.* Let $\alpha$ be a move (B′) with units $U_j,U'_j$. *Claim:* if a class $E\in\kappa$ belongs to $U_j$ (or $U'_j$), then every class in $\kappa$ belongs to $U_j$ or $U'_j$. Let $E\in U_j$ and $\pi(p)\subseteq F$ with $p\subseteq E$. Then $\langle p\rangle\preceq U_j$, so $\pi(p)$ is contained in a class of $U'_j$, and $F$ overlaps it. By (U1), $F\in U'_j$. The step from $B$ to $A$ is the same. Now let $\kappa$ be bad, and let $g\in M$ be a bad group in a class $E\in\kappa$. Since $\alpha\langle g\rangle$ is not simple, $g$ is not a kernel group, so it is contained in a class of some $U=U_j$, which $E$ overlaps, and $E\in U$ by (U1). For a bad group of $M'$ use $\alpha^{-1}$. By the claim all classes of $A$ in $\kappa$ belong to $U$. If $V_\kappa(R)\ne\varnothing$, then $U\subseteq R$, and $U$ contains all copies of its classes in $R$, by (U1). So $V_\kappa(R)$ is the multiset of the classes of $U$ in $\kappa$, which is 1, and $V_\kappa\subseteq U$ satisfies (U1) by (1). By Lemma 35.2, it satisfies (U2). $\square$

**Theorem 35.5 (moves (R)) [refereed, ANS-376].** Let $X,X'$ be admissible\* for $A$ and $B$, all four shapes allowed. $\alpha$ is the map of a move (R) with the sets $X,X'$ if and only if $\Theta=e_{X'}\circ\alpha\circ e_X^{-1}\colon e_X(D)\to e_{X'}(D')$ satisfies the condition of Theorem 35.4 for the rewritten systems, that is, with the members of the $e_X(R)$ and $e_{X'}(R')$ in place of classes, and with groups and equivalence of the rewritten systems.

*Proof.* $e_X$ maps ${\downarrow}R$ isomorphically onto ${\downarrow}e_X(R)$ (Lemma 25.5, Proposition 29.1). So $\Theta$ is an order isomorphism that maps rewritten realizations to rewritten realizations and preserves and reflects the equivalence. The proof of Theorem 35.4 uses about the two systems only that they are the lower sets of finitely many families, that the realizations form a class of their own, and the equivalence; [P5, Theorem 2.2], Lemma 26.1 and Lemma 35.2 hold for them without change. Neither fact (E) nor additivity of the equivalence is used. In the necessity part $\Theta$ is given by the formula $\Phi$ of Definition 29.2. In the sufficiency part ($\mathrm c_{\mathrm{full}}$) holds because $\Theta$ preserves and reflects the equivalence. $\square$

**35.6 Consequences [items 1 and 2 refereed, ANS-376].**

1. For a fixed isomorphism $\alpha$ and fixed admissible\* sets $X,X'$, there is a canonical smallest system of units for the rewritten map, whenever there is any system. The sets must be fixed: for $A=(\lbrace1^2,3\rbrace,\lbrace5\rbrace)$, $B=(\lbrace1^3,3\rbrace,\lbrace2,4\rbrace)$ and the isomorphism that fixes $1{\cdot}1$ and $1{\cdot}3$ and maps $\langle1{\cdot}1{\cdot}3\rangle$ to $\langle1{\cdot}1,1{\cdot}3\rangle$, the canonical smallest unit system is empty if $X=\lbrace1{\cdot}1{\cdot}3\rbrace$, $X'=\varnothing$, whereas for $X=X'=\varnothing$ it consists of the whole realizations.
2. Whether an isomorphism is a move (R) is decided by running through the finitely many pairs of admissible\* sets; the units need not be searched.
3. Theorem 35.4 is about the given map. Whether two presentations are joined by a single move (B′) or (R) is decided by applying it to all isomorphisms of the diagrams.

### Moves (N\*) with partial matches

In this case the bad components of Theorem 35.4 have an explicit form. Let $\alpha\colon A\to B$ be a move (N\*) with the canonical sets $X=X_0$, $X'=X_0'$ (Theorem 26.2, Lemma 26.4), of shapes T2 and T3a. The *match graph* has the vertices $X\sqcup X'$ (a group in both sets gives two vertices); $g\in X$ and $g'\in X'$ are joined if $\psi$ maps a member of $\varepsilon(g)$ to a member of $\varepsilon(g')$. For a connected component $\kappa$ let

- $\tilde U_\kappa$ consist of the $g\in X\cap\kappa$ and of the $\psi^{-1}(p')$, with multiplicity, for the members $p'$ of the $\varepsilon(g')$, $g'\in X'\cap\kappa$, for which $\psi^{-1}(p')$ is not a member of an expansion for $X$;
- $\tilde V_\kappa$ consist of the $g'\in X'\cap\kappa$ and of the $\psi(p)$, with multiplicity, for the members $p$ of the $\varepsilon(g)$, $g\in X\cap\kappa$, for which $\psi(p)$ is not a member of an expansion for $X'$.

**Theorem 35.7 [refereed, ANS-375].** $\alpha$ itself is a single move (B′) if and only if

1. (\*) holds for every $g\in X$ and every $g'\in X'$, and
2. every $\tilde U_\kappa$ satisfies (U2) in $A$.

If it is, the $\tilde U_\kappa\leftrightarrow\tilde V_\kappa$ are units for it. For every component $\kappa$, every presentation of $\alpha$ as a move (B′) has a pair of units $V_i\leftrightarrow V'_i$ with $\tilde U_\kappa\subseteq V_i$ and $\tilde V_\kappa\subseteq V'_i$. Condition 2 holds automatically for a component without an edge.

*Proof.* As in Section 33, every $g\in X$ is a class of a realization, and every pair contained in $g$ is a member of $\varepsilon(g)$; likewise for $X'$. There are no units, so all groups of the rewritten systems are kernel groups, and $\psi$ maps pairs that are members to pairs.

*Preparation, assuming (\*) on both sides.*

(i) *Sources are unique.* Let $m$ have the sources $s\ne s'$. One of them, say $s$, is in $X$. Then $m$ is a pair contained in $s$ and in the class $s'\ne s$, so $s'$ overlaps $s$, against (\*). So different groups in $X$ have no common member of their expansions. The same holds for $X'$.

(ii) *Multiplicities.* Let $p\in\varepsilon(g)$ and $\psi(p)\in\varepsilon(g')$, and let $g\in S$. Then $\psi(p)$ is a member of $e_{X'}(S')$, and by (i) its source is $g'$, so $g'\in S'$ (this order of the argument is from ANS-375). By (i) and (A), the number of copies of $p$ in $e_X(S)$ is its multiplicity in $\varepsilon(g)$, and that of $\psi(p)$ in $e_{X'}(S')$ is its multiplicity in $\varepsilon(g')$. These are equal by (b). If both are 2, then $\psi(\varepsilon(g))=\varepsilon(g')$ and $\alpha\langle g\rangle=\langle g'\rangle$, against $g\in X_0$. So both are 1. Hence groups of shape T3a have no edge.

(iii) *The pairs of a component.* Let $K_\kappa$ be the multiset $e_X(\tilde U_\kappa)$; it consists of pairs. By (i) and (ii), $\psi(K_\kappa)=e_{X'}(\tilde V_\kappa)$. Different components have no common pair. A pair $\psi^{-1}(p')$ in $\tilde U_\kappa$ is not a member of an expansion, so it is a class of every realization $S$ with $g'\in S'$.

(iv) *Occurrence.* If $g$ and $g'$ are joined by $p$, then $g\in S$ if and only if $p\in e_X(S)$, if and only if $\psi(p)\in e_{X'}(S')$, if and only if $g'\in S'$, by (i) and (b). So all vertices of $\kappa$ occur in the same realizations, and there $\tilde U_\kappa\subseteq S$ and $\tilde V_\kappa\subseteq S'$.

(v) *(U1) for $\tilde U_\kappa$.* Let a class $C$ of $S$ overlap a class $E$ of $\tilde U_\kappa$. If $E=g\in X$, then $C=g$ by (\*). Otherwise $E=\psi^{-1}(p')$ is a pair with $p'\in\varepsilon(g')$, and $E\subseteq C$. $C\in X$ is impossible by (\*), since $E$ is a class of a realization and $E\ne C$. So $C$ is a member of $e_X(S)$, and $\psi(C)\supseteq p'$ by (a). The source of $\psi(C)$ in $S'$ contains $p'$, so it overlaps $g'$ and is $g'$ by (\*). So $\psi(C)$ is a member of $\varepsilon(g')$, a pair, and $\psi(C)=p'$, $C=E$. In both cases a vertex of $\kappa$ occurs, so $\tilde U_\kappa\subseteq S$ by (iv). Further copies are excluded as follows (ANS-375). All copies of $p'$ in $e_{X'}(S')$ have the source $g'$, which occurs once by (A). So their number is the multiplicity of $p'$ in $\varepsilon(g')$, which may be 2, and by (b) it is the number of copies of $E$ in $S$. All of them are in $\tilde U_\kappa$. In the same way $\tilde V_\kappa$ satisfies (U1) in $B$.

(vi) *Restrictions.* For $f\in D$, $\alpha(f)|_{\tilde V_\kappa}=\alpha(f|_{\tilde U_\kappa})$. Let $P_\kappa$ be the set of pairs in $K_\kappa$. The groups contained in a class of $\tilde U_\kappa$ are the $g\in X\cap\kappa$ and the pairs in $P_\kappa$. A member of $e_X(f)$ is in $P_\kappa$ if and only if it comes from a member of $f|_{\tilde U_\kappa}$: if it comes from $g_1\in X$, then by (i) $g_1\in\kappa$, because the pairs $\psi^{-1}(p')$ in $\tilde U_\kappa$ are in no expansion. So $e_X(f|_{\tilde U_\kappa})$ is the part of $e_X(f)$ in $P_\kappa$. The same holds in $B$ with $\psi(P_\kappa)$. Since $e_{X'}(\alpha(f))=\psi(e_X(f))$, the families $e_{X'}(\alpha(f)|_{\tilde V_\kappa})$ and $e_{X'}(\alpha(f|_{\tilde U_\kappa}))$ are both the part of $\psi(e_X(f))$ in $\psi(P_\kappa)$. $e_{X'}$ is injective (Lemma 25.4).

*Sufficiency.* Assume 1 and 2. By (v), $\tilde U_\kappa$ is a unit of $A$. By (vi), $\alpha$ restricts to an order isomorphism $a_\kappa\colon{\downarrow}\tilde U_\kappa\to{\downarrow}\tilde V_\kappa$, and (U2) for $\tilde U_\kappa$ gives (U2) for $\tilde V_\kappa$, since $\alpha$ preserves and reflects the equivalence and realizations. Classes of different $\tilde U_\kappa$ do not overlap: a common pair would be in two sets $P_\kappa$. The groups of $A$ in no class of a $\tilde U_\kappa$ are the groups not in $X$ and in no $P_\kappa$. $\psi$ maps them bijectively to the corresponding groups of $B$, and (a) is inherited. The parts of $e_{X'}(\alpha(f))$ in the $\psi(P_\kappa)$ belong to the restrictions in (vi), and its other members are not in an expansion, so they are members of $\alpha(f)$, the images under $\psi$ of the other members of $f$. This is the formula of Definition 19.2. (b) and (c) hold because $\alpha$ is an isomorphism of diagrams.

*Necessity.* Let $\alpha$ be a move (B′) with units $V_i$ and images $V'_i$. Let $g\in X$. The image of $\langle g\rangle$ is not simple, so $g$ is not a kernel group and is contained in a class of some $V=V_i$. For a realization $S\ni g$, (U1) gives $V\subseteq S$ and $g\in V$. Let a class $C\ne g$ of $R_0$ overlap $g$. By (U1), $V\subseteq R_0$. So $g$ and $C$ are classes of the same realization, against (A) ($C$ shares a pair with $g$, and for shape T3a this pair is $uu$). So (\*) holds for $X$, and for $X'$ by symmetry. So (i)–(vi) hold.

Let $g\in V$ and let $g'$ be joined to $g$ by $p$. Then $\alpha\langle g\rangle$ is a family below $V'$, so its member $\psi(p)$ is contained in a class of $V'$. For $S\ni g$ we have $g'\in S'$, and $g'$ overlaps this class, so $g'\in V'$ by (U1). (Here $\alpha\langle g\rangle=\psi(\varepsilon(g))$: its two members are not decoded, because $g\in X_0$.) The same holds from $B$ to $A$. So all vertices of $\kappa$ lie in $V$ or $V'$. If $w=\psi^{-1}(p')$ is a pair in $\tilde U_\kappa$, with $p'\in\varepsilon(g')$, then $w\in\alpha^{-1}\langle g'\rangle$ is contained in a class of $V$, and $w$ is a class of each $S$ with $V\subseteq S$, so $w\in V$. By (U1), $V$ contains all copies, so $\tilde U_\kappa\subseteq V$. If $\kappa$ contains no vertex in $X$, start on the side of $B$. Finally, let $f\approx h$ be not realizations. By (U2) for $V$, $f|_V=h|_V$, or both are $\varnothing$ or $V$. The groups contained in classes of $\tilde U_\kappa$ are contained in classes of $V$, so $f|_{\tilde U_\kappa}=(f|_V)|_{\tilde U_\kappa}$. So the restrictions to $\tilde U_\kappa$ are equal, or both are $\varnothing$ or $V|_{\tilde U_\kappa}$, which is $\tilde U_\kappa$ by (U1). This is (U2) for $\tilde U_\kappa$.

*Components without an edge.* Then $\kappa=\lbrace g\rbrace$ or $\kappa=\lbrace g'\rbrace$. In the first case $\tilde V_\kappa=\psi(\varepsilon(g))$ consists of pairs, so it is a unit by (v) and Lemma 33.17, and (vi) gives (U2) for $\tilde U_\kappa$. In the second case $\tilde U_\kappa$ consists of pairs. $\square$

**35.8 The shape of the match graph [refereed, ANS-375].** By (i), (ii) and since a group of shape T2 has two pairs, every vertex has at most two neighbours. So, if (\*) holds on both sides, the components are single vertices, paths and cycles, and T3a occurs only as a single vertex. In Example 34.10 the component is a cycle with two groups on each side.

**Example 35.9 (the graph does not decide (U2)) [refereed, ANS-375].** (1) Let $W=\lbrace5^2,7^3,9^2,11\rbrace$, $y=\lbrace18,21^2\rbrace$, with the realizations $\lbrace5{\cdot}5{\cdot}11,\ 7{\cdot}7{\cdot}7,\ 9{\cdot}9\rbrace$ and $\lbrace5{\cdot}7{\cdot}9,\ 5{\cdot}7{\cdot}9,\ 7{\cdot}11\rbrace$ and 53 families. Exchange $5{\cdot}11$ and $9{\cdot}9$, and fix the other groups; this is a move (N\*) with $X=X'=\lbrace5{\cdot}5{\cdot}11\rbrace$. (\*) holds. The only match is $5{\cdot}5\mapsto5{\cdot}5$, and $\tilde U_\kappa=\tilde V_\kappa=\lbrace5{\cdot}5{\cdot}11,\ 9{\cdot}9\rbrace$. The families
$$\lbrace5{\cdot}11,\ 7{\cdot}7{\cdot}7,\ 9{\cdot}9\rbrace\approx\lbrace5{\cdot}7{\cdot}9,\ 7{\cdot}9,\ 7{\cdot}11\rbrace$$
have the sums $16,18,21$ and the single element $5$. Their restrictions to $\tilde U_\kappa$ are $\lbrace5{\cdot}11,9{\cdot}9\rbrace$ and $\varnothing$. So (U2) fails, and the map is not a single move (B′): one partial match can be enough.

(2) Let $W=\lbrace3,7,12^4,13\rbrace$, $y=\lbrace19,25,27\rbrace$, with the only realization $\lbrace3{\cdot}12{\cdot}12,\ 7{\cdot}12,\ 12{\cdot}13\rbrace$ and 16 families. Take $X=X'=\lbrace3{\cdot}12{\cdot}12\rbrace$, exchange $3{\cdot}12$ and $12{\cdot}13$, and fix the other groups of the rewritten system. The match graph is the same as in (1): one vertex of shape T2 on each side and one edge. Here $\tilde U_\kappa=\lbrace3{\cdot}12{\cdot}12,\ 12{\cdot}13\rbrace$. Different families have different contents, so equivalent families are equal, (U2) holds, and the map is a single move (B′).

### Moves (R) with units and expansions on both sides

**35.10 Condition (Q$_U$).** Let $\alpha$ be a move (R) with sets $X,X'$ of shapes T2 and T3a. Say that a unit $U_j$ *meets $X$* if one of its members is (as a group) a member of an expansion $\varepsilon(g)$, $g\in X$; likewise $U'_j$ meets $X'$.

- (Q$_U$i) No kernel group that is a member of an expansion for $X$ is mapped by $\psi$ to a member of an expansion for $X'$.
- (Q$_U$ii) There is no $j$ such that $U_j$ meets $X$ and $U'_j$ meets $X'$.

Both parts are symmetric. Without units, (Q$_U$) is the condition (Q) of Theorem 34.12; for $X'=\varnothing$ it is empty.

**Theorem 35.11 [refereed, ANS-374].** Let $\alpha\colon A\to B$ be a move (R) with $X,X'$ of shapes T2 and T3a that satisfies (Q$_U$). Then

1. every member of every $e_X(R)$ has the same source in all realizations in which it occurs, and likewise for $X'$; in particular different groups in $X$ do not overlap, and likewise in $X'$;
2. (\*) holds for every $g\in X$ and every $g'\in X'$;
3. $\alpha$ itself is a single move (B′), with the units described in Step 3 below.

This contains Theorem 34.12 (no units) and Theorem 33.20 ($X'=\varnothing$). The unit maps need not act member by member.

*Proof.* Every $g\in X$ is a class of a realization, by (N2) and the shapes, and every pair contained in $g$ is a member of $\varepsilon(g)$. A member of a rewritten realization is not in $X$ (Lemma 25.5). A member that is not a member of an expansion has itself as source, so it is a class of every realization in which it occurs.

*Step 1 (sources).* Let $m$ be a member of $e_X(R)$ and of $e_X(S)$ with different sources. Then $m$ is a member of an expansion for $X$. If $m$ is a kernel group, Proposition 34.3 gives different sources for $\psi(m)$ in $R'$ and $S'$; so $\psi(m)$ is a member of an expansion for $X'$, against (Q$_U$i). Otherwise $m$ lies in a unit $U_j$, which meets $X$, and $U_j\subseteq e_X(R),e_X(S)$ by (U1). By Proposition 34.5 (which allows unit maps that do not act member by member), some member of $U'_j$ has different sources in $R'$ and $S'$, so it is a member of an expansion for $X'$, and $U'_j$ meets $X'$, against (Q$_U$ii). The side of $B$ is the same, since $\alpha^{-1}$ is a move (R) with (Q$_U$). Two different $g,g_1\in X$ that overlap would have a common pair, a member of both expansions with two sources.

*Step 2 ((\*)).* Let $g\in X$ be a class of $R_2$, and let a class $C\ne g$ of $R_0$ overlap $g$. By (A), $g\notin R_0$, and by Step 1

(1) no member of $\varepsilon(g)$ is a member of $e_X(R_0)$.

$C$ contains a pair $h\in\varepsilon(g)=\lbrace h,\bar h\rbrace$. If $C\in X$, then $h\in\varepsilon(C)$ has the sources $g$ and $C$, against Step 1. So $C$ is a member of $e_X(R_0)$, and $h\subsetneq C$ by (1).

$C$ is a kernel group: otherwise $C$ lies in a unit $U$; $h\in e_X(R_2)$ overlaps $C$, so $U\subseteq e_X(R_2)$ by (U1), and $C$ is a member of $e_X(R_2)$ with source $C$, a class of $R_2$ that overlaps $g$, against (A). $h$ is a kernel group: otherwise $h$ lies in a member of a unit $U$, the member $C$ of $e_X(R_0)$ overlaps it, so $C\in U\subseteq e_X(R_0)$ by (U1), and $C$ would not be a kernel group.

Put $T=\psi(C)$, $H=\psi(h)$. By (a), $H\subsetneq T$; $H$ is a pair by Lemma 33.2 (3). $T$ is a member of $e_{X'}(R'_0)$ with at least three elements, so it is not a member of an expansion and is a class of $R'_0$. $H$ is a member of $e_{X'}(R'_2)$, not a member of an expansion by (Q$_U$i), so a class of $R'_2$. $H$ is not a member of $e_{X'}(R'_0)$: it is a kernel group, so by (b) this would give $h\in e_X(R_0)$, against (1). Lemma 33.5 gives a class $D\ne T$ of $R'_0$ and the realization $S'=R'_0-\lbrace T,D\rbrace+\lbrace H,E\rbrace$, $E=D+(T-H)\supsetneq D$, with $\lvert E\rvert=\lvert D\rvert+\lvert T\rvert-2\ge3$. Write $\hat D$ for $\lbrace D\rbrace$ or $\varepsilon(D)$, and $\hat E$ likewise. Then
$$e_{X'}(R'_0)=Z'+\lbrace T\rbrace+\hat D_0,\qquad e_{X'}(S')=Z'+\lbrace H\rbrace+\hat E_0,$$
where $\hat D_0,\hat E_0$ are $\hat D,\hat E$ with their common members removed. If $E\notin X'$, then $\hat E_0=\lbrace E\rbrace$. If $E\in X'$, then $\lvert E\rvert=3$, so $D$ is a pair, $D\notin X'$, $D\in\varepsilon(E)$, and $\hat D_0=\varnothing$, $\hat E_0=\lbrace e\rbrace$ with the other pair $e$ of $\varepsilon(E)$.

*Units of the two families.* A unit $U'$ contained in exactly one of them has, by (U1), no member that overlaps or occurs in the other. If $U'\subseteq e_{X'}(R'_0)$, its members lie in $\lbrace T\rbrace+\hat D_0$; $T$ is a kernel group, and the members of $\hat D_0$ are groups contained in $D$, which overlap $E$ (if $E\notin X'$; and $\hat D_0=\varnothing$ otherwise). So there is no such unit. If $U'\subseteq e_{X'}(S')$, its members lie in $\lbrace H\rbrace+\hat E_0$; $H$ is a kernel group, $E$ overlaps $D$ or a member of $\varepsilon(D)$, so $E\notin X'$ is impossible, and $U'=\lbrace e\rbrace$ with $E\in X'$. A unit contained in both contains, by (U1), all copies of its members in both families, so it contains none of $T,H$ and of the members of $\hat D_0,\hat E_0$, whose multiplicities differ. So, applying $\Phi^{-1}$ (the common units and the kernel groups of $Z'$ contribute the same family to both),
$$e_X(S)=Z+\lbrace h\rbrace+\Phi^{-1}(\hat E_0),\qquad e_X(R_0)=Z+\lbrace C\rbrace+\Phi^{-1}(\hat D_0),$$
where $\Phi^{-1}(\lbrace e\rbrace)$ is $\lbrace\psi^{-1}(e)\rbrace$ if $e$ is a kernel group, and the image of the unit $\lbrace e\rbrace$ under the inverse unit map otherwise, a single pair by Lemma 33.2 (2).

*End of Step 2.* The source of $h$ in $S$ is $g$ (Step 1), so $g\in S$ and $\varepsilon(g)$ is contained in $e_X(S)$; for T3a this is two copies of $uu$. By (1), $Z\subseteq e_X(R_0)$ contains neither $h$ nor $\bar h$. So $\bar h$ is a member of $\Phi^{-1}(\hat E_0)$. If $E\notin X'$, this is $\psi^{-1}(E)$, a kernel group that is not a pair (Lemma 33.2 (3) for $\alpha^{-1}$, as $E$ is not a pair). If $E\in X'$, then either $\bar h$ is a kernel group with $\psi(\bar h)=e\in\varepsilon(E)$, against (Q$_U$i), or $\lbrace\bar h\rbrace$ is a unit that meets $X$ with image $\lbrace e\rbrace$, which meets $X'$, against (Q$_U$ii). The side of $B$ follows by symmetry.

*Step 3 (the units).* Take the graph whose vertices are the groups in $X$ and in $X'$ (a group in both sets gives two vertices) and the indices $j$, and join $g\in X$ with $j$ if $U_j$ contains a member of $\varepsilon(g)$, and $g'\in X'$ with $j$ if $U'_j$ contains a member of $\varepsilon(g')$. By (Q$_U$ii), every $j$ is joined to vertices of at most one side, so every connected component $\kappa$ that contains a vertex in $X\cup X'$ contains vertices of one side only. Let $\kappa$ have vertices in $X$ (the other case follows by applying the argument to $\alpha^{-1}$). Put

- $\tilde U_\kappa$: the $g\in X\cap\kappa$, and the members of the $U_j$, $j\in\kappa$, that are not members of an expansion;
- $\tilde V_\kappa$: the $U'_j$, $j\in\kappa$, and the $\psi(p)$ for the kernel groups $p$ (with multiplicity) among the members of the $\varepsilon(g)$, $g\in X\cap\kappa$.

No member of a $U'_j$, $j\in\kappa$, is a member of an expansion for $X'$ (by (Q$_U$ii)), and no $\psi(p)$ is (by (Q$_U$i)). So $\tilde V_\kappa$ consists of classes of realizations of $B$, and no decoding is involved. The proof that $\tilde U_\kappa\leftrightarrow\tilde V_\kappa$ is a pair of units is that of Theorem 33.20, Steps 1–6, with the following changes. Step 1 (occurrence) uses Step 1 above in place of Lemma 33.12. Step 2 ((U1) in $A$) uses (\*) from Step 2. In Step 3 ((U1) in $B$), a class $T'$ of $S'$ that overlaps a class $P$ of $\tilde V_\kappa$ is not in $X'$: $P$ is a class of a realization and not in $X'$, so this would contradict (\*) for $T'$. Then $T'$ is a member of $e_{X'}(S')$ and the argument of 33.20 applies; for $P=\psi(p)$, $T'$ is a kernel group (a unit containing $T'$ would contain $\psi(p)$ by (U1)), $T'=\psi(C)$ with $C\supseteq p$, the source of $C$ overlaps $g$ and is $g$ by (\*), so $C=p$. Step 4 is Lemma 33.17 with the unit blocks $U'_j$ and the pair blocks of the $\psi(p)$. For this the $U'_j$, $j\in\kappa$, must be units of $B$ itself (ANS-374): their members are classes not in $X'$ and overlap no $g'\in X'$, by (\*). So $e_{X'}(f')|_{U'_j}=f'|_{U'_j}$ for all $f'\in D'$, and (U1) and (U2) carry over from the rewritten system. In Step 5 one more point is needed: decoding by $c_{X'}$ does not touch a member $m$ of $\Phi(e_X(f))$ that lies in a class $P$ of $\tilde V_\kappa$. Indeed, if $m$ belonged to a submultiset $\varepsilon(g')$ that is decoded, then $m\subseteq g'$ by Lemma 25.4, so the class $P\ne g'$ would overlap $g'$, against (\*) for $g'$. For the same reason no decoded $g'$ lies in a class of $\tilde V_\kappa$. So decoding neither removes a member from the restriction to $\tilde V_\kappa$ nor adds one.

The remaining units $U_j$ (in no component with a vertex in $X\cup X'$) have no member in an expansion on either side. Their members are classes, they overlap no $g\in X$ by (\*), so $e_X(f)|_{U_j}=f|_{U_j}$, and $U_j\leftrightarrow U'_j$ are units of $A$ and $B$ as in Theorem 33.20, Step 7.

*Step 4 (the move).* Classes of different new units do not overlap: two groups in $X$ by Step 1; $g\in X$ and a class of a realization by (\*); members of different old units by definition; a kernel pair and a member of a unit because kernel groups lie in no member of a unit; $\psi^{-1}$ of kernel members of $\varepsilon(g'_1)$ and $\varepsilon(g'_2)$, $g'_1\ne g'_2$, by Step 1 for $X'$. A group $q$ of $A$ in no class of a new unit is not in $X$, lies in a member of a rewritten realization, and lies in no member of an old unit (each old unit belongs to a component or is itself a new unit). So $q$ is an old kernel group, not a member of an expansion for $X$ and not $\psi^{-1}$ of a member of an expansion for $X'$. Then $\psi(q)$ lies in no class of a new unit of $B$: not in a member of a unit (it is a kernel group); not in a $\psi(p)$ (then $q\subseteq p\subseteq g$); not in a $g'\in X'$ (a group of the rewritten system contained in $g'$ is a pair in $\varepsilon(g')$). With the same argument for $\alpha^{-1}$, $\psi$ restricts to a bijection of the new kernel groups, and (a) is inherited. For such $q$, $\alpha$ maps the member $q$ to $\psi(q)$, which no decoding touches. With Step 5 for every component, $\alpha$ is given by the formula of Definition 19.2. This gives (b), and (c) holds because $\alpha$ is an isomorphism of diagrams. $\square$

**Example 35.12 ((Q$_U$ii) cannot be dropped) [refereed, ANS-374, ANS-375].** Take the map $\alpha$ of Example 34.10: $W=\lbrace2^3,7^2,12\rbrace$, $y=\lbrace16,16\rbrace$, $X=X'=\lbrace2{\cdot}2{\cdot}12,\ 2{\cdot}7{\cdot}7\rbrace$, with $2{\cdot}2\leftrightarrow2{\cdot}7$. The only rewritten realization is $\lbrace2{\cdot}2,\ 2{\cdot}12,\ 2{\cdot}7,\ 7{\cdot}7\rbrace$, four different pairs, and these are all groups of the rewritten system. Each $\lbrace p\rbrace$ is a unit of it: (U1) holds because different pairs do not overlap, and (U2) because the restriction of a family to $\lbrace p\rbrace$ is $\varnothing$ or $\lbrace p\rbrace$. So $\alpha$ is a move (R) with the units $\lbrace2{\cdot}2\rbrace\leftrightarrow\lbrace2{\cdot}7\rbrace$, $\lbrace2{\cdot}7\rbrace\leftrightarrow\lbrace2{\cdot}2\rbrace$, $\lbrace2{\cdot}12\rbrace\leftrightarrow\lbrace2{\cdot}12\rbrace$, $\lbrace7{\cdot}7\rbrace\leftrightarrow\lbrace7{\cdot}7\rbrace$ and no kernel group; ($\mathrm c_{\mathrm{full}}$) holds because $\alpha$ is an isomorphism of diagrams. (Q$_U$i) holds trivially, (Q$_U$ii) fails, and $\alpha$ is not a single move (B′) (34.10). $\square$

So (Q$_U$i) alone does not imply the conclusion of Theorem 35.11. The referee found the same example independently, with the values $1,3,5$ in place of $2,7,12$ (ANS-374, Section 3). This does not mean that every presentation of a single move (B′) as a move (R) satisfies (Q$_U$ii). The map is also a move (N\*), so it needs no (R).

**Example 35.13 (Theorem 35.11 for a map that is no move (N\*)) [from ANS-374, Section 6; recomputed].** Write $n=10^4$, $m=10^6$, $k=10^8$, and let
$$g=\lbrace1,1,3\rbrace,\quad L=\lbrace100^4\rbrace,\quad S=\lbrace n,3n\rbrace,\quad T=\lbrace m,3m\rbrace,\quad P=\lbrace7,11\rbrace,\quad V=\lbrace m,m+1\rbrace,\quad h=\lbrace k,k,3k\rbrace .$$
Let $A$ and $B$ have the contents and sums of $\lbrace g,L,S,T\rbrace$ and $\lbrace P,L,V,h\rbrace$. These are their only realizations, and both have 80 families. Take $X=\lbrace g\rbrace$, $X'=\lbrace h\rbrace$, the kernel map $1{\cdot}3\mapsto V$, $S\mapsto k{\cdot}k$, $T\mapsto k{\cdot}3k$, and the unit pair $\lbrace1{\cdot}1,L\rbrace\leftrightarrow\lbrace P,L\rbrace$, whose map sends $1{\cdot}1$ to $P$ and exchanges $\langle100^3\rangle$ and $\langle100^2,100^2\rangle$ below $L$. So a unit meets $X$, and its map does not act member by member. This is a move (R) that satisfies (Q$_U$). By Theorem 35.11 it is a single move (B′), with the units $\lbrace g,L\rbrace\leftrightarrow\lbrace P,L,V\rbrace$ and $\lbrace S,T\rbrace\leftrightarrow\lbrace h\rbrace$. The smallest units, by Theorem 35.4, are $\lbrace g\rbrace\leftrightarrow\lbrace P,V\rbrace$, $\lbrace L\rbrace\leftrightarrow\lbrace L\rbrace$ and $\lbrace S,T\rbrace\leftrightarrow\lbrace h\rbrace$. The map is not a move (N\*), because $100^3$ is in the canonical set $X_0$ and is a proper subgroup of the class $L$.

### Shapes T3b and T4a on one side

**Example 35.14 (Theorem 33.20 is false with shape T3b) [refereed, ANS-376; the diagrams and the uniqueness of $\alpha$ by computer].** Let
$$W=\lbrace16^4,27^6,38\rbrace,\ y=\lbrace54^2,75,81\rbrace,\qquad W'=\lbrace16^5,27^6,38\rbrace,\ y'=\lbrace32,54^2,59,81\rbrace .$$
Write $u=16$, $v=27$, $w=38$. The realizations are
$$\lbrace uuuv,\ uvw,\ vv,\ vv\rbrace,\ \lbrace uuuv,\ uw,\ vv,\ vvv\rbrace\quad\text{and}\quad\lbrace uu,\ uuv,\ uvw,\ vv,\ vv\rbrace,\ \lbrace uu,\ uuv,\ uw,\ vv,\ vvv\rbrace .$$
There are 127 families on each side. With $X=\lbrace uuu,uuuv\rbrace$, $X'=\varnothing$ and $\psi$ the identity, this is a move (N\*), so a move (R) without units that expands on one side only. It is not a single move (B′). Indeed $uuuv$ has a non-simple image. If it lay in a class of a unit $U$, then $uuuv\in U$ and $U$ would be contained in both realizations, by (U1). In the first realization $uvw$ overlaps $uuuv$, so $uvw\in U$. But $uvw$ is not a class of the second realization. ($A$ has no units at all.) By computation, repeated by the referee with an independent program, $\alpha$ is the only isomorphism of the two diagrams. So the two presentations are not joined by one move (B′) by any isomorphism.

This settles item 3 of the open questions of Section 33: for T3b not only (\*) but also the conclusion of Theorem 33.20 fails. The reason is that (A) allows another class to contain $uv$. The pair is joined by the move (N\*), so it needs no (R). (Version 31: the pair is also joined by one replacement (ii), at the class $uuuv$; see 36.10.)

**Theorem 35.15 [refereed, ANS-376].** Let $\alpha\colon A\to B$ be a move (N\*) with $X'=\varnothing$ in which all $g\in X$ have shape T2, T3a or T4a. Then $\alpha$ itself is a single move (B′), with the units $\lbrace g\rbrace\leftrightarrow\psi(\varepsilon(g))$, $g\in X$.

*Proof.* Every $g\in X$ is a class of a realization, by (N2). By Proposition 33.15 (2), (\*) holds for every $g\in X$, and by Lemma 33.12 sources are unique. The group $g$ is the only class of $A$ that contains a pair $p\subseteq g$. If a class $T$ of $S'$ contains $\pi(p)=\psi(p)$, then $T=\psi(C)$ with a member $C\supseteq p$ of $e_X(S)$, whose source overlaps $g$ and so is $g$; thus $T\in\psi(\varepsilon(g))$. (For $g=uuuu$ the only pair is $uu$.) So the component of $g$ in the pair graph consists of $g$ and of the members of $\psi(\varepsilon(g))$. A bad group of $A$ is in $X$, since $\alpha\langle q\rangle=\langle\psi(q)\rangle$ for $q\notin X$. If $\psi(q)$, $q\notin X$, is a group of $B$, then $\alpha^{-1}\langle\psi(q)\rangle=\langle q\rangle$, and every group of $B$ is of this form. So the bad components are those of the $g\in X$. Occurrence holds by (A). It remains to show (U2) for $\lbrace g\rbrace$ in $A$. For T2 and T3a, $\psi(\varepsilon(g))$ is a pair block or two pair blocks, so it satisfies (U2) by Lemma 33.17, and (2) in the proof of Theorem 35.4 carries this to $\lbrace g\rbrace$.

*Shape T4a.* Let $g=uuuu$, $V=\lbrace g\rbrace$, $tt=\psi(uu)$. $\psi(uuu)$ is a group whose lower interval is a chain with three elements, so it is $ttt$, as $tt$ is its only pair. Put $V'=\lbrace tt,ttt\rbrace$. $V$ and $V'$ satisfy (U1), each of $g,tt,ttt$ occurs once in every realization in which it occurs, and a class of a realization that contains $uu$ (or $tt$) is $g$ (or one of $tt,ttt$). On the families below $g$, $\alpha$ is
$$\varnothing\mapsto\varnothing,\quad uu\mapsto tt,\quad uuu\mapsto ttt,\quad\lbrace uu,uu\rbrace\mapsto\lbrace tt,tt\rbrace,\quad g\mapsto V' .$$
Let $f\approx h$ be not realizations, $a=f|_V$, $b=h|_V$, and suppose $a\ne b$ and $\lbrace a,b\rbrace\ne\lbrace\varnothing,g\rbrace$. Write $a',b'$ for the images; they are the restrictions of $\alpha(f)\approx\alpha(h)$. We use two arguments.

*Exchange.* Let $k\approx l$ be not realizations of a pair and $k\preceq S$. By (E) there is a bijection of the members of $k$ and $l$ that preserves the sums, and the single elements are the same. Replacing in $S$ each member of $k$ by its partner gives a realization $S^\*$ with $l\preceq S^\*$. Classes of $S$ without a member of $k$ remain. Common members of $k$ and $l$ may be cancelled first.

*Counting.* For $k\in D$ let $x(k)$ be the number of its members in $X$. Then $\alpha(k)$ has $x(k)$ more members than $k$. Equivalent families have the same number of members. So $k\approx l$ implies $x(k)=x(l)$, also for realizations.

(i) *$\lbrace a',b'\rbrace=\lbrace tt,\varnothing\rbrace$ or $\lbrace ttt,\varnothing\rbrace$ is impossible, for all equivalent families of $B$ that are not realizations.* Let $k|_{V'}$ be $tt$ or $ttt$ and $l|_{V'}=\varnothing$. Pack $k$ into $S'$ so that this member lies in the class $ttt$. Then the class $tt$ of $S'$ has no member of $k$, so it is a class of $S'^\*$, and $V'\subseteq S'^\*$ by (U1). The class $ttt$ of $S'^\*$ contains no member of $l$, since $l|_{V'}=\varnothing$. So it consists of single elements and is a class of $S'$ without a member of $k$. But the only class $ttt$ of $S'$ contains one.

(ii) By (i), after cancelling common members in $A$ or in $B$, the following cases are impossible: $\lbrace a,b\rbrace=\lbrace\varnothing,uu\rbrace$; $\lbrace\varnothing,uuu\rbrace$; $\lbrace uu,\lbrace uu,uu\rbrace\rbrace$; $\lbrace uu,g\rbrace$ (cancel $tt$); $\lbrace uuu,g\rbrace$ (cancel $ttt$).

(iii) $a=uuu$, $b=uu$. Let $f\preceq R$, and let $R^\*$ be the realization obtained by the exchange. Then $uuu$ lies in $g\in R$. The member $uu$ of $h$ lies in a class of $R^\*$ that contains $uu$, so this class is $g$, and it contains no other member of $h$. So it comes from a class of $R$ with two single elements $u,u$, which contains $uu$ and is therefore $g$. But in $R$ the class $g$ has only one single element.

(iv) $a=uuu$, $b=\lbrace uu,uu\rbrace$, so $a'=ttt$ and $b'=\lbrace tt,tt\rbrace$. Let $\alpha(f)\preceq S'$, with $ttt$ in the class $ttt$. The class $tt$ of $S'$ has no member of $\alpha(f)$ and remains in $S'^\*$, consisting of single elements. The two members $tt$ of $\alpha(h)$ lie in classes $tt$ or $ttt$ of $S'^\*$, and each of these occurs once. The class $tt$ consists of single elements, and $ttt$ has room for one $tt$ only, a contradiction.

(v) $a=\lbrace uu,uu\rbrace$, $b=\varnothing$. Let $f=a+f_0\preceq R$. The class $g$ of $R$ is filled by $a$. Let $m_1,m_2$ be the partners of the two members $uu$, $h=\lbrace m_1,m_2\rbrace+h_0$. Then $G=m_1+m_2$ is a class of $R^\*$. Put $F=\lbrace g\rbrace+f_0\preceq R$ and $H=\lbrace G\rbrace+h_0\preceq R^\*$. They have the same content and the same sums, so $F\approx H$. Counting gives $x(f_0)=x(m_1)+x(m_2)+x(h_0)$ and $1+x(f_0)=[G\in X]+x(h_0)$. So $G\in X$. $G$ has at least four elements, so $G=zzzz$ and $m_1=m_2=zz$. Now $2z=\sigma(m_1)=2u$, so $z=u$ and $m_1=uu$, against $b=\varnothing$.

(vi) $a=g$, $b=\lbrace uu,uu\rbrace$. Let $f\preceq R$, and let $R^\*$ be the realization obtained from $R$ by the exchange for $f\approx h$, so $h\preceq R^\*$. The two members $uu$ of $h$ lie in classes of $R^\*$ that contain $uu$. So $g\in R^\*$, once, and both lie in it. Let $n_1,n_2$ be their partners in $f$. Then $N=n_1+n_2$ is a class of $R$. Let $F$ be $f$ with $n_1,n_2$ replaced by $N$, and $H$ be $h$ with $\lbrace uu,uu\rbrace$ replaced by $g$. Then $F\preceq R$, $H\preceq R^\*$ and $F\approx H$. Counting for $f\approx h$ and $F\approx H$ gives $[N\in X]-x(n_1)-x(n_2)=1$. So $N\in X$, and as in (v), $N=zzzz$ with $2z=2u$. So $N=g$ is a second copy of $g$ in $R$, besides the one that contains $a$. This contradicts (A).

These are all cases. So (U2) holds for $\lbrace g\rbrace$, and Theorem 35.4 applies. $\square$

This treats the case that item 2 of the open questions of Section 33 left open, in which $uu$ and $uuu$ are kernel groups, for moves without units. If there are units, the counting in (v) and (vi) must also take into account that unit maps can change the number of members. This has not been done. (Version 31: done in Theorem 36.3, with Lemma 36.2 in place of the counting.)

### Computations and open questions

**35.16 Computations [counts not repeated by the referee, except where stated].** They are not used in the proofs, except the computation of the diagrams in Example 35.14. The referee recomputed Examples 35.9 (1), 35.12 and 35.14, and verified the map of Example 35.13, with independent programs, and compared Theorem 35.7 with an exhaustive search for systems of units for all 58 automorphisms of five fixed presentations (ANS-375, Section 6). "Census" means the 482 comparisons in rank seven of Remark 32.8. The time limits of about one minute per run were tested between two instances. Random instances need not be distinct.

*The program `bprime`.* It lists all units of a presentation. To present a map as a move (B′) it takes the smallest units that the map forces, and merges them; it does not run through all systems of units. If some group or family that must lie in one unit lies in none, the answer "no" is conclusive. The logs do not record for every negative answer that this was the reason. In 2. and 3. below "recognized" refers to this program.

1. *Theorem 35.7* (`testX.py`; logs audited in ANS-375). Moves (N\*) with canonical sets, both nonempty, shapes T2 and T3a. Census: at most 3 isomorphisms per comparison, one direction, 207 moves. Random: 14,562 presentations with $6\le\lvert W\rvert\le11$, two to five different values from $1,\ldots,15$, at least two classes and at most 200 families, at most 8 automorphisms each, 8,186 moves. For each move (\*) was tested on both sides. Only if it held, the $\tilde U_\kappa$ and $\tilde V_\kappa$ were formed, and it was tested whether they are units and whether $\alpha$ maps $\tilde U_\kappa$ to $\tilde V_\kappa$. (U1) and (U2) were not recorded separately. The prediction of the theorem was compared with `bprime`.

| (\*) on both sides | partial match | all $\tilde U_\kappa$ are units | single (B′) | census | random |
|---|---|---|---|---|---|
| no | not recorded | not tested | no | 82 | 146 |
| yes | no | yes | yes | 55 | 485 |
| yes | yes | no | no | 41 | 42 |
| yes | yes | yes | yes | 29 | 7,513 |

 There was no disagreement. Among the moves with (\*) on both sides, $\alpha$ always mapped $\tilde U_\kappa$ to $\tilde V_\kappa$, and one was a unit exactly when the other was. In the two samples together, components with one edge were units 5,529 times and not units 19 times, and cycles with two groups on each side 1,837 and 41 times. These are occurrences in the sampled maps, not different types.

2. *Theorem 35.11* (`testW.py`; logs audited in ANS-374). All pairs $(X,X')$ of admissible\* sets of shapes T2 and T3a for which the program recognized the map as a move (R). Presentations with more than 12 admissible\* sets of any shape were skipped. Census: three runs with 246 directed comparisons, that is, 123 comparisons in both directions, possibly with repetitions between the runs, at most 3 isomorphisms each, 630 maps. Random: automorphisms of 3,187 presentations with at least two realizations. Every map with a recognized presentation that satisfies (Q$_U$) was a single move (B′). In 36 presentations, all in the log `testW_C2b.log`, both sets and the system of units are nonempty and (Q$_U$) holds, and in 16 of these a unit meets an expansion. The random run had no such presentation. The program could not find presentations like that of Example 35.12, whose units are not forced.

3. *Moves (R) in random presentations* (`testV.py`; logs audited in ANS-374). Presentations with 6 to 9 elements, at least two realizations and at most 150 families, at most 8 automorphisms each, sets $X,X'$ of shapes T2 and T3a; presentations with more than 12 admissible\* sets of any shape were skipped. The column "then (R), recognized" counts maps that are not moves (N\*), were not recognized as a single move (B′), and were recognized as a move (R).

| run | presentations | (N\*) | single (B′), recognized | then (R), recognized | the latter with (Q) | not recognized by these tests |
|---|---|---|---|---|---|---|
| 1 | 4,931 | 7,548 | 14 | 8 | not recorded | 308 |
| 2 | 4,919 | 7,512 | 12 | 6 | not recorded | 277 |
| 3 | 4,810 | 7,427 | 10 | 2 | 0 | 289 |
| 4 | 4,847 | 7,399 | 28 | 12 | 0 | 266 |

 Here (Q) means that no pair $p$ in an expansion for $X$ has an image $\alpha\langle p\rangle=\langle q\rangle$ with $q$ in an expansion for $X'$. This is not a test of (Q$_U$).

4. *Theorems 35.4 and 35.5* (`testY.py`, program `crit.py`). The criterion was compared with `bprime`. Random: 26,675 presentations, at most 8 automorphisms each, all pairs of admissible\* sets with all four shapes, if there are at most 8 on each side. Census: two runs that reached 47 and 65 comparisons, possibly with repetitions, at most 4 isomorphisms each. For the ordinary systems 74,192 maps were compared, for the rewritten systems 185,614 triples $(\alpha,X,X')$. There was no disagreement.

5. *One-sided moves with shape T3b or T4a* (`testZ.py`, one run each). A presentation is a triple $(\alpha,X,\varnothing)$. In 3,889 random presentations, all presentations found belong to single moves (B′): 7,405 with T3b and 89,442 with T4a. Almost all of these have one realization, and then only (U2) is tested. In the census (all 482 comparisons, both directions, at most 4 isomorphisms) 29 presentations have shape T3b, and 9 of them, all without units, are not single moves (B′); Example 35.14 is the one with the fewest families. In all 9, occurrence fails. All 16 with shape T4a are single moves (B′).

6. *All comparisons of the census* (`testAA.py`, `testAB.py`; the criteria used, Theorems 35.4 and 35.5, are refereed; in ANS-377 the saved records of all 482 comparisons were audited, the ten maps that are no move (R) were recomputed independently, and 36 comparisons were replayed with the author's libraries, but the whole classification was not repeated). Each of the 482 comparisons was treated once, with an identifier, in one direction. This replaces the search with 468 comparisons in 34.23, whose coverage was not certain. The isomorphisms were listed up to a limit of 200. For 380 comparisons the list is complete, for 102 the limit was reached. Maps were tested with Corollary 26.5 and Theorem 35.4, and, if they are neither (N\*) nor (B′), with Theorem 35.5 for all pairs of admissible\* sets of all four shapes.

| map | number |
|---|---|
| (N\*) and single (B′) | 29,958 |
| (N\*), not a single (B′) | 4,837 |
| single (B′), not (N\*) | 18 |
| (R), neither (N\*) nor a single (B′) | 0 |
| no move (R) | 10 |
| all | 34,823 |

 For the 34,795 maps in the first two rows the formula and the hypotheses of (N\*) were also checked directly. The 10 maps are those of 34.23: the map of Example 32.6, a move (R+), and the nine maps of 34.22. For 481 comparisons a map that is a single move (N\*) or (B′) was found. The remaining one is that of Example 32.6, which has only one isomorphism. So, by this computation, no comparison of the census is joined only by maps that are moves (R) but neither (N\*) nor (B′); this does not depend on the limit of 200. That 481 comparisons are joined by single moves was known before (Remark 32.8). The cap still matters for statements about individual maps: unlisted isomorphisms may include moves (R) that are neither (N\*) nor single moves (B′).

**Open.**

1. *Shape T4a with units.* Theorem 35.15 for moves (R) with $X'=\varnothing$ and units, if $uu$ and $uuu$ are kernel groups. (Version 31: yes; the given map is a single move (B′), Theorem 36.3.)
2. *An explicit description for moves (R).* Theorem 35.5 decides whether a given map is a move (R), but an explicit description of the components, as in Theorem 35.7, is known only for moves (N\*) with shapes T2 and T3a. Unchecked idea: use the units $U_j$ as further vertices of the match graph, as in the proof of Theorem 35.11. The proof of Theorem 35.7 does not carry over directly, because it uses that every group contained in a class of $\tilde U_\kappa$ is a pair or in $X$, which is false if units are included.
3. *Shape T3b.* A necessary and sufficient condition for one-sided moves with shape T3b in terms of the presentation is not known. Theorem 35.4 decides each given map. (Version 31: partial results in 36.5–36.14, for a group $uuuv$ in every realization.)
4. *Question 9.35.* Theorem 35.5 decides whether a given isomorphism is a move (R), but not whether two presentations are joined by a chain of other moves. It is not known whether there is a pair of presentations that needs (R). A single candidate would have to have only isomorphisms that are neither (N\*) nor single moves (B′), and chains through other presentations would have to be excluded as well. (Version 31: there is such a pair, for chains of reduced sum-free presentations; see Theorem 37.4.)
5. Items 1 and 2 of Section 30 remain open. (Version 31: for item 2 see Theorem 37.4.)

**Programs.** [`v30/`](../../scripts/general-intervals/v30/README.md), in `author/`: `crit.py` (Theorems 35.4 and 35.5), `testX.py`, `exX2.py`, `ex35.py` (35.6, 35.7, 35.9), `testW.py`, `exX.py`, `ex80.py` (35.11–35.13), `testZ.py`, `exZ.py` (35.14, 35.15), `testY.py`, `testAA.py`, `testAB.py`, `sumAA.py` (35.16). They use `lib.py`, `moveN.py` and `combo.py` of Section 31, and `testP.py` of Section 34; `testV.py` (35.16, item 3) is also in the folder of Section 34. The referee's programs are in `referee/`.

## One-sided moves with shapes T4a and T3b (supplement to paper 6, version 31; Question 9.35)

**Status.** Everything here was produced by AI systems. No human has checked any of it, and nothing here is formalized in Lean. Statements, proofs and programs are by Anthropic Claude; the referee was a system of a different model family (OpenAI Codex), in reports [`ANS-378`](../../reviews/ANS-378-codex-moveS.md), [`ANS-379`](../../reviews/ANS-379-codex-moveT.md) and [`ANS-380`](../../reviews/ANS-380-codex-moveT9.md). Due to Codex are the locality formulas in the proofs of Lemma 36.2 and Theorem 36.3, the remarks marked with a report number, and the proof in 36.14 that the map is not a single (B′). The label [refereed, ANS-37x] names the report in which the statement and a proof were checked. The assembled Section 36 and its proposed cross-reference notes were confirmed in [`ANS-382`](../../reviews/ANS-382-codex-moves36.md), with corrections of wording, which are made.

**History of one statement.** A first version of Proposition 36.8 (1) claimed that $m$ is a class of *every* realization. ANS-378 marked this as correct. It is false, by Example 36.9, which the author found later. ANS-379 reproduced the example independently, withdrew that verdict of ANS-378, and accepted the corrected statement. The wrong sentence was never published. The other results accepted in ANS-378 do not use it.

## 36. One-sided moves with shapes T4a and T3b

Theorem 33.20 says that a move (R) that expands on one side only, with shapes T2 and T3a, is a single move (B′). Section 35 extends this to shape T4a without units and shows that it fails for shape T3b.

- With shape T4a it holds for arbitrary units (Theorem 36.3).
- For shape T3b, let $g=uuuv$ be expanded and contained in every realization. The conditions (C1) and, up to one kind of exception, (C2) of the replacement (ii) hold, with arbitrary units (Proposition 36.5, Theorem 36.6, Corollary 36.7). Condition (C3) need not hold, but in the examples it holds after a local gluing (36.14).
- The pair of Example 35.14 is joined by one replacement (ii) (36.10).

**36.1 Conventions.** Those of 33.1 and 35.1. $A=(W,y)$ and $B=(W',y')$ are reduced and sum-free. "Replacement (ii)" and "separated" are as in general-intervals, Definition 5.1. For $G=u^kv^\varepsilon$, $k\in\lbrace3,4\rbrace$, a group contained in $G$ is *of type $G$* if it contains $u$ at least twice. $G$ is separated if

- (C1) every realization contains $G$ exactly once, and its other classes contain $u$ at most once;
- (C2) no group of type $G$ has the same sum as a group of $M$ that is not of type $G$;
- (C3) every realization of $(W+\lbrace u\rbrace,\ y-\lbrace\sigma(G)\rbrace+\lbrace2u,\sigma(G)-u\rbrace)$ contains $uu$ and $G-u$, its other classes contain $u$ at most once, and the sums of the groups contained in $uu$ or $G-u$ that contain $u$ twice are different from the sums of the other groups.

[P5] is `../intervals/paper.md`; its Theorem 1.2 is proved partly by a finite computation.

### Shape T4a with units

**Lemma 36.2 (merging two members of equal sum) [refereed, ANS-378; uses P5, Theorem 1.2].** Let $\alpha\colon D\to D'$ be an isomorphism of diagrams, $R$ a realization of $A$, and $G$ a class of $R$ with $G=m_1+m_2$ for two groups with $\sigma(m_1)=\sigma(m_2)$. Suppose $G$ is not of the form $zzzz$. If $\lbrace G\rbrace+k\preceq R$, then $\alpha(\lbrace m_1,m_2\rbrace+k)$ has exactly one member more than $\alpha(\lbrace G\rbrace+k)$.

*Proof.* Put $R'=\alpha(R)$; $\alpha$ restricts to an isomorphism ${\downarrow}R\to{\downarrow}R'$. Let $N$ be the normal form of [P5, Definition 1.0′], with the isomorphisms ${\downarrow}R\cong{\downarrow}N(R)$ and ${\downarrow}R'\cong{\downarrow}N(R')$ composed of those of [P5, Theorem 5.2, Lemma 5.3]. By [P5, Theorem 1.2] the resulting isomorphism ${\downarrow}N(R)\to{\downarrow}N(R')$ is an automorphism of exceptional components, followed by a gluing $\theta$, which acts member by member. We follow $G,m_1,m_2$ through the steps.

(1) *$G$ is not rewritten and does not lie in an exceptional component.* $G$ has at least four elements. If it is rewritten by $N$, it is $u^3v$, $u^4$ or $u^4v$. If it is a member of an exceptional component, it is $u^4$ or $u^5$, the only members with at least four elements in the list of [P5, Theorem 1.2]. The form $u^4$ is excluded. The decompositions of the others into two groups are $uu+uv$ for $u^3v$; $uu+uuv$ and $uuu+uv$ for $u^4v$; $uu+uuu$ for $u^5$. Equal sums would give $u=v$; $v=0$ or $v=2u=\sigma(uu)$; $u=0$. All are impossible, since the values are positive and the pair is sum-free.

(2) *The rewriting in $A$.* Let $T\ne G$ be a class of $R$ that is rewritten by rule R2 at the value $u$. Then $G$ contains $u$ at most once, and so do $m_1,m_2$. The isomorphism of [P5, Theorem 5.2] changes only the part of a family that consists of members with $u$ at least twice; the other members, including members $uv$, are carried along unchanged, by equivariance. In formulas: let $P_u(f)$ be the part of $f$ of members containing $u$ at least twice. The isomorphism has the form $F(f)=S_u(P_u(f))+(f-P_u(f))$, so every member with $u$ at most once, including every copy of a shared $uv$, is kept. $P_u$ is the same for $\lbrace G\rbrace+k$, $\lbrace m_1,m_2\rbrace+k$ and $k$. So $m_1,m_2$ and $G$ are fixed, and $k$ has the same image in both families. (This formula is from ANS-378.) In Lemma 5.3 the rewritten class overlaps no other class, so the same holds. The images of the two families are $\lbrace m_1,m_2\rbrace+k_1$ and $\lbrace G\rbrace+k_1$ with the same $k_1$.

(3) *The automorphism and the gluing.* By (1) the automorphism is the identity on the component of $G$, in which $m_1$ and $m_2$ lie as well. So it gives $\lbrace m_1,m_2\rbrace+k_2$ and $\lbrace G\rbrace+k_2$ with the same $k_2$, and $\theta$ gives $\lbrace\theta(m_1),\theta(m_2)\rbrace+\theta(k_2)$ and $\lbrace\theta(G)\rbrace+\theta(k_2)$.

(4) *The rewriting in $B$, backwards.* On a class with at least four elements a gluing is given by a bijection of the values [P5, Proposition 3.7]. So $\theta(G)$ has the same multiplicities as $G$, and $\theta(G)=\theta(m_1)+\theta(m_2)$. If $\theta(G)$ came from a rewritten class of $R'$, it would be a member $u^{k-1}v^\varepsilon$ with at least four elements, so $u^3v$. Then $G=x^3y$, which (1) excludes. So $\theta(G)$ is a class of $R'$ that is not rewritten, and the argument of (2) applies to the inverse maps. The results are $\lbrace\theta(m_1),\theta(m_2)\rbrace+k'$ and $\lbrace\theta(G)\rbrace+k'$ with the same $k'$. $\square$

For $G=zzzz$ the lemma is false: for $W=\lbrace7^4\rbrace$, $y=\lbrace28\rbrace$ an automorphism exchanges $\langle7^3\rangle$ and $\langle7^2,7^2\rangle$ and fixes the top (ANS-378). Equal sums are needed as well: in Example 35.14 the splitting $uuuv=uu+uv$ gives the difference 0 (ANS-378).

**Theorem 36.3 (T4a with units) [refereed, ANS-378].** Let $\alpha$ be a move (R) with $X'=\varnothing$ in which all $g\in X$ have shape T2, T3a or T4a. Then $\alpha$ itself is a single move (B′). There is no restriction on the units.

This contains Theorems 33.20 and 35.15, and it settles item 1 of the open questions of Section 35. As there, the statement is about the given map $\alpha$.

*Proof.* Every $g\in X$ is a class of a realization, by (N2). (\*) holds for all $g\in X$ by Proposition 33.15 (2), and sources are unique by Lemma 33.12. If $g=uuuu\in X$ and one of $uu,uuu$ lies in a member of a unit, then both are members of the same unit, by Lemma 33.2 (1) and (U1), because they overlap. Otherwise both are kernel groups. Form the graph and the sets $\tilde U_\kappa,\tilde V_\kappa$ as in Theorem 33.20. If $g=uuuu$ has kernel members, its component is $\kappa=\lbrace g\rbrace$. In all other components the kernel groups among the members of expansions come from shapes T2 and T3a, so they are pairs, and the proof of Theorem 33.20 applies (ANS-368, Section 4.2).

Let $\kappa=\lbrace g\rbrace$, $g=uuuu$, with kernel groups $uu,uuu$, and put $V=\lbrace g\rbrace$, $V'=\lbrace\psi(uu),\psi(uuu)\rbrace$. No group contained in $\psi(uuu)$ lies in a member of a unit, since otherwise $\psi(uuu)$ would be a member of that unit. So by (a) the groups contained in $\psi(uuu)$ are $\psi(uu)$ and $\psi(uuu)$, hence $\psi(uu)=tt$ and $\psi(uuu)=ttt$. Steps 1–3 and 5 of Theorem 33.20 hold for $\kappa$: in Step 3, a class $T$ of $S'$ that contains $tt$ is a kernel group $\psi(C)$ with $uu\subseteq C$, the source of $C$ is $g$ by (\*), and so $T\in V'$. So $V$ and $V'$ satisfy (U1). In Step 5, $ttt$ is not a pair, but its only proper group is $tt$, so a kernel image contained in a class of $V'$ comes from $uu$ or $uuu$. Hence $\alpha(f)|_{V'}=\alpha(f|_V)$. More precisely, let $a_g$ be the map ${\downarrow}\lbrace g\rbrace\to{\downarrow}V'$ in the proof of Theorem 35.15. Then
$$\alpha(f)=a_g(f|_V)+\alpha(f-f|_V).$$
Indeed the local part consists of kernel groups and gives no input to a unit. So the unit maps, which need not act member by member, receive the same input from the rest (ANS-378).

It remains to show (U2) for $V$. Let $f\approx h$ be not realizations, $a=f|_V$, $b=h|_V$. Cases (i)–(iv) in the proof of Theorem 35.15 use only (E), (\*), that is (U1) for $V$, (U1) for $V'$, that $g,tt,ttt$ occur at most once, and the restriction formula. So they hold here. The other two cases are replaced by the following. By ($\mathrm c_{\mathrm{full}}$) and (E), equivalent families of $A$, also realizations, have images with the same number of members; call this (C).

(v) $a=\lbrace uu,uu\rbrace$, $b=\varnothing$. As there, write $f=a+f_0\preceq R$ and $h=\lbrace m_1,m_2\rbrace+h_0\preceq R^\*$, with the partners $m_1,m_2$ of the two members $uu$. Then $G=m_1+m_2$ is a class of $R^\*$, and $F=\lbrace g\rbrace+f_0\approx H=\lbrace G\rbrace+h_0$. By the restriction formula $\alpha(F)$ is $\alpha(f)$ with $\lbrace tt,tt\rbrace$ replaced by $\lbrace tt,ttt\rbrace$. So $\alpha(f)$ and $\alpha(F)$ have the same number of members, and by (C) so do $\alpha(h)$ and $\alpha(H)$. By Lemma 36.2, $G=zzzz$. Then $m_1=m_2=zz$ and $2z=2u$, so $m_1=uu$, against $b=\varnothing$.

(vi) $a=g$, $b=\lbrace uu,uu\rbrace$. As there, let $R^\*$ be the realization obtained from $R$ by the exchange for $f\approx h$, let $n_1,n_2$ be the partners in $f$ of the two members $uu$ of $h$, and $N=n_1+n_2$, a class of $R$. Let $F$ be $f$ with $n_1,n_2$ replaced by $N$, and $H$ be $h$ with $\lbrace uu,uu\rbrace$ replaced by $g$; then $F\approx H$. As in (v), $\alpha(h)$ and $\alpha(H)$ have the same number of members, so $\alpha(f)$ and $\alpha(F)$ do. By Lemma 36.2, $N=zzzz$, and $z=u$. The classes $N$ and $a=g$ of $R$ are different, because $\sigma(n_i)=2u\ne\sigma(g)$. So $N$ is a second copy of $g$ in $R$, against (A).

So $\lbrace g\rbrace$ is a unit. The $\tilde U_\kappa$ of all components and the units without a member of an expansion are the units of a move (B′), and its map is $\alpha$, as in Step 7 of Theorem 33.20. $\square$

### Shape T3b

**36.4 Shape T3b.** In Example 35.14 a group $uuuv\in X$ shares the pair $uv$ with another class, and the move is not a single (B′). So one can only ask which other moves replace it. The candidate is the replacement (ii) at $uuuv$.

**Proposition 36.5 [refereed, ANS-379; without units also ANS-378].** Let $\alpha$ be a move (R) with $X'=\varnothing$, all four shapes allowed in $X$, and arbitrary units. Let $g=uuuv\in X$. Then in every realization of $A$, every class that contains $uu$ is $g$.

*Proof.* $g$ is a class of some $R_2$, by (N2). Sources are unique (Lemma 33.12). Let $C\ne g$ be a class of $R_0$ with $uu\subseteq C$. By (A), $g\notin R_0$. The source of $uu$ and of $uuv$ is always $g$, so neither is a member of $e_X(R_0)$. If $C\in X$, its apex is $u$ and $uu\in\varepsilon(C)$ has the source $C\ne g$, a contradiction. So $C$ is a member of $e_X(R_0)$ with source $C$, and $uu\subsetneq C$.

*$C$ and $uu$ are kernel groups.* If $C$ were a member of a unit $U$, then $uu\in e_X(R_2)$ overlaps $C$, so $C\in U\subseteq e_X(R_2)$ by (U1). By unique sources $C$ is a class of $R_2$. It contains $u$ twice and is not $g$, against (A). So $C$ is a kernel group, by Lemma 33.2 (1). If $uu$ lay in a member of a unit, that member would overlap $C\in e_X(R_0)$, and $C$ would be a member of the unit by (U1).

*Exchange in $B$.* Put $T=\psi(C)$, $H=\psi(uu)$. By (a) $H\subsetneq T$; $T$ is a class of $R'_0$, and $H$ is a class of $R'_2$ and, by (b), not of $R'_0$. As in the proof of Proposition 33.14, Lemma 33.5 gives a class $D\ne T$ of $R'_0$ and a realization $S'=R'_0-\lbrace T,D\rbrace+\lbrace H,E\rbrace$, $D\subsetneq E$, with the same units as $R'_0$, and $D,E$ are kernel groups. With $d=\psi^{-1}(D)$, $e'=\psi^{-1}(E)$ and the corresponding realization $S$ of $A$,
$$e_X(S)=e_X(R_0)-\lbrace C,d\rbrace+\lbrace uu,e'\rbrace,\qquad d\subsetneq e' .$$
*End.* The content of $e_X(R)$ is $W$ and one more apex for each class of $R$ in $X$; each $s\in X$ occurs at most once in $R$, by (A). The source of $uu$ in $S$ is $g$. So $g\in S$, and $uuv$ is a member of $e_X(S)$ but not of $e_X(R_0)$. So $e'=uuv$, and $d=uv$, since $d=uu$ is not a member of $e_X(R_0)$. Let $s\in X$, $s\ne g$. No expansion consists of $C$ and $uv$, because $uu\subsetneq C$, and only that of $g$ consists of $uu$ and $uuv$. So if $s$ is a class of $R_0$ or of $S$, some member of $\varepsilon(s)$ is common to $e_X(R_0)$ and $e_X(S)$, and by unique sources $s$ is a class of both. So $S$ has exactly one more class in $X$ than $R_0$, namely $g$, and the content of $e_X(S)$ is that of $e_X(R_0)$ and one more $u$. By the formula, $uu+uuv=C+uv+u$, so $C=uu$, a contradiction. $\square$

So, if $g$ lies in every realization, (C1) holds, by (A) and Proposition 36.5. Another class may contain $uv$ (Example 35.14).

**Theorem 36.6 [refereed, ANS-379; uses P5, Theorem 1.2].** Let $g=uuuv\in M$, $u\ne v$. Suppose every realization of $A$ contains $g$ exactly once, and its other classes contain $u$ at most once (this is (C1)). Suppose there are a pair $B$ and an isomorphism of diagrams $\alpha\colon A\to B$ such that $\alpha\langle g\rangle$ is not simple. If $t$ is of type $g$, $m\in M$ is not, and $\sigma(m)=\sigma(t)$, then $t=g$, and every class of a realization that contains $m$ is $m$ itself.

$\alpha$ need not be a move. In particular units are allowed.

*Proof.* If $m\subseteq g$, then $m=uv$. $\sigma(uv)=\sigma(t)$ is possible only for $t=uu$, with $u=v$, or $t=uuu$, with $v=2u=\sigma(uu)$, against sum-freeness. So $m$ is contained in a class $C\ne g$ of a realization $R$, and $g\in R$. Exchanging $t$ and $m$ gives a realization $R-\lbrace g,C\rbrace+\lbrace g-t+m,\ C-m+t\rbrace$. The class $C-m+t$ contains $uu$, so it is $g$ by (C1), and $C=(g-t)+m$. This holds for every realization $R$ and every class $C$ of $R$ that contains $m$. If $t=g$, then $C=m$, as claimed. Let $t\ne g$. We derive a contradiction. $C$ contains $u$ at most once.

*Structure.* Use the isomorphisms $\Phi_A\colon{\downarrow}R\to{\downarrow}N(R)$ and $\Phi_B\colon{\downarrow}R'\to{\downarrow}N(R')$, $R'=\alpha(R)$, and write $\Phi_B\alpha\Phi_A^{-1}=\theta\beta$ with a gluing $\theta$ and an automorphism $\beta$ of exceptional components, as in Lemma 36.2. By (C1), $g$ is rewritten as $\lbrace uu,uuv\rbrace$. Here $\Phi_A$ maps $\langle uuu\rangle$ to $\langle uu,uu\rangle$ and $\langle g\rangle$ to $\langle uu,uuv\rangle$, and fixes $uu,uv,uuv$. Let $K$ be the component of $uu,uuv$ in $N(R)$. By the list in [P5, Theorem 1.2] it is exceptional only if $K=\lbrace uu,uuv\rbrace$. Then no other class overlaps $g$, and $\beta$ is on ${\downarrow}K$ the identity or the *flip*, which exchanges $\langle uuv\rangle$ and $\langle uu,uv\rangle$. Put $U=\theta(uu)$, $V=\theta(uuv)$, $P=\theta(uv)$. These are two pairs $U,P$ and a group $V$ with three elements that contains both.

*Claim 1.* $\Phi_B^{-1}$ carries members $U,V,P$ along unchanged, except possibly if $P=ww$, $V=wwx$, $U=wx$; in this case $uv$ is a member of $N(R)$, no member of $N(R)$ except $uv$ and $uuv$ contains $uv$, and the inverse R2 step at $w$ still fixes every family with at most one member $P$ and not both $P$ and $V$; other steps may change the rest of the family. *Proof.* Let $w$ be the value at which a class of $R'$ is rewritten by R2, with the pieces $ww$ and $Z=w^{k-1}x^\varepsilon$. All other members of $N(R')$ contain $w$ at most once. (Pieces of Lemma 5.3 overlap no other member, so $V$, $U\subset V$ and $P\subset V$ are not concerned.) If $U=ww$, then $V$ contains $ww$, so $V=Z$, and $\alpha\langle g\rangle=\Phi_B^{-1}\langle U,V\rangle$ is simple, against the assumption. If $V$ does not contain $ww$, nothing is changed. Otherwise $V=Z$ has three elements and a pair $U\ne ww$, so $V=wwx$, $U=wx$, $P=ww$. The member $ww$ of $N(R')$ is $\theta(uv)$, so $uv$ is a member of $N(R)$, and a further member that contains $uv$ would be mapped to one that contains $ww$. The rewriting for $w^3x$ maps only $\langle www\rangle$ and $\langle wwwx\rangle$ to families with other members, $\langle ww,ww\rangle$ and $\langle ww,wwx\rangle$. $\square$

*Claim 2 ($t=uu$ is impossible).* Here $C=uv+m$, $\sigma(m)=2u$, and $C$ overlaps $g$. So $K$ is not exceptional. $C$, or its larger piece in $N(R)$, contains $uv$ properly, so the exceptional case of Claim 1 does not occur. Let
$$l=\lbrace uu,uv,m\rbrace,\quad f=\lbrace g,m\rbrace,\quad h=\lbrace uu,C\rbrace .$$
$f\approx h$ by (E), so $\alpha(f)$ and $\alpha(h)$ have the same number of members. By Claim 1, $\alpha(f)=\lbrace U,V\rbrace+\Lambda$ and $\alpha(l)=\lbrace U,P\rbrace+\Lambda$, where $\Lambda$ comes from $m$. So $\alpha(l)$ has this number as well. On the other hand $h$ arises from $l$ by merging $uv$ and $m$ into $C$, and this lowers the number by one:

 - *$C$ is not rewritten in $A$.* $\theta$ maps $C$ by a bijection of the values. If $\theta(C)$ were a piece of a rewritten class, it would be $w^3x$, so $C=z^3y$ with $uv=zy$, $m=zz$ (as $u\ne v$), and $2z=2u$; but $C$ contains $u$ once. So $\theta(C)$ is a class of $R'$ that is not rewritten, and $C,uv,m$ go to $\theta(C),P,\theta(m)$.
 - *$C$ is rewritten in $A$.* $C$ has at least four elements and contains $v$, and $u$ once. So $C=v^3u$, $m=vv$, against $2v\ne2u$, or $C=v^4u$, $m=vvv$. In the second case $\langle C\rangle\mapsto\langle vv,vvvu\rangle$ and $\langle uv,vvv\rangle\mapsto\langle uv,vv,vv\rangle$ under $\Phi_A$. $\theta$ gives $\langle ww,wwwx\rangle$ and $\langle wx,ww,ww\rangle$, with two and three members. If $\Phi_B^{-1}$ combines $ww$ and $wwwx$, they become $\langle w^4x\rangle$ and $\langle wx,www\rangle$, with one and two.

This is a contradiction.

*Claim 3.* Let $t=uuu$ or $t=uuv$. Then $C$ does not contain $uv$. For $t=uuu$, $C=v+m$: if $u\in m$, then $m=u+m_1$ with $\sigma(m_1)=2u$. $m_1$ is not a single element, by sum-freeness, so it is a group with $\sigma(m_1)=\sigma(uu)$, not of type $g$, against Claim 2. For $t=uuv$, $C=u+m$: if $v\in m$, the same holds with $m=v+m_1$. So for $k=\lbrace m\rbrace$ and $k=\lbrace C\rbrace$ no member of $k$ contains $uv$ or $uu$, and there is a family $\Lambda(k)$ with
$$\alpha(s+k)=s'+\Lambda(k),\qquad\begin{array}{l|ccccc}s&uu&uuu&\lbrace uu,uv\rbrace&uuv&g\\\hline s'\text{ (no flip)}&U&\lbrace U,U\rbrace&\lbrace U,P\rbrace&V&\lbrace U,V\rbrace\\s'\text{ (flip)}&U&\lbrace U,U\rbrace&V&\lbrace U,P\rbrace&\lbrace U,V\rbrace\end{array}$$
and also $\alpha(\lbrace uv\rbrace+k)=\lbrace P\rbrace+\Lambda(k)$ and $\alpha(k)=\Lambda(k)$. Indeed the rewriting in $A$ carries $k$ along independently of $s$. If $K$ is exceptional, $k$ lies in other components; otherwise $\beta$ is the identity on $K$. In $B$ use Claim 1; $\theta(k)$ has no member $P$.

*The case $t=uuu$.* $\lbrace g,m\rbrace\approx\lbrace uuu,C\rbrace$ by (E). So $\lbrace U,V\rbrace+\Lambda(m)\approx\lbrace U,U\rbrace+\Lambda(C)$. By (E), $\lbrace V\rbrace+\Lambda(m)$ and $\lbrace U\rbrace+\Lambda(C)$ have the same content and sums, and they are the images of $s+\lbrace m\rbrace$ and $\lbrace uu,C\rbrace$ with $s=uuv$ (no flip) or $s=\lbrace uu,uv\rbrace$ (flip). So these are equivalent. In the first case the sums are $\lbrace2u+v,3u\rbrace$ and $\lbrace2u,3u+v\rbrace$, which are different. In the second the numbers of members are $3$ and $2$.

*The case $t=uuv$.* $\lbrace g,m\rbrace\approx\lbrace uuv,C\rbrace$. Without flip, cancelling $V$ gives $\lbrace U\rbrace+\Lambda(m)\approx\Lambda(C)$, so $\lbrace uu,m\rbrace\approx\lbrace C\rbrace$. With flip, cancelling $U$ gives $\lbrace V\rbrace+\Lambda(m)\approx\lbrace P\rbrace+\Lambda(C)$, so $\lbrace uu,uv,m\rbrace\approx\lbrace uv,C\rbrace$. In both cases the numbers of members differ. $\square$

The exception in Claim 1 occurs, for example between $(\lbrace3^4,5^2\rbrace,\lbrace8,14\rbrace)$ and $(\lbrace2^4,7^2\rbrace,\lbrace9,13\rbrace)$ (ANS-379). The case $C=v^4u$ in Claim 2 also occurs as a configuration: $A=(\lbrace3^4,2^5\rbrace,\lbrace11^2\rbrace)$ satisfies (C1), and $\sigma(3^2)=\sigma(2^3)$; the rewriting at $3^3{\cdot}2$ changes the diagram (78 and 115 families, ANS-379).

**Corollary 36.7 [refereed, ANS-379].** Let $\alpha$ be a move (R) with $X'=\varnothing$ and arbitrary units, $g=uuuv\in X$ a class of every realization of $A$, and $\alpha\langle g\rangle$ not simple. Then $g$ satisfies (C1), and (C2) can fail only through a class with the sum $\sigma(g)$.

*Proof.* (A), Proposition 36.5 and Theorem 36.6. $\square$

If $\alpha\langle g\rangle$ is simple, the expansion of $g$ is undone by a unit. Such $g$ occur.

**Proposition 36.8 (moves without units) [refereed, ANS-379; part 2 also ANS-378].** Let $\alpha$ be a move (N\*) with $X'=\varnothing$, and let $g=uuuv\in X$ be a class of every realization of $A$.

1. Let $t$ be of type $g$ and $m\in M$ not, with $\sigma(m)=\sigma(t)$. Then $t=g$, and every class of a realization that contains $m$ is $m$ itself.
2. Let $B=(W+\lbrace u\rbrace,\ y-\lbrace\sigma(g)\rbrace+\lbrace2u,\sigma(g)-u\rbrace)$, and suppose that $X=\lbrace uuu,g\rbrace$ and $\psi=\mathrm{id}$, and that no other class of a realization of $A$ has the sum $\sigma(g)$. Then $g$ is separated, and $B$ is obtained from $A$ by the replacement (ii) at $g$.

*Proof.* 1. Without units $\alpha\langle g\rangle=\langle\psi(uu),\psi(uuv)\rangle$, because $X'=\varnothing$. This is not simple. Apply Corollary 36.7 and Theorem 36.6. (The refereed proof in the working notes does not use [P5]. It counts expanded members.)

2. (C1) holds by Corollary 36.7. If (C2) failed, then by 1 a group $m$ with $\sigma(m)=\sigma(g)$ would be a class of some realization. This is excluded. The realizations of $B$ are the $e_X(R)=R-\lbrace g\rbrace+\lbrace uu,uuv\rbrace$, and $M'\subseteq M$, so (C3) follows from (C1) and (C2). $\square$

**Example 36.9 ($m$ need not be a class of every realization) [refereed, ANS-379].** $W=\lbrace2,3,4,5,9^3,11,31\rbrace$, $y=\lbrace7,38^2\rbrace$ has the realizations
$$\lbrace2{\cdot}5,\ 3{\cdot}4{\cdot}31,\ 9^3{\cdot}11\rbrace,\qquad\lbrace2{\cdot}5{\cdot}31,\ 3{\cdot}4,\ 9^3{\cdot}11\rbrace$$
and 112 families. With $g=9^3{\cdot}11$, $X=\lbrace9^3,g\rbrace$ and $X'=\varnothing$ the expansion is a move (N\*) to $(\lbrace2,3,4,5,9^4,11,31\rbrace,\lbrace7,18,29,38\rbrace)$. The group $m=3{\cdot}4{\cdot}31$ has the sum $38=\sigma(g)$, but it is a class of the first realization only.

**36.10 Example 35.14 is a replacement (ii) [refereed, ANS-378].** There put $G=uuuv$, $u=16$, $v=27$, $w=38$, $\sigma(G)=75$. Then $W+\lbrace u\rbrace=W'$ and $y-\lbrace75\rbrace+\lbrace32,59\rbrace=y'$. $G$ is separated:

- (C1) Both realizations contain $G$, and the other classes $uvw,uw,vv,vvv$ contain $u$ at most once.
- (C2) The groups $uu,uuu,uuv,uuuv$ of type $G$ have the sums $32,48,59,75$. The other groups $uv,uw,vv,vw,uvw,vvv$ have the sums $43,54,54,65,81,81$.
- (C3) Both realizations of $(W',y')$ contain $uu$ and $uuv$, the other classes contain $u$ at most once, and the sums $32,59$ are different from those of the other groups, since $M'\subseteq M$.

So this pair is joined by one replacement (ii), although not by a single move (B′).

**Example 36.11 (the condition on the sum) [refereed, ANS-378].** Multiply the pair of Example 35.14 by 100 and add the class $\lbrace3701,3799\rbrace$, whose sum is $7500=\sigma(g)$, on both sides. There are 254 families and two realizations on each side and only one isomorphism. It is a move (N\*) and not a single (B′). (C2) fails, so the replacement (ii) cannot be applied directly. If $3799$ is replaced by $3805$, a local gluing on each side, then $g$ is separated. So the pair is joined by the chain gluing, (ii), gluing.

**Example 36.12 (shape $u^2v$: no overlap is not enough) [refereed, ANS-379].** For a class $G=u^2v$ in every realization that overlaps no other class one might expect that $G\mapsto\lbrace uu,uv\rbrace$ preserves the diagram, because it preserves lower intervals [P5, Lemma 5.3]. This is false. Let $W=\lbrace7^4,10^5,23\rbrace$, $y=\lbrace27,37^2\rbrace$. The only realization is $\lbrace7{\cdot}7{\cdot}23,\ 7{\cdot}10{\cdot}10,\ 7{\cdot}10^3\rbrace$, and there are 84 families. No other class overlaps $G=7{\cdot}7{\cdot}23$. But $(\lbrace7^5,10^5,23\rbrace,\lbrace14,27,30,37\rbrace)$ has two realizations and 117 families. The reason is that $\lbrace G\rbrace$ violates (U2):
$$\lbrace7{\cdot}7{\cdot}23,\ 10^3\rbrace\approx\lbrace7{\cdot}10^3,\ 7{\cdot}23\rbrace,$$
with the same content and the sums $30,37$.

**Example 36.13 (one isomorphism, which is only a move (R), and a chain of two moves) [refereed, ANS-378].** Put side by side the pair of Example 35.14 and the pair $\lbrace p^4q\rbrace$, $\lbrace p^2,p^3q\rbrace$ with $p=1000$, $q=1700$:
$$W=\lbrace16^4,27^6,38,1000^4,1700\rbrace,\quad y=\lbrace54^2,75,81,5700\rbrace,$$
$$W'=\lbrace16^5,27^6,38,1000^5,1700\rbrace,\quad y'=\lbrace32,54^2,59,81,2000,4700\rbrace .$$
Both diagrams have 1,524 families and two realizations, and there is exactly one isomorphism. It is a move (R) with $X=\lbrace16^3,16^3{\cdot}27\rbrace$, $X'=\varnothing$ and the unit $\lbrace1000^4{\cdot}1700\rbrace\leftrightarrow\lbrace1000^2,1000^3{\cdot}1700\rbrace$. It is neither a move (N\*) nor a single move (B′). The pair does not need (R): it is joined by a chain of two moves, (N\*) on the first part and (B′) on the second, through
$$(\lbrace16^5,27^6,38,1000^4,1700\rbrace,\ \lbrace32,54^2,59,81,5700\rbrace).$$
The phenomenon is known from Example 29.6, where there are 16 isomorphisms.

### Condition (C3)

**36.14 (C3) does not follow [refereed, ANS-380].** Let $g=uuuv$ satisfy (C1) and (C2), and let $\alpha$ be an isomorphism such that $\alpha\langle g\rangle$ is not simple. Then (C3) can fail. Write $C_1$ for the pair in (C3) with $G=g$. Both examples use the four classes
$$\mathcal E=\bigl\lbrace\lbrace38,43,70,155\rbrace,\lbrace38,77,119\rbrace,\lbrace40,114\rbrace,\lbrace76,118\rbrace\bigr\rbrace$$
of general-intervals, Example 9.8, with $u=116$. There $u^3$ satisfies (C1) and (C2) but not (C3).

(1) *A single (B′).* Let $A$ have the only realization $\mathcal E+\lbrace g\rbrace+\lbrace pp,ppq\rbrace$ with $g=uuuv$, $u=116$, $v=1009$, $p=20011$, $q=300007$. It has 14,700 families. (C1) and (C2) hold for $g$. The exchange of $\langle g\rangle$ and $\langle pp,ppq\rangle$ is an automorphism of the diagram and a single (B′). $C_1$ has three realizations, and two of them do not contain $uu$. One of these is
$$\lbrace38,40,u\rbrace,\lbrace38,u\rbrace,\lbrace76,114,u\rbrace,\lbrace u,118\rbrace,\lbrace43,70,119\rbrace,\lbrace77,155,v\rbrace,\ pp,\ ppq .$$
So (C3) fails.

(2) *Not a single (B′).* Let $u=116$, $v=10007$, $w=2v-u=19898$, and let $A$ be given by the classes $\mathcal E$ and $uuuv,uvw,uw,vv,vvv$. This is an enlargement of the construction of Example 35.14, with different values and an additional class $uvw$, and with $\mathcal E$ added. $A$ is sum-free and has 127,200 families. Besides $\mathcal E$ and $g=uuuv$, its three realizations contain
$$uvw,uvw,vv,vv;\qquad uvw,uw,vv,vvv;\qquad uw,uw,vvv,vvv .$$
Let $B$ be $C_1$ with new values in $\mathcal E$:
$$\begin{array}{l|cccccccccc}\text{old}&38&40&43&70&76&77&114&118&119&155\\\hline\text{new}&380003&400031&430007&700027&760043&770039&1140053&1180049&1190029&1550081\end{array}$$

- The map $\alpha\colon A\to B$ that expands $uuu\mapsto\lbrace uu,uu\rbrace$, $g\mapsto\lbrace uu,uuv\rbrace$ and renames $\mathcal E$ is an isomorphism of diagrams. It is a one-sided move (N\*) with $X=\lbrace uuu,g\rbrace$, so a move (R) without units.
- $\alpha$ is not a single (B′). Otherwise $g$ would be in a unit $U$, since $\alpha\langle g\rangle$ is not simple. As $g$ is in every realization, so is $U$, by (U1). In the first realization $uvw$ overlaps $g$, so $uvw\in U$. But the third realization does not contain $uvw$ (ANS-380).
- (C1) and (C2) hold for $g$ in $A$. $C_1$ has nine realizations, and six of them do not contain $uu$. So (C3) fails. $C_1$ has 394,368 families, so its diagram is not isomorphic to that of $A$.
- Let $A_1$ be $A$ with the new values in $\mathcal E$. The renaming $A\to A_1$ is a local gluing, $g$ is separated in $A_1$, and $B$ is obtained from $A_1$ by the replacement (ii) at $g$.

So a one-sided move with shape T3b is not always a replacement (ii) at $g$ followed by a gluing; here a gluing has to come first. This does not contradict Proposition 36.8 (2), where the move goes to $C_1$ itself. In (1), too, new values in $\mathcal E$ make $g$ separated. The examples do not show that a move (R) is needed.

### Computations and open questions

**36.15 Computations [logs audited in ANS-378 and ANS-379 where stated, and the saved totals again in ANS-382; the two searches of item 8 were run again in ANS-382 with the supplied programs; the older random searches and the censuses were not repeated by the referee].** They are not used in the proofs. "Census" means the 482 comparisons in rank seven of Remark 32.8. A census run goes through all comparisons, but not through all presentations of a move in them, because of the limits below. The legacy random runs were time-limited as specified in their programs. The AP searches in item 8 instead use fixed budgets of 60,000 trials, without an elapsed-time limit. Random instances need not be distinct.

1. *Lemma 36.2* (`testAH.py`; logs audited in ANS-378). 3,361 random presentations built with a class $uuuu$, at most 400 families, at most 6 automorphisms each; census with at most 3 isomorphisms, in one direction. In all 29,407 cases with equal sums and $G\ne zzzz$ the difference is 1. In 8,095 of them some simple family has a non-simple image, so the map does not act member by member. Controls: the difference is not 1 in 16,365 cases with different sums and in 91,045 cases with $G=zzzz$.
2. *Theorem 36.3* (`testAH.py`; logs audited in ANS-378). In the random runs $B$ is obtained by replacing $uuuu$ by $uu,uuu$, only if $uuuu$ lies in every realization; at most 12 isomorphisms. Presentations with more than 16 admissible\* sets were skipped. 4,974 presentations of moves have a group $uuuu\in X$ with kernel members $uu,uuu$ and a nonempty system of units, 351 of them with several realizations. All are single moves (B′). Only the smallest system of units that the map forces was used. In the census (at most 4 isomorphisms, both directions) only 8 presentations have kernel members, and these have no units. The case that $uuuu$ is not in every realization is covered by the proof but was not tested.
3. *Proposition 36.8* (`testAD.py`; log audited in ANS-378). 21,132 random expansions with $X=\lbrace uuu,g\rbrace$, $\psi=\mathrm{id}$, $g$ in every realization, no units, at most 400 families. In 126 another class has the sum of $g$; in all others $g$ is separated. For the 126 the program tested only that $m$ is a class of some realization.
4. *Census, shape T3b without units* (`testAC.py`; log checked in ANS-379). At most 4 isomorphisms, both directions: 21 presentations. In all of them $g$ lies in every realization and is separated, and the result of the replacement is a local gluing of $B$. 9 of them are not single moves (B′).
5. *Shape T3b with units* (`testAK.py`, `testAL.py`; totals audited in ANS-379). Random $A$ with a class $uuuv$, at most 700 families, at most 12 isomorphisms; $g$ is in every realization by construction. Presentations with more than 16 admissible\* sets were skipped. Proposition 36.5 had no violation. In 7,949 cases with units, 681 of them with several realizations, (C2) fails in 22, only because another class has the sum of $g$. In another run 184 cases with units are not single moves (B′). In 171 of these $g$ is separated, and for one of the at most 24 tested isomorphisms to the result of the replacement the remaining map is a local gluing. Since $B$ was built as the result of the rewriting at $g$, this is almost built in. In 3, $g$ is not separated. In 10, $g$ is separated, but for none of the at most 24 tested isomorphisms was the remaining map a gluing or a single (B′). In the census (at most 8 isomorphisms) there are 29 cases, 8 of them with units, and these 8 are single moves (B′).
6. *Theorem 36.6* (`testAM.py`; totals audited in ANS-379). 2,598 groups $g$ with (C1) and an isomorphism such that $\alpha\langle g\rangle$ is not simple: no violation. Only 24 of them have several realizations. For collisions with $t=g$ the program tested only that $m$ is a class of some realization. Control: among the groups with (C1) for which no such isomorphism was found, (C2) fails in another way in 1,967 cases and holds in 166.
7. *(C3)* (`testAN.py`; totals audited in ANS-379). In 297 groups with (C1), (C2) and an automorphism such that $\alpha\langle g\rangle$ is not simple, (C3) holds. It also holds in all 2,556 controls, so this test says nothing about (C3).
8. *(C3), search* (`testAP0.py`, `testAP.py`, saved logs; programs and logs audited, and saved counts reproduced with the supplied programs in ANS-382). Two runs with different random numbers, 60,000 trials each, with three classes, one of them $uuuv$, $u,v\le13$, at most 300 families. They gave 13,125 and 12,805 presentations. In 7,560 and 7,490 of them $g$ satisfies (C1) and (C2). (C3) holds in all. So the examples of 36.14, which were built from a known example, are not of a kind that these searches find. These searches cannot detect a failure of (C3): every generated presentation has three classes, so (C3) follows from (C1),(C2) by general-intervals, Proposition 9.1. Their zero-failure totals therefore provide no additional evidence beyond that theorem.

The referee recomputed Examples 35.14, 36.9, 36.11, 36.12, 36.13 and 36.14 with independent programs.

**Open.**

1. *Separation after a gluing.* Let (C1) and (C2) hold for $g=uuuv$ in $A$, and let $\alpha\langle g\rangle$ be not simple for some isomorphism $\alpha$. Is there a local gluing $A\to A_1$ such that $g$ is separated in $A_1$? We have no proof and no counterexample.
2. *$g$ not in every realization.* Theorem 36.6, Corollary 36.7 and Proposition 36.8 assume that $g=uuuv$ is a class of every realization. The latter two additionally assume $g\in X$. The non-common-class case is not treated here. (This case occurs: see Examples 37.2 and 37.3.)
3. *Question 9.35.* It remains open. By Theorem 36.3 and the symmetry of the definition, a move (R) that expands on one side only and is not a single move (B′) has a group of shape T3b in $X$. Such a pair, for chains of reduced sum-free presentations, is given in Section 37 (Theorem 37.4). (Version 32: see also Theorem 38.5.)

**Programs.** [`v31/`](../../scripts/general-intervals/v31/README.md), in `author/`: `testAH.py` (36.2, 36.3), `exQ3ii.py` (36.10), `exAO.py` (36.9), `exAD.py` (36.11), `exT2.py` (36.12), `exAE.py` (36.13), `exAP.py`, `exAQ.py`, `exAR.py`, `exAS.py` (36.14), `testAC.py`, `testAD.py`, `testAK.py`, `testAL.py`, `testAM.py`, `testAN.py`, `testAP0.py`, `testAP.py` (36.15). They use `lib.py`, `crit.py`, `moveN.py`, `combo.py`, `testP.py` and `repl2.py` of the earlier versions. The referee's programs are in `referee/`. The published `repl2.py` (version 27) stops with a `TypeError` for $G=u^3$ and $G=u^4$ as soon as (C1) holds, because it sorts a missing value; it gives no wrong answer. Repair in `typeG`: `(v is None or g!=T((u,v)))`.

## A pair that needs a move (R) (supplement to paper 6, version 31; Question 9.35)

**Status.** Everything here was produced by AI systems. No human has checked any of it, and nothing in this section is formalized in Lean. Statements, proofs and programs are by Anthropic Claude; the referee was a system of a different model family (OpenAI Codex), in report [`ANS-381`](../../reviews/ANS-381-codex-moveU.md). The label [refereed, ANS-381] means that the statement and a proof were accepted there, or that the data were recomputed there with independent programs. Due to Codex are: the completion of Step 1 of the proof of Theorem 37.4 (the first version had a gap there, see 37.5), the full product argument in Step 0, the exclusion of (R+) in both directions in the form given here, and the exact scope in 37.7. The assembled Section 37 and its proposed cross-reference notes were confirmed in [`ANS-384`](../../reviews/ANS-384-codex-moves37.md).

## 37. A pair that needs a move (R)

Item 2 of Section 30 asks whether there are two presentations that are joined by a move (R) but by no chain of the moves (i)–(iv), (B′) and (N\*). There are, if all presentations in the chain are required to be reduced and sum-free (Theorem 37.4). The move expands on one side only, with $X=\lbrace uuu,uuuv\rbrace$, and has one unit. By Theorems 33.20 and 36.3, a one-sided example must have a group of shape T3b in $X$.

**37.1 Conventions.** *Presentation* means a reduced sum-free pair $(W,y)$. This holds for every intermediate pair in a chain as well. (i)–(iv) are the moves of general-intervals, Conjecture 9.22; (B′), (N\*), (R), (R+) are those of Definitions 19.2, 25.3, 29.2 and 32.2. Two groups *overlap* if they share at least two elements. ${\downarrow}f$ is the set of families below $f$. [P5] is `../intervals/paper.md`, and $N(\cdot)$ is its normal form (Definition 1.0′). A class is *squarefree* if its elements are different values. $F_j$ stands for a squarefree class of size $j$, and $5F_3$ for five such classes, not necessarily equal.

### Two examples

**Example 37.2 (an expanded group $uuuv$ that is not in every realization) [refereed, ANS-381; computer-assisted].** Let
$$W_A=\lbrace15,26,27,31,54,59,62^3,63^2,70,74,112,114,171\rbrace,\quad y_A=\lbrace131,190,200,256,288\rbrace,$$
$$W_B=\lbrace2,27,30,41,47,51,54,67,69^4,84^3,87,88\rbrace,\quad y_B=\lbrace137,138,158,168,208,213\rbrace .$$
Both are reduced and sum-free, with $|W_A|=16$, $|W_B|=17$ and rank 11. The realizations of $A$ are
$$\lbrace62^3,70\rbrace,\lbrace15,63,112\rbrace,\lbrace26,31,74\rbrace,\lbrace27,59,114\rbrace,\lbrace54,63,171\rbrace;$$
$$\lbrace27,31,62,70\rbrace,\lbrace63,63,74\rbrace,\lbrace15,54,62\rbrace,\lbrace26,59,171\rbrace,\lbrace62,112,114\rbrace .$$
$B$ also has two realizations. Each diagram has 11,873 families, and each interval 11,872 elements. Put $u=62$, $v=70$, $x=63$, $y=74$. Then $g=uuuv$ is a class of the first realization only.

Let $\alpha$ expand
$$uuu\mapsto\lbrace69^2\rbrace,\lbrace69^2\rbrace;\qquad g\mapsto\lbrace69^2\rbrace,\lbrace69^2,30\rbrace;\qquad xxy\mapsto\lbrace84^2\rbrace,\lbrace84,54\rbrace,$$
also $uu\mapsto\lbrace69^2\rbrace$, $uuv\mapsto\lbrace69^2,30\rbrace$, $xx\mapsto\lbrace84^2\rbrace$, $xy\mapsto\lbrace84,54\rbrace$, and rename the groups contained in the other classes class by class, in the order written:

| class of $A$ | class of $B$ | class of $A$ | class of $B$ |
|---|---|---|---|
| $62,70,31,27$ | $69,30,47,67$ | $63,15,112$ | $84,2,51$ |
| $62,15,54$ | $69,2,87$ | $63,54,171$ | $84,47,27$ |
| $62,112,114$ | $69,51,88$ | $74,31,26$ | $84,88,41$ |
| $171,26,59$ | $69,27,41$ | $27,114,59$ | $54,87,67$ |

$\alpha$ is an isomorphism of diagrams; the bijection, the equivalence and all 77,249 cover relations were checked. It is a move (N\*) with $X=\lbrace uuu,g,xxy\rbrace$, $X'=\varnothing$, so a one-sided move (R) without units.

$\alpha$ is not a single (B′). Otherwise $g$ would be in a unit $U$, since $\alpha\langle g\rangle$ is not simple. The class $\lbrace27,31,u,v\rbrace$ of the second realization overlaps $g$, so by (U1) $U$ would be contained in the second realization, which does not contain $g$.

**Example 37.3 (the pair of the theorem) [refereed, ANS-381; computer-assisted].** Let
$$W_A=\lbrace19,25,50,56,71,90,101,139,159^3,161^4,167,174,181,222,254,270,286,309\rbrace,$$
$$y_A=\lbrace391,434,454,463,527,532,734\rbrace,$$
$$W_B=\lbrace20,55,100,141,147,150,168,179,196,214,242,249,253,269^4,286^5,305,340\rbrace,$$
$$y_B=\lbrace537,538,572,577,633,753,777,878\rbrace .$$
Here $|W_A|=23$, $|W_B|=24$, and both ranks are 16. Both pairs are reduced and sum-free, and each has exactly two realizations:

| | $R_1$ | $R_0$ |
|---|---|---|
| $A$ | $\lbrace159^3,50\rbrace$, $\lbrace25,90,167,181\rbrace$, $\lbrace19,161,254\rbrace$, $\lbrace56,161,174\rbrace$, $\lbrace71,161,222\rbrace$, $\lbrace101,161,270\rbrace$, $\lbrace139,286,309\rbrace$ | $\lbrace161^4,90\rbrace$, $\lbrace50,159,254\rbrace$, $\lbrace25,159,270\rbrace$, $\lbrace101,159,174\rbrace$, $\lbrace19,222,286\rbrace$, $\lbrace56,167,309\rbrace$, $\lbrace71,139,181\rbrace$ |
| $B$ | $\lbrace269^2\rbrace$, $\lbrace269^2,340\rbrace$, $\lbrace20,100,147,305\rbrace$, $\lbrace168,179,286\rbrace$, $\lbrace141,150,286\rbrace$, $\lbrace55,196,286\rbrace$, $\lbrace214,253,286\rbrace$, $\lbrace242,249,286\rbrace$ | $\lbrace286^2\rbrace$, $\lbrace286^3,20\rbrace$, $\lbrace168,269,340\rbrace$, $\lbrace55,253,269\rbrace$, $\lbrace150,214,269\rbrace$, $\lbrace179,269,305\rbrace$, $\lbrace141,147,249\rbrace$, $\lbrace100,196,242\rbrace$ |

*Sizes.* On both sides $|{\downarrow}R_1|=7\cdot15\cdot5^5=328{,}125$ and $|{\downarrow}R_0|=12\cdot5^6=187{,}500$. The only families below both realizations are $\varnothing$ and one pair, $\langle50,159\rangle$ in $A$ and $\langle269,340\rangle$ in $B$. So each diagram has $328{,}125+187{,}500-2=515{,}623$ families. The only nontrivial equivalence is between the two realizations, so each interval has 515,622 elements. There are 66 groups in $A$ and 62 in $B$.

*The map.* Put $u=159$, $v=50$, $x=161$, $y=90$ and $p=269$, $q=340$, $z=286$, $t=20$. The map $\alpha$ is given by:

1. *Expansions.* $uuu\mapsto\lbrace pp,pp\rbrace$ and $uuuv\mapsto\lbrace pp,ppq\rbrace$; also $uu\mapsto pp$, $uuv\mapsto ppq$.
2. *Unit.* ${\downarrow}\lbrace x^4y\rbrace$ is mapped to ${\downarrow}\lbrace zz,zzzt\rbrace$ by the isomorphism of [P5, Theorem 5.2]:

| family | image | family | image |
|---|---|---|---|
| $\varnothing$ | $\varnothing$ | $xx,xy$ | $zz,zt$ |
| $xx$ | $zz$ | $xxx,xy$ | $zz,zz,zt$ |
| $xy$ | $zt$ | $xx,xxy$ | $zzzt$ |
| $xxx$ | $zz,zz$ | $xxxy$ | $zz,zzt$ |
| $xxy$ | $zzt$ | $xxxx$ | $zz,zzz$ |
| $xx,xx$ | $zzz$ | $xxxxy$ | $zz,zzzt$ |

3. *Renaming.* The groups contained in the other twelve classes are renamed class by class, in the order written:

| class of $A$ | class of $B$ | class of $A$ | class of $B$ |
|---|---|---|---|
| $159,50,254$ | $269,340,168$ | $161,101,270$ | $286,214,253$ |
| $159,101,174$ | $269,214,150$ | $161,254,19$ | $286,168,179$ |
| $159,270,25$ | $269,253,55$ | $161,174,56$ | $286,150,141$ |
| $19,222,286$ | $269,179,305$ | $161,222,71$ | $286,55,196$ |
| $56,167,309$ | $141,249,147$ | $286,309,139$ | $286,249,242$ |
| $71,181,139$ | $196,242,100$ | $90,25,181,167$ | $20,305,147,100$ |

The renaming is not induced by one map of the values; for example $25$ goes to $55$ in one class and to $305$ in another. It is well defined on groups.

$\alpha$ is an isomorphism of diagrams. The bijection, the equivalence and all 4,809,374 cover relations were checked. It is a one-sided move (R) with
$$X=\lbrace uuu,uuuv\rbrace,\quad X'=\varnothing,\qquad\text{unit }\lbrace x^4y\rbrace\leftrightarrow\lbrace zz,zzzt\rbrace .$$
$X$ is admissible\*. After the rewriting there are 57 core groups, and the conditions of Definition 29.2 were checked for all of them. Condition (U2) and the equivalence condition $(c_{\mathrm{full}})$ hold because all equivalence classes of proper families are singletons.

### The theorem

**Theorem 37.4 [refereed, ANS-381, with the repair in Step 1; the finite data by computer].** The presentations $A$ and $B$ of Example 37.3 are joined by one move (R). They are not joined by any chain of moves (i)–(iv), (B′) and (N\*) in which all presentations are reduced and sum-free. This remains true if moves (R+) are allowed as well.

*Proof.* The first statement is Example 37.3. Let $\mathcal Q$ be the diagram of $A$, $b=\langle uv\rangle$ the common atom of its two branches ${\downarrow}R_1$ and ${\downarrow}R_0$, and $I$ the interval of $A$.

*Step 0: every presentation in a chain has the diagram $\mathcal Q$.* (B′), (N\*) and (R+) preserve the diagram. (i)–(iv) preserve the interval, and for reduced sum-free pairs isomorphic intervals imply isomorphic diagrams (general-intervals, Theorem 9.84; for (i)–(iv) also Theorem 9.25). Only the existence of an isomorphism is used, not that a given isomorphism of intervals lifts.

The moves (i)–(iv) are defined for lists, which stand for products. We show that $I$ is not a product of two nontrivial posets. Let $A_1$ and $A_0$ be the sets of atoms that lie only below $R_1$, and only below $R_0$. Both are nonempty. For $a\in A_1$ and $c\in A_0$ the only common upper bound is the top, because a proper common upper bound would be a single family in one of the branches, and that branch would contain both atoms. Suppose $I=P\times Q$ with both factors nontrivial. Every atom belongs to one factor. If $a$ and $c$ belonged to different factors, they would have a common upper bound of rank two; but the top has rank 16. So all atoms of $A_1\cup A_0$ belong to the same factor. The top of this factor is a common upper bound of some $a\in A_1$ and $c\in A_0$, so it is the top of $I$, and the other factor is trivial, a contradiction.

So every list in a chain has exactly one member with a nontrivial interval, and we may speak of single presentations. Move (iii) never separates or joins two nontrivial parts. Move (iv) does not apply in either direction, because a presentation with diagram $\mathcal Q$ is not value-injective: its top has two realizations.

*Step 1: there are two types.* Let $C=(W_C,y_C)$ be a presentation with diagram $\mathcal Q$. Fix an isomorphism, and let $S_1,S_0$ be the realizations of $C$ that correspond to $R_1,R_0$, and $b_C$ the common atom. We have
$$N(R_1)=\lbrace uu,uuv\rbrace+F_4+5F_3,\qquad N(R_0)=\lbrace xx,xxxy\rbrace+6F_3 .$$
By [P5, Theorem 1.2 and Proposition 3.7], $N(S_i)$ has classes of the same sizes and, for size at least three, the same multiplicities as $N(R_i)$, and the isomorphism of the normalized branches is a gluing composed with an automorphism from the list of nine exceptional kinds of components. For $N(S_0)$ this gives $\lbrace rr,rrrs\rbrace+6F_3$. For $N(S_1)$ there are two possibilities. A gluing may exchange $ww$ and $wt$ below $wwt$, so the special component is $\lbrace ww,wwt\rbrace$ or $\lbrace wt,wwt\rbrace$.

The second possibility is excluded by the common atom.

- *In the second branch.* $b$ lies in the squarefree class $\lbrace254,u,v\rbrace$ of $R_0$. No component of $N(R_0)$ is of one of the nine exceptional kinds. So the isomorphism of the normalized second branches is induced by a gluing, and it maps this class to a squarefree class. Hence $b_C$ is a pair of two different values.
- *In the first branch.* $b=\langle uv\rangle$ lies below the component $\lbrace uu,uuv\rbrace$. Every automorphism of the lower set of this component fixes both of its atoms, because $\langle uu\rangle$ has three elements of rank two above it and $\langle uv\rangle$ has two. If the special component of $N(S_1)$ were $\lbrace wt,wwt\rbrace$, the gluing would map the class $uu$ to $wt$, and therefore $uv$ to $ww$. Then $b_C=\langle ww\rangle$, a contradiction.

The normalization maps fix the atoms, so $b_C$ is the same pair in both normalized branches. We obtain
$$N(S_1)=\lbrace ww,wwt\rbrace+F_4+5F_3,\qquad N(S_0)=\lbrace rr,rrrs\rbrace+6F_3,\qquad b_C=\langle wt\rangle .$$

Each step of the normalization adds one element and creates at least one class of size two, and classes of size two are never removed. $N(S_1)$ and $N(S_0)$ have one such class each, so at most one step was made in each. The steps $w^2t\mapsto\lbrace ww,wt\rbrace$ and $w^3\mapsto\lbrace ww,ww\rbrace$ would give two classes of size two, and $w^4\mapsto\lbrace ww,www\rbrace$ would give a class $www$. There remains $w^4t\mapsto\lbrace ww,wwwt\rbrace$ for $S_0$ and $w^3t\mapsto\lbrace ww,wwt\rbrace$ for $S_1$. So

| | 23 elements | 24 elements |
|---|---|---|
| $S_1$ | $\lbrace w^3t\rbrace+F_4+5F_3$ | $\lbrace ww,wwt\rbrace+F_4+5F_3$ |
| $S_0$ | $\lbrace r^4s\rbrace+6F_3$ | $\lbrace rr,rrrs\rbrace+6F_3$ |

Since $C$ is reduced, both realizations use all of $W_C$. So they have the same number of elements, and $C$ is of

- **type I**: $|W_C|=23$, with $g_C=w^3t\in S_1$ and $h_C=r^4s\in S_0$; or
- **type II**: $|W_C|=24$, with $ww,wwt\in S_1$ and $rr,rrrs\in S_0$.

$A$ is of type I and $B$ of type II. The branches have different sizes, 328,125 and 187,500, so every isomorphism between diagrams of such presentations maps $S_1$ to $S'_1$ and $S_0$ to $S'_0$. A chain from $A$ to $B$ contains a step between a presentation $C$ of type I and a presentation $D$ of type II, with realizations $S'_1,S'_0$. We show that no such step exists. We use that *a presentation of type I has no class that lies in both realizations*: for such a class $K$ the element $\langle K\rangle$ would be below both, so $\langle K\rangle=b_C$ and $K$ would be a pair; but $S_1$ has no class of size two.

*Step 2: (i)–(iv).* A local gluing (i) preserves the sizes of the classes, so $|W|$. A replacement (ii), in either direction, needs a class common to all realizations of $C$, and there is none. (iii) and (iv) were treated in Step 0.

*Step 3: (B′).* Suppose a move (B′) between $C$ and $D$ gives the isomorphism $\beta$ from the diagram of $C$ to that of $D$. ((B′) is symmetric.) The element $\beta\langle g_C\rangle$ has rank 3 and lies below $S'_1$. If it were simple, it would be a group with four elements, so the class $F_4$ of $S'_1$, whose lower set has 15 elements. But $|{\downarrow}\langle g_C\rangle|=7$. So $\beta\langle g_C\rangle$ is not simple. Core groups have simple images, so $g_C$ is contained in a class of a unit, and by (U1) for $S_1$ there is a unit $U$ with $g_C\in U\subseteq S_1$. The pair $wt$ of $b_C$ is contained in $g_C$ and in a class $E$ of $S_0$. So $E$ overlaps $g_C$, and (U1) for $S_0$ gives $U\subseteq S_0$. Then $g_C$ lies in both realizations, a contradiction.

*Step 4: (N\*).* (N\*) is symmetric, so let $\beta$ go from $C$ to $D$, with admissible\* sets $X_C$, $X_D$. The class $h_C=r^4s$ has none of the shapes T2, T3a, T3b, T4a. So $h_C\notin X_C$, and $\beta\langle h_C\rangle$ is obtained from the family $\lbrace\psi(h_C)\rbrace$ by undoing the expansions of $X_D$. Every expansion has two members, so a family with one member is not changed. Hence $\beta\langle h_C\rangle=\langle\psi(h_C)\rangle$ is simple of rank 4, and $\psi(h_C)$ is a group with five elements. But the classes of $D$ have at most four elements, a contradiction.

*Step 5: (R+).* On one of its two sides, a move (R+) has a common member $a^4b$, which lies in every rewritten realization (Definition 32.1). No expansion produces a member with five elements, so $a^4b$ is a class of every realization of that side. A presentation of type I has no common class, and one of type II has no class with five elements. So neither $C$ nor $D$ can be this side. $\square$

**37.5 Remark (the gap in the first version) [refereed, ANS-381].** The first version of Step 1 took $\lbrace ww,wwt\rbrace$ as the special component of $N(S_1)$ without excluding $\lbrace wt,wwt\rbrace$. The first branch alone does not exclude it: $\lbrace aa,aab\rbrace\leftrightarrow\lbrace ab,aab\rbrace$ is a gluing. The referee found this and gave the argument with the common atom that is used above.

**37.6 Why (R) is needed here.** In $R_1$ the class $uuuv$ has to be expanded: the pair $uv$ also lies in a class of $R_0$, so $uuuv$ cannot be in a unit, and (B′) cannot change it. In $R_0$ the class $x^4y$ has to be exchanged by a unit, because it has no expandable shape, and (N\*) cannot change it. Each change adds one element. If only one of them were made, the two realizations would have different numbers of elements. So there is no presentation in between. In Example 29.6 there is one.

**37.7 What the examples do and do not refute [refereed, ANS-381].** Theorems 33.20 and 36.3 reduce one-sided moves with shapes T2, T3a and T4a to one move (B′). For shape T3b two natural expectations are false.

- *"If a one-sided move (R) expands $g=uuuv$, then $g$ is a class of every realization."* Example 37.2 refutes this, and so does Example 37.3.
- *"Every one-sided move (R) is a chain of local gluings, replacements (ii) and one move (B′)."* Theorem 37.4 refutes this, for chains of reduced sum-free presentations.

The examples do not refute the second statement under the additional assumption that $g$ is a class of every realization. In both of them $g$ lies in one realization only. So they say nothing about Open 1 of Section 36. They also do not affect the results of Section 36 that assume that $g$ is in every realization.

**37.8 Scope and dependencies.**

1. *Only reduced sum-free presentations.* Step 0 uses Theorem 9.84, which is stated for them. Chains through pairs that are not sum-free or not reduced are not excluded. (Version 32: Theorem 38.6 excludes them, if the moves (B′), (N\*) and (R+) are used with all their defining conditions and (i)–(iv) only where they are defined. Theorem 9.84 is not extended.)
2. *Cited results.* The proof uses [P5, Theorem 1.2 and Proposition 3.7] and Theorem 9.84, with the dependencies on computations stated there. They were not checked again in ANS-381.
3. *Finite data.* The realizations, the numbers of families, sum-freeness, the equivalences, the maps and the kinds of the moves in 37.2 and 37.3 were computed from the definitions with the programs below, and recomputed in ANS-381 with programs written independently. The counts of cover relations and of core groups are from ANS-381.
4. *How the examples were found.* The shapes of the classes were fixed first, so that the changes in the two realizations add the same number of elements. Then the sums of the two realizations were matched, and values were chosen that solve the resulting linear equations and give no further realization. This was not an exhaustive search.

**Open.**

1. *Intermediate pairs that are not sum-free.* Are $A$ and $B$ of Example 37.3 joined by a chain of (i)–(iv), (B′) and (N\*) if such pairs are allowed? (Version 32: no, if these moves are used with all their defining conditions and (i)–(iv) only where they are defined; see Theorem 38.6.)
2. *The smallest example.* What is the smallest pair of presentations that needs a move (R)? The example has 23 and 24 elements and rank 16. We do not claim that it is minimal. (Version 32: Proposition 38.7 shows that the example is smallest within its design. The general question is open.)
3. *Question 9.35.* Do the moves (i)–(iv), (B′), (N\*), (R) and (R+) connect all presentations with isomorphic diagrams? ((B′) and (N\*) are special cases of (R).) By Theorem 37.4, (R) cannot be left out of this list, if all presentations in a chain are reduced and sum-free. Whether the list is sufficient is not known. (Version 32: no, the list is not sufficient; see Theorem 38.5. A further move (L) is defined in 38.9. Whether (i)–(iv) and (L) suffice is open.)

**Programs.** [`v31/`](../../scripts/general-intervals/v31/README.md), in `author/`: `exBG.py`, `exBH.py` (37.2: values, check), `exBL.py`, `exBM.py` (37.3: shapes, values), `exBN.py` (37.3: check). They use `lib.py`, `crit.py`, `testP.py` and `exBD.py`. The programs of the referee are in `referee/ans381/`.

## The moves (R) and (R+) do not suffice, and a further move (L) (supplement to paper 6, version 32; Question 9.35)

**Status.** Everything here was produced by AI systems. No human has checked any of it, and nothing in this section is formalized in Lean. Statements, proofs and programs are by Anthropic Claude; the referee was a system of a different model family (OpenAI Codex), in reports [`ANS-383`](../../reviews/ANS-383-codex-moveV.md), [`ANS-385`](../../reviews/ANS-385-codex-moveW.md), [`ANS-386`](../../reviews/ANS-386-codex-moveX.md) and [`ANS-387`](../../reviews/ANS-387-codex-moveY.md). The label [refereed, ANS-38x] names the report in which the statement and a proof were accepted, if necessary after a repair that is included here. Due to Codex are: the argument that the moves preserve the diagram for pairs that are not sum-free (38.2), Example 38.8 and the comparison after it, the requirement on the maps $a_j$ in Definition 38.9 and the example that shows that it is needed, and the proof of Theorem 38.10 for several special classes. The assembled Section 38 and its proposed cross-reference notes were confirmed in [`ANS-391`](../../reviews/ANS-391-codex-moves38.md), with corrections of the history and of wording, which are made.

**History.** The results of Proposition 38.3 for Example 37.3 and the extension now stated in Theorem 38.6(1) were accepted in ANS-383 before version 31 was published. They were deferred to version 32 because including them would have contradicted the statement in Section 37, Open 1, that the extension remained open. Separately, ANS-383 found that the original Proposition V.3 was false without exclusivity assumptions on the two special classes; Example 38.8 is its counterexample. The author independently identified gaps in that proof and added the source-side exclusivity assumptions used in Proposition 38.7. ANS-385 accepted the corrected statement and proof.

## 38. The moves (R) and (R+) do not suffice

Open 3 of Section 37 asks whether the moves (i)–(iv), (B′), (N\*), (R) and (R+) connect all presentations with isomorphic diagrams. They do not (Theorem 38.5). This also holds if intermediate pairs are allowed that are not reduced or not sum-free, and the same extension holds for Theorem 37.4 (Theorem 38.6). This answers Open 1 and Open 3 of Section 37.

The idea is as follows. In Example 37.3 the pair common to the two realizations lies below a class $uuuv$, which can be expanded. In Example 38.4 it lies below a class $x^4y$. This class has no expandable shape. It is not in a unit, because a class of the other realization overlaps it. It is not a common member as in (R+), because it lies in one realization only. A move (L) that allows such classes is defined in 38.9. It contains (R) and (R+), and it joins the pair of Example 38.4. Whether (i)–(iv) and (L) suffice is open.

### Pairs that are not reduced or not sum-free

**38.1 Conventions.** Those of 37.1, except that *presentation* is replaced by two notions. A *reduced sum-free presentation* is as in 37.1. A *general pair* is a pair $(W,y)$ of finite multisets of positive integers such that $y$ is obtained by grouping $W$; it need not be reduced or sum-free. Realizations of a general pair may have classes with one element. The families in $D$ have only members with at least two elements, and $f\approx g$ means that $f$ and $g$ give the same element of $[W,y]$. The rank of a family is $\sum_g(|g|-1)$; every realization has rank $|W|-|y|$, and every family of this rank is a realization.

An *extended chain* is a finite chain of general pairs (or lists of them) in which

- the moves (B′), (N\*), (R), (R+) are used between general pairs with **all** their defining conditions, where $\approx$ is the equivalence just described;
- the moves (i)–(iv) are used only where they are defined, that is, between lists of reduced sum-free presentations.

**38.2 The moves preserve the diagram of general pairs [refereed, ANS-383 for (B′) and (N\*), ANS-386 for (R) and (R+)].** The parts of the proofs of Theorems 19.3, 29.3 and 32.4 and of Section 25 that concern the order use only packing, overlap and the conditions of the definitions. For the equivalence, let $C(f)$ be the content of $f$, let $e_w$ be the basis element of a value $w$ in the free abelian group on the values, and put
$$\Delta(f)=\sum_{g\in f}e_{\sigma(g)}-\sum_{a\in C(f)}e_a .$$
Then $f\approx g$ if and only if $\Delta(f)=\Delta(g)$, and $\Delta$ is additive. So a common subfamily can be removed from equivalent families. This is the only property of $\approx$ that the proof of Theorem 19.3 needs; that content and sums are determined separately, which needs sum-freeness, is not used. For (N\*), (R) and (R+) the equivalence of families that are not realizations is part of the conditions, and no such family is equivalent to a realization, because equivalent families have the same rank. This does not extend Theorem 9.84, and nothing is claimed about marks.

**Proposition 38.3 (the two types) [refereed, ANS-383, ANS-385, ANS-386].** Let $\mathcal Q$ be the diagram of Example 37.3 or of Example 38.4 below, and let $C=(W,y)$ be a general pair whose diagram is isomorphic to $\mathcal Q$. Then $C$ has exactly two realizations $S_1,S_0$. They have the same classes with one element, with multiplicities. Without these classes, $S_1$ and $S_0$ have the same number of elements, 23 or 24, and their classes have the shapes of type I or type II in the proof of Theorem 37.4 or of Theorem 38.5, respectively.

*Proof.* An isomorphism preserves the rank, so $C$ has exactly two families of rank $|W|-|y|$, that is, two realizations. Number them so that ${\downarrow}S_i\cong{\downarrow}R_i$. The part of Step 1 (of the proof of Theorem 37.4 or 38.5) that determines the shapes uses the isomorphisms of the two branches, their common atom, and [P5], which concerns multisets and needs neither sum-freeness nor reducedness. It gives the shapes and the numbers $n_i\in\lbrace23,24\rbrace$ of elements in classes of $S_i$ with at least two elements. In each case seven of these classes have at least three elements.

Let $a_i(w)$ be the number of classes $\lbrace w\rbrace$ in $S_i$, and suppose $a_0(w)>a_1(w)$ for some $w$. The multiplicity of $w$ in $y$ is the same for both realizations, so $S_1$ has a class $K$ with $|K|\ge2$ and $\sigma(K)=w$. The value $w$ occurs at least $a_0(w)$ times in $W$, so some copy of $w$ lies in a class $K'$ of $S_1$ with at least two elements. The values are positive, so $w\notin K$ and $K'\ne K$. Then
$$S_1^{*}=S_1-\lbrace K',K\rbrace+\lbrace K'-w+K,\ \lbrace w\rbrace\rbrace$$
has the same content and the same sums, so it is a realization, and it is different from $S_1$. At least five of the seven classes of $S_1$ with at least three elements are also classes of $S_1^{*}$. So $S_1^{*}\ne S_0$, because below both $S_1$ and $S_0$ there are only $\varnothing$ and one atom. This is a third realization, a contradiction. By symmetry $a_0=a_1$, and then $n_1=n_0$. $\square$

### An example that (R) and (R+) do not reach

**Example 38.4 [refereed, ANS-386; computer-assisted].** Let
$$W_A=\lbrace5,48,66,69^3,88,95,96^4,102,113,116,136,182,184,221,225,257,301,403\rbrace,$$
$$y_A=\lbrace237,346,365,432,510,614,629\rbrace,$$
$$W_B=\lbrace5,12,47,56,68,85,97,152,170,176,192^4,198^5,206,212,250,292,324\rbrace,$$
$$y_B=\lbrace271,384,396,447,459,466,569,918\rbrace .$$
Here $|W_A|=23$, $|W_B|=24$, and both ranks are 16. Both pairs are reduced and sum-free, and each has exactly two realizations:

| | $R_1$ | $R_0$ |
|---|---|---|
| $A$ | $\lbrace96^4,48\rbrace$, $\lbrace66,69,102\rbrace$, $\lbrace69,184,257\rbrace$, $\lbrace69,95,182\rbrace$, $\lbrace88,225,301\rbrace$, $\lbrace5,221,403\rbrace$, $\lbrace113,116,136\rbrace$ | $\lbrace69^3,225\rbrace$, $\lbrace48,96,221\rbrace$, $\lbrace66,96,184\rbrace$, $\lbrace5,96,136\rbrace$, $\lbrace96,113,301\rbrace$, $\lbrace95,116,403\rbrace$, $\lbrace88,102,182,257\rbrace$ |
| $B$ | $\lbrace198^2\rbrace$, $\lbrace198^3,324\rbrace$, $\lbrace68,192,206\rbrace$, $\lbrace5,192,250\rbrace$, $\lbrace85,192,292\rbrace$, $\lbrace97,170,192\rbrace$, $\lbrace12,47,212\rbrace$, $\lbrace56,152,176\rbrace$ | $\lbrace192^2\rbrace$, $\lbrace192^2,12\rbrace$, $\lbrace47,198,324\rbrace$, $\lbrace5,68,198\rbrace$, $\lbrace56,198,212\rbrace$, $\lbrace97,152,198\rbrace$, $\lbrace85,176,198\rbrace$, $\lbrace170,206,250,292\rbrace$ |

*Sizes.* On both sides $|{\downarrow}R_1|=12\cdot5^6=187{,}500$ and $|{\downarrow}R_0|=7\cdot15\cdot5^5=328{,}125$. The only families below both realizations are $\varnothing$ and one pair, $\langle48,96\rangle$ in $A$ and $\langle198,324\rangle$ in $B$. So each diagram has $515{,}623$ families. The only nontrivial equivalence is between the two realizations, so each interval has 515,622 elements. There are 66 groups in $A$ and 62 in $B$.

*The map.* Put $x=96$, $y=48$, $u=69$, $v=225$ and $z=198$, $t=324$, $p=192$, $q=12$. The map $\alpha\colon A\to B$ is given by:

1. ${\downarrow}\lbrace x^4y\rbrace$ is mapped to ${\downarrow}\lbrace zz,zzzt\rbrace$ by the isomorphism of [P5, Theorem 5.2], written out in the table of Example 37.3.
2. $uuu\mapsto\lbrace pp,pp\rbrace$ and $uuuv\mapsto\lbrace pp,ppq\rbrace$; also $uu\mapsto pp$, $uv\mapsto pq$, $uuv\mapsto ppq$.
3. The groups contained in the other twelve classes are renamed class by class, in the order written:

| class of $A$ in $R_1$ | class of $B$ | class of $A$ in $R_0$ | class of $B$ |
|---|---|---|---|
| $69,66,102$ | $192,68,206$ | $96,48,221$ | $198,324,47$ |
| $69,184,257$ | $192,5,250$ | $96,66,184$ | $198,68,5$ |
| $69,95,182$ | $192,85,292$ | $96,5,136$ | $198,212,56$ |
| $225,301,88$ | $192,97,170$ | $96,113,301$ | $198,152,97$ |
| $221,5,403$ | $12,47,212$ | $95,403,116$ | $198,85,176$ |
| $136,113,116$ | $56,152,176$ | $102,257,182,88$ | $206,250,292,170$ |

As in Example 37.3, the renaming is well defined on groups, but it is not induced by one map of the values.

$\alpha$ is an isomorphism of diagrams. The bijection, the equivalence and all 4,809,374 cover relations were checked. There is also a structural reason: the branches meet only in $\varnothing$ and one atom, and only the two realizations are equivalent, so any two isomorphisms of the branches that agree on this atom give an isomorphism of diagrams.

**Theorem 38.5 (the moves (R) and (R+) do not suffice) [refereed, ANS-386; the finite data by computer].** The presentations $A$ and $B$ of Example 38.4 have isomorphic diagrams, but they are not joined by any chain of moves (i)–(iv), (B′), (N\*), (R) and (R+) through reduced sum-free presentations.

*Proof.* Let $\mathcal Q$ be the diagram of $A$ and $b=\langle xy\rangle$ the common atom of the two branches.

*Step 0.* Every presentation in a chain has the diagram $\mathcal Q$, every list in the chain has exactly one member with a nontrivial interval, and (iii) and (iv) play no role. The proof is Step 0 of the proof of Theorem 37.4. It uses only that the moves preserve the diagram (now including (R), Theorem 29.3), that the two branches meet in $\varnothing$ and one atom, that each branch has further atoms, that the rank is 16, and that the top has two realizations.

*Step 1: two types.* Let $C$ be a presentation with diagram $\mathcal Q$, let $S_1,S_0$ be the realizations that correspond to $R_1,R_0$, and $b_C$ the common atom. The two branches have different sizes, so every isomorphism of such diagrams respects this labelling. We have
$$N(R_1)=\lbrace xx,xxxy\rbrace+6F_3,\qquad N(R_0)=\lbrace uu,uuv\rbrace+F_4+5F_3 .$$

*First branch.* No component of $N(R_1)$ is of one of the nine exceptional kinds of [P5, Theorem 1.2]. So the isomorphism of the normalized branches is induced by a gluing, and on $xxxy$ it is given by a bijection of values [P5, Proposition 3.7]. Hence
$$N(S_1)=\lbrace ww,wwwt\rbrace+6F_3,\qquad b_C=\langle wt\rangle,\qquad w\ne t .$$

*Second branch.* Because of the gluing $\lbrace aa,aab\rbrace\leftrightarrow\lbrace ab,aab\rbrace$ there are two possibilities,
$$N(S_0)=\lbrace rr,rrs\rbrace+F_4+5F_3\qquad\text{or}\qquad N(S_0)=\lbrace rs,rrs\rbrace+F_4+5F_3 .$$

Each step of the normalization adds one element and creates a class of two equal elements, and classes of size two are never removed. $N(S_1)$ has one class of size two, so at most one step was made, and it is $w^4t\mapsto\lbrace ww,wwwt\rbrace$. In the first case for $N(S_0)$ at most one step was made, and it is $r^3s\mapsto\lbrace rr,rrs\rbrace$; the other steps would leave two classes of size two or a class $rrr$. In the second case there is no class of two equal elements, so no step was made. Since $C$ is reduced, both realizations use all of $W_C$, so they have the same number of elements:

| | type I | type II |
|---|---|---|
| $\lvert W_C\rvert$ | 23 | 24 |
| $S_1$ | $\lbrace w^4t\rbrace+6F_3$ | $\lbrace ww,wwwt\rbrace+6F_3$ |
| $S_0$ | $\lbrace r^3s\rbrace+F_4+5F_3$ | $\lbrace rr,rrs\rbrace+F_4+5F_3$ or $\lbrace rs,rrs\rbrace+F_4+5F_3$ |

$A$ is of type I and $B$ of type II. We use three properties.

- (1) In type I no class lies in both realizations. For such a class $K$ we would have $\langle K\rangle=b_C$, so $K$ would be a pair; but $S_1$ has no class of size two.
- (2) In type II every class of a realization has at most four elements.
- (3) In type I some squarefree class $E$ of $S_0$ contains $wt$. Indeed, $b$ lies below the squarefree class $\lbrace48,96,221\rbrace$ of $R_0$, which is a component of its own in $N(R_0)$. The automorphisms in [P5, Theorem 1.2] are the identity on this component, and a gluing maps the class to a squarefree class of $N(S_0)$. The normalization fixes atoms and changes only the special component, so this is a class of $S_0$.

A chain from $A$ to $B$ contains a step between a presentation $C$ of type I and a presentation $D$ of type II. We show that there is no such step.

*Step 2: (i)–(iv).* A local gluing preserves $|W|$. A replacement (ii), in either direction, needs classes of $C$ that are common to all realizations, against (1).

*Step 3: (R), including (B′) and (N\*).* The inverse of a move (R) is a move (R), so let the move go from $C$ to $D$, with sets $X,X'$ and $\alpha=c_{X'}\circ\Phi\circ e_X$. Put $G=w^4t\in S_1$. Neither $G$ nor $E$ has an expandable shape. So $G\in e_X(S_1)$ and $E\in e_X(S_0)$.

Suppose that $G$ is contained in a member of a unit $U$. This member overlaps $G$. By (U1) for $e_X(S_1)$, $U\subseteq e_X(S_1)$, and no member of $e_X(S_1)-U$ overlaps a member of $U$; so $G\in U$. The class $E$ overlaps $G$, because both contain $wt$. By (U1) for $e_X(S_0)$, $U\subseteq e_X(S_0)$, and so $G\in e_X(S_0)$. No expansion has a member with five elements. So $G$ is a class of $S_0$, against (1).

Hence $G$ is a core group, and $\Phi\langle G\rangle=\langle\psi(G)\rangle$. Every expansion has two members, so $c_{X'}$ does not change a family with one member, and $\alpha\langle G\rangle=\langle\psi(G)\rangle$. Since $\alpha$ preserves the rank, $\psi(G)$ has five elements. It is contained in a class of a realization of $D$, against (2).

*Step 4: (R+).* On one of its two sides, a move (R+) has a common member $a^4b$, which lies in every rewritten realization. No expansion produces it, so it is a class of every realization of this side. For $C$ this contradicts (1), and for $D$ it contradicts (2). $\square$

**Theorem 38.6 (extended chains) [refereed, ANS-383 and ANS-385 for Example 37.3, ANS-386 and ANS-387 for Example 38.4].**

1. The presentations of Example 37.3 are not joined by any extended chain of moves (i)–(iv), (B′), (N\*) and (R+).
2. The presentations of Example 38.4 are not joined by any extended chain of moves (i)–(iv), (B′), (N\*), (R) and (R+).

*Proof.* By 38.2 and the Step 0 argument, every list in the chain has exactly one factor with a nontrivial interval, and that factor has diagram $\mathcal Q$. Apply Proposition 38.3 to this factor. It is of type I or II, where "number of elements" means the number of elements in classes with at least two elements. The steps that exclude a move between the two types (Steps 2–5 of the proof of Theorem 37.4, Steps 2–4 of the proof of Theorem 38.5) concern only classes with at least two elements, overlap, (U1) and the rank. Classes with one element are not members of families and do not overlap anything. So these steps remain valid, with "common class" read as "common class with at least two elements". $\square$

### The size of Example 37.3 within its design

**Proposition 38.7 [refereed, ANS-385].** Let $A$ and $B$ be as follows, in the notation of Example 37.3.

- (D1) $A$ and $B$ are reduced and sum-free, each with exactly two realizations $R_1,R_0$ and $R'_1,R'_0$.
- (D2) There is a move (R) from $A$ to $B$ that maps $R_i$ to $R'_i$, with $X=\lbrace uuu,uuuv\rbrace$, $X'=\varnothing$ and the single unit $\lbrace x^4y\rbrace\leftrightarrow U'=\lbrace zz,zzzt\rbrace$. Here $uuuv\in R_1$, $x^4y\in R_0$, the pair $uv$ is contained in a class of $R_0$, all other groups are core groups, and
$$uuuv\notin R_0,\qquad x^4y\notin R_1 .$$
- (D3) Apart from $pp=\psi(uu)$ and $zz$, no class of a realization of $A$ or $B$ has two elements.

Then $R'_1$ and $R'_0$ have at least 8 classes, $|W_B|\ge24$ and $|W_A|\ge23$. Example 37.3 attains both bounds.

*Proof.* Let $ppq=\psi(uuv)$ and $pq=\psi(uv)$. Then $pp,ppq\in R'_1$.

*(a) $U'$ lies in $R'_0$ only.* The rewritten $R_1$ does not contain $x^4y$, since no expansion produces a member with five elements. So $U'\not\subseteq R'_1$. By (U1), no class of $R'_1$ overlaps $zz$ or $zzzt$. So each class of $R'_1$ contains $z$ at most once, and none contains both $z$ and $t$.

*(b) $R_0$ contains no group of $X$, and $|W_B|=|W_A|+1$.* By (A), $uuuv$ is the only class of $R_1$ in $X$, and it occurs once. So $R'_1$ has one class more than $R_1$, and $|y_B|=|y_A|+1$. In $R_0$ the unit adds one class, and each class in $X$ would add another one. So there is none. The ranks are equal, so $|W_B|=|W_A|+1$.

*(c) The classes of $R'_1$ with the sums of $zz$ and $zzzt$ share no element with $zz$ and $zzzt$, respectively.* Let $E\in U'$, $F\in R'_1$ with $\sigma(F)=\sigma(E)$, and suppose that both contain $w$. Replace $F$ by $F-w$ in $R'_1$ and $E$ by $E-w$ in $R'_0$, and drop members with one element. The two families have the same value, so they are equivalent, and they are not realizations. By (a) the first has the restriction $\varnothing$ to $U'$. The second has the restriction $\lbrace zzzt\rbrace$ or $\lbrace zz,zzzt-w\rbrace$, which is neither $\varnothing$ nor $U'$. This contradicts (U2).

*(d) $pp\notin R'_0$.* Suppose $pp\in R'_0$. By (b), $uu$ is a class of $R_0$. So $2u$ occurs in $y_A$, and $R_1$ has a class $F_0$ with $\sigma(F_0)=2u$. It is not $uuuv$, whose sum is larger. By (A) it contains $u$ at most once. Then
$$R^{*}=R_1-\lbrace uuuv,F_0\rbrace+\lbrace uu,\ F_0+u+v\rbrace$$
has the same content and the same sums, so it is a realization. It does not contain $uuuv$, since $F_0+u+v$ contains $u$ at most twice. So $R^{*}=R_0$. Since $x^4y$ is in $R_0$ and not in $R_1$, we get $x^4y=F_0+u+v$, so $\lbrace u,v\rbrace=\lbrace x,y\rbrace$ and $F_0=xxx$. If $u=x$, then $F_0$ contains $u$ three times, a contradiction. If $u=y$ and $v=x$, then $xxx\notin X=\lbrace yyy,yyyx\rbrace$, so $xxx$ is a member of the rewritten $R_1$. It overlaps the unit class $x^4y$, so by (U1) $x^4y\in R_1$, a contradiction.

*(e) Seven classes.* $p\ne z$, since otherwise $pp\in R'_1$ would overlap $zz$. The value $z$ occurs at least five times in $W_B$, and each class of $R'_1$ contains it at most once. If $q\ne z$, there are at least five classes of $R'_1$ that contain $z$, and in addition $pp$ and $ppq$. If $q=z$, the class of $R'_0$ that contains $pq$ is not in $U'$, because $pq$ is a core group. So $z$ occurs at least six times in $W_B$, and there are at least six classes of $R'_1$ that contain $z$, one of which may be $ppq$, and in addition $pp$.

*(f) An eighth class.* All classes counted in (e) contain $z$ or $p$. If $t\notin\lbrace p,q\rbrace$, a class of $R'_1$ that contains $t$ does not contain $z$ by (a), and it is not $pp$ or $ppq$. If $t=p$, the class of $R'_1$ with the sum of $zzzt$ contains neither $z$ nor $p$ by (c). If $t=q$, then $q\ne z$. There is one $q$ in $zzzt$ and one in the class of $R'_0$ that contains $pq$. So $q$ occurs at least twice in $W_B$, and a copy outside $ppq$ lies in a class of $R'_1$ that does not contain $z$ by (a), and that is not $pp$ or $ppq$.

*(g) Count.* $R'_0$ has as many classes as $R'_1$, at least 8. By (U1) it contains $zz$ only once, and by (d) it does not contain $pp$. So by (D3) all its classes except $zz$ have at least three elements. Hence $|W_B|\ge2+4+6\cdot3=24$ and $|W_A|\ge23$. $\square$

**Example 38.8 (the last two conditions of (D2) are needed) [refereed, ANS-383, ANS-385].** Let $u=1000$, $v=10^4$, $x=10^5$, $y=10^6$ and
$$P_1=\bigl\lbrace\lbrace101,103,113\rbrace,\lbrace107,109,127\rbrace\bigr\rbrace,\qquad P_0=\bigl\lbrace\lbrace101,107,109\rbrace,\lbrace103,113,127\rbrace\bigr\rbrace .$$
Both have the sums $317,343$. Let $A$ have the realizations $P_i+\lbrace u^3v,\ x^4y\rbrace$ and $B$ the realizations $P_i+\lbrace uu,uuv,xx,xxxy\rbrace$, $i=0,1$. These are all realizations: the sums $317$ and $343$ can only be formed from the six small values, and then the other classes are forced. Both pairs are reduced and sum-free, and they are joined by a move (R) with $X=\lbrace uuu,uuuv\rbrace$, $X'=\varnothing$, the unit $\lbrace x^4y\rbrace\leftrightarrow\lbrace xx,xxxy\rbrace$ and $\psi=\mathrm{id}$. All conditions of Proposition 38.7 hold except the last two of (D2), since both special classes are common to both realizations. But $|W_A|=15$ and $|W_B|=17$. Each diagram has 3,864 families.

*Comparison [refereed, ANS-385].* One can also exclude such examples by requiring that $R'_1$ and $R'_0$ have no common class. This implies the last two conditions of (D2), but it is strictly stronger: add a common class $\lbrace M,M^2,M^3\rbrace$ with $M=10^6$ to both sides of Example 37.3.

Proposition 38.7 is a statement about one design. It does not say that Example 37.3 is the smallest pair that needs a move (R). Further classes with two elements, other units and more than two realizations are not treated.

### The move (L)

**Definition 38.9 (move (L)) [refereed, ANS-387, with the repair on $a_j$].** Let $(W,y)$ and $(W',y')$ be reduced sum-free presentations, and let $X$, $X'$ be admissible\* sets for them, with shape T4a allowed. Choose

- systems of units $U_1,\dots,U_s$ and $U'_1,\dots,U'_s$ of the two rewritten systems, and **order isomorphisms** $a_j\colon{\downarrow}U_j\to{\downarrow}U'_j$;
- groups $G_i=u_i^4v_i$, $u_i\ne v_i$, and pairs of groups $H'_i=\lbrace u_i'^2,u_i'^3v_i'\rbrace$, $u'_i\ne v'_i$, for $i=1,\dots,n$, $n\ge0$, with different $u_1,\dots,u_n$ and different $u'_1,\dots,u'_n$.

For every rewritten realization $S=e_X(R)$ and every $i$ we require, with members counted with multiplicity:

- (L1) if $G_i\in S$, every other member of $S$ contains $u_i$ at most once;
- (L2) if $G_i\notin S$, every member of $S$ contains $u_i$ at most twice, and at most one member contains it twice;
- (L3) no member of a unit $U_j$ overlaps $G_i$.

For every rewritten realization $S'=e_{X'}(R')$ and every $i$ we require one of the following: both members of $H'_i$ are in $S'$, and every other member contains $u'_i$ at most once; or no member of $H'_i$ is in $S'$, and (L2) holds for $S'$ and $u'_i$. No member of a unit $U'_j$ overlaps a member of $H'_i$.

*Kernel groups* are the groups of the rewritten system that are contained in no member of a unit and are none of $u_i^3$, $u_i^3v_i$, $u_i^4$, $G_i$; on the other side, none of $u_i'^3$, $u_i'^3v'_i$. Let $\psi$ be a bijection of the kernel groups that satisfies (a) of Definition 19.2 and
$$\psi(u_i^2)=u_i'^2,\qquad\psi(u_iv_i)=u'_iv'_i,\qquad\psi(u_i^2v_i)=u_i'^2v'_i .$$
Let $\Phi_{0,i}\colon{\downarrow}\lbrace G_i\rbrace\to{\downarrow}H'_i$ be the isomorphism of general-intervals, Theorem 5.2, step 4, with the letters renamed. For $k\in e_X(D)$ let $k_i$ be the family of those members of $k$ that are contained in $G_i$ and contain $u_i$ at least twice, and let $k_K$ be the family of the other members that are kernel groups. Put
$$\Phi(k)=\sum_i\Phi_{0,i}(k_i)+\psi(k_K)+\sum_ja_j(k|_{U_j}).$$
The pairs are *related by (L)* if

- $S\mapsto\Phi(S)$ is a bijection between the rewritten realizations, and $G_i\in S$ if and only if $H'_i\subseteq\Phi(S)$;
- ($\mathrm c_{\mathrm{full}}$) $k\approx l\iff\Phi(k)\approx'\Phi(l)$ for all $k,l\in e_X(D)$ that are not rewritten realizations.

The map is $\alpha=c_{X'}\circ\Phi\circ e_X$.

*The $a_j$ have to be order isomorphisms.* The first version did not say this. It is needed: let both pairs be $W=\lbrace1,3,9\rbrace$, $y=\lbrace13\rbrace$, with the unit $\lbrace\lbrace1,3,9\rbrace\rbrace$ and $n=0$, and let $a$ exchange $\varnothing$ and $\langle1,3\rangle$ and fix the other three families. All other conditions hold, but the map does not preserve the order (ANS-387).

**Theorem 38.10 [refereed, ANS-387; the proof for several $G_i$ is due to the referee].** The map of a move (L) is an isomorphism of diagrams.

*Proof.* *Decomposition.* Fix a rewritten realization $S$ and $k\preceq S$, and let $I(S)=\lbrace i:G_i\in S\rbrace$. For $i\in I(S)$, all members of $k_i$ go into the one occurrence of $G_i$, by (L1). So $k_i\preceq\lbrace G_i\rbrace$. For $i\notin I(S)$, (L2) leaves only
$$k_i\in\bigl\lbrace\varnothing,\ \langle u_i^2\rangle,\ \langle u_i^2v_i\rangle\bigr\rbrace,$$
and on these $\Phi_{0,i}$ agrees with $\psi$. So $\Phi$ is defined, and for $i\notin I(S)$ the members of $k_i$ can be treated as kernel groups. A member cannot belong to $k_i$ and to $k_l$ for $i\ne l$, because a group contained in $u_i^4v_i$ contains no value other than $u_i$ twice. With (L3), $k$ is the sum of the $k_i$, of $k_K$ and of the $k|_{U_j}$.

*Order on one branch.* Let $k\preceq l\preceq S$, and fix a packing of $k$ into $l$. Members of $k_i$, $i\in I(S)$, go into members of $l_i$. Members in units stay in the same unit. Apart from the members of $k_i$, the only group that can go into a member of $l_i$ is $u_iv_i$. All other members of $k$ go into kernel members of $l$; by (a), $u_i^2\subseteq T$ if and only if $u_i'^2\subseteq\psi(T)$, so no kernel member acquires $u'_i$ twice on the other side when $i\in I(S)$.

Two different $G_i,G_l\in S$ share a group only if $G_i=u_i^4v_i$ and $G_l=v_i^4u_i$: by (L1) the shared group contains $u_i$ and $u_l$ at most once each, so it is $u_iu_l$. Then $\psi(u_iv_i)=u'_iv'_i=u'_lv'_l$, and the targets share the corresponding pair.

Distribute the copies of $u_iv_i$ in $k$ as in the packing: into $l_i$, into $l_l$ in the case just described, or into kernel members. Apply $\Phi_{0,i}$ to each local part together with its share of these copies, (a) to each kernel member, and $a_j$ to the units. The result does not depend on the distribution, because
$$\Phi_{0,i}(f+u_iv_i)=\Phi_{0,i}(f)+u'_iv'_i$$
whenever $f+u_iv_i\preceq\lbrace G_i\rbrace$. So $\Phi(k)\preceq\Phi(l)$. With $l=S$ we get $\Phi(k)\preceq\Phi(S)$.

*Inverse.* For a family $h$ of the other side let $h_i$ be the family of its members that are contained in a member of $H'_i$ and contain $u'_i$ at least twice, and $h_K$ the family of its other kernel members. Put
$$\Phi'(h)=\sum_i\Phi_{0,i}^{-1}(h_i)+\psi^{-1}(h_K)+\sum_ja_j^{-1}(h|_{U'_j}).$$
Below $\Phi(S)$ this is defined: for $i\in I(S)$ all members of $h_i$ go into $H'_i$; for $i\notin I(S)$, $h_i$ is $\varnothing$, $\langle u_i'^2\rangle$ or $\langle u_i'^2v'_i\rangle$, where $\Phi_{0,i}^{-1}$ agrees with $\psi^{-1}$. $\Phi_{0,i}$ maps the families without a member $u_iv_i$ onto the families without a member $u'_iv'_i$. The groups $u_i^2$ and $u_i^2v_i$ have prescribed images under the bijection $\psi$, so no other kernel group is mapped to $u_i'^2$ or $u_i'^2v'_i$. Hence the parts of $\Phi(k)$ are the images of the parts of $k$, and $\Phi'\Phi=\mathrm{id}$. In the same way $\Phi\Phi'=\mathrm{id}$, and $\Phi'$ preserves the order by the argument above. So $\Phi\colon{\downarrow}S\to{\downarrow}\Phi(S)$ is an order isomorphism.

*All branches.* The formulas for $\Phi$ and $\Phi'$ do not mention $S$. So the maps agree where branches meet, and $\Phi$ is a bijection from $e_X(D)=\bigcup_S{\downarrow}S$ onto $\bigcup_S{\downarrow}\Phi(S)=e_{X'}(D')$ with the inverse $\Phi'$. If $k\preceq l$, choose $S$ with $l\preceq S$; then $k\preceq S$, and $\Phi(k)\preceq\Phi(l)$ by the statement for $S$. The converse is the same with $\Phi'$.

*Equivalence.* For families that are not rewritten realizations this is ($\mathrm c_{\mathrm{full}}$). The rewritten realizations are equivalent to each other and to no other family, and they correspond to each other. $e_X$ and $c_{X'}$ are order isomorphisms that respect the equivalences. $\square$

**Proposition 38.11 (relation to (R) and (R+)) [refereed, ANS-387].** A move (R) is a move (L) with $n=0$. A move (R+) with the common member $G=u^4v$ (Definition 32.1) and the common pair $H'$ (Definition 32.2) is a move (L) with $n=1$, $G_1=G$, $H'_1=H'$, in which $G_1$ is a member of **every** rewritten realization. (L) is strictly more general than both.

*Proof.* The case $n=0$ is Definition 29.2. For (R+), condition (G1) says that $G$ is in every rewritten realization, and (G2) is then (L1); (L2) is empty. The conditions on $H'$ are those in Definition 32.1. (L3) and its counterpart are the statement of the remark on units after Definition 32.2. In Definition 32.2 the groups $u^2$ and $u^2v$ are of type $G$ and not kernel groups. Extend $\psi$ by $\psi(u^2)=u'^2$ and $\psi(u^2v)=u'^2v'$. The old kernel groups contain $u$ at most once, and their images contain $u'$ at most once; the only old kernel group contained in $u^2v$ is $uv$; and no two groups fit into $u^2v$. So the extended $\psi$ satisfies (a). The formulas for $\Phi$ agree, because here the copies of $uv$ are part of $k_K$. The last statement follows from Corollary 38.12 and Theorem 38.5. $\square$

What is new compared with (R+): the class $u^4v$ may lie in some realizations only, the other realizations may contain $u^2$ or $u^2v$ inside one of their members, and there may be several such classes.

**Corollary 38.12 [refereed, ANS-387; computer-assisted].** The presentations $A$ and $B$ of Example 38.4 are joined by one move (L), with $X=\lbrace uuu,uuuv\rbrace$, $X'=\varnothing$, no units, $n=1$, $G_1=x^4y$ and $H'_1=\lbrace zz,zzzt\rbrace$.

*Proof.* In $R_1$ only $x^4y$ contains $x=96$. The members of $e_X(R_0)$ contain $x$ at most once. On side $B$, $z=198$ occurs in $R'_1$ only in $zz$ and $zzzt$, and at most once in each class of $R'_0$. $\psi$ is the renaming of Example 38.4 with $uu\mapsto pp$, $uv\mapsto pq$, $uuv\mapsto ppq$, $xx\mapsto zz$, $xy\mapsto zt$, $xxy\mapsto zzt$. On the groups contained in one class it comes from a bijection of the elements, which gives (a). The equivalence was computed (Example 38.4). ANS-387 checked the conditions with an independent program, with 60 kernel groups on each side, and found that the map of the move (L) agrees with the map of Example 38.4 on all 515,623 families. $\square$

**Proposition 38.13 (the same $u$ with two different partners) [refereed, ANS-387].** Let $R\ne S$ be realizations of $(W,y)$ with $u^4v\in R$ and $u^4w\in S$, where $u,v,w$ are different, and let $R',S'$ be realizations of $(W',y')$ with $\lbrace p^2,p^3q\rbrace\subseteq R'$ and $\lbrace p^2,p^3r\rbrace\subseteq S'$. There is no isomorphism of diagrams that maps
$$R-\lbrace u^4v\rbrace+a\ \text{ to }\ R'-\lbrace p^2,p^3q\rbrace+\Phi_0(a)\quad\text{for all }a\preceq\lbrace u^4v\rbrace,$$
and likewise $S-\lbrace u^4w\rbrace+a$ to $S'-\lbrace p^2,p^3r\rbrace+\Phi_0(a)$ for all $a\preceq\lbrace u^4w\rbrace$.

*Proof.* Let $f'=R'-\lbrace p^2\rbrace$ and $h'=S'-\lbrace p^2\rbrace$. Both have the value $y'-\lbrace2p\rbrace+\lbrace p,p\rbrace$, so $f'\approx h'$. Since $\Phi_0(\lbrace uu,uuv\rbrace)=\lbrace p^3q\rbrace$, and likewise for $w$ and $r$, their preimages are $f=R-\lbrace u^4v\rbrace+\lbrace uu,uuv\rbrace$ and $h=S-\lbrace u^4w\rbrace+\lbrace uu,uuw\rbrace$, with the values
$$y-\lbrace4u+v\rbrace+\lbrace2u,2u+v\rbrace,\qquad y-\lbrace4u+w\rbrace+\lbrace2u,2u+w\rbrace .$$
If these were equal, then $\lbrace4u+w,2u+v\rbrace=\lbrace4u+v,2u+w\rbrace$ as multisets. So $4u+w$ would be $4u+v$ or $2u+w$, and both are impossible. So $f\not\approx h$, a contradiction. $\square$

So the condition that the $u_i$ are different does not exclude isomorphisms that act in this way. The proposition says nothing about isomorphisms that act differently.

### Computations, scope and open questions

**38.14 Computations.**

1. *Examples 38.4 and 38.8, Corollary 38.12.* The realizations, the numbers of families, sum-freeness, the equivalence and the map of Example 38.4 were computed with the programs below and recomputed in ANS-386 with programs written independently, including all cover relations. Example 38.8 is from ANS-383, which checked it with an independent program.
2. *Proposition 38.7* (`chkW.py`; audited and reproduced in ANS-385). The program tests the exchange in (d) on 3,141 random cases, all with $u\notin F_0$, and checks (a), (c), the number of classes that contain $z$, and $pp\notin R'_0$ on side $B$ of Example 37.3. It does not test (U2). The cases $q=z$, $t=p$ and $t=q$ of the proof do not occur in Example 37.3, and we know no example for them. ANS-385 tested the exchange on 72,789 further cases, 6,403 of them with $u\in F_0$.
3. *Theorem 38.10, order only* (`testY.py`; saved counts audited in ANS-387, not repeated). Random systems of two or three families that play the role of the realizations, without numerical values, with $\psi=\mathrm{id}$, one $G$, no units and $X=X'=\varnothing$. In all 1,282 systems with (L1) and (L2) no failure was found. The limits are:
   - the bijection was checked completely, but the order on all pairs only for at most 70 families, and on a sample otherwise;
   - the systems are abstract: the "realizations" need not have the same content or the same rank, and need not come from a pair $(W,y)$;
   - the condition on the other side in Definition 38.9 was not tested, and the generated systems may violate it;
   - in the controls, where (L1) or (L2) fails, the program did not check that realizations are mapped to the intended realizations. So the controls say nothing about whether (L2) is necessary;
   - units, expansions, other $\psi$, several $G_i$ and the equivalence were not tested.
4. *Theorem 38.10, order only, by the referee* (ANS-387). 666 abstract systems, 21 of them with two $G_i$, with complete comparison of the lower covers (247,719 cover relations). No failure was found. 613 of them satisfy the condition on the other side.

The computations in items 3 and 4 are not used in the proofs. Theorem 38.10 is stated for reduced sum-free presentations; the use of (L) between general pairs was not examined.

**38.15 Scope and dependencies.** Theorems 38.5 and 38.6 use [P5, Theorem 1.2 and Proposition 3.7] and, for the moves (i)–(iv), Theorem 9.25 or Theorem 9.84. These results were not checked again in the reports named above. The values of Example 38.4 were found as in 37.8, item 4: the shapes of the classes were fixed first, and values were then searched at random. The search was not exhaustive, and we do not claim that the example is minimal.

**Open.**

1. *Question 9.35.* Do (i)–(iv) and (L) connect all presentations with isomorphic diagrams? This is not known.
2. *Condition (L2).* Is there an isomorphism of diagrams of presentations that acts by $\Phi_0$ on a class $u^4v$ of one realization, although another realization contains $u$ three times in one class, or twice in two classes, and that is not a move (L)? We know no example and no proof that there is none.
3. *The smallest examples.* What are the smallest pair that needs a move (R), and the smallest pair that is not joined by (i)–(iv), (B′), (N\*), (R) and (R+)? Proposition 38.7 answers the first question only within one design.

**Programs.** [`v32/`](../../scripts/general-intervals/v32/README.md), in `author/`: `exDA.py`, `exDB.py` (38.4: shapes, values), `exDC.py` (38.4: check), `chkW.py` (38.7), `testY.py` (38.10). They use `lib.py`, `crit.py`, `exBD.py`, `exBL.py` and `exBM.py` of the earlier versions. The programs of the referee are in `referee/ans383/`, `referee/ans385/`, `referee/ans386/`, `referee/ans387/` and `referee/ans391/`.
