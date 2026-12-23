# The rank-four inputs of Theorem 9.84 by hand

Appendix to [`paper.md`](paper.md), version 26. Written by Anthropic Claude from three answers of OpenAI Codex, `ANS-349`, `ANS-350` and `ANS-351`, and from the referee reports on them. **No human has checked any proof here.** The repairs found by the referees are built into the text; the footnotes say whose they are.[^src]

## 0. What is proved, and what is used

The proof of Theorem 9.84 in version 25 used the following computer-assisted inputs: the rank-four classification (Theorem 9.30, Proposition 9.43), part (b) of Theorem 9.51, Proposition 9.60, the finite part of Theorem 4.1 ($n=4,5,6$), the four finite statements (C1)–(C4) of [`lifting.md`](lifting.md), the finite table of [`branch.md`](branch.md), Section 2, and the finite statement on $C_5$ in [`branch.md`](branch.md), Section 3. This appendix replaces all of them by the following six statements, proved by hand.

- **H1** (Part 1). Every isomorphism of reduced sum-free intervals of rank at most three that preserves the marks lifts to the diagrams.
- **H2** (Part 2). The five exceptional intervals $C_1,\ldots,C_5$ of rank four: explicit models valid for every presentation, the characterization of (U1)–(U3), its consequences used in Section 9, the table of [`branch.md`](branch.md), Section 2, and the statement on $C_5$.
- **H3** (Part 3, R2). Every isomorphism between reduced sum-free intervals of rank four that are not isomorphic to one of $C_1,\ldots,C_5$ preserves the marks.
- **H4** (Part 3, R3). Theorem 4.1 of [`paper.md`](paper.md) for $n=4,5,6$. (Part 4 uses only $n=5$; the case $n=6$ is needed only in [`lifting.md`](lifting.md), see 5.2.)
- **H5** (Part 3, R4). The statements (C1)–(C4) of [`lifting.md`](lifting.md).
- **H6** (Part 4, R1). Every isomorphism of reduced sum-free intervals of rank four that preserves the marks lifts to the diagrams.

Part 5 explains how these replace the computer-assisted inputs, gives the new form of the dependency table after Theorem 9.84, and proposes a new text for Remark 9.89 (b), (c).

**Inputs.** Only the following results are used.

- From the paper: Lemma 1.1; Definition 2.4 and Lemma 2.5; Theorems 3.3 and 3.5; Theorem 9.13; Theorem 9.27; Proposition 9.40; Theorem 9.41; Theorem 9.51 (a); and, only for the second proof in Part 1, Theorems 2.3 and 9.9. All of them are proved by hand (Lemma 1.1 and Theorems 3.3, 3.5 also in Lean).
- From [P5] (`../intervals/paper.md`): the packing model $U$; Definitions 1.0, 1.0′ (gluings, normal form); Theorems 1.1, 1.2, 2.2, 2.14, 4.1, 5.2, 6.5; Lemmas 3.1, 3.2, 3.3 (iv), 5.1, 5.3, 6.2, 6.4; Propositions 3.7, 5.5, 6.6; and the following **small-map data**: the list of the partners of $\lbrace u^2,u^3v\rbrace$ with all isomorphisms (the computation stated with [P5, Lemma 6.4]; it is not part of the statement of that lemma), and the explicit maps R2 with their numbers (proof of [P5, Theorem 5.2]). Lemmas 5.1 and 6.2 are not cited in the proofs below; they are listed because the rest of the proof of Theorem 9.84 (Lemma 9.81) uses Lemma 5.1, and [P5] uses Lemma 6.2 in the proof of Lemma 6.4. Several of these statements are summarized in [`lifting.md`](lifting.md), Section 1. Some proofs in [P5], and the small-map data, are computer-assisted; we take [P5] as given.[^r3]
- From [`lifting.md`](lifting.md): the facts (F1), (F2), (U), Lemma A, Lemma A′, and the Lemmas M, T, D, V, S, W of its Sections 4.2 and 4.4. These lemmas are stated there for rank $r\ge5$, but their proofs only look at elements of rank at most three strictly below the realization, so they hold for $r=4$ without change. (Lemmas L, P2, P3 and the counting of Section 4.4 of [`lifting.md`](lifting.md) use (C2)–(C4) at families of rank four strictly below the realization; they are **not** used here.)

Neither the rank-four classification nor the list of 8,144 enriched types nor any other computer list of general intervals is used; the only computational inputs are those inside [P5]. Part 6 lists computations that were run as corroboration. They are not part of the proofs.

**Notation.** $(W,y)$ is a reduced sum-free pair, $P=[W,y]$ its interval, $M$ the set of groups contained in a class of a realization, $D\subseteq U$ the down-set of families of $M$-groups below a realization, and $q:D\to P$ the evaluation $f\mapsto[f]$. Primes denote the same objects for $(W',y')$. $\partial f$ is the **set** of lower covers of $f$ in $U$; $\delta(f)=|W|-|C(f)|$ for $f\in D$. $D_k$ is the set of families of rank $k$ in $D$, and $D^-=D\setminus\lbrace\text{realizations}\rbrace$. Letters $a,b,c,\ldots$ denote values (or colours in $U$); different letters are different unless stated. A group is written as a word ($ccx$ is the group $\lbrace c,c,x\rbrace$), $\langle G\rangle$ is the one-member family, and $\lbrace G_1,\ldots,G_s\rbrace$ is a family. In Part 2 we also write $F+G$ for the union of two families and use one letter for a one-member family. For a family $F$, $\Sigma(F)$ is the multiset of sums of its members.

Recall the facts from [`lifting.md`](lifting.md) that are used most often.

- **(F1)** No entry of $y$ is a value of $W$; every class of a realization has at least two entries; a realization has $|y|$ members and content $W$.
- **(F2) (boundary observation).** Let $f\in D$ have rank $\operatorname{rk}P-1$. Then $f$ is covered by a realization $R^\ast$, obtained from $f$ by one of the three cover operations of [P5, Lemma 3.1]. So $\delta(f)\le2$; if $\delta(f)=2$, $R^\ast=f+\lbrace\text{the two remaining values}\rbrace$; if $\delta(f)=1$, $R^\ast$ adds the remaining value to one member of $f$; if $\delta(f)=0$, $R^\ast$ merges two members of $f$.
- **(U)** If $y$ has a single realization $R$, then $D_{r-1}=\partial R$.

**The mark.** By Theorem 9.27, Proposition 9.40 and Theorem 9.13 (type D), an element $t$ of rank three whose lower interval is of type $\Delta$ has exactly two representatives,
$$A_t=\lbrace ccc,xe\rbrace,\qquad B_t=\lbrace cc,cxe\rbrace,\qquad x+e=2c,$$
with $c,x,e$ different, and $|{\downarrow}A_t|=6$, $|{\downarrow}B_t|=10$. Its *mark* is $m(t)=[xe]$. Its *outer atoms* are $[xe],[cx],[ce]$, and $[cc]$ is its fourth atom. These are defined by the presentation; a lift of an isomorphism preserves marks, because it maps ${\downarrow}A_t$ onto the down-set with six elements ([`branch.md`](branch.md), Section 1). An isomorphism $\beta$ *preserves the marks* if $\beta(m(t))=m'(\beta t)$ for every such $t$.

**Colour rigidity.** The following consequence of [P5] is used in Parts 3 and 4. Let $X=\lbrace(2,1),(3),(4),(3,1),(4,1),(5)\rbrace$ (shape sets as in [P5, Section 1]).

**Lemma 0.1 (PROVED, using [P5]).** Let $Q$ be a group with at least three entries whose shape is not in $X$, and let $\eta:{\downarrow}\langle Q\rangle\to{\downarrow}F$ be an isomorphism, $F\in U$. Then $F=\langle Q'\rangle$ is simple, and $\eta$ is induced by a bijection of colours $Q\to Q'$. In particular $\eta$ maps $\langle G\rangle$ to a simple element for every $G\subseteq Q$ with at least two entries.

*Proof.* The rules of Definition 1.0′ of [P5] apply only to members of the shapes $(3),(4),(3,1),(4,1)$ and $(2,1)$, so $\langle Q\rangle$ is in normal form. By [P5, Theorem 1.1] there is a gluing between $\langle Q\rangle$ and $N(F)$; a gluing preserves the number of members, so $N(F)$ has one member. Every normalization step increases the number of members, so $F=N(F)=\langle Q'\rangle$. The family $\langle Q\rangle$ is not of one of the nine exceptional kinds of [P5, Theorem 1.2] (the only one with a single member is $\langle u^5\rangle$), so $\eta$ is induced by a gluing. Since the shape of $Q$ is not in $\lbrace(2,1),(3,1),(4),(5)\rbrace\subset X$, [P5, Proposition 3.7] shows that this gluing is a bijection of colours. $\square$[^r3]

**Status labels.** PROVED means proved by hand from the inputs above. CHECKED means confirmed by a computation in a bounded range; such statements are never used as premises.

## Part 1. Rank three: mark-preserving isomorphisms lift

**Proposition 1.1 (H1; PROVED).** Let $\beta:P\to P'$ be an isomorphism of reduced sum-free intervals of rank $r\le3$. If $\beta$ preserves the marks, then $\beta$ lifts to the diagrams. If $r=3$ and $P$ has type $\Delta$, then $\beta$ lifts if and only if it preserves the mark.[^p1]

*Proof.* **Step 1 (the lift over the proper part).** By Theorem 9.27 (1), on both sides every element other than the top has exactly one representative. So $q$ restricts to a bijection from $D^-$ onto $P\setminus\lbrace\hat1\rbrace$, and by Lemma 1.1 (with the unique representative prescribed) this bijection is an order isomorphism. Hence
$$\alpha^-=(q'|_{D'^-})^{-1}\circ\beta\circ q|_{D^-}:D^-\to D'^-$$
is an order isomorphism with $q'\alpha^-=\beta q$. By Theorem 9.41 (3), $\beta$ lifts if and only if $\alpha^-$ maps the collection $\mathscr B=\lbrace\partial R:R\text{ a realization of }y\rbrace$ onto the corresponding collection $\mathscr B'$. Since $q$ and $q'$ are bijective on $D_{r-1}$ and $D'_{r-1}$, it suffices to show that $\beta$ maps the collection of the sets $q(\partial R)$ of coatoms onto the corresponding collection for $P'$. We describe these sets by the order of $P$ alone.

**Step 2 (one realization).** If $y$ has one realization $R$, then $q(\partial R)$ is the set of all coatoms, by (U). For $r\le2$ there is always one realization: a family of rank at most two is a pair, a triple or two pairs, and two ways of dividing four entries into two pairs with the same two sums give the same family of value multisets ($a+b=a+c$ forces $b=c$). For $r=3$, the number $\rho$ of realizations is determined by the interval: Theorem 9.27 (3) lists the fifteen intervals of rank three, distinguished by the number of atoms and the numbers of lower covers of the coatoms, together with their value of $\rho$. So if $\rho=1$ on one side, then $\rho=1$ on both sides, and $\beta$ maps the set of all coatoms onto the set of all coatoms.

**Step 3 ($r=3$, $\rho=2$).** By Theorem 9.27 (2), (3), $P$ is then the interval of item (2) (two copies of $B_3$) or of type A, B/C, D or E of Theorem 9.13, and $P'$ is of the same kind. We treat each kind. In each case a two-atom coatom is determined by its two atoms (we check that the atom sets are different), and we use the graph whose vertices are the atoms and whose edges are the two-atom coatoms.

*Two copies of $B_3$.* By Theorem 9.27 (2) the two realizations $R_1,R_2$ consist of three pairs each, and they have no pair in common. A family of rank two in $D$ consists of two pairs that are classes of the same realization (a pair packs into a pair only if they are equal). So the coatoms are the six families $\lbrace\pi,\pi'\rbrace$ with $\pi\ne\pi'$ classes of one $R_i$, and $\partial R_i$ consists of the three coatoms coming from $R_i$. Two coatoms from the same $R_i$ have a common atom (two 2-subsets of a 3-set meet), and coatoms from different realizations have disjoint atom sets. So "having a common atom" is an equivalence relation on the coatoms whose two classes are exactly the sets $q(\partial R_i)$. An isomorphism preserves this relation.

*Types A, B/C, D, E.* By Theorem 9.13 every presentation has the form $W=P\uplus Q\uplus\lbrace e\rbrace$ with realizations $R_1=\lbrace P,Q+e\rbrace$ and $R_2=\lbrace Q,P+e\rbrace$, where $P\ne Q$ are pairs with the same sum and without a common value (here $P,Q$ denote pairs, not intervals). The lower covers of a family $\lbrace\pi,T\rbrace$ ($\pi$ a pair, $T$ a triple) are $\langle T\rangle$ and $\lbrace\pi,\tau\rbrace$ for the different pairs $\tau\subset T$ ([P5, Lemma 3.1]). So
$$\partial R_1=\lbrace\langle Q+e\rangle\rbrace\cup\lbrace\lbrace P,\tau\rbrace:\tau\subset Q+e\rbrace,\qquad \partial R_2=\lbrace\langle P+e\rangle\rbrace\cup\lbrace\lbrace Q,\tau\rbrace:\tau\subset P+e\rbrace,$$
and $\lbrace P,Q\rbrace$ lies in both.

- **Type A** ($P=ab$, $Q=cd$, $e$ new). Atoms: $ab,cd,ce,de,ae,be$. Coatoms: $\langle cde\rangle$ (atoms $cd,ce,de$), $\langle abe\rangle$ (atoms $ab,ae,be$), and the edges $ab$–$cd$, $ab$–$ce$, $ab$–$de$, $cd$–$ae$, $cd$–$be$. For the three-atom coatom $\langle cde\rangle$ exactly one atom outside its atom set is joined by edges to all three of its atoms, namely $ab$ ($ae$ and $be$ are joined only to $cd$); for $\langle abe\rangle$ this atom is $cd$ ($ce$, $de$ are joined only to $ab$). In both cases the boundary consists of the three-atom coatom and these three edges. This rule uses only the order.
- **Type B** ($P=ab$, $Q=cd$, $e=a$) and **type C** ($P=aa$, $Q=bc$, $e$ new). In type B: atoms $ab,cd,ac,ad,aa$; coatoms $\langle acd\rangle$ (atoms $cd,ac,ad$), the edges $ab$–$cd$, $ab$–$ac$, $ab$–$ad$ (with $\langle acd\rangle$ they form $\partial R_1$), and $\langle aab\rangle$ (the edge $aa$–$ab$) and $aa$–$cd$ (with $ab$–$cd$ they form $\partial R_2$). In type C: atoms $aa,bc,be,ce,ae$; coatoms $\langle bce\rangle$ (atoms $bc,be,ce$), the edges $aa$–$bc$, $aa$–$be$, $aa$–$ce$ ($\partial R_1$), and $\langle aae\rangle$ (the edge $aa$–$ae$) and $bc$–$ae$ (with $aa$–$bc$ they form $\partial R_2$). The rule is the same in both: there is one three-atom coatom $K$; exactly one atom outside $K$ is joined to all atoms of $K$, and $K$ with these three edges is one boundary; the other boundary consists of the two remaining edges together with the edge joining their two ends that are not common.
- **Type E** ($P=aa$, $Q=bc$, $e=b$, so $W=a^2b^2c$, $2a=b+c$). The realizations are $\lbrace aa,bbc\rbrace$ and $\lbrace bc,aab\rbrace$. Atoms: $aa,bb,bc,ab$. Coatoms: $\langle bbc\rangle$ (atoms $bb,bc$), $\lbrace aa,bb\rbrace$, $\lbrace aa,bc\rbrace$, $\langle aab\rangle$ (atoms $aa,ab$), $\lbrace bc,ab\rbrace$. All five have two atoms, and the graph is $K_4$ on $\lbrace aa,bb,bc,ab\rbrace$ with the edge $bb$–$ab$ removed. The two boundaries are $\lbrace\langle bbc\rangle,\lbrace aa,bb\rbrace,\lbrace aa,bc\rbrace\rbrace$ and $\lbrace\langle aab\rangle,\lbrace bc,ab\rbrace,\lbrace aa,bc\rbrace\rbrace$, that is, the two triangles $\lbrace aa,bb,bc\rbrace$ and $\lbrace aa,bc,ab\rbrace$ of the graph. $K_4$ minus an edge has exactly these two triangles, and an isomorphism of intervals induces an isomorphism of the graphs.
- **Type D** ($=\Delta$; $P=aa$, $Q=bc$, $e=a$, so $W=a^3bc$, $b+c=2a$). Here $R_2=\lbrace bc,aaa\rbrace=A_t$ and $R_1=\lbrace aa,abc\rbrace=B_t$, and the mark is $bc$. $\partial A_t=\lbrace\langle aaa\rangle,\lbrace aa,bc\rbrace\rbrace$ and $\partial B_t=\lbrace\langle abc\rangle,\lbrace aa,ab\rbrace,\lbrace aa,ac\rbrace,\lbrace aa,bc\rbrace\rbrace$. By the order: $\langle aaa\rangle$ is the only coatom with one atom, $aa$ is that atom, $\langle abc\rangle$ is the only coatom with three atoms, and the other coatoms are the edges from $aa$ to the three outer atoms. So $q(\partial B_t)$ is always mapped onto $q'(\partial B'_{t'})$, and $q(\partial A_t)$ is mapped onto $q'(\partial A'_{t'})$ if and only if the edge $aa$–$m$ is mapped to the edge $a'a'$–$m'$, that is, if and only if $\beta(m)=m'$.

In each kind the description uses only the order, and it holds for every presentation of that kind (types B and C are the same interval and have the same rule). So $\beta$ maps the collection of the boundaries onto the corresponding collection, except in type D, where this holds exactly when $\beta$ preserves the mark. $\square$

**A second proof of Step 3, from the automorphism groups.** Step 3 can also be deduced from results that are already proved by hand in the paper and in its source [A3]. We record this, because it shows which isomorphisms are local gluings.[^p1b]

**Lemma 1.2 (PROVED).** Let $\beta:P\to P'$ be an isomorphism of reduced sum-free intervals of rank three with $\rho=2$.

1. If $\beta$ is induced by a local gluing, then $\beta$ lifts to the diagrams.
2. If $P$ is two copies of $B_3$ or of type A or B/C, then $\beta$ is induced by a local gluing.
3. If $P$ is of type D or E, then $\beta=\gamma\sigma$, where $\gamma:P\to P'$ is induced by a local gluing and $\sigma$ is an automorphism of $P$. In type E the group of automorphisms is $C_2^2$, and each of its elements permutes the two boundaries $q(\partial R_1)$, $q(\partial R_2)$. In type D it is $S_3$, acting on the three outer atoms, and the automorphisms induced by local gluings are exactly the two that fix the mark.

*Proof.* 1. A local gluing $\psi$ maps $D$ bijectively onto $D'$ and preserves $\preceq$ in both directions (proof of Theorem 2.3). That $\beta$ is induced by $\psi$ means $\beta[f]=[\psi(f)]$, that is, $\beta q=q'\psi$. So $\psi$ is a lift.

2. By Theorem 9.27 (3), $P'$ is of the same kind as $P$. For two copies of $B_3$ every class of every realization, on both sides, is a pair, and Theorem 9.9 applies. For types A and B/C, choose an isomorphism $\gamma:P\to P'$ induced by a local gluing (Theorem 9.13; types B and C are related by a local gluing). Then $\gamma^{-1}\beta$ is an automorphism of $P$. By the table of Theorem 9.13 all automorphisms in these types (8 in type A, 2 in types B and C) are induced by local gluings, and local gluings can be composed.

3. The factorization is obtained in the same way. The groups are those of the table of Theorem 9.13; the proof in [A3] is by hand. In type E the graph of Step 3 is $K_4$ minus an edge; an automorphism exchanges or fixes the two vertices of degree three, and exchanges or fixes the two of degree two, so it permutes the two triangles, which are the boundaries. In type D the realizations are $\lbrace bc,aaa\rbrace$ and $\lbrace aa,abc\rbrace$; the three atoms $bc,ab,ac$ below $\langle abc\rangle$ can be permuted arbitrarily, and the realizations are preserved if and only if $bc$, the mark, is fixed. $\square$

*Second proof of Step 3.* For two copies of $B_3$ and types A and B/C use items 2 and 1. In types D and E write $\beta=\gamma\sigma$ as in item 3; $\gamma$ lifts by item 1, and a lift preserves marks. In type E, $\sigma$ permutes the two boundaries and lifts by Theorem 9.41 (3). In type D, $\beta$ preserves the mark if and only if $\sigma$ does; if so, $\sigma$ is induced by a local gluing and lifts, and if not, $\beta$ does not lift. $\square$

Neither proof uses Proposition 9.43, the rank-four classification or the models of Part 2.

In particular the rank-three part of Proposition 9.43 is proved by hand: in ranks one to three every automorphism of an interval lifts, except the four automorphisms of $\Delta$ that move the mark.

## Part 2. The six exceptional intervals

This part is OpenAI Codex's `ANS-349`, Sections 1–8, with three places written out in full.[^p2]

### 2.1 Notation

Let $t$ be an element of type $\Delta$ of a reduced sum-free interval, with core $c^3xe$, $x+e=2c$. Write
$$k=cc,\quad u=ccc,\quad m=xe,\quad b=cx,\quad a=ce,\quad g=cxe,\qquad A=u+m,\quad B=k+g,$$
so $A=A_t$, $B=B_t$, $t=q(A)=q(B)$, and $m,a,b$ represent the three outer atoms. Put $W_0=W-c^3xe$. The conditions (U1)–(U3) are those of Proposition 9.60:

- (U1) $c^2xe\notin M$;
- (U2) no value of $W_0$ can be attached to a class of a representative of $t$ below $y$;
- (U3) the only pair of values of $W_0$ with sum $2c$ that can be merged alongside $t$ is $cc$.

The five intervals $C_1,\ldots,C_5$ are the isomorphism classes of the intervals of the five pairs listed in Proposition 9.43:
$$C_1:(1^3,3^3,5;\,2,6,9),\quad C_2:(1,2,5^3,8,12;\,10,13,15),\quad C_3:(1^2,3^3,5,7;\,6,8,9),$$
$$C_4:(1^2,3^4,5;\,4,6,9),\quad C_5:(1,3^5,5;\,6,6,9)$$
(first $W$, then $y$). Section 2.3 gives models of them that hold for every presentation. Consider the condition
$$(\mathcal E)\qquad c^2xe\notin M,\ \text{and for every cover } t\lessdot z,\ [\hat0,z]\ \text{is isomorphic to one of } C_1,\ldots,C_5.$$

### 2.2 The realizations of a residual-pair cover

**Lemma 2.1 (PROVED).** Let $(W,y)$ be reduced and sum-free of rank four with
$$W=c^3xe\uplus pq,\qquad y=\lbrace2c,3c,s\rbrace,\qquad s=p+q,\tag{2.1}$$
and suppose that $R_A=u+m+r$ is a realization, where $r=pq$. Then the realizations are exactly
$$R_A=u+m+r,\qquad R_B=k+g+r,\tag{2.2}$$
together with the following ones when their condition holds:
$$\begin{array}{c|c} s & \text{additional realization}\\\hline 2c & \lbrace cpq,k,m\rbrace\\ c+e & \lbrace xpq,k,a\rbrace\\ c+x & \lbrace epq,k,b\rbrace \end{array}\tag{2.3}$$
(as families of value multisets; a family listed twice is one realization).

*Proof.* $R_B$ has the same content and sums as $R_A$, so it is a realization, and $u,m,k,g,r$ and their subgroups $cx,ce$ are in $M$. Hence $2c$, $c+x$ and $c+e$ are not values of $W$ (sum-freeness).

A realization has three classes and seven entries, and by (F1) no class is a singleton; so its classes have sizes $3,2,2$.

*A pair of sum $3c$.* If a pair $\lbrace v,w\rbrace$ of values of $W$ with $v\in\lbrace c,x,e\rbrace$ (as a value) has sum $3c$, then $w$ is $2c$, $c+e$ or $c+x$ respectively, which is not a value of $W$. So a pair of sum $3c$ has no value in $\lbrace c,x,e\rbrace$; it is $\lbrace p,q\rbrace$, with $p,q\notin\lbrace c,x,e\rbrace$ and $s=3c$.

*The triple has sum $3c$.* The class of sum $3c$ is the triple, or a pair. In the second case the pair is $pq$ and $s=3c$, and the triple uses five core entries only, so it is one of $ccc,ccx,cce,cxe$, with sums $3c,2c+x,2c+e,3c$; its sum is in $\lbrace2c,3c\rbrace$, so it is $3c$. Thus in every realization the triple has sum $3c$.

*Triples of sum $3c$.* With no residual entry the triple is $ccc$ or $cxe$ ($2c+x$, $2c+e\ne3c$). With one residual entry $v$ and two core entries $w,w'$: $w+w'\in\lbrace 2c,c+x,c+e\rbrace$ (the sums of two different entries of $c^3xe$), so $v\in\lbrace c,e,x\rbrace$ as a value, and the triple is the value multiset $ccc$ or $cxe$ again. With both residual entries the triple is $vpq$ with $v\in\lbrace c,x,e\rbrace$ and $v+s=3c$, that is $s=2c,c+e,c+x$ respectively.

*The pairs.* Once the triple (as a value multiset) is fixed, the remaining four entries must be divided into two pairs with the two remaining sums of $y$. Two such divisions give the same family of value multisets ($a+b=a+c$ forces $b=c$). For the triple $ccc$ the pairs are $xe,pq$; for $cxe$ they are $cc,pq$; for $cpq$ ($s=2c$) the remaining entries $c,c,x,e$ with sums $\lbrace2c,2c\rbrace$ give $cc,xe$; for $xpq$ ($s=c+e$) the entries $c,c,c,e$ with sums $\lbrace2c,c+e\rbrace$ give $cc,ce$; for $epq$ symmetrically $cc,cx$. $\square$

The argument uses only cancellation, positivity of nonempty sums and sum-freeness, so it holds for vector values.

### 2.3 Models of the five intervals

In (2.1) put $h=xpq$ when $s=c+e$ (the case $s=c+x$ is the same with $x,e$ exchanged).

| class | realizations | conditions |
|---|---|---|
| $C_1$ | $u+m+r$, $k+g+r$ | $s\notin\lbrace2c,c+x,c+e\rbrace$ |
| $C_2$ | $u+m+r$, $k+g+r$, $k+a+h$ | $s=c+e$, $p\ne q$ both new ($h$ has three different values) |
| $C_3$ | $u+m+r$, $k+g+r$, $k+a+h$ | $s=c+e$, and $r=pp$ with $p$ new, or $r=xv$ with $v$ new ($h$ of shape $(2,1)$) |
| $C_4$ | $u+m+a$, $k+g+a$ | $s=c+e$, $r=a$ |
| $C_5$ | $u+m+k$, $k+k+g$ | $s=2c$, $r=k$ |

"New" means not in $\lbrace c,x,e\rbrace$. The five numerical pairs of 2.1 satisfy the conditions of their rows: $C_1$: $(c,x,e)=(3,1,5)$, $r=\lbrace1,1\rbrace$, $s=2$; $C_2$: $(5,2,8)$, $r=\lbrace1,12\rbrace$, $s=13=c+e$; $C_3$: $(3,1,5)$, $r=\lbrace1,7\rbrace=xv$, $s=8=c+e$; $C_4$: $(3,5,1)$, $r=\lbrace1,3\rbrace=ce$, $s=4=c+e$; $C_5$: $(3,1,5)$, $r=\lbrace3,3\rbrace=k$. So once we show that each row determines the diagram up to isomorphism (2.3.3), every presentation in a row has an interval isomorphic to the corresponding $C_i$.

#### 2.3.1 The rows exhaust the residual-pair covers

**Lemma 2.2 (PROVED).** In (2.1), exactly one of the following holds: $s\notin\lbrace2c,c+x,c+e\rbrace$ (row $C_1$); $s=c+e$ or $s=c+x$ (then, up to exchanging $x,e$, one of the rows $C_2,C_3,C_4$); $s=2c$ and $r=cc$ (row $C_5$); $s=2c$ and $r\ne cc$. In the last case $r=xe$, or $r$ consists of two different new values.

*Proof.* Let $s=c+e$. If $r$ contains a value $c$, its other value is $e$, and $r=ce=a$. If it contains $e$, the other value is $c$. If it contains $x$, the other value is $v=c+e-x=2e-c$, which is new: $v=c$ or $v=e$ would give $e=c$, and $v=x$ would give $3c=3e$. Otherwise both values are new; they are equal ($r=pp$) or different. These are the rows $C_4$, $C_3$ ($r=xv$ or $r=pp$) and $C_2$. Let $s=2c$. A value $c$ in $r$ forces $r=cc$; a value $x$ forces $r=xe$, and $e$ forces $r=xe$; if both values are new they are different, since $2p=2c$ gives $p=c$. $\square$

#### 2.3.2 The diagrams of the rows

In each row, $D$ is the union of the principal down-sets of the realizations. By [P5, Theorem 2.2] the down-set of a family is the product of the down-sets of its components (members are adjacent when they have a common divisor of degree at least two). We use the following groups: $cc,ccc,xe,cx,ce,cxe$, the residual pair $r$, and in $C_2$, $C_3$ the group $h$ and its subpairs.

- $C_1$: $r$ is not one of $cc,cx,ce,xe$ (their sums are $2c,c+x,c+e,2c$), and it is a pair, so it has no common divisor of degree two with $u,m,k,g$. Hence ${\downarrow}R_A={\downarrow}u\times{\downarrow}m\times{\downarrow}r$ ($3\cdot2\cdot2=12$ families) and ${\downarrow}R_B={\downarrow}k\times{\downarrow}g\times{\downarrow}r$ ($2\cdot5\cdot2=20$). Here ${\downarrow}g\cong\mathsf M_3$, the lattice of rank two with three atoms. The intersection is ${\downarrow}(k+m+r)$, with $8$ families, so $|D|=24$.
- $C_2$, $C_3$: in addition ${\downarrow}R_H={\downarrow}k\times{\downarrow}a\times{\downarrow}h$, where ${\downarrow}h\cong\mathsf M_3$ (atoms $xp,xq,r$) in $C_2$ and ${\downarrow}h\cong B_2$ (atoms $xp,r$ for $r=pp$; $xx,r$ for $r=xv$) in $C_3$. One checks member by member that ${\downarrow}R_B\cap{\downarrow}R_H={\downarrow}(k+a+r)$ ($8$ families), ${\downarrow}R_A\cap{\downarrow}R_B={\downarrow}(k+m+r)$ ($8$), ${\downarrow}R_A\cap{\downarrow}R_H={\downarrow}(k+r)$ ($4$), and the triple intersection is ${\downarrow}(k+r)$. So $|D|=12+20+20-8-8-4+4=36$ in $C_2$ and $12+20+16-8-8-4+4=32$ in $C_3$.
- $C_4$: $k$ is a component of $R_B$, and $g,a$ form one component; ${\downarrow}(g+a)$ has $9$ families (the bottom, the atoms $cx,ce,xe$, the four families $\langle cxe\rangle$, $\lbrace cx,ce\rbrace$, $\lbrace ce,ce\rbrace$, $\lbrace xe,ce\rbrace$, and $g+a$), so $|{\downarrow}R_B|=18$. The families of ${\downarrow}R_A$ not below $R_B$ are those containing $u$: $u$, $u+m$, $u+a$, $u+m+a$. So $|D|=22$.
- $C_5$: ${\downarrow}R_B={\downarrow}\lbrace k,k\rbrace\times{\downarrow}g$ has $3\cdot5=15$ families; the families of ${\downarrow}R_A$ not below $R_B$ are $u$, $u+m$, $u+k$, $u+k+m$. So $|D|=19$.

**Lemma 2.3 (fibres; PROVED).** The nontrivial fibres of $q$ are: in $C_1$, $C_4$, $C_5$, the fibre $\lbrace A,B\rbrace$ (that is, $u+m\approx k+g$) and the top fibre $\lbrace R_A,R_B\rbrace$; in $C_2$, $C_3$, the fibre $\lbrace A,B\rbrace$, the fibre
$$g+r\approx a+h,\tag{2.4}$$
and the top fibre $\lbrace R_A,R_B,R_H\rbrace$.

*Proof.* By Lemma 2.5 of the paper, $f\approx f'$ if and only if $C(f)=C(f')$ and $\Sigma(f)=\Sigma(f')$. These are fibres: $u+m$ and $k+g$ have content $c^3xe$ and sums $\lbrace3c,2c\rbrace$; $g+r$ and $a+h$ have content $c\,x\,e\,C(r)$ and sums $\lbrace3c,c+e\rbrace$ because $\sigma(h)=x+c+e=3c$. We show there are no others. Every family of $D$ below $A$ or $B$ is a *core family*; the core pair $(c^3xe,\lbrace2c,3c\rbrace)$ is the presentation of $\Delta$, and by Theorem 9.27 (1) two different core families with the same content and sums are $A$ and $B$.

*$C_1$.*[^g1] Every family is $X$ or $X+r$ with $X$ a core family. Let $f\approx f'$, $f\ne f'$. If exactly one of them contains the member $r$, say $f=X+r$ and $f'=X'$, then $C(X')=C(X)+C(r)$ and $\Sigma(X')=\Sigma(X)+\lbrace s\rbrace$. So $C(r)=\lbrace p,q\rbrace$ is a submultiset of $c^3xe$, and $s$ is the sum of a member of $X'$, a subgroup of a core member; the sums of these subgroups are $2c,3c,c+x,c+e$, so $s=3c$. But the sum of two entries of the multiset $c^3xe$ is $2c$, $c+x$ or $c+e$, never $3c$. If both contain $r$ or neither does, cancel $r$; we get two core families with the same content and sums, so they are $A$ and $B$, and $\lbrace f,f'\rbrace$ is $\lbrace A,B\rbrace$ or $\lbrace R_A,R_B\rbrace$.

*$C_2$ and $C_3$.* Call $p,q$ (for $r=pq$ with $p,q$ new), $p,p$ (for $r=pp$), or $v$ (for $r=xv$) the *residual letters*. In a family of $D$ they occur in at most one member, and that member is $r$ (sum $c+e$), $h$ (sum $3c$), or in $C_2$ one of $xp,xq$, in $C_3$ the pair $xp$ ($r=pp$); for $r=xv$ the member $xx$ carries no residual letter but uses the second $x$. A family with a member $xp$, $xq$ or $xx$ is $Y+(\text{that member})$ with $Y\le k+a$, and it is the only kind of family with that content (only one of the two residual letters $p,q$; one $p$ for $r=pp$; two $x$ without $v$ for $r=xv$). So two such families with the same content have the same extra member; cancel it, and $Y=Y'$, because the four families below $k+a=\lbrace cc,ce\rbrace$ have different contents. Families without residual letters (and with at most one $x$) are core families. It remains to compare families with a member $r$ or $h$.
- Both contain $r$: cancel $r$; the rest are core families, so the pair is $\lbrace A+r,B+r\rbrace$ or trivial.
- Both contain $h$: cancel $h$; the rests lie below $k+a$ and are equal.
- $f=X+r$ and $f'=Y'+h$, with $X$ a core family and $Y'\le k+a$: then $C(X)=C(Y')+x$ and $\Sigma(X)+\lbrace c+e\rbrace=\Sigma(Y')+\lbrace3c\rbrace$. Since $c+e\ne3c$, $3c\in\Sigma(X)$, so $X$ contains $ccc$ or $cxe$; and $c+e\in\Sigma(Y')$, so $Y'$ contains $a=ce$. If $Y'=a$, then $C(X)=cxe$ and $X=g$: this is (2.4). If $Y'=k+a$, then $C(X)=c^3xe$ and $\Sigma(X)=\lbrace2c,3c\rbrace$, so $X\in\lbrace A,B\rbrace$ and $\lbrace f,f'\rbrace$ lies in the top fibre.

*$C_4$.* The families containing $u$ are $u,u+m,u+a,u+m+a$, with contents $c^3$, $c^3xe$, $c^4e$, $c^4xe^2$. A family below $R_B=k+g+a$ with a member of sum $3c$ contains $g$, hence $x$. So a family containing $u$ and one not containing $u$ can only agree if both contain $x$: $u+m\approx k+g$, and $u+m+a\approx k+g+a$ (top). Two families containing $u$: cancel $u$; the rests lie below $m+a$ and have different contents. Two families below $R_B$: the nine families below $g+a$ have different contents (listed above: $\varnothing$, $cx$, $ce$, $xe$, $cxe$, $c^2xe$, $c^2e^2$, $cxe^2$, $c^2xe^2$), and adding $k$ adds $c^2$; a family $Y$ without $k$ and $k+Y'$ with the same content need $C(Y)=c^2+C(Y')$, which forces $Y'=xe$ and $Y=\lbrace cx,ce\rbrace$, with sums $\lbrace c+x,c+e\rbrace\ne\lbrace2c,2c\rbrace$.

*$C_5$.* The families containing $u$ are $u,u+m,u+k,u+k+m$, with contents $c^3$, $c^3xe$, $c^5$, $c^5xe$. A family below $R_B=k+k+g$ with a member of sum $3c$ contains $g$. So the only agreements between families with and without $u$ are $u+m\approx k+g$ and $u+k+m\approx k+k+g$. Two families containing $u$: cancel $u$; the rests lie below $m+k$ and have different contents. Two families below $R_B$ are $k^i+Z$ with $Z\le g$; $Z$ has at most one $c$, so the number of $c$ determines $i$, and then the five families below $g$ have different contents. $\square$

#### 2.3.3 Every presentation in a row has the same diagram

**Corollary 2.4 (PROVED).** Two presentations in the same row of the table of 2.3 (for $C_3$, also with different variants $r=pp$, $r=xv$) have isomorphic diagrams, by an isomorphism that maps $u,m,k,g,a,b,r$ to $u,m,k,g,a,b,r$ (and $h$ to $h$). In particular every presentation in row $C_i$ has an interval isomorphic to $C_i$, with $|D|$ and $|P|$ as follows:
$$\begin{array}{c|rrrrrr} &\Delta&C_1&C_2&C_3&C_4&C_5\\\hline |D|&12&24&36&32&22&19\\ |P|&11&22&32&28&20&17 \end{array}\tag{2.5}$$

*Proof.* In each row, $D$ is described in 2.3.2 by the groups listed there and their inclusions only, and these inclusions are the same for all presentations of the row. For the two variants of $C_3$ use the bijection $xp\mapsto xx$, $pp=r\mapsto xv=r$, $xpp=h\mapsto xxv=h$, the identity on the core groups; it preserves inclusions among the groups that occur, hence packing of the families of $D$. The fibres of Lemma 2.3 are described in the same terms, so they correspond. A bijection of diagrams that preserves packing and fibres is an isomorphism of diagrams. $|P|=|D|$ minus the number of identifications: one for $\Delta$; two for $C_1,C_4,C_5$; four for $C_2,C_3$ (two in the top fibre of three families, one each for $\lbrace A,B\rbrace$ and (2.4)). $\square$

#### 2.3.4 The coatoms

We use the names of Theorem 9.27 for intervals of rank three: $H=C_3\times B_1$ (the class $aaa;bc$), $F=B_3$ (the class $aab;cc$; also three different pairs), $J=\mathsf M_3\times B_1$ ($abc;dd$), $L$ ($abc;ab$), $V$ (the class $aaaa$, that is ${\downarrow}\lbrace aaa,aa\rbrace$), $T_A$ (type A of Theorem 9.13), $T_{BC}$ (types B/C), $E$ (type E).

**Lemma 2.5 (coatom table; PROVED).** The coatoms of the five intervals have the following types:
$$\begin{array}{c|l} C_1&\Delta,\ H,\ 3F,\ J\\ C_2&\Delta,\ H,\ 5F,\ T_A,\ J\\ C_3&\Delta,\ H,\ 5F,\ T_{BC}\\ C_4&\Delta,\ 2H,\ 2F,\ L\\ C_5&\Delta,\ 3H,\ V \end{array}\tag{2.6}$$

*Proof.* The coatoms are the values of the families of rank three in $D$, and each of these is a lower cover of a realization ([P5, Lemma 3.1]: remove one value from a triple, or delete a pair). Lemma 2.3 gives the identifications. The lower interval of a coatom with a single representative $f$ is ${\downarrow}f$ (no two families below $f$ are identified, by Lemma 2.3), and its type is read off from the product structure.

- $C_1$. $\partial R_A=\lbrace k+m+r,\ u+r,\ u+m\rbrace$, $\partial R_B=\lbrace g+r,\ k+b+r,\ k+a+r,\ k+m+r,\ k+g\rbrace$. Coatoms: $q(u+m)=q(k+g)$ ($\Delta$); $u+r$ ($H$); $g+r$ ($J$); $k+p+r$ for $p\in\lbrace a,b,m\rbrace$ (three different pairs: $F$).
- $C_2$. In addition $\partial R_H=\lbrace a+h,\ k+h,\ k+a+xp,\ k+a+xq,\ k+a+r\rbrace$. Coatoms: $\Delta$; $u+r$ ($H$); $k+m+r$, $k+b+r$, $k+a+r$, $k+a+xp$, $k+a+xq$ ($5F$); $q(g+r)=q(a+h)$; $k+h$ ($J$). The lower interval of $q(g+r)$ is the rank-three pair $(cxepq,\lbrace3c,c+e\rbrace)$ with realizations $\lbrace ce,xpq\rbrace$ and $\lbrace pq,cxe\rbrace$, that is $P=ce$, $Q=pq$, $e'=x$ in Theorem 9.13: type A.
- $C_3$. As in $C_2$, but $h$ has only two subpairs, so $\partial R_H=\lbrace a+h,\ k+h,\ k+a+xp,\ k+a+r\rbrace$ for $r=pp$ (with $xx$ in place of $xp$ for $r=xv$), and $k+h=\lbrace cc,h\rbrace$ has down-set $B_1\times B_2=B_3$ ($F$). Coatoms: $\Delta$; $H$; $k+m+r$, $k+b+r$, $k+a+r$, $k+a+xp$, $k+h$ ($5F$); $q(g+r)=q(a+h)$, of type C ($P=pp$, $Q=ce$, $e'=x$ new) for $r=pp$ and of type B ($P=xv$, $Q=ce$, $e'=x\in P$) for $r=xv$: $T_{BC}$.
- $C_4$. $\partial R_A=\lbrace k+m+a,\ u+a,\ u+m\rbrace$, $\partial R_B=\lbrace g+a,\ k+b+a,\ k+a+a,\ k+m+a,\ k+g\rbrace$. Coatoms: $\Delta$; $u+a$ ($H$); $k+a+a$ (${\downarrow}k\times{\downarrow}\lbrace ce,ce\rbrace=B_1\times C_3$: $H$); $k+b+a$, $k+m+a$ ($2F$); $g+a=\lbrace cxe,ce\rbrace$ ($L$).
- $C_5$. $\partial R_A=\lbrace k+k+m,\ u+k,\ u+m\rbrace$, $\partial R_B=\lbrace k+g,\ k+k+b,\ k+k+a,\ k+k+m\rbrace$. Coatoms: $\Delta$; $u+k=\lbrace ccc,cc\rbrace$ ($V$); $k+k+p$ for $p\in\lbrace a,b,m\rbrace$ (${\downarrow}\lbrace cc,cc\rbrace\times{\downarrow}p=C_3\times B_1$: $3H$). $\square$

In particular: (1) every $C_i$ has exactly one coatom of type $\Delta$; (2) no $C_i$ has a coatom of type $aabc$ or $abcd$; (3) no $C_i$ has a coatom of type $E$; (4) only $C_3$ has a coatom of type $T_{BC}$, and it has exactly one coatom of type $H$. All these types are distinguished by the invariants of Theorem 9.27 (3).

### 2.4 Attachments do not give the five intervals

**Lemma 2.6 (PROVED).** Let $(W,y)$ be reduced and sum-free of rank four, with a $\Delta$ element $t$ as in 2.1, and suppose the top is obtained from a representative of $t$ by attaching one further value $h$ to one of its classes. Then $P$ is not isomorphic to any $C_i$.

*Proof.* *Attachment to the class of sum $3c$.* Then $W=c^3xe\uplus h$, $y=\lbrace2c,3c+h\rbrace$, and $\lbrace cc,cxeh\rbrace$ is a realization (attach $h$ to $cxe$ in $B$). So $\langle cxeh\rangle$ is a coatom. Its lower interval is the rank-three pair $(cxeh,\lbrace3c+h\rbrace)$, which has one realization, so it is value-injective (Theorem 9.27 (1)) and isomorphic to $U(cxeh)$. As $c,x,e$ are different, $cxeh$ has shape $aabc$ (if $h\in\lbrace c,x,e\rbrace$) or $abcd$. Neither occurs in (2.6).

*Attachment to the class of sum $2c$.* Then $W=c^3xe\uplus h$, $y=\lbrace2c+h,3c\rbrace$, with the realizations $\lbrace ccc,xeh\rbrace$ and $\lbrace cch,cxe\rbrace$.

- $h=c$. Then $y=\lbrace3c,3c\rbrace$. No pair has sum $3c$ (pairs of $c,x,e$ have sums $2c,c+x,c+e,2c$), so a realization consists of two triples of sum $3c$, which are $ccc$ and $cxe$. So there is one realization $\lbrace ccc,cxe\rbrace$, whose down-set is ${\downarrow}u\times{\downarrow}g$ with $15$ families. Two of them, $Y+Z$ and $Y'+Z'$ with $Y,Y'\le u$ and $Z,Z'\le g$, can have the same content only if $Y=Y'$ (then $Z=Z'$), or $\lbrace Y,Y'\rbrace=\lbrace ccc,cc\rbrace$ and the $Z$ beside $ccc$ has no $c$: then $Z=xe$, $Z'=cxe$, and the pair is $\lbrace u+m,k+g\rbrace$. So $|P|=14$, which is not in (2.5).
- $h\in\lbrace x,e\rbrace$. The families $\lbrace cc,xeh\rbrace\le\lbrace ccc,xeh\rbrace$ and $\lbrace xe,cch\rbrace\le\lbrace cch,cxe\rbrace$ have the same content $c^2xeh$ and the same sums ($x+e+h=2c+h$). They give a coatom whose lower interval is the rank-three pair with realizations $\lbrace cc,xe+h\rbrace$ and $\lbrace xe,cc+h\rbrace$: $P=cc$, $Q=xe$, $e'=h\in Q$, type E of Theorem 9.13. No $C_i$ has a coatom of type $E$.
- $h$ new. The same coatom has type C ($e'=h$ new), so type $T_{BC}$. The families $\lbrace ccc,xh\rbrace$ and $\lbrace ccc,eh\rbrace$ (lower covers of $\lbrace ccc,xeh\rbrace$) give two coatoms of type $H$: they have different contents, and each has one representative, because by Theorem 9.13 a second representative of a family consisting of $ccc$ and a pair would need a pair of sum $2c$ in that position, that is $x+h=2c$ or $e+h=2c$, i.e. $h=e$ or $h=x$. A coatom of type $T_{BC}$ together with at least two coatoms of type $H$ occurs in no row of (2.6). $\square$

### 2.5 The characterization of (U1)–(U3)

**Proposition 2.7 (PROVED).** $(\mathcal E)\iff$ (U1) $\wedge$ (U2) $\wedge$ (U3).

*Proof.* $(\Rightarrow)$. (U1) is the first clause of $(\mathcal E)$. If (U2) fails, attaching the offending value to the corresponding class of a representative of $t$ gives a cover $z$ of $t$; by Proposition 9.40 its lower interval is the interval of a reduced sum-free pair of rank four of the kind in Lemma 2.6, so it is not a $C_i$. If (U3) fails, a pair $pq\ne cc$ of values of $W_0$ with $p+q=2c$ can be merged alongside $t$, giving a cover with lower presentation $(c^3xe\uplus pq,\lbrace2c,2c,3c\rbrace)$. By Lemma 2.2, $pq=xe$ or $p\ne q$ are new.

- If $pq\ne xe$, Lemma 2.1 gives the realization $\lbrace cpq,k,m\rbrace$, and $\lbrace ccc,pq\rbrace\le u+m+r$ and $\lbrace cc,cpq\rbrace\le\lbrace cpq,k,m\rbrace$ have content $c^3pq$ and sums $\lbrace3c,2c\rbrace$. So there is a second element of type $\Delta$ (Theorem 9.13, type D), different from $t$ by its content. Every $C_i$ has exactly one $\Delta$ coatom.
- If $pq=xe$, the realizations are $\lbrace ccc,xe,xe\rbrace$ and $\lbrace cc,cxe,xe\rbrace$ (Lemma 2.1 with $s=2c$: $\lbrace cpq,k,m\rbrace=\lbrace cxe,cc,xe\rbrace$ coincides with the second). Their down-sets have $3\cdot3=9$ and $2\cdot9=18$ families (${\downarrow}\lbrace cxe,xe\rbrace$ has the $9$ families $\varnothing$, $cx$, $ce$, $xe$, $\langle cxe\rangle$, $\lbrace cx,xe\rbrace$, $\lbrace ce,xe\rbrace$, $\lbrace xe,xe\rbrace$, $\lbrace cxe,xe\rbrace$), and the intersection consists of the $6$ families made of at most one $cc$ and at most two $xe$. So $|D|=21$. As in Lemma 2.3, the only identifications are $u+m\approx k+g$ and the top (families with $u$ against families without $u$ agree only when the latter contain $g$; families without $u$ are $k^i+Z$ with $Z\le\lbrace cxe,xe\rbrace$, which have different contents). So $|P|=19$, not in (2.5).

$(\Leftarrow)$. Let $z$ cover $t$. By Lemma 1.1, a representative of $z$ arises from a representative of $t$ by one further merge. Merging the two core classes puts $c^3xe$, hence $c^2xe$, into one class, against (U1). Merging a core class with a value of $W_0$ is excluded by (U2). So two values $p,q$ of $W_0$ are merged, and the lower presentation of $z$ (Proposition 9.40) is (2.1); the merged family is $A+r$ or $B+r$, and both are realizations of it, since they have the same content and sums. If $p+q=2c$, (U3) gives $r=cc$, row $C_5$. Otherwise Lemma 2.2 puts it in row $C_1$, $C_2$, $C_3$ or $C_4$, and Corollary 2.4 gives $[\hat0,z]\cong C_i$. $\square$

### 2.6 Consequences of (U1)–(U3)

The following were used in Section 9 of the paper (Theorems 9.63–9.68 and Lemma 9.76) with Proposition 9.60 as reference. They follow from (U1)–(U3) directly.

**(a) Literal members ((F1) of Section 9 of the paper).** If $A$ or $B$ packs into $F\in D$, its two groups are whole members of $F$. *Proof.* Extend the packing to a packing into a realization $R$. The two groups do not lie in one class of $R$, since that class would contain $c^2xe$ (U1). If a class were larger than the core group packed into it, the excess would be a value of $W_0$ attached to that group, against (U2). So the two classes are exactly the core groups, and the members of $F$ that contain them are the groups themselves. In particular every realization that is not beside $t$ is $A\uplus R_0$ or $B\uplus R_0$.

**(b) Frozen outputs and the residual interval.** The outputs $2c,3c$ take part in no further merge above $t$: a merge between them is against (U1), a merge with a value of $W_0$ against (U2), and a larger merge has such a first step (a later merge of $2c$ or $3c$ with a block $S$ of residual values gives a family into which $\lbrace ccc\,s,xe\rbrace$ or $\lbrace cc\,s,cxe\rbrace$ packs for one $s\in S$, against (U2)). So $2c,3c\in y$; with $y_0=y-\lbrace2c,3c\rbrace$ cancellation gives $[t,\hat1]\cong[W_0,y_0]$, and $(W_0,y_0)$ is reduced and sum-free (its groups are those of $M$ that avoid the core, and its classes are not singletons since their sums are entries of $y$). For rank $r\ge4$ its rank is $r-3$, so $r-2\le|W_0|\le2(r-3)$ and $r+3\le|W|\le2r-1$.

**(c) Frozen residual groups.** Let a member of a residual realization contain $J\uplus U'$ with $U'\ne\varnothing$ and $\sigma(J)\in\lbrace2c,3c\rbrace$. In $B\uplus R_0$, exchange $J$ with the core member of the same sum; the result is a realization in which $U'$ is attached to $cc$ or $cxe$, against (U2). So a residual subgroup of sum $2c$ or $3c$ is a whole member whenever it occurs in a residual realization; $cc$ always packs onto a whole residual member; no residual group contains $ccc$; and no residual group contains $xe$, by (U3).

**(d) Normalization.** If a moved element $s$ satisfies the hypotheses above, replacing its literal members $A_s=\lbrace ddd,vw\rbrace$ by $B_s=\lbrace dd,dvw\rbrace$ preserves content and sums and decreases the number of cube members by one. This is the termination argument of [`branch.md`](branch.md), Section 7, and of the normalization step in Theorem 9.68. That the replacement keeps the realization beside $t$ is the direct argument in the proof of Theorem 9.68, which uses (a) and the uniqueness of the centre.

The proof of Theorem 9.63 itself ([`branch.md`](branch.md), Sections 1–6) does not use (U1)–(U3); they enter in its Section 7.

### 2.7 The table of [`branch.md`](branch.md), Section 2

A family $f\in D$ is *admissible* for an automorphism $\alpha$ of $P$ if $A_s\not\preceq f$ for every element $s$ of type $\Delta$ whose mark $\alpha$ moves; a *principal lift* of $f$ is an order isomorphism $\gamma:{\downarrow}f\to{\downarrow}f'$ onto a down-set of $D$ with $q\gamma=\alpha q$ ([`branch.md`](branch.md), Section 0). In each of the six intervals $\Delta,C_1,\ldots,C_5$ there is one element of type $\Delta$, namely $t$ (Lemma 2.5).

**2.7.1 The admissible families.** In $\Delta$ the only family containing $A$ is $A$. In each $C_i$ the only families containing $A$ are $A$ and $R_A=A+r$: a family above $A$ lies below a realization above $A$, and $ccc$ packs into no member of $R_B$ or $R_H$ (in $C_5$, $r=cc$ is too small). Let $D_{\mathrm{adm}}$ be $D$ without these families; it is a down-set, with
$$11,\ 22,\ 34,\ 30,\ 20,\ 17\tag{2.7}$$
families for $\Delta,C_1,\ldots,C_5$ (2.5).

**Lemma 2.8 (descent; PROVED).** Let $\varphi$ be an order automorphism of $D_{\mathrm{adm}}$ that maps fibres of $q$ to fibres of $q$ and fixes $u$, $B$, and (in the $C_i$) $u+r$. Then $\alpha(q(f))=q(\varphi(f))$ defines an automorphism $\alpha$ of $P$, and $\varphi|_{{\downarrow}f}$ is a principal lift of $\alpha$ at every $f\in D_{\mathrm{adm}}$. If moreover $\varphi$ fixes $m$, then $\varphi$ extends to an automorphism of $D$ fixing $A$ and $R_A$, which is a lift of $\alpha$.

*Proof.* Every element of $P$ has a representative in $D_{\mathrm{adm}}$ ($t$ has $B$, the top has $R_B$), so $\alpha$ is a well defined bijection. Let $Z\le Z'$ in $P$; take a representative $z\in D_{\mathrm{adm}}$ of $Z$. By Lemma 1.1 there is a representative $z'$ of $Z'$ with $z\preceq z'$. If $z'$ can be chosen in $D_{\mathrm{adm}}$, then $\varphi z\preceq\varphi z'$ and $\alpha Z\le\alpha Z'$. Otherwise $z'\in\lbrace A,R_A\rbrace$ and $z$ lies below no representative of $Z'$ in $D_{\mathrm{adm}}$: then $z\in{\downarrow}A\setminus{\downarrow}B=\lbrace u,A\rbrace$ or $z$ contains $u$, so $(Z,Z')$ is $(q(u),t)$, $(q(u),\hat1)$ or $(q(u+r),\hat1)$. These pairs are fixed by $\alpha$ ($\alpha t=q(\varphi B)=t$). So $\alpha$ is order-preserving; the same argument for $\varphi^{-1}$ shows that $\alpha^{-1}$ is. The rest is immediate: $D_{\mathrm{adm}}$ is a down-set, so ${\downarrow}f\subseteq D_{\mathrm{adm}}$ and ${\downarrow}\varphi(f)=\varphi({\downarrow}f)$. Now let $\varphi$ fix $m$. It fixes $k$, the only atom below $u$, and $r$, which is $k$ or the only other atom below $u+r$. Hence it fixes $k+m$ and, in the $C_i$, first $k+r$ and $m+r$ and then $k+m+r$, because each of these families is determined in $D_{\mathrm{adm}}$ by its lower covers, up to a twin that $\varphi$ fixes. Indeed, by [P5, Lemmas 3.2, 3.3 (iv)] another element with the same lower covers would be $\langle z^3\rangle$, $\langle z^2v\rangle$ or $\langle z^4\rangle$. The only group $z^3$ in $M$ is $ccc$, the twin of $k+k$ (the case $r=k$), and $\langle ccc\rangle=u$ is fixed; the only group $z^2v$ in $M$ is $h$ in $C_3$, which contains neither $k$ nor $m$; there is no group $z^4$ in $M$. So setting $\varphi(A)=A$ and $\varphi(R_A)=R_A$ keeps packing (the lower covers of $A$ are $u$ and $k+m$, those of $R_A$ are $A$, $u+r$ and $k+m+r$, all fixed) and fibres.[^r4] $\square$

**2.7.2 The automorphisms.** In every case $k$ is fixed by every automorphism: it is the atom of $t$ below the one-atom coatom of $[\hat0,t]\cong\Delta$ (Part 1, type D).

- **$\Delta$.** ${\downarrow}B={\downarrow}k\times{\downarrow}g\cong B_1\times\mathsf M_3$. For a permutation $\sigma$ of the atoms $a,b,m$ of ${\downarrow}g$, let $\varphi$ be $\mathrm{id}\times\sigma$ on ${\downarrow}B$ and fix $u$. It satisfies Lemma 2.8 (the only nontrivial fibre meeting $D_{\mathrm{adm}}$ is $\lbrace B\rbrace$). Conversely every automorphism fixes $q(u)$, $k$ and $q(g)$ (the coatoms with one and three atoms), so it is determined by its action on the outer atoms. $\operatorname{Aut}P\cong S_3$.
- **$C_1$.** The same $\varphi$ on ${\downarrow}(k+g)\times{\downarrow}r$, fixing $u,u+r$: it maps $g+r$ to itself and preserves the fibres of Lemma 2.3. $\operatorname{Aut}P\cong S_3$: the three outer atoms are permuted, and $r$ is fixed (it is the only atom not below $t$).
- **$C_2$.** Let $D_B={\downarrow}(k+g+r)$ and $D_H={\downarrow}(k+a+h)$, which meet in ${\downarrow}(k+a+r)$. Exchange $m,b$ in the factor ${\downarrow}g$ of $D_B$ and fix $a,k,r$; act as the identity on $D_H$. These agree on the intersection; fix $u$, $u+r$. This preserves (2.4) ($g\mapsto g$) and the other fibres, so Lemma 2.8 gives an automorphism moving the mark. A second involution exchanges $xp$ and $xq$ (the colours $p,q$), fixes $r$ and is the identity on $D_B$; it is defined on all of $D$ and preserves all fibres, so it is a lift. They commute, and $\operatorname{Aut}P\supseteq C_2\times C_2$. Conversely: the unique $\Delta$ coatom fixes $k$ and the set $\lbrace a,b,m\rbrace$; the unique $H$ coatom fixes $r$; the remaining atoms $xp,xq$ can only be exchanged; and in the unique $T_A$ coatom $q(g+r)=q(a+h)$ (realizations $\lbrace ce,xpq\rbrace$, $\lbrace pq,cxe\rbrace$; its two-atom coatoms are $a$–$r$, $a$–$xp$, $a$–$xq$, $r$–$b$, $r$–$m$), $a$ is the only outer atom of $t$ joined to $xp$ and $xq$. So only $m,b$ can be exchanged, and $\operatorname{Aut}P=C_2\times C_2$.
- **$C_3$.** The same exchange of $m,b$ on $D_B$, identity on $D_H$, fixing $u,u+r$. Here ${\downarrow}h\cong B_2$; its atom $r$ is fixed by the unique $H$ coatom ($u+r$), so its other atom ($xp$, resp. $xx$) is fixed too, and in the unique $T_{BC}$ coatom $a$ is the only outer atom of $t$ joined to that atom (its two-atom coatoms are $a$–$r$, $a$–$xp$, $r$–$b$, $r$–$m$, and $\langle h\rangle$). So $\operatorname{Aut}P\cong C_2$, generated by the exchange of $m,b$.
- **$C_4$.** ${\downarrow}(k+g+a)={\downarrow}k\times{\downarrow}(g+a)$. In ${\downarrow}(g+a)$ exchange $m,b$ and fix $a$; this preserves the nine families listed in 2.3.2. Fix $u,u+a$. The outer atom $a$ is distinguished: $q(a+a)$ is a rank-two element whose only atom is $a$, while no rank-two element has $m$ or $b$ as its only atom ($\lbrace xe,xe\rbrace$ and $\lbrace cx,cx\rbrace$ would need two $x$); and $k$ is fixed. So $\operatorname{Aut}P\cong C_2$.
- **$C_5$.** ${\downarrow}(k+k+g)={\downarrow}\lbrace k,k\rbrace\times{\downarrow}g\cong C_3\times\mathsf M_3$. Permute the three outer atoms in ${\downarrow}g$, and fix $u,u+k$. The unique $\Delta$ coatom distinguishes $q(u)$ from $q(k+k)$, although both are rank-two elements with the single atom $k$ ($q(u)$ is below $t$, $q(k+k)$ is not). So $\operatorname{Aut}P\cong S_3$.

In all six cases an automorphism is determined by its action on the atoms.[^g2] Indeed, by Theorem 3.3 a non-simple element is determined by its lower covers, and by Theorem 3.5 two elements with the same lower covers are, up to order, $\langle aaa\rangle$ and $\lbrace aa,aa\rbrace$, $\langle aab\rangle$ and $\lbrace aa,ab\rbrace$, or $\langle aaaa\rangle$ and $\lbrace aaa,aa\rbrace$; so by induction on the rank an automorphism fixing all atoms fixes every element, except possibly such pairs. The only such pair in the six intervals is $q(u)$, $q(k+k)$ in $C_5$, which the $\Delta$ coatom separates.

**2.7.3 Principal lifts.** By Lemma 2.8 every family of $D_{\mathrm{adm}}$ has a principal lift for every automorphism, and the mark-fixing automorphisms lift to the whole diagram. Conversely let $\alpha$ move the mark and let $A\preceq f$ have a principal lift $\gamma$. Then $\gamma(A)$ represents $\alpha(t)=t$ and $|{\downarrow}\gamma(A)|=|{\downarrow}A|=6$, so $\gamma(A)=A$. The atoms below $A$ are $k$ and $m$; $\gamma$ acts on atoms as $\alpha$, and $\alpha(k)=k$, so $\alpha(m)=m$, a contradiction. This gives:
$$\begin{array}{c|r|r|r|r|r} &|D|&|\operatorname{Aut}P|&\text{moving the mark}&\text{admissible families for each}&|\operatorname{Aut}\mathcal Q|\\\hline \Delta&12&6&4&11&2\\ C_1&24&6&4&22&2\\ C_2&36&4&2&34&2\\ C_3&32&2&1&30&1\\ C_4&22&2&1&20&1\\ C_5&19&6&4&17&2 \end{array}\tag{2.8}$$
Here $|\operatorname{Aut}\mathcal Q|$ is the number of automorphisms that lift (lifts are unique by Theorem 9.41 (2)), which is the order of the stabilizer of the mark. This is the table of [`branch.md`](branch.md), Section 2, now **PROVED by hand**.

**2.7.4 Arbitrary presentations.** **Proposition 2.9 (PROVED).** Every reduced sum-free pair whose interval is isomorphic to some $C_i$ has the diagram model of row $C_i$ in 2.3, with its actual mark.

*Proof.* Take its unique coatom $t$ of type $\Delta$ (Lemma 2.5, (1)). The top arises from a representative of $t$ by one further merge. By reducedness there are three possibilities: (1) merging the two core classes ($|W|=5$); (2) attaching one value ($|W|=6$); (3) merging two further values ($|W|=7$). In case (1) $c^2xe\in M$ and $\langle c^2xe\rangle$ is a coatom of type $aabc$, excluded by (2.6), (2). Case (2) is excluded by Lemma 2.6. In case (3) we are in (2.1). By Lemma 2.2 either the presentation lies in one of the rows of 2.3, or $s=2c$ and $r\ne cc$; the latter gives two $\Delta$ coatoms or $|P|=19$ (proof of Proposition 2.7), which is excluded. The rows are distinguished by $|P|$ in (2.5) ($22,32,28,20,17$), so the presentation lies in row $C_i$, and Corollary 2.4 gives a diagram isomorphism to the standard model that maps the mark to the mark. The rank-three interval $\Delta$ is Theorem 9.27. $\square$

So an isomorphism between any presentations of one of the six intervals reduces to the automorphisms of 2.7.2; the appeal to Theorem 9.30 and Proposition 9.32, made in [`branch.md`](branch.md), Section 2, before version 26, is not needed for these six intervals.

### 2.8 The statement on $C_5$ used in Theorem 9.64

**Lemma 2.10 (PROVED).** In $C_5$ exactly one element of rank three has a single atom below it, namely $q(\lbrace ccc,cc\rbrace)$, and its sums are $\lbrace3c,2c\rbrace$.

*Proof.* By the proof of Lemma 2.5 the elements of rank three are $q(u+k)$, $q(k+k+p)$ for $p\in\lbrace a,b,m\rbrace$, and $t$. The first has only the atom $k$; each $q(k+k+p)$ has the atoms $k,p$; $t$ has four atoms. $\square$

With Proposition 2.7 this also shows that a cover of type $C_5$ of an element satisfying (U1)–(U3) is exactly the one given by the residual pair $cc$. This replaces the finite check quoted in [`branch.md`](branch.md), Section 8, before version 26.

## Part 3. R2, R3, R4

This part is OpenAI Codex's `ANS-350`, Sections 2–4, with the repairs of the review of `ANS-350` and of Codex's `ANS-355` built in.[^p3]

### 3.1 R2: marks outside the five exceptional intervals

**Theorem 3.1 (H3; PROVED).** Let $\beta:P\to P'$ be an isomorphism of reduced sum-free intervals of rank four, and suppose $P$ (hence $P'$) is not isomorphic to any of $C_1,\ldots,C_5$. Then $\beta$ preserves the marks.

Let $t$ be an element of type $\Delta$ of $P$; it is a coatom. In the notation of 2.1 the top arises from a representative of $t$ by one further merge, and reducedness leaves four possibilities:

1. the two core classes are merged ($y=\lbrace5c\rbrace$);
2. a value $h$ of $W_0$ is attached to the class of sum $3c$;
3. a value $h$ is attached to the class of sum $2c$;
4. two values $p,q$ are merged (2.1).

In case 1, $c^2xe\in M$, and Theorem 9.51 (a) shows that $\beta$ preserves the mark of $t$. We use Theorem 9.51 (a) whenever $c^2xe\in M$ on either side (for $\beta^{-1}$ if necessary); it also covers case 2 with $h=c$. In case 4 the presentation lies in one of the rows of 2.3, hence $P\cong C_i$, unless $s=2c$ and $r\ne cc$, that is $r=xe$ or $r$ two different new values (Lemma 2.2). So the cases to treat are 3.1.1–3.1.4 below. In each we list the coatoms with their types (Theorem 9.27 (3)) and give an order-theoretic rule that selects the mark among the outer atoms of $t$.

#### 3.1.1 Attachment to $2c$

$W=c^3xe\uplus h$, $y=\lbrace2c+h,3c\rbrace$. Put $f=cch$, $j=xeh$.

**The realizations are $u+j$ and $f+g$** (one family if $h=c$). Indeed, a pair of sum $3c$ would need a value $2c$, $c+x$ or $c+e$, excluded by sum-freeness. The four-entry subgroups of $c^3xe$ have sums $3c+x$, $3c+e$, $4c$, so a group of four entries with sum $3c$ contains $h$ and three core entries; the sums of three core entries are $3c,2c+x,2c+e$, so the group is $ccxh$ or $cceh$ with $x+h=c$ or $e+h=c$. But $xh,eh\subseteq j\in M$, and their sum $c$ is a value of $W$, against sum-freeness. So both classes are triples of sum $3c$ and $2c+h$; the triples of sum $3c$ are $ccc$ and $cxe$ (a triple containing $h$ with sum $3c$ would be $chw$ with $h+w=2c$, i.e. $w\in\lbrace x,e\rbrace$ and $h\in\lbrace e,x\rbrace$, giving the value multiset $cxe$ again).

Splitting the members gives the coatoms (Lemma 2.5 of the paper decides the identifications by content and sums):

| case | coatoms and types | atoms |
|---|---|---|
| $h=c$ | $t$ ($\Delta$); $q(u+a)$, $q(u+b)$ ($H$) | 4 |
| $h=x$ | $t$ ($\Delta$); $q(k+j)=q(m+f)$ ($E$); $q(u+xx)$ ($H$); $q(f+b)$ ($aaab$); $q(b+g)$ ($L$); $q(f+a)$ ($F$) | 5 |
| $h$ new | $t$ ($\Delta$); $q(k+j)=q(m+f)$ ($T_{BC}$); $q(u+xh)$, $q(u+eh)$ ($H$); $q(ch+g)$ ($J$); $q(f+a)$, $q(f+b)$ ($F$) | 7 |

($h=e$ is $h=x$ with $x,e$ exchanged.) For $h$ new, the rank-three families are $k+j$, $u+m$, $u+xh$, $u+eh$, $k+g$, $ch+g$, $f+a$, $f+b$, $f+m$, and the only identifications are $u+m\approx k+g$ and $k+j\approx f+m$: any other equality of content and sums forces $h=c$, two core values to be equal, or a core value to equal $2c$. For $h=x$ the families are $k+j$, $u+xx$, $u+m$ (from $u+j$) and $k+g$, $b+g$, $f+b$, $f+m$, $f+a$ (from $f+g$), with the same two identifications.

*Selection of the mark.* If $h=c$: $m$ is the only outer atom of $t$ below neither $H$ coatom. If $h=x$: the $E$ coatom has the atoms $cc,xx,xe,cx$, so it contains exactly the outer atoms $m,b$; the unique coatom of type $aaab$ contains $b$ but not $m$; so $m$ is the other outer atom in the $E$ coatom. If $h$ is new: the unique $T_{BC}$ coatom contains exactly one outer atom of $t$, namely $m$ (its atoms are $cc,xe,xh,eh,ch$).

#### 3.1.2 The residual pair $xe$

The realizations are $u+m+m$ and $k+g+m$ (Lemma 2.1 with $s=2c$), and the coatoms are $t$, $q(g+m)$, $q(k+m+m)$, $q(k+m+a)$, $q(k+m+b)$, of types $\Delta,L,H,F,F$; there are four atoms. *Selection:* $m$ is the only outer atom of $t$ that is the only atom of some rank-two element, namely $q(m+m)$; neither $a+a$ nor $b+b$ packs into a realization.

#### 3.1.3 A new residual pair of sum $2c$

$r=pq$ with $p\ne q$ new and $p+q=2c$. Put $v=cpq$, $d=cp$, $e_1=cq$. The realizations are $u+m+r$, $k+g+r$, $k+m+v$ (Lemma 2.1). There are exactly two coatoms of type $\Delta$, $t=q(u+m)=q(k+g)$ and $s=q(u+r)=q(k+v)$, and the coatom types are $2\Delta,T_A,5F$. The outer atoms are $O_t=\lbrace m,a,b\rbrace$ and $O_s=\lbrace r,d,e_1\rbrace$. Join two outer atoms in different triples if they lie below a common rank-two element. The cross edges are exactly $\lbrace m\rbrace\times O_s\cup O_t\times\lbrace r\rbrace$. Indeed, a rank-two element with two atoms is the value of a family of two pairs or of a triple; the triples $g=cxe$ and $v=cpq$ have their atoms inside one outer triple, and the families of two pairs below the realizations, with one pair in each triple, are: below $u+m+r$, $\lbrace m,r\rbrace$; below $k+g+r$, $\lbrace a,r\rbrace$, $\lbrace b,r\rbrace$, $\lbrace m,r\rbrace$; below $k+m+v$, $\lbrace m,r\rbrace$, $\lbrace m,d\rbrace$, $\lbrace m,e_1\rbrace$. *Selection:* in each outer triple, the mark is the only vertex of cross-degree three. This rule does not depend on which of the two $\Delta$ coatoms is called $t$, so it is preserved also by an isomorphism that exchanges them.

#### 3.1.4 Attachment to $3c$

$W=c^3xe\uplus h$, $y=\lbrace2c,3c+h\rbrace$, with $h\ne c$ and $c^2xe\notin M$ on both sides. The realizations are $\lbrace cc,cxeh\rbrace$ and $\lbrace ccch,xe\rbrace$, and there are the simple coatoms $v_0=\langle cxeh\rangle$ and $w_0=\langle ccch\rangle$.

Inside $[\hat0,t]$, $q(u)$ and $q(g)$ are fixed by $\beta$ (their lower intervals have one and three atoms). The image of $w_0$ covers $\beta q(u)$ and has type $aaab$; it must be a simple element $\langle G\rangle$ with $|G|=4$, because a family $\lbrace ccc,\pi\rbrace$ ($\pi$ a pair) has type $H$ or $aaaa$. Likewise the image of $v_0$ covers $\beta q(g)$ and has type $aabc$ or $abcd$; it must be simple, because $\lbrace cxe,\pi\rbrace$ has type $J$ or $L$. So the target has realization classes of size four. It is not a residual-pair cover (class sizes $3,2,2$) or an attachment to $2c$ (sizes $3,3$), and case 1 is excluded by Theorem 9.51 (a). So the target is again an attachment to $3c$, and comparison of the sums identifies the images of $v_0,w_0$ with the corresponding simple coatoms of the target. Moreover the source and the target are in the same subcase ($h$ new, or $h\in\lbrace x,e\rbrace$), because $[\hat0,v_0]$ has type $abcd$ in the first and $aabc$ in the second.[^r2a]

- *$h$ new.* The atom $n=ch$ is the atom of $w_0$ other than $k$. In ${\downarrow}v_0\cong U(cxeh)$ (type $abcd$), $m=xe$ is the only outer atom of $t$ that has a common upper rank-two element with $n$ having exactly two atoms ($\lbrace ch,xe\rbrace$); $cx$ and $ce$ meet $n$ in $\langle cxh\rangle$, $\langle ceh\rangle$, which have three atoms.
- *$h=x$.* The atoms below $v_0=\langle cx^2e\rangle$ are $xx,b,m,a$, and its rank-two elements are $\langle cxx\rangle$, $\langle xxe\rangle$, $\langle cxe\rangle$, $\lbrace xx,ce\rbrace$, $\lbrace cx,xe\rbrace$. Exactly $a$ lies below two of them; the others lie below three. $b$ is the atom of $w_0=\langle cccx\rangle$ other than $k$. So $m$ is the remaining outer atom. ($h=e$ is symmetric.)

#### 3.1.5 Matching the rows

The selection rules of 3.1.1–3.1.4 apply to any presentation of the respective kind. It remains to see that $P$ and $P'$ are of the same kind around $t$ and $\beta t$. The intervals of 3.1.1–3.1.3 have no coatom of type $aabc$ or $abcd$, while an attachment to $3c$ has $v_0$; so an attachment to $3c$ is matched only with an attachment to $3c$ (3.1.4), and this is decided first.[^r2b] The remaining five kinds are distinguished as follows: the new residual pair has two $\Delta$ coatoms; attachment $h=c$ has three coatoms; the residual pair $xe$ has five coatoms and four atoms; attachment $h=x/e$ has five atoms and an $E$ coatom; attachment $h$ new has seven atoms and a $T_{BC}$ coatom. (The attachment to $3c$ with $h=x/e$ also has five atoms and an $E$ coatom; it was excluded in the first step.) In each kind the selection rule picks the actual mark on both sides, so $\beta(m(t))=m'(\beta t)$. $\square$

*Every presentation of an element of type $\Delta$ has the form used here*: by Theorem 9.27, Proposition 9.40 and Theorem 9.13 (type D), its representatives are $\lbrace ccc,xe\rbrace$, $\lbrace cc,cxe\rbrace$ with $x+e=2c$.[^r2c]

**Corollary 3.2 (Theorem 9.51 (b) by hand; PROVED).** Let $t$ be an element of type $\Delta$ of a reduced sum-free interval of any rank, and suppose there is $z>t$ of rank four with $[\hat0,z]$ not isomorphic to any $C_i$. Then every isomorphism from $P$ to a reduced sum-free interval preserves the mark of $t$. *Proof.* Restrict the isomorphism to $[\hat0,z]\to[\hat0,\beta z]$; by Proposition 9.40 these are intervals of reduced sum-free pairs of rank four whose diagrams are the parts of the diagrams over them, so the mark of $t$ is the same in both descriptions. Apply Theorem 3.1. $\square$

### 3.2 R3: Theorem 4.1 for $n=4,5,6$

**Theorem 3.3 (H4; PROVED, using [P5]).** Part (iv) of the proof of Theorem 4.1 ($n=4,5,6$) holds without the computation: for $n=4,5,6$ the pairs $(T;Z)$ with $U(T)\cong{\downarrow}Z$ are exactly those of the table of Theorem 4.1, and both sides are value-injective.

We keep the notation of the proof of Theorem 4.1: $\Phi:U(T)\to{\downarrow}Z$ is an isomorphism, $c_w=\langle T-w\rangle$, and $w\in T$ is of type A if $\Phi(c_w)$ is simple and of type B otherwise. By part (i) of that proof at most one value is of type A when $n\ge4$; by induction, a value $w$ of type B has $T-w$ in the table for $n-1$.

#### 3.2.1 Four elementary facts

**(a) One exceptional value.** A sum-free $U(d^ke)$ with $d\ne e$ is value-injective. *Proof.* At most one group contains $e$. Two different families with the same content and sums differ in the placement of $e$ or in the division of the copies of $d$. In the second case, the pure-$d$ groups are determined by their sums. In the first, the group containing $e$ has the same sum in both, $e+id=jd$ with $i\ne j$, so $e=(j-i)d$ with $1\le j-i\le k$: $j-i=1$ contradicts $d\ne e$, and $j-i\ge2$ contradicts sum-freeness ($d^{j-i}$ is a group). $U(d^k)$ is value-injective likewise.

**(b) Two values in five entries.** $U(d^3e^2)$ is value-injective. *Proof.*[^g31] By Lemma 2.5 of the paper, two families with the same value have the same content and the same merged sums. In ranks at most two there is no collision: a family of rank at most two is a pair, a triple or two pairs, and two divisions of four entries into two pairs with the same sums coincide. A first collision therefore has rank three and content of five entries, and is a rank-three element with two representatives; by Theorem 9.13 its representatives have classes $2+3$ (a class of one entry is excluded by sum-freeness) and need two different disjoint pairs with the same sum. With two values no two different disjoint pairs have the same sum ($dd$, $de$, $ee$ have different sums).

**(c) Three values in five entries.** For different $d,e,f$, $U(d^3ef)$ is value-injective if and only if $e+f\ne2d$. *Proof.* As in (b), a collision has rank three and needs two different disjoint pairs with equal sums; in $d^3ef$ these are $dd$ and $ef$, with the remaining $d$, which is the $\Delta$ collision $\lbrace ddd,ef\rbrace\approx\lbrace dd,def\rbrace$.

**(d) Recognizable-pair cancellation.** Let $R=\lbrace G,\pi\rbrace$ with $|\pi|=2$, $W=G\uplus\pi$, and suppose $\pi$ is the only group of $W$ with sum $\sigma(\pi)$. Then every realization contains $\pi$, so the top has the single representative $R$. A family below $R$ contains $\pi$ or packs into $G$, and two families with the same value contain the output $\sigma(\pi)$ on both sides or on neither (it is recognizable), so a copy of $\pi$ can be cancelled (when $G$ contains entries equal to those of $\pi$, a member $\pi$ and a copy of $\pi$ inside a member of $G$ give the same multiset partition, so the cancellation is well defined). Hence if $U(G)$ is value-injective, so is ${\downarrow}R$.

#### 3.2.2 Reduction by deletions

A value of type A gives, by Lemma 3.1 of [P5], a representative
$$Z=\lbrace G,\pi\rbrace,\qquad |G|=n-1,\ |\pi|=2,\tag{3.1}$$
and $G$ has the multiplicities of $T-w$ by [P5, Theorem 2.14] (its exception (c) is not sum-free), as in the proof of Theorem 4.1. For $n=5$ the table for $n=4$ is $\lbrace aaaa,aaab\rbrace$, and the patterns $(2,2,1)$, $(2,1,1,1)$, $(1^5)$ have at least two deletions outside it; so besides $T=a^5$ (handled by part (ii) of the proof of Theorem 4.1) only
$$a^4b,\qquad a^3b^2,\qquad a^3bc\tag{3.2}$$
remain. For $n=6$ the table for $n=5$ is $\lbrace aaaab\rbrace$, and only
$$a^5b,\qquad a^4b^2,\qquad a^4bc\tag{3.3}$$
remain.

#### 3.2.3 Four entries

$U(T)$ has rank three and its top has one realization, so it is value-injective (Theorem 9.27 (1)). The fifteen intervals of Theorem 9.27 (3) determine $\rho$, so ${\downarrow}Z$, which is a reduced sum-free interval of rank three by Proposition 9.40, is value-injective too, hence isomorphic to the formal down-set of its representative. [P5, Theorem 4.1] gives exactly $T=aaaa$, $Z=\lbrace uu,uuu\rbrace$, and $T=aaab$, $Z=\lbrace uu,uuv\rbrace$ or $\lbrace uv,uuv\rbrace$.

#### 3.2.4 Five entries, $T=a^4b$

$U(T)$ is value-injective by (a). Every proper lower interval of ${\downarrow}Z$ has rank at most three and is isomorphic to a lower interval of $U(T)$, so it is value-injective (Theorem 9.27 (3) detects this). So all proper fibres of ${\downarrow}Z$ are singletons, and it suffices to show that the top of ${\downarrow}Z$ has one representative. $U(T)$ has two atoms.

*Some value has type A.* If $G=d^4$ in (3.1), the target atoms are $dd$ and the pair $\pi$ (two atoms; $\pi=dd$ would give one). If $\pi$ avoids $d$, a realization mixing $d$ with an entry of $\pi$ would create a third atom, so the only realization is $\lbrace d^4,\pi\rbrace$. If $\pi=de$, another realization has classes $d^je$, $d^{5-j}$ ($1\le j\le3$), and $\lbrace jd+e,(5-j)d\rbrace=\lbrace d+e,4d\rbrace$ forces $j=1$ or $e=2d$ (excluded by sum-freeness, $dd\in M$). If $G=d^3e$, the two atoms force $\pi\in\lbrace dd,de\rbrace$, and $\pi$ is recognizable: another group of sum $2d$ or $d+e$ would force $e=d$ or $e=jd$ with $d^j\subseteq G$, against sum-freeness. Then (d) and (a) make ${\downarrow}Z$ value-injective.

*Both values have type B.* Deleting $b$ gives, by 3.2.3, $\Phi(c_b)$ with representative $\lbrace dd,ddd\rbrace$. $Z$ covers it and is not simple, so its representative arises by one cover operation ([P5, Lemma 3.1]): $\lbrace ddh,ddd\rbrace$, $\lbrace dd,dddh\rbrace$ or $\lbrace dd,ddd,\pi\rbrace$. With $h=d$ or $\pi=dd$ there is one atom, which is excluded. For $\lbrace ddh,ddd\rbrace$ the only other division into two classes with the sums $\lbrace2d+h,3d\rbrace$ is $\lbrace d^4,dh\rbrace$, which needs $h=2d$ (excluded). For $\lbrace dd,dddh\rbrace$, $dd$ is recognizable and (d), (a) apply. For $\lbrace dd,ddd,\pi\rbrace$: if $\pi$ avoids $d$ it cannot mix with $d$ (third atom); if $\pi=de$, the only other division into three classes is $\lbrace dde,dd,dd\rbrace$, whose sums equal those of $\lbrace ddd,dd,de\rbrace$ only if $e=d$.

So ${\downarrow}Z$ is value-injective, and [P5, Theorem 4.1] gives exactly $Z=\lbrace dd,d^3e\rbrace$.

#### 3.2.5 Five entries, $T=a^3b^2$

The deletion of $a$ is of type A, so $G=d^2e^2$ and $\pi\in\lbrace dd,de,ee\rbrace$ ($G$ already gives the three atoms of $U(T)$). Each $\pi$ is recognizable: for $dd$, another group of sum $2d$ forces $d=e$ or $d=2e$, and the latter is against sum-freeness ($ee\subseteq G$); $ee$ is symmetric; for $de$, a mixed group of that sum is $de$, and a pure one forces $e=d$, $e=2d$ or $d=2e$, all excluded. So (d) and (b) make ${\downarrow}Z$ value-injective; $U(T)$ is value-injective by (b); and [P5, Theorem 4.1] excludes this pattern.

#### 3.2.6 Five entries, $T=a^3bc$

The deletion of $a$ is of type A, so
$$G=d^2ef,\qquad \pi\in\lbrace dd,de,df,ef\rbrace.\tag{3.4}$$
The steps must be taken in this order.[^g32]

*Step 1: $\pi=dd$ with $e+f=2d$ is impossible.* Then $\lbrace d^4,ef\rbrace$ is a second realization, so the target has the coatom $\langle d^4\rangle$, which has one atom below it. $U(a^3bc)$ has no rank-three element with one atom: such an element is a family of powers of one value (if some member has at least three entries) or a family consisting of one repeated pair; the first has rank at most two here (at most three equal entries), the second rank at most one (a nonsquare pair occurs at most once).

*Step 2: the top has one representative.*

| $\pi$ | other divisions |
|---|---|
| $dd$ | a group of sum $2d$ other than $dd$ is $ef$ (excluded by Step 1) or $def$ ($e+f=d$, against sum-freeness since $ef\in M$) |
| $de$ | atoms $ee,ff$ would exceed the four atoms of $U(T)$, so each class has one $e$: $d^je$ and $d^{3-j}ef$, $1\le j\le3$; equal sums give $j=1$ or $f=d$, or a zero sum |
| $df$ | symmetric |
| $ef$ | each class has one $e$ and one $f$: $d^ief$, $d^{2-i}ef$; $i=1$ gives equal sums $\lbrace d+e+f,d+e+f\rbrace$, unlike $\lbrace2d+e+f,e+f\rbrace$ |

*Step 3.* So every coatom of ${\downarrow}Z$ is below the representative $\lbrace G,\pi\rbrace$, which has no cube member; so ${\downarrow}Z$ has no coatom of type $\Delta$, and neither has $U(T)$. By (c), $U(T)$ is value-injective; so the proper fibres of ${\downarrow}Z$ are singletons (Theorem 9.27 (3)), and with Step 2 ${\downarrow}Z$ is value-injective. [P5, Theorem 4.1] excludes $a^3bc$. This completes $n=5$.

#### 3.2.7 Six entries

Each pattern of (3.3) has a value of type A ($b$ for $a^5b$, $a$ for $a^4b^2$ and $a^4bc$), so there is a representative $R=\lbrace G,\pi\rbrace$ with $G$ of multiplicities $(5)$, $(3,2)$, $(3,1,1)$. Each pattern also has a value of type B whose deletion is $a^4b$ ($a$ for $a^5b$; $b$ for $a^4b^2$; $b$ for $a^4bc$), so by 3.2.4 the element $Y=\Phi(c_w)$ has the single representative $\lbrace pp,p^3q\rbrace$, $p\ne q$.

**(i) The representative of $Z$ above $Y$.**[^r37i] By Lemma 1.1, with the representative of $Y$ prescribed, some representative $R'$ of $Z$ satisfies $\lbrace pp,p^3q\rbrace\preceq R'$. $C(R')$ has seven entries and $Y$ has six, and $Z$ has two merged outputs, so $R'=\lbrace pph,p^3q\rbrace$ or $R'=\lbrace pp,p^3qh\rbrace$ for one value $h$. $R$ and $R'$ have the same content and sums.

- $R'=\lbrace pph,p^3q\rbrace$ is impossible. $\sigma(\pi)$ would be $2p+h$ or $3p+q$. The available pairs are $pp,pq,ph,qh$ (with coincidences if $h\in\lbrace p,q\rbrace$); equating their sums with $2p+h$ or $3p+q$ gives a zero nonempty sum or one of $q=p+h$, $q=2p$, $h=3p$, $h=2p+q$, each against sum-freeness (the groups $ph$, $pp$, $ppp$, $ppq$ lie in members of $R'$).
- $R'=\lbrace pp,p^3qh\rbrace$. The sum $3p+q+h$ exceeds every pair sum, so $\sigma(\pi)=2p$, and $\pi=pp$, or $\pi=qh$ with $q+h=2p$. In the second case $G=p^5$, so $T=a^5b$; then $h$ is new and the target has the four atoms $pp,pq,ph,qh$, while $U(a^5b)$ has two. So $\pi=pp$ and $G=p^3qh$.

Hence $a^5b$ is excluded (its $G$ is monochromatic), and $G=p^3q^2$ for $a^4b^2$, $G=p^3qr$ for $a^4bc$ ($h=r$ new).

**(ii) The target is value-injective.** For $R=\lbrace pp,p^3q^2\rbrace$, $W=p^5q^2$: the only group of sum $2p$ is $pp$ ($pqq$ would need $p=2q$, against sum-freeness as $qq\subseteq G$; other groups contradict positivity or $p\ne q$), so (d) and (b) apply. For $R=\lbrace pp,p^3qr\rbrace$: first $q+r\ne2p$, since otherwise $\lbrace p^5,qr\rbrace$ is a second realization and the target has a coatom $\langle p^5\rangle$ with one atom below it, which $U(a^4bc)$ does not have (four equal entries give rank at most three, and a nonsquare pair occurs at most once). Then $pp$ is the only group of sum $2p$ ($qr$ and $pqr$ need $q+r=2p$ or $q+r=p$, the latter against sum-freeness), and (d), (c) apply. So in both cases ${\downarrow}Z$ is the formal down-set ${\downarrow}R$.

**(iii) The source is not.** The source $U(T)$ need not be value-injective: for $T=\lbrace2,2,2,2,3,3\rbrace$ the families $\lbrace2222,33\rbrace$ and $\lbrace222,233\rbrace$ have the same sums $\lbrace8,6\rbrace$, and for $T=\lbrace3,3,3,3,4,5\rbrace$, $\lbrace3333,45\rbrace$ and $\lbrace333,345\rbrace$ have the sums $\lbrace12,9\rbrace$; both are sum-free.[^r37ii] So [P5, Theorem 4.1] cannot be applied, and we compare lower covers of coatoms instead. Recall that the lower covers of an element are the values of the one-member splits ([P5, Lemma 3.1]) of its representatives.

*$T=a^4b^2$.* Let $X=q(\lbrace aab,aab\rbrace)$, a coatom of $U(T)$. A representative of $X$ divides $a^4b^2$ into two groups of sum $2a+b$. A group containing both $b$ is $a^kb^2$ with $b=(2-k)a$, i.e. $b=2a$ or $b=a$, both excluded. So each group has one $b$ and two $a$, and the representative is unique. Its lower covers are $q(\lbrace aa,aab\rbrace)$ and $q(\lbrace ab,aab\rbrace)$, which have different contents. So $X$ has exactly two lower covers. The coatoms of ${\downarrow}\lbrace pp,p^3q^2\rbrace$ and their numbers of lower covers are

| coatom | $\langle p^3q^2\rangle$ | $\lbrace pp,ppqq\rbrace$ | $\lbrace pp,pppq\rbrace$ | $\lbrace pp,pp,pqq\rbrace$ | $\lbrace pp,pq,ppq\rbrace$ | $\lbrace pp,qq,ppp\rbrace$ |
|---|---|---|---|---|---|---|
| lower covers | 5 | 5 | 4 | 3 | 4 | 3 |

None has two, so $U(T)\not\cong{\downarrow}Z$, whether or not $2b=3a$.

*$T=a^4bc$.* First $b+c\ne2a$: otherwise $q(\lbrace aaa,bc\rbrace)=q(\lbrace aa,abc\rbrace)$ is a rank-three element of type $\Delta$ of $U(T)$, while all rank-three lower intervals of the value-injective target are value-injective. The coatoms of $U(T)$ are the values of the three simple families $\langle a^3bc\rangle$, $\langle a^4b\rangle$, $\langle a^4c\rangle$ and of the six families
$$A_1=\lbrace aaaa,bc\rbrace,\ A_2=\lbrace aaab,ac\rbrace,\ A_3=\lbrace aaac,ab\rbrace,\ A_4=\lbrace aabc,aa\rbrace,\ A_5=\lbrace aab,aac\rbrace,\ A_6=\lbrace aaa,abc\rbrace.$$
The simple ones differ in content from each other and from the $A_i$. For the $A_i$ (all with content $a^4bc$), equality of the sums requires, in one of the two matchings:[^r37c]

| pair | condition | pair | condition | pair | condition |
|---|---|---|---|---|---|
| $A_1,A_2$ | $b=a$ or $c=3a$ | $A_2,A_3$ | $b=c$ or $a=0$ | $A_3,A_5$ | $b=a+c$ or $a=0$ |
| $A_1,A_3$ | $c=a$ or $b=3a$ | $A_2,A_4$ | $c=a$ or $a+b=0$ | $A_3,A_6$ | $c=0$ or $b=2a$ |
| $A_1,A_4$ | $b+c=2a$ or $a=0$ | $A_2,A_5$ | $a=0$ or $c=a+b$ | $A_4,A_5$ | $c=0$ or $b=0$ |
| $A_1,A_5$ | $b=2a$ or $c=2a$ | $A_2,A_6$ | $b=0$ or $c=2a$ | $A_4,A_6$ | $a=b+c$ or $a=0$ |
| $A_1,A_6$ | $a=0$ or $b+c=3a$ | $A_3,A_4$ | $b=a$ or $a+c=0$ | $A_5,A_6$ | $b=a$ or $c=a$ |

Distinctness, positivity, sum-freeness ($b=2a$, $c=2a$, $c=3a$, $b=3a$, $c=a+b$, $b=a+c$, $a=b+c$ are each a value equal to the sum of a group of $M$) and $b+c\ne2a$ leave only $A_1\approx A_6$, when $b+c=3a$.

- If $b+c\ne3a$, $U(T)$ has nine coatoms and ${\downarrow}\lbrace pp,p^3qr\rbrace$ has eight ($\langle p^3qr\rangle$, $\lbrace pp,ppqr\rbrace$, $\lbrace pp,pppq\rbrace$, $\lbrace pp,pppr\rbrace$, $\lbrace pp,pp,pqr\rbrace$, $\lbrace pp,pq,ppr\rbrace$, $\lbrace pp,pr,ppq\rbrace$, $\lbrace pp,qr,ppp\rbrace$).
- If $b+c=3a$, the coatom $q(A_1)=q(A_6)$ has the six lower covers $q\langle aaaa\rangle$, $q\lbrace aaa,bc\rbrace$, $q\lbrace aa,aa,bc\rbrace$, $q\lbrace aa,abc\rbrace$, $q\lbrace aaa,ab\rbrace$, $q\lbrace aaa,ac\rbrace$, pairwise different (by content, and for the two of content $a^3bc$ by the sums $\lbrace3a,3a\rbrace$ and $\lbrace2a,4a\rbrace$). The other coatoms have unique representatives, with $7,4,4,4,4,6,4$ lower covers. So $U(T)$ has no coatom with exactly three lower covers, while the target coatom $\lbrace pp,ppp,qr\rbrace$ has exactly three (split each member).

In these counts, the lower covers of one representative are pairwise different. This is not a general fact,[^r37q] but it holds here: with two values no two different disjoint pairs have equal sums; in $a^4bc$ the only possible different disjoint pairs with equal sums are $aa$ and $bc$, and a five-entry rank-three collision then uses the remaining $a$, which is $\Delta$ with $b+c=2a$, excluded; a three-pair collision would compare $\lbrace aa,aa,bc\rbrace$ with $\lbrace aa,ab,ac\rbrace$, whose sums agree only if letters are equal. All arguments use only cancellation and nonzero sums, so they hold for vector values.

So no case with $n=6$ occurs, and Theorem 4.1 for $n=6$ is proved; part (v) of the proof of Theorem 4.1 ($n\ge7$) proceeds unchanged. $\square$

### 3.3 R4: the statements (C1)–(C4) of [`lifting.md`](lifting.md)

**Theorem 3.4 (H5; PROVED, using [P5]).** The statements (C1)–(C4) of [`lifting.md`](lifting.md), Section 4.3, hold.

We use the terminology of [`lifting.md`](lifting.md), Section 4.3 ("$x$ can be simple in $y$", "in the proper part of $y$"). Restriction of an order isomorphism of ${\downarrow}y$ or of ${\downarrow}y\setminus\lbrace y\rbrace$ onto a down-set to ${\downarrow}z$, $z<y$, gives an order isomorphism of complete principal down-sets
$${\downarrow}z\longrightarrow{\downarrow}\gamma z,\tag{3.5}$$
to which the results of [P5] apply.

#### 3.3.1 Two observations

(O1) A simple element of rank two with exactly one atom is a cube $\langle u^3\rangle$.

(O2) No element of rank three with exactly three lower covers has two different simple lower covers of rank two with two atoms each. Indeed, the elements of rank three with three lower covers are $\langle u^3v\rangle$ (its simple lower covers are $\langle u^3\rangle$, with one atom, and $\langle u^2v\rangle$), a family $\lbrace T,\pi\rbrace$ with $T$ a triple of two values (one simple lower cover, $\langle T\rangle$), and three pairs (none).

We also use Lemmas S and V of [`lifting.md`](lifting.md) (rank three).

#### 3.3.2 (C1)

Let $\lbrace g,h\rbrace$ with $g\ne h$ have a simple image in the proper part of $\lbrace Q,h\rbrace$, where $g\subset Q$.

- $Q=aaaa$, or $Q=aaab$ and $g=aa$: take the triple $aaa\subseteq Q$ containing $g$; Lemma S (with $T=aaa$) is contradicted.
- $Q=aaab$ and $g=ab$: take $T=aab$ and $g'=aa$. Both $\lbrace aab,h\rbrace$ and $\lbrace aa,ab,h\rbrace$ are below $\lbrace Q,h\rbrace$, against Lemma V.
- $Q\in\lbrace aabb,aabc,abcd\rbrace$: restrict to ${\downarrow}\langle Q\rangle$ by (3.5). These shapes are not in $X$, so by Lemma 0.1 $\langle Q\rangle$ and all its simple divisors have simple images, induced by a bijection of colours.[^g2r1] Choose a triple $T\subseteq Q$ containing $g$. Lemma S excludes $T$ of shape $aaa$ or $abc$, so $T=aab$. Then $\lbrace T,h\rbrace$ has three lower covers, among them the two different elements $\langle T\rangle$ and $\lbrace g,h\rbrace$, both with simple images having two atoms. This contradicts (O2).

This proves (C1) with no bound on the colours of the image.

#### 3.3.3 (C2)

Every source family listed in (C2) is in normal form (Definition 1.0′ of [P5]). We first show that the relevant target component is also normal. By [P5, Theorem 1.1] the normal form of the target is related to the source by a gluing, and gluings preserve member degrees, the shapes of blocks of degree at least three, and components; normalization strictly increases the number of members.

| source form | why the target component is normal |
|---|---|
| two triples | every normalization step creates a pair member; the normal form has none |
| a quartet and a pair | a non-normal precursor would be a single group $u^4v$, whose normal form has a quartet of shape $(3,1)$; no listed quartet has that shape |
| $\lbrace aaa,aa,aa\rbrace$ | reversing two square pairs into a cube is blocked by the existing cube; reversing a cube and a square into a fourth power is blocked by the remaining square |
| the component of $ab,abc$ in $\lbrace ab,abc,F\rbrace$ | a triple of three colours with one or two of its nonsquare pair divisors: no inverse step R2 applies, and the pairs are not an isolated component for the inverse isolated-$(2,1)$ rule; $ab$ (and $F$ if $F$ divides $abc$) lie in the block $abc$ of degree three, where a gluing is a colour bijection ([P5, Proposition 3.7]), so their images are not squares (a gluing may send a degree-two block to a square, but not here)[^c2] |

Components not containing the tested element are independent of it. By [P5, Theorem 6.5], bad elements between normal forms are crossed twins.

- For $\lbrace ab,ab\rbrace$: there is no simple twin, since $ab$ is not a square. This covers the second bullet of (C2), including $\lbrace abc,abd\rbrace$.
- For $\lbrace aa,aa\rbrace$: a crossing at the twin pair $(\langle a^3\rangle,\lbrace aa,aa\rbrace)$ needs $\langle a^3\rangle$ in the source down-set, and [P5, Proposition 6.6] then restricts the component to $\langle a^5\rangle$, $\lbrace aaa,aa\rbrace$ or $\lbrace aaa,aaa\rbrace$. None of these is the relevant component in the first bullet: in $\lbrace aab,aac\rbrace$, $\lbrace aab,aab\rbrace$, $\lbrace aa,aabb\rbrace$, $\lbrace aa,aabc\rbrace$ the cube is absent, and $\lbrace aaa,aab\rbrace$, $\lbrace aa,aaaa\rbrace$ are not on that list.
- For $\lbrace aaa,aa\rbrace$: the twin is $\langle aaaa\rangle$, which needs $a^4$ to divide a member; no member in the third bullet has degree four.

So Theorem 6.5 excludes every crossing, and (C2) holds.

#### 3.3.4 Small maps from [P5]

Put $t_1=\lbrace aa,aaab\rbrace$. By the small-map data of [P5] (the computation stated with Lemma 6.4 there) its only partners are $\lbrace u^2,u^3v\rbrace$ and $\langle u^4v\rangle$, with one isomorphism to each up to renaming colours (the count "1/1" in the proof of [P5, Theorem 5.2]). The explicit map R2 of [P5, Theorem 5.2] gives:

| source | partner $\lbrace u^2,u^3v\rbrace$ | partner $\langle u^4v\rangle$ |
|---|---|---|
| $ab$ | $uv$ | $uv$ |
| $\langle aaab\rangle$ | $\langle u^3v\rangle$ | $\lbrace u^2,u^2v\rbrace$ |
| $\lbrace aaa,aa\rbrace$ | $\lbrace u^3,u^2\rbrace$ | $\langle u^4\rangle$ |

So: (1) $ab$ always has a nonsquare image; (2) if $\lbrace aaa,aa\rbrace$ becomes simple, $\langle aaab\rangle$ becomes non-simple. Similarly, [P5, Theorem 4.1] gives only the partners $\langle u^4v\rangle$ and $\lbrace u^2,u^3v\rbrace$ for $\langle a^4b\rangle$; both maps send $ab$ to a nonsquare atom, and the map to the non-simple partner sends $\lbrace aa,aa\rbrace$ to a cube.

#### 3.3.5 (C3)

- $y=\lbrace aa,ab,aab\rbrace$: if both doubled pairs become simple, their images are cubes $u^3,v^3$ with $u\ne v$, so $aa,ab$ map to the different squares $u^2,v^2$. The two different elements $\langle aab\rangle$ and $\lbrace aa,ab\rbrace$ lie above these two atoms, but the only rank-two element above two different square atoms is $\lbrace u^2,v^2\rbrace$.
- $y=\lbrace aa,ab,aaab\rbrace$: restrict to $t_1<y$; by 3.3.4 the image of $ab$ is not a square, so $\lbrace ab,ab\rbrace$ cannot become a cube.
- $y=\lbrace aa,bb,aaabbb\rbrace$: a simple image of $\lbrace aaa,aa\rbrace$ would make $\langle aaab\rangle$ non-simple (restriction to $t_1$, 3.3.4 (2)); restriction to $\langle aaabbb\rangle$ makes it simple by Lemma 0.1 (shape $(3,3)$). Exchange $a,b$ for the other statement.
- $y=\lbrace ab,aaaab\rbrace$: restrict to $\langle aaaab\rangle$; by 3.3.4, $ab$ has a nonsquare image, so its double cannot become simple.

#### 3.3.6 (C4)

Let $x=\lbrace aaa,aa\rbrace$ become simple in the proper part of $\lbrace aa,Q\rbrace$. In every case $t_1=\lbrace aa,aaab\rbrace$ lies strictly below the top, so by 3.3.4 (2) $\langle aaab\rangle$ becomes non-simple.

- $Q=aaabb$ or $aaabc$: restriction to $\langle Q\rangle$ makes the image of $\langle aaab\rangle$ simple by Lemma 0.1 (shapes $(3,2)$, $(3,1,1)$). Contradiction.
- $Q=aaaab$: the family $\lbrace aa,aa,aa\rbrace$ lies strictly below the top and has the single lower cover $\lbrace aa,aa\rbrace$. So $\lbrace aa,aa\rbrace$ cannot map to a cube: the rank-three elements covering $\langle u^3\rangle$ are $\langle u^4\rangle$, $\langle u^3v\rangle$, $\lbrace u^3,\pi\rbrace$, with $2,3,2$ lower covers. By 3.3.4 the image of $\langle Q\rangle$ is then not the non-simple partner, so it is simple, and the unique isomorphism for the shape $(4,1)$ sends $\langle aaab\rangle$ to a simple element, against the restriction to $t_1$.

This proves (C4), and Theorem 3.4. $\square$

## Part 4. R1: mark-preserving isomorphisms of rank four lift

This part is OpenAI Codex's `ANS-351`, with the repairs of its referee report built in.[^p4]

**Theorem 4.1 (H6; PROVED, using [P5]).** Every isomorphism $\beta:P\to P'$ of reduced sum-free intervals of rank four that preserves the marks lifts to the diagrams.

### 4.1 Reduction

In this part $\lbrace G_1,\ldots,G_s\rbrace$ always denotes a formal family; $\langle aaa\rangle$, $\lbrace aa,aa\rbrace$ and $\lbrace aaa,aa\rbrace$ are three different families.

The coatoms of $P$ have rank three. By Proposition 9.40 their lower intervals are intervals of reduced sum-free pairs of rank three, whose diagrams are the parts of $\mathcal Q(W,y)$ over them, and the marks are the same in both descriptions. The restrictions of $\beta$ preserve the marks, so they lift by Proposition 1.1. By Theorem 9.41 (2), (3) the lifts glue to an order isomorphism
$$\alpha^-:D^-\to D'^-,\qquad q'\alpha^-=\beta q,\tag{4.1}$$
and $\beta$ lifts if and only if
$$\alpha^-\lbrace\partial R:R\text{ a realization of }y\rbrace=\lbrace\partial R':R'\text{ a realization of }y'\rbrace.\tag{4.2}$$
We prove (4.2). We do not use Proposition 9.43, the rank-four classification, Theorem 9.84, or the invariance of the number of realizations.

### 4.2 Two preliminary cases

**Lemma 4.2 (one output; PROVED).** If $|y|=1$ or $|y'|=1$, then $\beta$ lifts.

*Proof.* Let $|y|=1$; then $|W|=5$ and the only realization is $\langle W\rangle$. If $|y'|=1$, both sides have one realization, the boundaries are $D_3$ and $D'_3$ by (U), and $\alpha^-$ preserves rank. If $|y'|\ge2$, the top of $P'$ is not simple, and Theorem 4.1 of [`paper.md`](paper.md) for $n=5$ (Theorem 3.3 above) gives $W=a^4b$ and the representative $\lbrace uu,uuuv\rbrace$ of the top of $P'$. That presentation has one realization: a class of sum $2u$ other than $uu$ would force equal values or a group whose sum is a value, against sum-freeness. Again both boundaries are the full layers of rank three. The case $|y'|=1$ is the same with $\beta^{-1}$. $\square$

This is the only use of Theorem 4.1 of [`paper.md`](paper.md) in Part 4, and only $n=5$ is needed; the case $n=6$ (3.2.7) is not used here.[^n5]

From now on $|y|,|y'|\ge2$, so by (F1) every realization has at least two members.

**Lemma 4.3 (one atom; PROVED).** If one of the intervals has a realization $R$ such that ${\downarrow}R$ has one atom, then $\beta$ lifts.

*Proof.* If a member of $R$ has at least three entries, all pairs in it are one square $aa$, so all members of $R$ are powers of $a$ and $W$ is monochromatic; then the realization is determined by the sums and the interval is value-injective. Otherwise $R$ consists of copies of one pair $g$. If $g=ab$ with $a\ne b$, a class of sum $a+b$ other than $ab$ would be $a^ub^v$ with $u,v\ge1$ (then $u=v=1$) or a pure power, say $a^k$ with $b=(k-1)a$: $k=2$ gives $a=b$, and $k\ge3$ gives a group $a^{k-1}$ with sum $b\in W$. So the realization is unique and the interval is value-injective and has one atom. Conversely, by Lemma 2.5 of the paper (atoms correspond to the pairs in $M$), an interval with one atom has all pairs of all realizations equal, so by the same argument it is value-injective. Hence the isomorphic interval also has one atom and is value-injective, and $\beta$ itself is the lift. $\square$

This covers the normal families $\lbrace aaaa,aa\rbrace$, $\lbrace aaa,aaa\rbrace$, $\lbrace aaa,aa,aa\rbrace$.

### 4.3 Seven small families

$$T_1=\lbrace aa,aaab\rbrace,\ T_2=\lbrace aa,aabb\rbrace,\ T_3=\lbrace aa,aabc\rbrace,\ T_4=\lbrace aaa,aab\rbrace,\ T_5=\lbrace aab,aab\rbrace,\ T_6=\lbrace aab,aac\rbrace,\ T_7=\lbrace aab,abb\rbrace.\tag{4.3}$$
Section 4.4 shows that these, together with the families of Lemmas 4.2 and 4.3, are the only normal families for which the method of Section 4.4 can fail.[^n1]

**Lemma 4.4 (PROVED).** If some realization of $y$ is one of (4.3), it is the only realization, except that for $T_3$ with $b+c=2a$ there is exactly one more:
$$W=a^4bc,\quad y=\lbrace2a,4a\rbrace,\quad \text{realizations }\lbrace aa,aabc\rbrace,\ \lbrace aaaa,bc\rbrace.\tag{4.4}$$

*Proof.* Classes have at least two entries (F1), and the groups of the given realization and their subgroups are in $M$.

- $T_1$: a class of sum $2a$ is $aa$ (the only other candidate $ab$ needs $b=a$); the rest is then $aaab$.
- $T_2$: a class of sum $2a$ is $aa$; the only other comparison gives $a=2b$, excluded since $bb\in M$.
- $T_3$: a class of sum $2a$ is $aa$, or $bc$ with $b+c=2a$; $abc$ would need $b+c=a$, excluded since $bc\in M$; larger classes are excluded by positivity or the same argument. This gives (4.4).
- $T_4$: $W=a^5b$, $y=\lbrace3a,2a+b\rbrace$. The class without $b$ is $a^k$ with $2\le k\le4$ (the other class contains $b$ and at least one $a$). If $ka=3a$, $k=3$ and the realization is $T_4$. If $ka=2a+b$, then $b=(k-2)a$: $k=2$ gives $b=0$, $k=3$ gives $b=a$, and $k=4$ gives $b=2a$, against sum-freeness ($aa\in M$).
- $T_5$: a class $a^ub^v$ of sum $2a+b$ has $(u-2)a=(1-v)b$, $0\le v\le2$; $v=1$ gives $u=2$, and $v\in\lbrace0,2\rbrace$ forces equal values or $b=2a$, excluded since $aa\in M$.
- $T_6$: class sizes $4+2$ or $3+3$; another division forces $b=a$, $c=a$, $b=2a$, $c=2a$, $b=a+c$ or $c=a+b$, excluded by distinctness and sum-freeness ($aa,ab,ac\in M$).
- $T_7$: comparing $a^ub^v$ ($u,v\le3$) with $2a+b$ leaves only $aab$; the alternatives force $a=b$, $a=2b$ or $b=2a$, excluded since $aa,bb\in M$. $\square$

#### 4.3.1 The boundary table

Let $\gamma:{\downarrow}T_i\setminus\lbrace T_i\rbrace\to J$ be an order isomorphism onto a down-set $J\subseteq U$, and $B=\gamma(\partial T_i)$. Up to renaming target colours, the following table lists all possibilities for $B$, and in the last column **all** families $F$ of rank four with $\partial F\subseteq B$; an asterisk means $\partial F=B$.

| source | row | $B$ | families $F$ of rank four with $\partial F\subseteq B$ |
|---|---:|---|---|
| $T_1$ | 1 | $\lbrace aa,aa,ab\rbrace,\lbrace aa,aaa\rbrace,\lbrace aa,aab\rbrace,\langle aaab\rangle$ | $\lbrace aa,aaab\rbrace^\ast$, $\lbrace aaa,aaa\rbrace$ |
| $T_1$ | 2 | $\lbrace aa,aa,ab\rbrace,\lbrace aa,aab\rbrace,\langle aaaa\rangle,\langle aaab\rangle$ | none |
| $T_1$ | 3 | $\lbrace aa,aaa\rbrace,\lbrace aa,aab\rbrace,\lbrace aaa,ab\rbrace,\langle aaab\rangle$ | $\lbrace aaa,aaa\rbrace$, $\lbrace aaa,aab\rbrace$ |
| $T_1$ | 4 | $\lbrace aa,aab\rbrace,\lbrace aaa,ab\rbrace,\langle aaaa\rangle,\langle aaab\rangle$ | $\langle aaaab\rangle^\ast$ |
| $T_2$ | 1 | $\lbrace aa,aa,bb\rbrace,\lbrace aa,aab\rbrace,\lbrace aa,ab,ab\rbrace,\lbrace aa,abb\rbrace,\langle aabb\rangle$ | $\lbrace aa,aabb\rbrace^\ast$ |
| $T_2$ | 2 | $\lbrace aa,ab,ab\rbrace,\lbrace aa,abb\rbrace,\lbrace aaa,bb\rbrace,\langle aaab\rangle,\langle aabb\rangle$ | none |
| $T_3$ | 1 | $\lbrace aa,aa,bc\rbrace,\lbrace aa,aab\rbrace,\lbrace aa,aac\rbrace,\lbrace aa,ab,ac\rbrace,\lbrace aa,abc\rbrace,\langle aabc\rangle$ | $\lbrace aa,aabc\rbrace^\ast$ |
| $T_3$ | 2 | $\lbrace aa,ab,ac\rbrace,\lbrace aa,abc\rbrace,\lbrace aaa,bc\rbrace,\langle aaab\rangle,\langle aaac\rangle,\langle aabc\rangle$ | none |
| $T_4$ | 1 | $\lbrace aa,aa,ab\rbrace,\lbrace aa,aaa\rbrace,\langle aaab\rangle$ | $\lbrace aaa,aaa\rbrace$ |
| $T_4$ | 2 | $\lbrace aa,aa,ab\rbrace,\langle aaaa\rangle,\langle aaab\rangle$ | none |
| $T_4$ | 3 | $\lbrace aa,aaa\rbrace,\lbrace aa,aab\rbrace,\lbrace aaa,ab\rbrace$ | $\lbrace aaa,aaa\rbrace$, $\lbrace aaa,aab\rbrace^\ast$ |
| $T_4$ | 4 | $\lbrace aa,aab\rbrace,\lbrace aaa,ab\rbrace,\langle aaaa\rangle$ | none |
| $T_5$ | 1 | $\lbrace aa,aab\rbrace,\lbrace aab,ab\rbrace$ | $\lbrace aab,aab\rbrace^\ast$ |
| $T_5$ | 2 | $\langle aaab\rangle,\lbrace aab,ab\rbrace$ | none |
| $T_6$, $T_7$ | 1 | $\lbrace aa,aab\rbrace,\lbrace aa,aac\rbrace,\lbrace aab,ac\rbrace,\lbrace aac,ab\rbrace$ | $\lbrace aab,aac\rbrace^\ast$ |
| $T_6$, $T_7$ | 2 | $\lbrace aa,abb\rbrace,\lbrace aab,ab\rbrace,\lbrace aab,bb\rbrace,\lbrace ab,abb\rbrace$ | $\lbrace aab,abb\rbrace^\ast$ |
| $T_6$, $T_7$ | 3 | $\langle aaab\rangle,\langle aaac\rangle,\lbrace aab,ac\rbrace,\lbrace aac,ab\rbrace$ | none |

The last three rows apply to each of $T_6$, $T_7$, so there are twenty cases.

**Proof that the table is complete.**

*$T_2$, $T_3$.* Restrict $\gamma$ to the proper element $\langle aabb\rangle$ or $\langle aabc\rangle$ (3.5). By Lemma 0.1 its image and the images of all its simple divisors are simple, induced by a bijection of colours.[^g2r2] Rename the target colours so that these images are unchanged. Every element of rank two is then fixed except possibly $\lbrace aa,aa\rbrace\mapsto\langle aaa\rangle$; for instance $\lbrace aa,ab\rbrace$ cannot map to $\langle aab\rangle$, which is the image of the different source element $\langle aab\rangle$. The two choices for $\lbrace aa,aa\rbrace$ give exactly the two rows, the elements of rank three being determined by their lower covers ([P5, Lemma 3.2] and Lemma 3.3 (iv); a simple element of rank three that could take the place of a non-simple one would be $\langle u^4\rangle$, which has the lower covers $\langle u^3\rangle$, $\lbrace u^2,u^2\rbrace$).

*$T_1$, $T_4$.* Their proper down-sets contain the two twin pairs
$$\langle aaa\rangle,\ \lbrace aa,aa\rbrace\qquad\text{and}\qquad\langle aab\rangle,\ \lbrace aa,ab\rbrace.\tag{4.5}$$
The images of a twin pair have the same lower covers, so they are a twin pair of [P5, Lemma 3.3 (iv)] or equal; equality is excluded by injectivity. The first pair forces the atom $aa$ to map to a square $u^2$, and the second forces the other atom to map to $uv$. Name the target colours accordingly. The element $\lbrace aa,ab\rbrace$ cannot map to $\langle aab\rangle$: there is a source element of rank three with exactly two lower covers, one of which is $\lbrace aa,ab\rbrace$ ($\lbrace aa,aa,ab\rbrace$ for $T_1$, $\lbrace aaa,ab\rbrace$ for $T_4$), while every element covering $\langle aab\rangle$ has at least three lower covers ($\langle aaab\rangle$: 3, $\langle aabb\rangle$: 4, $\langle aabc\rangle$: 5, $\lbrace aab,\pi\rbrace$: 3). So $\langle aab\rangle\mapsto\langle aab\rangle$, $\lbrace aa,ab\rbrace\mapsto\lbrace aa,ab\rbrace$, and there remain exactly two independent choices: whether $\langle aaa\rangle$ and $\lbrace aa,aa\rbrace$ are exchanged, and whether the element with lower covers $\lbrace\langle aaa\rangle,\lbrace aa,aa\rbrace\rbrace$ maps to $\langle aaaa\rangle$ or to $\lbrace aaa,aa\rbrace$ (the twins of rank three). The four choices give the four rows; all other images of rank three are determined by their lower covers.

*$T_5$.* The rank-two elements $\langle aab\rangle$ and $\lbrace aa,ab\rbrace$ are twins, so the two atoms map to a square $u^2$ and to $uv$. Exchanging these twins does not change the lower-cover sets of the coatoms. The doubled nonsquare $\lbrace ab,ab\rbrace$ cannot become a cube (its atom has a nonsquare image), and the doubled square $\lbrace aa,aa\rbrace$ may stay doubled or become $\langle aaa\rangle$: the two rows.

*$T_6$, $T_7$.* Their proper down-sets have the same abstract description: three atoms $p,q,r$, twin pairs above $\lbrace p,q\rbrace$ and above $\lbrace p,r\rbrace$, and a doubled element above $p$ alone. Two atoms carry a twin pair only if they are a square and its associated nonsquare. So the target atoms are $(p,q,r)=(aa,ab,ac)$ or $(ab,aa,bb)$. In the first case the doubled $p$ may become a cube or stay doubled; in the second it stays doubled ($ab$ is not a square). These are the three rows. Exchanging only one of the two twin pairs is impossible: some rank-three image would then have exactly three lower covers and two different simple lower covers of rank two with two atoms, against (O2). Exchanging both leaves the boundary set unchanged.

*The last column.* For each row, take each upper cover of each member of $B$, by the three operations of [P5, Lemma 3.1] (add a pair, add one colour to a member, merge two members), and keep it if all its lower covers lie in $B$. Every colour of a candidate $F$ occurs in an atom below some member of $\partial F$ (lifting.md, Section 6), so no colour outside those of $B$ (at most three) can occur. This finite hand calculation gives the last column.

#### 4.3.2 A unique realization of shape $T_i$

**Lemma 4.5 (PROVED).** If $y$ has a unique realization $T_i$, then $\beta$ lifts.

*Proof.* By (U), $D_3=\partial T_i$, and $D'_3=\alpha^-(D_3)=B$ for $\gamma=\alpha^-|_{{\downarrow}T_i\setminus\lbrace T_i\rbrace}$ (whose image is a down-set of $D'$, hence of $U$). Every target realization $R'$ has $\partial R'\subseteq D'_3=B$, so it is a candidate of its row; and the boundaries of the target realizations cover $D'_3$ (by (F2) every family of rank three in $D'$ is covered by a realization). Rows without an asterisk are impossible: most have no candidate; in row $T_1$-3 no candidate has $\langle aaab\rangle$ below it; in row $T_4$-1 the only candidate $\lbrace aaa,aaa\rbrace$ has the single lower cover $\lbrace aa,aaa\rbrace$. Row $T_1$-4 has only the simple candidate $\langle aaaab\rangle$, but $|y'|\ge2$ and realizations have at least two members (F1).[^g3] In the remaining rows there is one full candidate; the only other candidate is $\lbrace aaa,aaa\rbrace$ (rows $T_1$-1, $T_4$-3), of content $a^6$, while the full candidate has content $a^5b$; two realizations have the same content, and the full candidate must occur to cover $B$. So the target has exactly the full candidate as its realization, with boundary $B$, and (4.2) holds. $\square$

#### 4.3.3 The marked presentation (4.4)

In (4.4) the realization $T_3=\lbrace aa,aabc\rbrace$ has the image boundary of row $T_3$-1, with completion $\lbrace aa,aabc\rbrace$. Indeed, after renaming the restriction to $\langle aabc\rangle$ is the identity (as in 4.3.1), and the only other possibility is $\lbrace aa,aa\rbrace\mapsto\langle aaa\rangle$. The proper diagram contains the $\Delta$ fibre $\lbrace aaa,bc\rbrace\approx\lbrace aa,abc\rbrace$. The restriction of $\alpha^-$ to ${\downarrow}\lbrace aaa,bc\rbrace$ (six families) is onto the six-element down-set of the small representative of the image $\Delta$ element, in which the only rank-two family with one atom is the cube; so $\alpha^-(\langle aaa\rangle)=\langle aaa\rangle$ after the renaming. As $\lbrace aa,aa\rbrace\ne\langle aaa\rangle$ are both in $D^-$, injectivity excludes $\lbrace aa,aa\rbrace\mapsto\langle aaa\rangle$. The other realization $\lbrace aaaa,bc\rbrace$ is treated in Section 4.4: its normal form is $\lbrace aa,aaa,bc\rbrace$, and its graph $\Gamma$ is disconnected.[^g34] Indeed, the vertex $bc$ has no edge of type E2 (no other member contains $bc$) or E3 (it is not a square), and Lemma S excludes an edge of type E1 to $aaa$. An edge of type E1 to the pair member $aa$ would make $\lbrace aa,bc\rbrace$ bad; but $\lbrace aa,aa,bc\rbrace\le\lbrace aa,aaa,bc\rbrace$, with one $aa$ from the pair member and one from $aaa$, against Lemma M. So $bc$ is an isolated vertex.[^r1]

### 4.4 All other realizations have a formal completion

**Lemma 4.6 (PROVED).** Let $|y|,|y'|\ge2$, and suppose that Lemmas 4.3 and 4.5 do not apply to $\beta$ or to $\beta^{-1}$. Then every realization $R$ of $y$ has a family $F\in U$ with
$$\partial F=\alpha^-(\partial R),\tag{4.6}$$
and $\alpha^-|_{{\downarrow}R\setminus\lbrace R\rbrace}$ extends by $R\mapsto F$ to an isomorphism ${\downarrow}R\to{\downarrow}F$ (for the realization $T_3$ in (4.4), $F=\lbrace aa,aabc\rbrace$ by 4.3.3). The same holds for the realizations of $y'$ and $(\alpha^-)^{-1}$.

*Proof.* Let $N(R)$ be the normal form of $R$ and $\theta:{\downarrow}N(R)\to{\downarrow}R$ the isomorphism of [P5, Proposition 5.5]; put $\gamma=\alpha^-\circ\theta$ on ${\downarrow}N(R)\setminus\lbrace N(R)\rbrace$. Normalization does not decrease the number of members, so $N(R)$ has at least two members. Let $\Gamma$ be the graph of [`lifting.md`](lifting.md), Section 4.1, on the members of $N(R)$, with edges from bad elements of the forms (Lemma A′)
$$\text{(E1) }\lbrace g,h\rbrace,\ g\ne h,\ \gamma\mapsto\langle u^2v\rangle;\qquad\text{(E2) }\lbrace g,g\rbrace\mapsto\langle u^3\rangle;\qquad\text{(E3) }\lbrace aaa,aa\rbrace\mapsto\langle u^4\rangle.$$
If $\Gamma$ is disconnected, the union of the members of one component is a part $A_0$ satisfying (A), and Lemma A gives $F$ with $\partial F=\gamma(\partial N(R))=\alpha^-(\partial R)$ and the isomorphism ${\downarrow}N(R)\to{\downarrow}F$; composing with $\theta^{-1}$ gives the claim. The Lemmas M, T, D, V, S, W used below concern elements of rank at most three strictly below $N(R)$. The member sizes of a non-simple family of rank four are $4+2$, $3+3$, $3+2+2$ or $2+2+2+2$.

*Four pairs.* Let $P=\lbrace g\rbrace$ be a pair member. E3 is impossible (no triple). Two E1 edges to members $C\ne C'$ (with $h\subseteq C$, $h'\subseteq C'$) give $\lbrace g,h,h'\rbrace\le N(R)$, against Lemma T if $h\ne h'$ and Lemma M if $h=h'$. An E1 edge to $C$ and an E2 edge to $K_2\ne C$ (the second copy of $g$) give $\lbrace g,g,h\rbrace\le N(R)$, against Lemma M ($K_2=C$ is impossible: a pair containing $g$ and $h\ne g$). Two E2 edges to different members give $\lbrace g,g,g\rbrace\le N(R)$, against Lemma D. So every vertex has at most one neighbour, and a matching on four vertices is disconnected.

*A triple $T$ and two pairs.* As above, a pair vertex has at most one neighbour; in addition, if $T=aaa$ and the pair is $aa$: an E1 and an E3 edge give $\lbrace aa,aa,h\rbrace\le N(R)$ (one $aa$ from $T$), against Lemma M; an E2 edge to the other pair and an E3 edge to $T$ force both pairs to be $aa$, which is the one-atom family $\lbrace aaa,aa,aa\rbrace$ (Lemma 4.3). A connected $\Gamma$ would therefore join $T$ to both pairs.
- $T=abc$: Lemma S excludes E1 edges at $T$. Its atoms have nonsquare images ($\gamma\langle abc\rangle$ has three atoms, so it is $\langle uvw\rangle$), so E2 is impossible; E3 needs $aaa\subseteq T$.
- $T=aaa$: Lemma S excludes E1; two neighbours (by E2 or E3) force both pairs to be $aa$: the one-atom case.
- $T=aab$: if $T$ has an E1 edge to a pair $\pi_1$, Lemma W makes $\pi_1$ the only member adjacent to $T$ (sharing a divisor of degree two); an E2 edge from $T$ to $\pi_2$ needs $\pi_2\in\lbrace aa,ab\rbrace$, which is adjacent to $T$, so $\pi_2=\pi_1$. Without E1 edges, two E2 neighbours are pair members equal to $aa$ or $ab$; they are not equal (three members containing $aa$, resp. $ab$, contradict Lemma D), so $N(R)=\lbrace aab,aa,ab\rbrace$ with $\lbrace aa,aa\rbrace$ and $\lbrace ab,ab\rbrace$ both bad. Then $\gamma(aa)=u^2$ and $\gamma(ab)=v^2$ with $u\ne v$, and the two different elements $\langle aab\rangle$ and $\lbrace aa,ab\rbrace$ (rank two, strictly below $N(R)$) both map to rank-two elements with the atoms $u^2,v^2$; the only such element is $\lbrace u^2,v^2\rbrace$. This contradicts injectivity.[^c3] So $\Gamma$ is disconnected except in the one-atom case.

*A quartet $Q$ and a pair $\pi$.* (C1) (Theorem 3.4; it is stated for the proper part, so it applies at $N(R)$) excludes E1. For $Q\in\lbrace aabb,aabc,abcd\rbrace$ the simple divisors of $Q$ have simple images induced by a bijection of colours (Lemma 0.1), so an E2 edge needs a square pair $g\subset Q$ with $\pi=g$: $N(R)=\lbrace aa,aabb\rbrace=T_2$ or $\lbrace aa,aabc\rbrace=T_3$. For $Q\in\lbrace aaaa,aaab\rbrace$, normality (rule (1) of Definition 1.0′) forces $\pi$ to have $a$-degree two, $\pi=aa$: $\lbrace aa,aaaa\rbrace$ (one atom) or $T_1$. E3 gives nothing new.

*Two triples.* A member $abc$ has no edge (Lemma S; nonsquare atoms). If neither triple has three different colours, both are of shape $aaa$ or $aab$; normality (rule (1) for $aaa$: the other member must have $a$-degree at least two; rule (2) for $aab$: it must be adjacent to the other member) leaves exactly $\lbrace aaa,aaa\rbrace$ (one atom), $T_4$, $T_5$, $T_6$, $T_7$.

So $\Gamma$ is disconnected unless $N(R)$ has one atom or is one of $T_1,\ldots,T_7$. If $N(R)$ has one atom, so has ${\downarrow}R$ (Lemma 4.3). If $N(R)=T_i$ and $R\ne N(R)$, then $R$ has fewer members (every normalization step adds a member), so $R$ is simple, against $|y|\ge2$ (Lemma 4.2; in fact $R=\langle aaaab\rangle$, $N(R)=T_1$). If $R=T_i$, Lemma 4.4 shows that $R$ is the only realization, so that Lemma 4.5 applies (excluded), or we are in (4.4) with $R=T_3$, treated in 4.3.3. $\square$

### 4.5 The obstruction lemma in rank four

A formal completion need not lie in $D'$. The following lemma is the rank-four case of Lemma N of [`lifting.md`](lifting.md) (proved in [R13], Section 3); we write out its proof for $r=4$.[^g4]

**Lemma 4.7 (PROVED).** Let $(V,s)$ be reduced and sum-free of rank four, and let $F$ be a non-simple family of rank four of values of $V$ with $\partial F\subseteq D(V,s)$ and $F\notin D(V,s)$. Then one of the following holds:

| case | form |
|---|---|
| I | ${\downarrow}F$ has one atom |
| II | $F=\lbrace aab,aab\rbrace$ |
| III | $F=g_1^{\,p}g_2^{\,q}$ with $p+q=4$, $p,q\ge1$, $g_1\ne g_2$ pairs with a common colour $c$, $V=C(F)-c$; then $s$ has the realization $F-g_1-g_2+\lbrace g_1\cup g_2-c\rbrace$ |
| IV | $F=\lbrace ccc,cx,cx\rbrace$, $x\ne c$, and either $V=C(F)-c$, with the realization $\lbrace cccx,cx\rbrace$, or $V=C(F)-c+e$ with $x+e=2c$ and $c,x,e$ different, with the realizations $\lbrace ccc,cx,xe\rbrace$ and $\lbrace cc,cxe,cx\rbrace$ |

*Proof.* Put $C=C(F)$. Every $H\in\partial F$ is in $D=D(V,s)$ and has rank three, so (F2) applies to it: $\delta(H)\le2$; if $\delta(H)=2$ then $H$ plus the pair of the two remaining values is a realization; if $\delta(H)=1$ the remaining value joins a member of $H$; if $\delta(H)=0$ two members of $H$ merge. Also $C(H)\subseteq V$. The lower covers of $F$ are obtained by splitting a member of size at least four into two groups (same content), removing one value from a member of size at least three, or deleting a pair ([P5, Lemma 3.1]). In each case below, "the completion of $H$" means a realization obtained from $H$ as in (F2); it is never $F$ itself, since $F\notin D$.

**Case $C=V$.** If $F$ had a pair member $\pi$, then $H=F-\pi$ has $\delta(H)=2$ with remaining values $\pi$, and $H+\pi=F$ would be a realization. So $F$ has no pair member, and as $F$ is non-simple of rank four, $F=\lbrace E_1,E_2\rbrace$ with two triples, $|V|=6$, $|s|=2$. Let $\sigma_i=\sigma(E_i)$. For $w\in E_1$, $H=\lbrace E_1-w,E_2\rbrace$ has $\delta(H)=1$, and the completion adds $w$ to $E_2$ (adding it to $E_1-w$ gives $F$): $s=\lbrace\sigma_1-w,\sigma_2+w\rbrace$. Likewise for $v\in E_2$: $s=\lbrace\sigma_1+v,\sigma_2-v\rbrace$. Comparing ($\sigma_1-w=\sigma_1+v$ is impossible) gives $\sigma_1-w=\sigma_2-v$, i.e. $w-v=\sigma_1-\sigma_2$ for all $w\in E_1$, $v\in E_2$. So $E_1=w^3$, $E_2=v^3$, and $3w-3v=w-v$ gives $w=v$: $F=\lbrace ccc,ccc\rbrace$, case I.

**Case $C\subsetneq V$.** A pair member $\pi$ would give $\delta(F-\pi)=|V-C|+2\ge3$. So $F=\lbrace E_1,E_2\rbrace$ (two triples). Removing $w\in E_1$ gives $\delta=|V-C|+1\le2$, so $V=C+e$ for one value $e$, and the two remaining values $w,e$ form a pair of the completion: $s=\lbrace\sigma_1-w,\sigma_2,w+e\rbrace$, and similarly for $E_2$.
- *Each triple is constant or of the form $e^2z$.* For different values $w\ne w'$ in $E_1$, $\lbrace\sigma_1-w,w+e\rbrace=\lbrace\sigma_1-w',w'+e\rbrace$ gives $\sigma_1=w+w'+e$, so the third entry of $E_1$ is $e$. If $E_1$ had three different values, this would make two of them equal to $e$. So $E_1=w^3$ or $E_1=\lbrace e,e,z\rbrace$ with $z\ne e$; the same for $E_2$.
- *Comparison of the two triples.* For $w\in E_1$ and $v\in E_2$: $\lbrace\sigma_1-w,\sigma_2,w+e\rbrace=\lbrace\sigma_1,\sigma_2-v,v+e\rbrace$.
  - $E_1=p^3$, $E_2=q^3$, $p\ne q$: $\lbrace2p,3q,p+e\rbrace=\lbrace3p,2q,q+e\rbrace$; $3q$ must equal $q+e$, so $e=2q$, against sum-freeness ($qq$ lies in the member $qqq$ of a lower cover of $F$, so $qq\in M$). If $p=q$, $F=\lbrace ppp,ppp\rbrace$: case I.
  - $E_1=p^3$, $E_2=e^2z$: with $v=z$, $\lbrace2p,2e+z,p+e\rbrace=\lbrace3p,2e,z+e\rbrace$. $2e+z$ can only equal $3p$; then $\lbrace2p,p+e\rbrace=\lbrace2e,z+e\rbrace$ forces $p=e$ and then $z=e$, a contradiction. So constant and nonconstant triples do not occur together.
  - $E_1=e^2z$, $E_2=e^2z'$: with $w=z$, $v=z'$, $\lbrace2e,2e+z',z+e\rbrace=\lbrace2e+z,2e,z'+e\rbrace$, so $\lbrace2e+z',z+e\rbrace=\lbrace2e+z,z'+e\rbrace$; $2e+z'=z'+e$ is impossible, so $z=z'$ and $F=\lbrace eez,eez\rbrace$: case II.

**Case $C\not\subseteq V$.** Let $X=C\ominus V$ be the excess (the multiset difference, positive part). Every lower cover $H$ has $C(H)\subseteq V$, so the operation producing $H$ removes $X$. Splitting a member keeps the content, so $F$ has no member of size at least four.
- *$|X|\ge2$.* Removing one value from a triple cannot remove $X$, so there are no triples; all members are pairs, and deleting any pair must remove $X$, so every pair equals $X$ (and $|X|=2$). Then $F=X^4$: case I.
- *$X=\lbrace c\rbrace$.* Removing any entry of a triple must remove $c$, so every triple is $ccc$; deleting a pair must remove $c$, so every pair contains $c$. Write $V=C-c+E$, where $E$ contains no $c$. If there are no pairs, $F=\lbrace ccc,ccc\rbrace$: case I. Let a pair $cv$ occur; then $\delta(F-cv)=|E|+1$, so $|E|\le1$. The non-simple families of rank four of this form are $\lbrace ccc,ccc\rbrace$, $\lbrace ccc,cv,cw\rbrace$ and $\lbrace cv_1,cv_2,cv_3,cv_4\rbrace$.
  - *$E=\lbrace e\rbrace$.* Deleting $cv$ leaves the values $v,e$, which form a pair of the completion: $s=\Sigma(F)-\lbrace c+v\rbrace+\lbrace e+v\rbrace$. For two pair types $cv\ne cw$ this gives $\lbrace e+v,c+w\rbrace=\lbrace e+w,c+v\rbrace$, hence $e=c$, which is excluded. So all pairs have one type $cx$. If $x=c$, ${\downarrow}F$ has one atom (case I); if $F=\lbrace cx,cx,cx,cx\rbrace$, likewise. Otherwise $F=\lbrace ccc,cx,cx\rbrace$, and $s=\lbrace3c,c+x,e+x\rbrace$. Removing $c$ from $ccc$ gives $H=\lbrace cc,cx,cx\rbrace$ with the remaining value $e$, whose completion is $\lbrace cce,cx,cx\rbrace$ or $\lbrace cc,cxe,cx\rbrace$, with sums $\lbrace2c+e,c+x,c+x\rbrace$ or $\lbrace2c,c+x+e,c+x\rbrace$. The first equals $s$ only if $2c+e=e+x$ (then $c+x=3c$, so $x=2c$, against sum-freeness since $cc\in M$) or $2c+e=3c$ ($e=c$). The second equals $s$ exactly when $x+e=2c$. So $x+e=2c$, $c,x,e$ are different, and $s$ has the realizations $\lbrace ccc,cx,xe\rbrace$ and $\lbrace cc,cxe,cx\rbrace$: case IV with $e$.
  - *$E=\varnothing$, only pairs.* $F=\lbrace cv_1,\ldots,cv_4\rbrace$, $|V|=7$, $|s|=3$. Deleting $cv$ leaves $v$, which joins another member $cv'$: $s=\Sigma(F)-\lbrace c+v,c+v'\rbrace+\lbrace c+v+v'\rbrace$. Here $c+v+v'$ is not a sum $c+v''$ of a member (then $v''=v+v'$, and $vv'\subseteq cvv'\in M$ has sum $v''\in V$). So $\Sigma(F)\ominus s=\lbrace c+v,c+v'\rbrace$ is the same two-element multiset for every deleted type $v$; hence at most two pair types occur. One type: case I. Two types $cx,cz$: the negative part is $\lbrace c+x,c+z\rbrace$, so $s$ has the realization $F-cx-cz+\lbrace cxz\rbrace$, and $F=(cx)^p(cz)^q$: case III (one of $x,z$ may be $c$).
  - *$E=\varnothing$, a cube and two pairs.* $F=\lbrace ccc,cv,cw\rbrace$, $V=C-c$, $|s|=2$. Removing $c$ from $ccc$ gives $\lbrace cc,cv,cw\rbrace$ with $\delta=0$: two members merge, so $s\in S_1=\lbrace\lbrace3c+v,c+w\rbrace,\lbrace3c+w,c+v\rbrace,\lbrace2c,2c+v+w\rbrace\rbrace$. Deleting $cv$ leaves $v$, which joins $ccc$ or $cw$: $s\in S_2=\lbrace\lbrace3c+v,c+w\rbrace,\lbrace3c,c+v+w\rbrace\rbrace$; deleting $cw$: $s\in S_3=\lbrace\lbrace3c+w,c+v\rbrace,\lbrace3c,c+v+w\rbrace\rbrace$. Note that $cc\in M$ (it lies in the member $ccc$ of the lower cover $F-cv$), so no value equals $2c$.
    - $v=x\ne w=y$, both $\ne c$: an element of $S_2\cap S_3$ is $\lbrace3c,c+x+y\rbrace$, or forces $y=2c$ or $x=2c$ (excluded). $\lbrace3c,c+x+y\rbrace\in S_1$ forces $y=2c$, $x=2c$, or $x+y=c$; in the last case the completion of $F-cx$ with sums $\lbrace3c,c+x+y\rbrace$ is $\lbrace ccc,cxy\rbrace$ (the other option has a sum $3c+x>3c$, and $3c+x=c+x+y$ would give $y=2c$), so $xy\in M$ has the sum $c\in V$. All excluded.
    - $v=c$, $w=x\ne c$: $S_1=\lbrace\lbrace4c,c+x\rbrace,\lbrace2c,3c+x\rbrace\rbrace$ (merging $cc$ with $cc$ or with $cx$), $S_2$ (delete $cc$; $c$ joins $ccc$ or $cx$) $=\lbrace\lbrace4c,c+x\rbrace,\lbrace3c,2c+x\rbrace\rbrace$, $S_3$ (delete $cx$; $x$ joins $ccc$ or $cc$) $=\lbrace\lbrace3c+x,2c\rbrace,\lbrace3c,2c+x\rbrace\rbrace$. $S_2\cap S_3$ is $\lbrace\lbrace3c,2c+x\rbrace\rbrace$ (the other coincidences force $x=c$ or $x=2c$), and $\lbrace3c,2c+x\rbrace\notin S_1$ ($3c=c+x$ gives $x=2c$). Excluded.
    - $v=w=c$: one atom, case I.
    - $v=w=x\ne c$: $F=\lbrace ccc,cx,cx\rbrace$, $S_1=\lbrace\lbrace3c+x,c+x\rbrace,\lbrace2c,2c+2x\rbrace\rbrace$, $S_2=\lbrace\lbrace3c+x,c+x\rbrace,\lbrace3c,c+2x\rbrace\rbrace$. Common elements: $\lbrace3c+x,c+x\rbrace$; or $\lbrace2c,2c+2x\rbrace=\lbrace3c,c+2x\rbrace$, which needs $c=2x$, and then the completion of $F-cx$ is $\lbrace ccc,cxx\rbrace$ with $xx\in M$ of sum $c\in V$; or $\lbrace3c+x,c+x\rbrace=\lbrace3c,c+2x\rbrace$, which needs $x=2c$. So $s=\lbrace3c+x,c+x\rbrace$, with the realization $\lbrace cccx,cx\rbrace$: case IV without $e$. $\square$

### 4.6 Every formal completion is a realization

**Lemma 4.8 (PROVED).** In the situation of Lemma 4.6, $F$ is a realization of $y'$.

*Proof.* Let $\gamma:{\downarrow}R\to{\downarrow}F$ be the isomorphism of Lemma 4.6; it equals $\alpha^-$ on ${\downarrow}R\setminus\lbrace R\rbrace$. Every colour of $F$ occurs in an atom below a lower cover of $F$, and the lower covers lie in $D'$, so $F$ is a family of values of $W'$.[^n6] If $F\in D'$, then $F$ has rank four and lies below a realization of the same rank, so it is a realization.

*$F$ simple.* Then ${\downarrow}F=U(T)$ with $|T|=5$, and $R$ is not simple; [P5, Theorem 4.1] gives $T=a^4b$ and $R=\lbrace uu,uuuv\rbrace=T_1$ up to renaming, which is excluded in Lemma 4.6 (Lemmas 4.4, 4.5). So $F$ is not simple. Suppose $F\notin D'$, and apply Lemma 4.7 to $(V,s)=(W',y')$.

*Case I.* ${\downarrow}R\cong{\downarrow}F$ has one atom: Lemma 4.3.

*Case II.* $F=\lbrace aab,aab\rbrace$ is normal. By [P5, Theorem 1.1] there is a gluing $N(R)\to F$; gluings preserve the shape of blocks of degree three, so $N(R)$ consists of two equal triples of shape $(2,1)$. Normalization creates pair members, so $R=N(R)=T_5$, excluded in Lemma 4.6.

*Case III and case IV without $e$.* Here ${\downarrow}F\cong C_{p+1}\times C_{q+1}$ with $(p,q)\in\lbrace(1,3),(2,2),(3,1)\rbrace$ (for case IV, $p=q=2$: the components $\lbrace ccc\rbrace$ and $\lbrace cx,cx\rbrace$ have no common divisor of degree two, [P5, Theorem 2.2]). The normal form of $F$ consists of four pairs of two types with multiplicities $p,q$ (rule (1) turns $ccc$ beside $cx,cx$ into $cc,cc$). By [P5, Theorem 1.1], $N(R)$ consists of four pairs of two different types $h_1,h_2$ with the same multiplicities. Inverse normalization steps from such a family: the inverse of rule (2) would produce a member $u^2v$ adjacent to no other member, but the remaining two members are copies of $u^2$ or $uv$, which are adjacent to it; the inverse of rule (1) can only replace two copies of a square $u^2$ by $u^3$, and only if no other member has $u$-degree at least two, so only a factor of length two can become a cube. Hence: for lengths $(1,3)$, $R=h_1h_2^3$; for $(2,2)$, each factor is $h_i^2$ or a cube $u_i^3$ with $h_i=u_i^2$.

By Lemma 4.7, the target has a realization containing a newly merged member: $F-g_1-g_2+\lbrace g_1\cup g_2-c\rbrace$ in case III, $\lbrace cccx,cx\rbrace$ in case IV. Let $H'$ be a family of rank three below it that contains the merged member (delete a remaining pair if necessary). Then $H'\in D'^-$, $H'\notin{\downarrow}F$, and two lower covers of $H'$ lie in ${\downarrow}F$:
- case III, $(p,q)=(1,3)$: $H'=\lbrace g_1\cup g_2-c,\ g_2\rbrace$, with the lower covers $\lbrace g_1,g_2\rbrace$ and $\lbrace g_2,g_2\rbrace$ in ${\downarrow}F$;
- case III, $(2,2)$: $H'=\lbrace g_1\cup g_2-c,\ g_1\rbrace$, with the lower covers $\lbrace g_1,g_1\rbrace$ (a full factor) and $\lbrace g_1,g_2\rbrace$;
- case IV: $H'=\langle cccx\rangle$, with the lower covers $\langle ccc\rangle$ (a full factor) and $\lbrace cc,cx\rbrace$.

Put $H=(\alpha^-)^{-1}(H')\in D^-$; it has rank three, and it covers the $\gamma$-preimages of these two lower covers.

*Lengths $(1,3)$.* $C_2\times C_4$ has no automorphism exchanging the factors, so the preimages are $\lbrace h_1,h_2\rbrace$ and $\lbrace h_2,h_2\rbrace$. $\lbrace h_1,h_2\rbrace$ has content of four entries, and $|W|=8$; by (F2) $\delta(H)\le2$, so $H$ adds a pair to $\lbrace h_1,h_2\rbrace$, and since $H$ also covers $\lbrace h_2,h_2\rbrace$, the added pair is $h_2$. So $H=\lbrace h_1,h_2,h_2\rbrace\le R$, hence $H'=\gamma(H)\in{\downarrow}F$, a contradiction.

*Lengths $(2,2)$.* The preimages are a full factor $A$ of $R$ and the element $\lbrace g_1,g_2\rbrace$ formed by the atoms $g_1$ of $A$ and $g_2$ of the other factor $B'$ (an isomorphism of $C_3\times C_3$ maps full factors to full factors and the element above both atoms to itself). By (F2), $|C(H)|\ge|W|-2$.
- If $|W-C(A)|=4$ (that is, $B'=g_2^2$), $H$ adds a pair to $A$, and covering $\lbrace g_1,g_2\rbrace$ forces that pair to be $g_2$: $H=A+g_2\le R$, a contradiction as before.
- If $|W-C(A)|=3$, then $B'=u^3$ and $g_2=u^2$; $H$ adds a pair to $A$ (as before, a contradiction) or adds one value $v$ to a member of $A$.
  - $A=\langle p^3\rangle$: $H=\langle p^3v\rangle$, whose lower covers are $\langle p^3\rangle$, $\langle p^2v\rangle$ and $\lbrace p^2,pv\rbrace$ (or $\lbrace p^2,p^2\rbrace$ if $v=p$). $\lbrace p^2,u^2\rbrace$ is among them only if $u=p$, but the two factors have different atoms.
  - $A=\lbrace g_1,g_1\rbrace$: $H=\lbrace g_1,g_1+v\rbrace$, whose lower covers other than $\langle g_1+v\rangle$ and $\lbrace g_1,g_1\rbrace$ are $\lbrace g_1,g_1+v-w\rbrace$ for $w\in g_1$. So $g_1+v-w=g_2=u^2$, which leaves only $g_1=ux$, $v=u$, $w=x$, $x\ne u$: $H=\lbrace ux,u^2x\rbrace$, $R=\lbrace ux,ux,u^3\rbrace$, $W=u^5x^2$, $y=\lbrace u+x,u+x,3u\rbrace$. Then $\delta(H)=2$ with the remaining values $u,u$, and by (F2) $\lbrace ux,u^2x,u^2\rbrace$ is a realization; its sums $\lbrace u+x,2u+x,2u\rbrace$ contain $u+x$ once, while $y$ contains it twice. A contradiction.

*Case IV with $e$.* $F=\lbrace ccc,cx,cx\rbrace$, $W'=C(F)-c+e$, $x+e=2c$. The realizations $\lbrace ccc,cx,xe\rbrace$ and $\lbrace cc,cxe,cx\rbrace$ contain the $\Delta$ fibre $\lbrace ccc,xe\rbrace\approx\lbrace cc,cxe\rbrace$ of an element $t'$ of type $\Delta$ with mark $q'(xe)$. Let $t=\beta^{-1}(t')$, of type $\Delta$ with core $p^3vw$, $v+w=2p$. The map $(\alpha^-)^{-1}$ sends the two representatives of $t'$ to those of $t$, the small one to the small one (six families below each), so it sends the cube $\langle ccc\rangle$ to $\langle ppp\rangle$ (the only rank-two family with one atom below $A_t$) and $cc$ to $pp$. As $\beta^{-1}$ preserves the marks, it sends the mark $xe$ of $t'$ to the mark $vw$ of $t$, and therefore the remaining outer atoms $cx,ce$ to $pv,pw$ in some order;[^r2] exchange $v,w$ so that $cx\mapsto pv$. In ${\downarrow}R\cong{\downarrow}F\cong C_3\times C_3$, the factor of $R$ corresponding to $\langle ccc\rangle$ has the full element $\gamma^{-1}\langle ccc\rangle=\langle ppp\rangle$, so it is a cube; the other factor has the nonsquare atom $pv$, so it is not a cube. So $R=\lbrace ppp,pv,pv\rbrace$ and $W=p^5v^2$. But the atom $vw$ of $t$ lies in $D$, so $w$ is a value of $W$; it is not. A contradiction.[^g6]

So $F\in D'$, and $F$ is a realization. (The completion $\lbrace aa,aabc\rbrace$ of 4.3.3 has a quartet, so it is none of the forms of Lemma 4.7.) $\square$

### 4.7 End of the proof of Theorem 4.1

If $|y|=1$ or $|y'|=1$, Lemma 4.2 applies. If Lemma 4.3 or 4.5 applies to $\beta$ or to $\beta^{-1}$, then $\beta$ lifts (the inverse of a lift of $\beta^{-1}$ is a lift of $\beta$; note that $\beta^{-1}$ also preserves the marks). Otherwise, by Lemmas 4.6 and 4.8, for every realization $R$ of $y$ there is a realization $R'$ of $y'$ with $\alpha^-(\partial R)=\partial R'$, and likewise for $(\alpha^-)^{-1}$. Realizations have at least two members, so different realizations have different boundaries ([P5, Lemma 3.2]). So $\alpha^-$ maps the finite collection of source boundaries injectively into the collection of target boundaries, and $(\alpha^-)^{-1}$ maps back injectively; hence (4.2) holds, and by Theorem 9.41 (3) $\alpha^-$ extends to the lift of $\beta$. $\square$

## Part 5. Consequences for the paper

### 5.1 Protection, Theorem 9.51 (b) and Proposition 9.60

**Proposition 5.1 (PROVED).** For a reduced sum-free interval $Z$ of rank four the following are equivalent: (i) every automorphism of $Z$ lifts to the diagram; (ii) $Z$ is not isomorphic to any of $C_1,\ldots,C_5$.

*Proof.* (ii) $\Rightarrow$ (i): an automorphism preserves the marks (Theorem 3.1) and therefore lifts (Theorem 4.1). (i) $\Rightarrow$ (ii): if $Z\cong C_i$, then $Z$ has an automorphism moving its actual mark, for every presentation (table (2.8) for the model, Proposition 2.9 for the transport), and a lift preserves marks. $\square$

So the two readings of condition (b) of Theorem 9.51 coincide, by hand, and the definition of "protected" can be kept: $t$ is protected if (a) $c^2xe\in M$, or (b) some $z>t$ of rank four has $[\hat0,z]$ not isomorphic to any of $C_1,\ldots,C_5$ (equivalently, every automorphism of $[\hat0,z]$ lifts). Both are properties of the interval. Then:

- **Theorem 9.51 (b)** is Corollary 3.2 (PROVED).
- **Proposition 9.60**: $t$ is unprotected if and only if (U1) holds and every cover $z$ of $t$ has $[\hat0,z]\cong C_i$ for some $i$, that is, $(\mathcal E)$; by Proposition 2.7 this is (U1)–(U3). The description of the covers is the proof of Proposition 2.7 ($\Leftarrow$) with Lemma 2.2 and Corollary 2.4; the frozen outputs, the residual interval and the bound on $|W|$ are 2.6 (b) (PROVED).
- **Proposition 9.43**, in its qualitative form "an isomorphism of reduced sum-free intervals of rank at most four lifts if and only if it preserves the marks", follows from Proposition 1.1 and Theorem 4.1 (PROVED); the table of the six exceptional classes is (2.8). Only the numbers of classes (1, 3, 15, 163) remain computer-assisted, and they are not used.
- **Theorem 9.30** (the rank-four classification) is not used.

### 5.2 Theorem 9.49 and [`lifting.md`](lifting.md)

Corollary 2 of [`lifting.md`](lifting.md) (= Theorem 9.49) used Proposition 9.43 for the base $1\le r\le4$; in version 26 this is replaced by Proposition 1.1 ($r\le3$) and Theorem 4.1 ($r=4$). Theorem B there uses Theorem 4.1 of the paper, now proved by hand for all $n$ (Theorem 3.3 and part (v) of its proof in the paper). This is the only way in which the case $n=6$ enters the proof of Theorem 9.84: Theorem B needs it for $|y|=1$, $|W|=6$, and for $|W|\ge7$ through the induction in part (v). Part 4 uses only $n=5$ (Lemma 4.2). Theorem C of [`lifting.md`](lifting.md) uses (C1)–(C4), now Theorem 3.4. Lemma N for $r\ge5$ is proved by hand in [R13]. So Theorem 9.49 is proved by hand, using [P5]. The *Status* lines of [`lifting.md`](lifting.md) (before: four finite statements checked by computation; Proposition 9.43) are changed accordingly in version 26; `finite_checks.py` is a computational corroboration that the proof does not use.

### 5.3 Theorem 9.63 and [`branch.md`](branch.md), Section 2

Ranks at most four, after the reduction to $f$ a realization: if $P$ has no element of type $\Delta$, $\beta$ lifts (Proposition 1.1, Theorem 4.1; there are no marks), and every family has a principal lift. If $P$ has an element of type $\Delta$ and is not one of $\Delta,C_1,\ldots,C_5$, then $P$ has rank four (in rank three an interval with an element of type $\Delta$ is $\Delta$), $\beta$ preserves the marks (Theorem 3.1) and lifts (Theorem 4.1); no mark is moved and every family has a principal lift (restrict the lift). If $P$ is one of the six, Proposition 2.9 gives diagram isomorphisms of both presentations onto the standard model, which lift and preserve marks; composing with them reduces $\beta$ to an automorphism of the standard model, with the same admissible families and principal lifts (the argument marked † in [`branch.md`](branch.md), Section 2), and table (2.8) applies. The local gluings of Theorem 9.30 and Proposition 9.32 are not needed.

### 5.4 Theorem 9.64

The finite statement on $C_5$ in [`branch.md`](branch.md), Section 8, is Lemma 2.10; the use of Proposition 9.60 is covered by 5.1.

### 5.5 The dependency table after Theorem 9.84

| result | used for | status |
|---|---|---|
| Lemmas 1.1, 2.5 | comparison of content and sums | Lemma 1.1 in Lean; Lemma 2.5 by hand |
| Theorems 3.3, 3.5 | elements with the same lower covers; [`handrank4.md`](handrank4.md), 2.7.2 | by hand; also in Lean |
| Theorems 9.13, 9.27, Proposition 9.40, Theorem 9.41, Theorem 9.51 (a) | rank three, lower intervals, uniqueness and gluing of lifts | by hand |
| Theorem 4.1 for $n=4,5$ ([`handrank4.md`](handrank4.md), 3.2) | $n=4$: the case $n=5$; $n=5$: Lemma 4.2 of [`handrank4.md`](handrank4.md) and the case $n=6$ | by hand, using [P5, Theorems 2.14, 4.1] |
| Theorem 4.1 for $n=6$ ([`handrank4.md`](handrank4.md), 3.2.7) | **only** Theorem B of [`lifting.md`](lifting.md) ($\lvert y\rvert=1$, $\lvert W\rvert\ge6$; for $\lvert W\rvert\ge7$ through the induction in the proof of Theorem 4.1); not used in Part 4 of [`handrank4.md`](handrank4.md) | by hand, using [P5, Theorems 2.14, 4.1] |
| (C1)–(C4) of [`lifting.md`](lifting.md) ([`handrank4.md`](handrank4.md), 3.3) | Theorem C of [`lifting.md`](lifting.md) | by hand, using [P5] |
| lifting in rank at most three ([`handrank4.md`](handrank4.md), Part 1) | base of Theorem 9.49 | by hand |
| lifting in rank four ([`handrank4.md`](handrank4.md), Part 4) | base of Theorem 9.49; base of Theorem 9.63 | by hand, using [P5] |
| Theorem 9.49 (marks and lifts), [`lifting.md`](lifting.md) | last step of 9.84; base of 9.63 | by hand, using [P5] and [R13] |
| Theorem 9.51 (b) ([`handrank4.md`](handrank4.md), 3.1) | a moved mark is unprotected | by hand |
| Proposition 9.60 ((U1)–(U3)) ([`handrank4.md`](handrank4.md), Part 2) | everywhere | by hand |
| Theorem 9.63 (lifting one branch), [`branch.md`](branch.md) | everywhere | by hand; ranks at most four by [`handrank4.md`](handrank4.md), 2.7 and Theorems 3.1, 4.1 |
| Theorem 9.64 (coordinates), [`branch.md`](branch.md) | everywhere | by hand; the statement on $C_5$ is [`handrank4.md`](handrank4.md), Lemma 2.10 |
| Theorems 9.66, 9.67, 9.68, Proposition 9.71 | (TW) $\Rightarrow$ conjecture; outer pairs beside $t$; twists | by hand |
| [P5, Theorem 1.2] (isomorphisms of normal forms) | Lemma 9.81; [`lifting.md`](lifting.md); [`handrank4.md`](handrank4.md), Lemma 0.1 | by hand with a finite computation; also in Lean (`theorem12'`) |
| [P5, Proposition 3.7] (local isomorphisms) | Lemma 9.81; colour rigidity ([`handrank4.md`](handrank4.md), Lemma 0.1, used in its Sections 3.3, 4.3 and 4.4) and its 3.3.3 | by hand with a finite computation; also in Lean (`localIso_deg2`, `localIso_deg3_iff`) |
| [P5, Theorem 5.2, Lemma 5.3, Proposition 5.5] (normalization) | Lemma 9.81; [`lifting.md`](lifting.md); [`handrank4.md`](handrank4.md) | in Lean (`ruleR2`, `lower_interval_tfae`, `iic_iso_normalForm`) as statements that the intervals are isomorphic |
| [P5, Lemma 5.1] (the explicit form of these isomorphisms) | Lemma 9.81 | **by hand**; only the packing step is in Lean |
| small-map data of [P5]: partners and isomorphisms of $\lbrace u^2,u^3v\rbrace$ (stated with [P5, Lemma 6.4]); explicit maps R2 (proof of [P5, Theorem 5.2]) | (C3) and (C4), through 3.3.4 of [`handrank4.md`](handrank4.md) | finite computations of [P5], replayed by `python3 verify/run_all.py` in `../intervals/` (`check_local`, `check_R2`); the finite part of Theorem 5.2 is also in Lean (`r2Finite`), the list of maps as such is not |
| [P5, Theorem 1.1] (classification of lower intervals) | [`lifting.md`](lifting.md); [`handrank4.md`](handrank4.md) | in Lean (`lower_intervals_iso_iff`); also by hand with a finite computation |
| [P5, Theorem 4.1] (one block against several; Theorem 1.3 there) | [`handrank4.md`](handrank4.md), Parts 3 and 4 | in Lean (`multi_iff_XS`, `theoremC`, `partner_*`); also by hand with a finite computation |
| [P5, Theorem 2.14] (upper intervals; Theorem 1.5 there) | Theorem 4.1; [`handrank4.md`](handrank4.md), 3.2 | in Lean (`upper_iso_iff_all`) |
| [P5, Theorem 2.2, Lemmas 3.1, 3.2, 3.3] (components, covers, lower covers, twins) | [`lifting.md`](lifting.md); [`handrank4.md`](handrank4.md) | in Lean (`prod_decomp`, `component_decomp`; `covBy_iff_split`, `covBy_iff_card`; `eq_of_lowerCovers_eq`; `twins_classify`); for Lemma 3.1 the form in $\mathcal U$ is by hand |
| [P5, Lemmas 6.2, 6.4, Theorem 6.5, Proposition 6.6] (bad elements) | [`handrank4.md`](handrank4.md), 3.3 (Lemma 6.2 only inside [P5]) | by hand, in part with finite computations; also in Lean (`lemmaP`, `lemmaS2`, `theoremA`, `prop66`) |

The rank-four classification (Theorem 9.30, and the number of classes in Proposition 9.43) and the enumerations of ranks five, six and seven (Theorems 9.45, 9.54, 9.61) are not used. They are computational corroborations of Theorem 9.84 in these ranks, not premises of its proof.

The Lean names are those listed in [P5, 1.3]; "in Lean" refers to these results of [P5] and not to their use here.

### 5.6 Remark 9.89 (b), (c)

In version 25 the remark said: "(b) The proofs depend on the computer-assisted classification in rank four; we have no proof of Proposition 9.60 or of the base of Theorem 9.63 without it. (c) Nothing after Theorem 5.2 of this paper is in Lean. A formalization would have to include the rank-four classification, or replace it."

In version 26 it says:

> (b) Since version 26 the proof of Theorem 9.84 does not use the computer-assisted classification in rank four. The appendix [`handrank4.md`](handrank4.md) gives proofs by hand of the lifting statements in ranks three and four, Proposition 9.60, Theorem 9.51 (b), the table of the exceptional models in [`branch.md`](branch.md), the statement on $C_5$ used in Theorem 9.64, the finite part of Theorem 4.1, and the statements (C1)–(C4) of [`lifting.md`](lifting.md). The remaining inputs are arguments by hand and the results of [P5] listed in the table after Theorem 9.84, including its explicit small-map data; some of these results of [P5] have computer-assisted proofs. The classifications in ranks four to seven remain as computational corroborations and are not premises of the proof. The arguments of the appendix were found by an AI system and refereed by AI systems of two model families; no human has checked them. (c) Nothing after Theorem 5.2 of this paper is in Lean. A formalization of Theorem 9.84 no longer needs the rank-four classification; it needs the arguments in the chain of its proof, including the appendices, and the results of [P5] listed there.

Other places changed in version 26 for this reason: the abstract, the labels "computer-assisted" of Theorem 9.51 (b) and Propositions 9.43 and 9.60, the proofs of Theorem 9.51 (b) and Proposition 9.60 (now by reference to Parts 2 and 3), the outlines of the proofs of Theorems 9.49 and 9.63, and the *Status* lines of [`lifting.md`](lifting.md) and [`branch.md`](branch.md), with Section 2 of the latter.

## Part 6. Computational corroborations (CHECKED; not used in the proofs)

All values are integers in bounded ranges; these checks corroborate the proofs and do not replace them. Programs were written from the definitions, independently of the earlier enumerations.

- Six standard presentations (2.1): $|D|$, $|P|$, rank profiles, fibres, coatom types (2.6), admissible families (2.7), $|\operatorname{Aut}P|$, mark-moving automorphisms, $|\operatorname{Aut}\mathcal Q|$ (2.8), and the principal-lift criterion for every pair of an automorphism and a family (principal lifts $68,136,140,62,42,106$). Reproduced by Codex (`ANS-349`, Section 10) and by two Claude referees.
- Residual-pair covers with $2\le c\le16$, $1\le x<c$, $e=2c-x$, $p\le q\le48$: $108{,}956$ reduced sum-free presentations; the realizations are (2.2)–(2.3) in every case, and the predicted row holds ($C_1$ $105{,}624$; $C_2$ $1{,}730$; $C_3$ $258$; $C_4$ $224$; $C_5$ $112$; the $19$-element interval $112$; two $\Delta$ coatoms $896$). Attachments ($h\le48$): $9{,}362$ presentations, none with interval isomorphic to a $C_i$; $y=\lbrace5c\rbrace$: $112$, none.
- R2 (Part 3.1), same range: for each of the nine kinds (attachment to $2c$ with $h=c$: $112$; $h=x/e$: $219$; $h$ new: $4{,}378$; residual $xe$: $112$; new residual pair: $896$; attachment to $3c$ with $h=x/e$: $214$; $h$ new: $4{,}327$; $h=c$: $112$; $y=\lbrace5c\rbrace$: $112$), the coatom lists and atom counts agree, the selection rule gives the actual mark in every case, and every isomorphism from the first presentation of a kind to any other preserves the marks. The nine signatures are pairwise different.
- R3: for $T=\lbrace2,2,2,2,3,3\rbrace$ and $T=\lbrace3,3,3,3,4,5\rbrace$, $|U(T)|=28$ and $37$, one less than the formal counts $29$ and $38$; the two posets are not isomorphic to the target down-sets, and the lower-cover counts of the coatoms used in 3.2.7 were confirmed. Codex (`ANS-355`, Section 6) checked $1{,}050$ presentations of the four families with letters in $1,\ldots,12$.
- R1 (Part 4): all reduced sum-free presentations of rank four with values in $[1,N]$, $N\le12$ ($1{,}186{,}900$ for $N=12$), all isomorphisms from a reference presentation of each interval class to every member ($3{,}219{,}260$ for $N=12$): an isomorphism preserves the marks if and only if it lifts, with no exception; the class counts $145,153,162$ for $N=8,9,12$ agree with the census reported in the paper. Rank three ($N=12$): $69{,}598$ presentations, $15$ classes, $30{,}316$ isomorphisms, same result. The boundary table of 4.3.1 (twenty rows, $42$ embeddings) was recomputed exactly; the obstruction lemma 4.7 was tested for $N=10$ ($4{,}416$ families: I $3{,}238$, II $61$, III $1{,}029$, IV $60$, IV with $e$ $28$; none unclassified). Lemma 4.4 was tested for values up to $10$.

## Notes on sources

[^src]: Sources. Original arguments: OpenAI Codex, [`ANS-349`](../../reviews/ANS-349-codex-hand-rank4.md), [`ANS-350`](../../reviews/ANS-350-codex-remaining-computer.md), [`ANS-351`](../../reviews/ANS-351-codex-R1.md). Referee reports by Anthropic Claude: [`review349.md`](../../reviews/ANS-349-claude-review.md) and [`review350.md`](../../reviews/ANS-350-claude-review.md) (by the instance that wrote this appendix), and [`review351.md`](../../reviews/ANS-351-claude-review.md) (by an independent instance). Codex's check of the repair of Part 3.2.7: [`ANS-355`](../../reviews/ANS-355-codex-review350-repair.md). Lemma N: [R13] = [`ANS-323`](../../reviews/ANS-323-codex-lifting-theorem.md), Section 3. Codex's reviews of this appendix: [`ANS-357`](../../reviews/ANS-357-codex-handrank4.md) (first version) and [`ANS-359`](../../reviews/ANS-359-codex-v26-diffs.md) (the changes made after it). Codex concluded in `ANS-351`, Section 9, that Theorem 9.84 follows from hand arguments and [P5]; the referee of `ANS-351` agreed conditionally on `ANS-349`, `ANS-350` and the rank-three statement of Part 1.

[^p1]: `ANS-349`–`ANS-351` cite "the hand rank-three classification" for this, but the only written statement, Proposition 9.43, is computer-assisted. The gap was noted in `review351.md` (G1) and `review350.md` (Section 5). The proof combines `review351.md`, Section 8 (two copies of $B_3$, types D and E; Claude) and `ANS-355`, Section 5 (types A and B/C by incidences; Codex). Written out here by Claude.

[^p1b]: `review351.md`, Section 11 (2) (Claude), which lists the sources: Theorem 9.27 (2)–(4), Theorem 9.9, and [A3] = [`ANS-273`](../../reviews/ANS-273-codex-beyond-pairs.md) (Codex; the proof following the table of the types A–E, which determines the automorphism groups by hand and shows that every isomorphism between two such intervals is a local gluing composed with an automorphism). Written out here by Claude.

[^p2]: Original: `ANS-349`, Sections 1–8 (Codex). Repairs from `review349.md` (Claude): G1 (fibres by content and sums), G2 (an automorphism is determined by its action on atoms), G3 (the steps of Lemma 2.1). The fibre arguments for $C_2$–$C_5$ in Lemma 2.3, Lemma 2.4, Lemma 2.8 (descent) and the explicit coatom lists in the proof of Lemma 2.5 were written for this appendix by Claude; `ANS-349` states these facts more briefly ("list the lower covers and compare content").

[^g1]: `review349.md`, G1: `ANS-349` derived the $C_1$ model from "$r$ is not a subpair of a core member", which gives the product structure but not the absence of further fibres; when $r$ shares values with the core (for example the standard $C_1$, $r=\lbrace1,1\rbrace=xx$) this argument is needed.

[^g2]: `review349.md`, G2 (reference to Theorems 3.3 and 3.5 for "the lower-cover descriptions distinguish elements with the same atom set").

[^p3]: Original: `ANS-350`, Sections 2–4 (Codex). Repairs from `review350.md` (Claude): R2-a, R2-b, R2-c, G3-1, G3-2, and the repair of `ANS-350`, Section 3.7 (item (i) and Section C). Codex's `ANS-355` confirmed the objection and the repair, supplied the table of the fifteen comparisons in 3.2.7, and restricted one sentence of the repair (note [^r37q]).

[^r2a]: `review350.md`, R2-a.

[^r2b]: `review350.md`, R2-b: the attachment to $3c$ with $h=x/e$ has the signature $(|P|=25$, five atoms, coatoms $\Delta,E,3F,aaab,aabc)$, so the order of the two steps matters.

[^r2c]: `review350.md`, R2-c.

[^g31]: `review350.md`, G3-1 (why a first collision cannot have rank at most two).

[^g32]: `review350.md`, G3-2: `ANS-350` used "every coatom refines $\lbrace G,\pi\rbrace$" before the top was known to have one representative.

[^r37i]: `review350.md`, Section A, 3.7 (i); confirmed in `ANS-355`, Section 2. `ANS-350` assumed that the prescribed representative of $Z$ lies above that of $Y$.

[^r37ii]: `review350.md`, Section A, 3.7 (ii). `ANS-350`, Section 3.7, claimed that $U(T)$ is value-injective and appealed to [P5, Theorem 2.14] for the formal down-set of a two-member family; both steps are invalid (`ANS-355`, Section 1). The conclusion ($n=6$ does not occur) is true; the proof given here is `review350.md`, Section C.

[^r37c]: `review350.md`, Section C; the table of the fifteen comparisons is from `ANS-355`, Section 4.2.

[^r37q]: `ANS-355`, Section 4.3: the sentence of `review350.md` "splits of one representative have pairwise different values in rank three, unless there is a $\Delta$ collision" is false in general: for the single group $\lbrace4,6,9,11,12\rbrace$, $\lbrace\lbrace4,11\rbrace,\lbrace6,9,12\rbrace\rbrace\approx\lbrace\lbrace6,9\rbrace,\lbrace4,11,12\rbrace\rbrace$ (type A). The restricted statement used here is proved in the text.

[^g2r1]: `review351.md`, G2: the colour bijection is in the proof of [P5, Lemma 6.2], not in its statement. Lemma 0.1 replaces the citation.

[^c2]: `review350.md`, remark on (C2) (degree-two blocks).

[^p4]: Original: `ANS-351` (Codex). Repairs from `review351.md` (independent Claude instance): G1 (Part 1), G2 (citation), G3 (row $T_1$-4), G4 (full proof of the obstruction lemma), N1 (forward reference), and the notes on Sections 3.4 and 6. The counting at pair vertices with Lemmas M, T, D only (Lemma 4.6) and the written-out comparisons of Lemma 4.7 were written for this appendix by Claude, following `review351.md`, Section 5, and [R13], Section 3.

[^n5]: `review351.md`, Section 11 (1).

[^n1]: `review351.md`, N1.

[^g2r2]: `review351.md`, G2.

[^g3]: `review351.md`, G3.

[^g34]: `review351.md`, note on Section 3.4.

[^c3]: This replaces (C3) of [`lifting.md`](lifting.md), which concerns families strictly below $R$, by a direct argument at $R$ (`ANS-351`; `review351.md`, Section 4).

[^g4]: `review351.md`, G4. Lemma N of [`lifting.md`](lifting.md) is stated for $r\ge5$; `ANS-351`, Section 5, gave a sketch for $r=4$. In [R13] the first item of Case IIIb is garbled; the comparisons are written out here directly.

[^n6]: `review351.md`, Section 6.

[^g6]: Here the preservation of marks by $\beta$ (for $t=\beta^{-1}t'$) is used (`review351.md`, Section 6).

[^r1]: Repair from `ANS-357`, Section 5.2 (Codex). The earlier text appealed to a second neighbour of $aa$ that had not been established.

[^r2]: `ANS-357`, Section 5.5 (Codex): the direction of the map was reversed in the first version.

[^r3]: `ANS-357`, Section 6 (Codex): the statement and proof of Lemma 0.1, and the completed list of inputs.

[^r4]: `ANS-357`, Section 3.3, suggested stating why $k$ and $r$ are fixed; the reason for $k+m$ and $k+m+r$ was added by Claude.
