# Square-free arms: the longer proof

2026-12-23. This is the proof of the theorem on square-free arms that stood as Theorem 9.68 in the first draft of version 24 (reviewed in [ANS-343](../../reviews/ANS-343-codex-referee-v24.md)). It was refereed there and found correct (ANS-343, Section 3). In the present draft the theorem is a special case of Theorem 9.68 ([`paper.md`](paper.md), Corollary 9.69), so the proof is no longer needed. It is kept because its lemma on isomorphisms and contents may be useful elsewhere. Labels 9.63 etc. refer to `v24.md`; "Theorem 1" is the theorem below.

**Theorem 1 (square-free arms) [ANS-338, ANS-339].** Let $x+e=2c$ with three different values $c,x,e$. Let $U$ and $V$ be nonempty sets of values, disjoint from each other and from $\lbrace c,x,e\rbrace$, with $|U|+|V|\ge3$. Let $(W,y)$ be reduced and sum-free with $W=c^3x^2e^2\uplus U\uplus V$, and suppose that
$$R=\lbrace cc,\ cxe,\ xU,\ eV\rbrace\quad\text{and}\quad S=\lbrace cxe,\ xe,\ cU,\ cV\rbrace$$
are realizations and that the element $t$ with core $c^3xe$ is unprotected. Then every isomorphism from $[W,y]$ to a reduced sum-free interval preserves the mark of $t$.

There may be further realizations. ($xU$ is the group consisting of $x$ and the elements of $U$.) The proof uses a lemma on the packing poset $U$ of [P5], which contains no arithmetic. Here $\mathcal X$ is the set of shapes $(2,1),(3),(4),(3,1),(4,1),(5)$.

**Lemma.** *Let $F$ be a family with pairwise different pair members and no member of shape in $\mathcal X$, and let $\gamma:{\downarrow}F\to{\downarrow}G$ be an isomorphism. Then there are a gluing $\psi$ from $F$ to $N(G)$ and a number $j\ge0$ such that $G$ arises from $N(G)$ by replacing $j$ disjoint couples of members $uu,uv$ by $uuv$. We have $\gamma\langle g\rangle=\langle\psi(g)\rangle$ for pairs $g$, and $|C(G)|=|C(F)|-j$. If $j=0$, then $\gamma$ is induced by $\psi$, member by member.*

*Proof.* $F$ is in normal form and has no component of the nine kinds of [P5, Theorem 1.2], since each of these has a member of shape in $\mathcal X$. Let $\nu:{\downarrow}G\to{\downarrow}N(G)$ be the canonical isomorphism of the normal form, which fixes atoms. By [P5, Theorem 1.2], $\nu\gamma$ is induced by a gluing $\psi$. Gluings are injective and preserve sizes, and shapes of groups of size at least three. So $N(G)$ also has pairwise different pair members and no member of shape in $\mathcal X$. The first rule of the normal form produces two equal pairs $uu,uu$ or a member $uuu$, $uuv$ or $uuuv$, so it was not used. The second rule replaces $uuv$ by $uu,uv$ and adds one entry to the content. It was used $j$ times. $\square$

*Proof of Theorem 1.* We may assume $|V|\ge2$. By the two realizations, $y=\lbrace2c,3c,\alpha,\eta\rbrace$ with
$$\alpha=x+\sigma(U)=c+\sigma(V),\qquad \eta=e+\sigma(V)=c+\sigma(U).$$
(0) *$2c$ occurs once in $y$.* If $\alpha=2c$, then $\sigma(U)=e$. If $\eta=2c$, then $\sigma(V)=x$. This contradicts sum-freeness or, if the set has one element, disjointness.

Suppose that $\beta$ moves the mark of $t$. Denote the values of the core of $\beta t$ by $C,X,E$, $X+E=2C$, where $X$ is chosen so that $\beta(m(t))=\langle CX\rangle$. Theorem 9.51 is a statement about the interval, so $\beta t$ is unprotected, and (U1)–(U3) of Proposition 9.60 hold for it.

(1) *The lifts of $R$ and $S$.* No class of $R$ or $S$ contains three equal values, so both are safe. By Theorem 9.63 they have lifts $R'$ and $S'$, which are realizations of $y'$. The lemma applies to both, with gluings $\psi_R$ and $\psi_S$. Both map $cxe$ to $CXE$, because $\beta\langle cxe\rangle=\langle CXE\rangle$.
For $R$ we have $j=0$. This is clear if $cc$ is the only pair in $R$. If $U=\lbrace u\rbrace$, the pairs are $cc$ and $xu$, and $j=1$ would give a class $CCw$ of $R'$ next to the class $CXE$, against (U2) for $\beta t$. Hence $|W'|=|C(R')|=|C(R)|=|W|$. So $|C(S')|=|C(S)|$, and $j=0$ for $S$ as well.

(2) *An exchange.* $S'$ has the class $\psi_S(xe)=CX$, so $C+X\in y'$. This is neither $2C$ nor $3C$ ($X=2C$ is excluded by sum-freeness). So $R'=\lbrace CC,CXE,J,K\rbrace$ with $\lbrace J,K\rbrace=\lbrace\psi_R(xU),\psi_R(eV)\rbrace$ and $\sigma(J)=C+X$. Since $E+C+X=3C$,
$$H'=\lbrace CC,\ CX,\ EJ,\ K\rbrace$$
is also a realization of $y'$.

(3) *The general case.* Suppose $|J|\ge3$, or $J=PQ$ with $P,Q,E$ different. $J$ and $K$ are gluing images of square-free groups, so they are square-free if they have at least three elements. So $EJ$ is square-free, or it has at least four elements and only one repeated value, which occurs twice. If $K$ is a pair, then $K=\psi_R(xu)$, and $K\ne CC,CX$ since $\langle xu\rangle$ is not below $t$. So $H'$ is safe and satisfies the hypotheses of the lemma. By Theorem 9.63 for $\beta^{-1}$ it has a lift $H$, a realization of $y$. As $|C(H)|=|W|=|W'|$, we have $j=0$. So $H$ has the two members $\beta^{-1}\langle CC\rangle=cc$ and $\beta^{-1}\langle CX\rangle=xe$, both with the sum $2c$. This contradicts (0).

(4) *What remains.* $|J|=2$, so $U=\lbrace u\rbrace$, $J=\psi_R(xu)=PQ$, and $P=Q$ or $E\in\lbrace P,Q\rbrace$. Write $K=\psi_R(eV)=TV'$, where $V'$ is the image of $V$. The two lifts agree on $\langle V\rangle$, so $S'=\lbrace CXE,CX,ZZ',YV'\rbrace$ with $ZZ'=\psi_S(cu)$. Neither $PQ$ nor $ZZ'$ is a pair of $C,X,E$ below $\beta t$. Put $v=\sigma(V')$; by sum-freeness $v$ is not a value of $W'$. If $P$ or $Q$ were $X$, the other would be $C$, since $P+Q=C+X$. So $X\notin\lbrace P,Q\rbrace$. Comparing contents and sums of $R'$ and $S'$ gives
$$\lbrace C,P,Q,T\rbrace=\lbrace X,Z,Z',Y\rbrace,\qquad\lbrace2C,T+v\rbrace=\lbrace Z+Z',Y+v\rbrace .$$
So $T=X$ and $\lbrace C,P,Q\rbrace=\lbrace Z,Z',Y\rbrace$. If $Y=C$, then $2C$ is $C+v$ or $Z+Z'=P+Q=C+X$, and both are impossible. So $Y\in\lbrace P,Q\rbrace$, say $Y=P$ and $ZZ'=CQ$. Since $CQ\ne CC$, we get $2C=P+v$. Then $P\ne E$, since otherwise $v=X$. Also $Q\ne E$, since $CQ\ne CE$. So $P=Q=:A$ with $2A=C+X$, and
$$H'=\lbrace CC,\ CX,\ EAA,\ XV'\rbrace .$$
Here $A\ne C,X,E$, and $A\notin V'$ and $X\notin V'$ because $YV'=AV'$ and $TV'=XV'$ are square-free. So $H'$ is safe, and $EAA$ has no pair in common with another member. The normal form of $H'$ is $\lbrace CC,CX,AA,EA,XV'\rbrace$. It has $|W|+1$ entries and satisfies the hypotheses of the lemma.

Let $H$ be the lift of $H'$ for $\beta^{-1}$. By the lemma, applied to the normal form of $H'$ and $H$, we have $j=1$. The images of $CC,CX,AA$ are $cc,xe,xu$; let $g$ be the image of $EA$. One couple of these four pairs is of the form $aa,ab$ and is replaced by $aab$ in $H$. No two of $cc,xe,xu$ have this form. So the couple consists of $g$ and one of them.
- *$xu$ and $g$.* Then $cc$ and $xe$ are members of $H$, which contradicts (0).
- *$cc$ and $g$.* Then $H=\lbrace ccz,xe,xu,L\rbrace$ with $z\ne c$. Comparing contents, $z=e$ or $z\in V$. The sums $2c$ and $\alpha$ belong to $xe$ and $xu$, so $2c+z\in\lbrace3c,\eta\rbrace$, and $z\ne c$ gives $2c+z=\eta=e+\sigma(V)$. If $z=e$, then $\sigma(V)=2c$, and $\lbrace cxe,V,xu,cce\rbrace$ is a realization in which $e$ is attached to $cc$, against (U2). If $z\in V$, then $\sigma(V-z)=2c-e=x$, against sum-freeness or, if $|V|=2$, disjointness.
- *$xe$ and $g$.* Then $H$ contains $xxe$ or $xee$. With $xxe$ and $xu$ it would contain $x$ three times. So $H=\lbrace cc,xu,xee,cV\rbrace$, and $\alpha$ is the sum of both $xu$ and $cV$. So $\alpha$ occurs twice in $y$. But $\alpha\ne2c$ by (0). If $\alpha=3c$, then $\sigma(V)=2c$, which is excluded as before. If $\alpha=\eta$, then $x=c$. Contradiction. $\square$

The exception in (4) occurs. For $W'=\lbrace17,23,29,36,90^2,95^2,100^3,110\rbrace$, $y'=\lbrace190,195,200,300\rbrace$ and $(C,X,E,A)=(100,90,110,95)$, one of the five realizations is $\lbrace100\,100,\ 90\,100,\ 95\,95\,110,\ 17\,23\,29\,36\,90\rbrace$. An example of the theorem is $W=\lbrace7,13,24,29,83,90^2,100^3,110^2\rbrace$, $y=\lbrace173,183,200,300\rbrace$, with $U=\lbrace83\rbrace$ (rank eight). As a check, 16 members of the family of ranks six and seven were generated at random, two of them with further realizations; in all of them the orbit of the mark under the automorphisms that fix $t$ has one element.

