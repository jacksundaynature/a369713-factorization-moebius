# Isomorphisms that lift over the proper part lift at the top: a proof of (S) in every rank

2026-12-22. Appendix to `paper.md`, version 21 (Theorem 9.49). Written by Anthropic Claude; refereed by OpenAI Codex (`../../reviews/ANS-326-codex-referee-S.md`: accepted after 14 corrections; `../../reviews/ANS-328-codex-confirm-S.md`: corrections confirmed, two more made). Not checked by a human; not in Lean. Version 26 changes only the status: what was computer-assisted here is now proved by hand in [`handrank4.md`](handrank4.md) (refereed by OpenAI Codex, `../../reviews/ANS-357-codex-handrank4.md`, `../../reviews/ANS-359-codex-v26-diffs.md`).

## 0. Result and status

Notation and numbering are those of the paper on general intervals [P6] and of its companion on lower intervals [P5]. Remark 9.48 of [P6] splits Conjecture 9.39 (the interval determines the diagram) into two statements, (S) and (A). This report proves (S).

**Theorem 1 (lifting at the top).** Let $(W,y)$ and $(W',y')$ be reduced and sum-free of rank $r\ge5$, let $\beta:[W,y]\to[W',y']$ be an isomorphism, and let $\alpha:D^-\to D'^-$ be a lift of $\beta$ over the proper part. Then $\alpha$ extends to a lift of $\beta$ to the whole diagrams.

**Corollary 2 ((S) of Remark 9.48).** An isomorphism of reduced sum-free intervals that preserves the marks (Proposition 9.43) lifts to the diagrams, in every rank.

Hence Conjecture 9.39 is equivalent to (A): if two reduced sum-free intervals are isomorphic, some isomorphism between them preserves the marks.

**Status.**
- *Proved by hand*, using results of [P5] and [P6] (listed in Section 7; some results of [P5] rest on finite computations of that paper), Lemma N, proved by hand in [R13], and the appendix [`handrank4.md`](handrank4.md).
- *The four finite statements (C1)–(C4)* about explicitly given families are proved by hand, using [P5], in [`handrank4.md`](handrank4.md), Theorem 3.4; Theorem 4.1 of [P6] for $n=4,5,6$ is proved by hand in Theorem 3.3 there; and the ranks at most four in Corollary 2 are Proposition 1.1 and Theorem 4.1 there.
- *Corroboration, not used in the proof*: the program `../../scripts/general-intervals/lifting/finite_checks.py` (standard library only, about one second) checks (C1)–(C4) by exhausting all isomorphisms in question with no bound on the colours of the image (Section 6). No catalogue of intervals is used. Before version 26 the proof relied on this program and on the computer-assisted Proposition 9.43.
- *Nothing conjectural* is used.

**Outline.** Theorem 1 reduces, by Theorem 9.41(3), to finding for every realization $R$ an element $z\in U$ whose lower covers are the images of those of $R$ (Theorem B, Section 3): such a $z$ must then be a realization, because the families that are not realizations but have all lower covers in $D'$ are classified (Lemma N) and each kind is excluded. The element $z$ is built by additivity over a partition of the members of $R$ (Lemma A, Section 2). Such a partition exists when $R$ is in normal form (Theorem C, Section 4), and the normal form has an isomorphic down-set.

## 1. Setting and facts used

**Intervals.** A value is a nonzero vector in $\mathbb N^c$ [P6, Section 1]. Sums of values are taken in $\mathbb Z^c$; we use that a nonempty sum of values is not zero, and that $kv=kw$ with $k\ge1$ implies $v=w$. $(W,y)$ is reduced and sum-free, $P=[W,y]$, $q:D\to P$ the diagram, $r$ the rank, $D^-$ the families of rank less than $r$ and $D_{k}$ those of rank $k$. $M$ is the set of groups contained in a class of a realization; sum-free means $\sigma(g)\notin W$ for $g\in M$ [P6, Definition 2.4]. A lift of $\beta$ over the proper part is an order isomorphism $\alpha:D^-\to D'^-$ with $q'\alpha=\beta q$ on $D^-$.

**The poset $U$** [P5]. $U$ is the poset of formal families: finite multisets of groups, a group being a finite multiset of at least two colours, ordered by packing. Families of values are elements of $U$, with the different values of $W$ as colours, and $D$ is a down-closed subset of $U$. $\mathrm{LC}(f)=\partial f$ is the *set* of lower covers of $f$ in $U$; for $f\in D$ it lies in $D$. A family is *simple* if it has one member; $\langle T\rangle$ denotes the simple family with member $T$. $C(f)$ is the content (multiset sum of the members), $\operatorname{rk}f=|C(f)|-(\text{number of members})$, and $\delta(f)=|W|-|C(f)|$. Shapes of groups are written with letters, e.g. $aab$ is a group with two equal colours and one other.

**From [P5].**
- Lemma 3.1: the lower covers of $f$ arise by splitting one member: a member of size at least four into two groups, a member of size at least three by removing one value, or a pair by deleting it. Conversely an upper cover adds a pair, adds one value to a member, or merges two members. So the content grows by 2, 1 or 0 along a cover.
- Lemma 3.2: two different non-simple elements of $U$ have different sets of lower covers.
- Lemma 3.3(iv): if a simple and a non-simple element have the same lower covers, the pair is, up to renaming, $(\langle u^3\rangle,\{u^2,u^2\})$ or $(\langle u^2v\rangle,\{u^2,uv\})$ in rank 2, or $(\langle u^4\rangle,\{u^3,u^2\})$ in rank 3 (the *twins*).
- Components: two members are adjacent if they have a common divisor of degree at least two; Theorem 2.2: ${\downarrow}x$ is the product of the down-sets of the components of $x$.
- Normal form (Definition 1.0′): (1) every member $u^kv^\varepsilon$ ($k\in\{3,4\}$, $\varepsilon\in\{0,1\}$) all of whose fellow members have $u$-degree at most one is replaced by $u^2,u^{k-1}v^\varepsilon$; (2) then every member $u^2v$ adjacent to no other member is replaced by $u^2,uv$. Proposition 5.5 (with Theorem 5.2 and Lemma 5.3): $N$ is well defined, $N(N(x))=N(x)$, and there is a rank-preserving isomorphism ${\downarrow}N(x)\to{\downarrow}x$, obtained by composing the isomorphisms for the successive normalization steps supplied by Theorem 5.2 and Lemma 5.3. $N$ never merges members, so $N(x)$ has at least as many members as $x$, the same rank, and every pair member of $x$ is a member of $N(x)$.
- Gluings (Definition 1.0): a gluing $x\to y$ is a bijection $\psi:M(x)\to M(y)$ of the non-unit divisors of members that respects packing and maps the multiset of members of $x$ onto that of $y$; on a block of degree at least three it is induced by a bijection of colours (on $u^2v$ possibly composed with $u^2\leftrightarrow uv$), so it preserves the shape of such members.
- Theorem 1.1: ${\downarrow}x\cong{\downarrow}y$ if and only if there is a gluing $N(x)\to N(y)$.
- Theorem 1.2: an isomorphism between down-sets of normal forms is $\Psi\circ\alpha_0$, where $\Psi$ is induced by a gluing (member by member) and $\alpha_0$ is an automorphism that is the identity except on components of the nine kinds $\langle u^5\rangle$, $\langle u^3,u^2\rangle$, $\langle u^3,u^3\rangle$, $\langle u^4,u^2\rangle$, $\langle u^2v,u^2\rangle$, $\langle u^2v,uv\rangle$, $\langle u^2v,uv^2\rangle$, $\langle u^2v,u^2w\rangle$, $\langle u^2v,u^2v\rangle$.

**From [P6].**
- Lemma 2.5: in a sum-free pair, $z\approx z'$ if and only if $C(z)=C(z')$ and the multisets of sums agree; so the fibres of $q$ are these classes.
- Theorem 4.1 (with Corollary 4.2): if $U(T)$ with $|T|\ge3$ is isomorphic to the lower interval of a non-simple element of a sum-free interval, then $T$ has one of the shapes $aab,aaa,aaaa,aaab,aaaab$; in particular $|T|\le5$.
- Proposition 9.40, Theorem 9.41, and the lifting criterion in rank at most four (Proposition 9.43; by hand in [`handrank4.md`](handrank4.md), Proposition 1.1 and Theorem 4.1), used in Section 5.

**Lemma N** ([R13, Section 3], the proof of Theorem 9.46 of [P6]). Let $(W',y')$ be reduced and sum-free of rank $r\ge5$, and let $F$ be a family of values of $W'$ of rank $r$ with at least two members, $\partial F\subseteq D'$ and $F\notin D'$. Put $C=C(F)$. Then $(F,W')$ has one of the following forms; displayed multiplicities are positive unless stated otherwise.

| Row | $F$ | $W'$ |
|---|---|---|
| N1 | $(c^3)^k$ | $C$ |
| N2 | $(c^3)^k$ | $C+e$, $e\ne c$ |
| N3 | $(c^m)^k$, $m\ge3$ | $C+c$ |
| N4 | $(e^2w)^k$, $w\ne e$ | $C+e$ |
| N5 | $g^k$, $\lvert g\rvert=2$ | $(k-1)g+U$, $\lvert U\rvert\le2$ |
| N6 | $(c^3)^i(c^2)^j$, $i\ge1$, $j\ge0$ | $C-c+V$, $c\notin V$; $\lvert V\rvert\le2$ if $j=0$, $V=\emptyset$ if $j>0$ |
| N7 | $(cx)^p(cz)^s$, $c,x,z$ pairwise different | $C-c$ |
| N8 | $(cx)^\ell(c^2)^j$, $x\ne c$, $\ell,j\ge1$ | $C-c$ |
| N9 | $(c^3)^i(cx)^\ell$, $x\ne c$, $i,\ell\ge1$ | $C-c$ |
| N10 | $(c^3)^i(cx)^\ell$, $c,x,e$ pairwise different | $C-c+e$, $x+e=2c$ |

In rows N4 and N7–N10, $y'$ has the following realizations: $\{(e^2w)^{k-1},e^2,ew\}$ (N4); $F-cx-cz+cxz$ (N7); $F-cx-c^2+c^2x$ (N8); $F-c^3-cx+c^3x$ (N9); both $F-cx+xe$ and $F-c^3-cx+c^2+cxe$ (N10).

**Two counting facts.**
- **(F1)** No entry of $y$ is a value of $W$: by reducedness every entry is the sum of a class with at least two elements of some realization, that class lies in $M$, and sum-freeness applies. Hence every class of every realization has at least two elements, and every realization, as a family, has $|y|$ members.
- **(F2)** If $f\in D$ has rank $r-1$, then $\delta(f)\le2$, and if $\delta(f)=2$, then $f$ plus the pair of the two values of $W-C(f)$ is a realization. Indeed $f$ packs into a realization $R^\ast$, which has rank $r$ and $\delta(R^\ast)=0$, so $R^\ast$ covers $f$; by Lemma 3.1, $\delta(f)\in\{0,1,2\}$, and $\delta(f)=2$ means that $R^\ast$ arises from $f$ by adding a pair.

**(U)** If $y$ has only one realization $R$, then $D_{r-1}=\partial R$, since every family of rank $r-1$ in $D$ packs into a realization.

## 2. Lemma A (additivity)

**Lemma A.** Let $R\in U$, and let $\gamma:{\downarrow}R\setminus\{R\}\to J$ be an order isomorphism onto a down-closed subset $J\subseteq U$. Let $R=A_0\uplus B_0$ with nonempty $A_0,B_0$ (a partition of the members). Assume

**(A)** for all nonempty $a\le A_0$ and $b\le B_0$ with $a\uplus b\ne R$ and $\operatorname{rk}(a\uplus b)\in\{2,3\}$, $\gamma(a\uplus b)$ is not simple.

Then $\gamma(a\uplus b)=\gamma a\uplus\gamma b$ for all nonempty $a\le A_0$, $b\le B_0$ with $a\uplus b\ne R$. Moreover $z:=\gamma A_0\uplus\gamma B_0$ satisfies $\mathrm{LC}(z)=\gamma(\partial R)$, and $\gamma\cup\{R\mapsto z\}$ is an isomorphism ${\downarrow}R\to{\downarrow}z$.

*Proof.* By Lemma 3.1, for any families $a,b$,
$$\mathrm{LC}(a\uplus b)=\{a'\uplus b:a'\in\mathrm{LC}(a)\}\cup\{a\uplus b':b'\in\mathrm{LC}(b)\},$$
where $a'$ and $b'$ may be empty. As $J$ is down-closed, $\mathrm{LC}(\gamma f)=\gamma(\mathrm{LC}f)$ for $f<R$.

Induction on $\operatorname{rk}(a\uplus b)\ge2$. By the induction hypothesis (trivially when a part is empty), $\mathrm{LC}(\gamma(a\uplus b))=\gamma(\mathrm{LC}(a\uplus b))=\mathrm{LC}(\gamma a\uplus\gamma b)$. The element $\gamma a\uplus\gamma b$ is not simple. If $\gamma(a\uplus b)$ is not simple, Lemma 3.2 gives equality. If it is simple, Lemma 3.3(iv) forces rank 2 or 3, which (A) excludes.

The same computation for $(A_0,B_0)$ gives $\mathrm{LC}(z)=\gamma(\partial R)$. Finally ${\downarrow}z=J\cup\{z\}$: an element below $z$ lies below a lower cover of $z$, hence in $J$; and $J=\bigcup_{f\in\partial R}{\downarrow}\gamma f$. $\square$

## 3. Theorem B (an extension hypothesis suffices)

Let $(W,y)$, $(W',y')$ be reduced and sum-free of rank $r\ge5$, $\beta:P\to P'$ an isomorphism and $\alpha:D^-\to D'^-$ a lift of $\beta$ over the proper part. For a realization $R$ put $\gamma_R=\alpha|_{{\downarrow}R\setminus\{R\}}$. Since $\alpha$ is an order isomorphism between down-closed subsets of $U$, $\gamma_R$ is an order isomorphism onto the down-closed set $J_R=\bigcup_{f\in\partial R}{\downarrow}\alpha f$.

**(H′)** For every realization $R$ of $y$ there is $z\in U$ with $\mathrm{LC}(z)=\gamma_R(\partial R)$; and likewise for the realizations of $y'$ and $\alpha^{-1}$.

**Theorem B.** Under (H′), $\alpha$ extends to a lift of $\beta$ to the whole diagrams.

*Proof.*

**The case $|y|=1$.** Then $P$ is the partition lattice $U(W)$ with $|W|=r+1\ge6$. If $|y'|\ge2$, the top of $P'$ is not simple, and Theorem 4.1 of [P6] would give $|W|\le5$. So $|y'|=1$. Both sides have a single realization, $D_{r-1}=\partial\langle W\rangle$ and $D'_{r-1}=\partial\langle W'\rangle$ by (U), and $\alpha(D_{r-1})=D'_{r-1}$ since $\alpha$ preserves rank. Theorem 9.41(3) extends $\alpha$. The case $|y'|=1$ is symmetric.

**The case $|y|,|y'|\ge2$.** Fix a realization $R$; it has $|y|\ge2$ members (F1). Let $z$ be given by (H′) and write $\gamma=\gamma_R$ and $J=J_R$.

*$z$ is a non-simple family of rank $r$, and $\gamma$ extends.* As in the last step of Lemma A, ${\downarrow}z=J\cup\{z\}$, so $\gamma\cup\{R\mapsto z\}$ is an isomorphism ${\downarrow}R\to{\downarrow}z$ (again called $\gamma$), and $\operatorname{rk}z=r$. If $z$ were simple, its member would have $r+1\ge6$ colours, so $N(z)=z$; by Theorem 1.1 of [P5] there would be a gluing $N(R)\to z$, which maps the at least two members of $N(R)$ onto the members of $z$. This is impossible, so $z$ has at least two members. Every colour of $z$ occurs in a lower cover of $z$, and these lie in $D'$, so $z$ is a family of values of $W'$, with $\partial z=\alpha(\partial R)\subseteq D'$.

If $z\in D'$, then $z$ is a family of rank $r$ packing into a realization, hence a realization of $y'$. Suppose $z\notin D'$. Then $(z,W')$ is one of the rows of Lemma N, and we derive a contradiction in each row. Besides (U) we use:

**(N)** By Theorem 1.1 of [P5] there is a gluing $N(R)\to N(z)$.

**Rows N1, N2, N3, N6.** Here every member of $z$ is a power of $c$.
1. ${\downarrow}z$ has exactly one atom, $c^2$, so ${\downarrow}R$ has exactly one atom $g$. Moreover $z$ has a member of size at least three ($c^3$ in N1, N2, N6, using $i\ge1$; $c^m$ in N3) and at least one further member, so ${\downarrow}z$ contains the two different elements $\langle c^3\rangle$ and $\{c^2,c^2\}$ of rank 2 and is not a chain. If $g=ab$ with $a\ne b$, every member of $R$ would be $ab$ (a group of size three or more has two different subpairs or is $a^m$), and ${\downarrow}R$ would be a chain. So $g=aa$, every member of $R$ is a power of $a$, and $W=C(R)$ has the single value $a$.
2. $P$ has a single atom, since the atoms of $P$ are the images of the pairs in $M$ and the only pair is $aa$. If $W'$ has a value $e\ne c$, then by (F1) $e$ lies in a class of size at least two of a realization of $y'$, so $D'$ has an atom containing $e$; it also has the atom $c^2$, which lies below $\partial z\subseteq D'$. These atoms have different contents, so by Lemma 2.5 $P'$ has at least two atoms, a contradiction.
3. Otherwise $W'$ consists of copies of $c$. A multiset of copies of one value has exactly one partition into classes with prescribed sums, so $y$ and $y'$ each have one realization $R$, $R''$. By (U) on both sides, $\partial R''=D'_{r-1}=\alpha(D_{r-1})=\alpha(\partial R)=\partial z$. Both $R''$ and $z$ are non-simple, so $R''=z$ by Lemma 3.2, and $z\in D'$, a contradiction.

**Row N4, $z=(e^2w)^k$.** Here $r=2k$, so $k\ge3$.
1. $z$ is in normal form: rule (1) does not apply (no member $u^3,u^4,u^3v,u^4v$), and rule (2) does not apply since the copies of $e^2w$ are adjacent to each other. By (N), $N(R)$ consists of $k$ members of shape $(2,1)$ and no pair. Since every pair member of $R$ is a member of $N(R)$, and both rules of $N$ create pair members, no rule was applied: $R=N(R)=(a^2b)^k$ with $a\ne b$, and $W=a^{2k}b^k$.
2. $y$ has only one realization. Let $X=a^ub^v$ be a class of a realization with $\sigma(X)=2a+b$, so $(u-2)a=(1-v)b$. Every submultiset of $X$ with at least two elements lies in $M$. If $u\ge3$ and $v\ge1$, the left side is a nonzero sum of values and the right side is $\le0$, impossible. If $u\ge3$ and $v=0$, then $b=(u-2)a$: for $u=3$ this says $a=b$, and for $u\ge4$ the group $a^{u-2}\subseteq X$ has sum $b\in W$. If $u=1$, then $a=(v-1)b$: impossible for $v\le1$, $a=b$ for $v=2$, and the group $b^{v-1}$ has sum $a$ for $v\ge3$. Hence $u\in\{0,2\}$, and $u=2$ forces $v=1$. The realization has $k$ classes, all of sum $2a+b$, containing $2k$ copies of $a$ in total, so every class has $u=2$: every class is $a^2b$.
3. By (U), $D'_{r-1}=\alpha(\partial R)=\partial z$. Every element of $\partial z$ has $k$ members (a member $e^2w$ loses one value). But $y'$ has the realization $\{(e^2w)^{k-1},e^2,ew\}$, whose lower cover $\{(e^2w)^{k-2},e^2,e^2,ew\}$ lies in $D'_{r-1}$ and has $k+1$ members. Contradiction.

**Row N5, $z=g^r$ with $|g|=2$.**
1. ${\downarrow}z$ is a chain, so ${\downarrow}R$ is a chain, i.e. every element of ${\downarrow}R$ has at most one lower cover. A member of size at least four has a split into two groups and a removal of a value, two different lower covers; a member $T$ of size three that is not $u^3$ has two different subpairs. If $u^3$ is a member, $R$ has another member, which contains a pair $m$, and $\langle u^3\rangle$, $\{u^2,m\}$ are two different elements of rank 2. So all members are pairs, and two different pairs would be two atoms. Hence $R=g_0^r$ for a pair $g_0$.
2. $y=(\sigma g_0)^r$ has only one realization. If $g_0=a^2$, a class with sum $2a$ is $a^2$. If $g_0=ab$, a class $a^ub^v$ with sum $a+b$ satisfies $(u-1)a+(v-1)b=0$; if $u,v\ge1$ this forces $u=v=1$, and if $v=0$, then $b=(u-1)a$, which means $a=b$ for $u=2$ and gives the group $a^{u-1}$ of sum $b\in W$ for $u\ge3$; symmetrically for $u=0$.
3. By (U), $D'_{r-1}=\alpha(\partial R)=\{\alpha(g_0^{r-1})\}$ is a single element, and it equals $\partial z=\{g^{r-1}\}$. A realization $R''$ of $y'$ has $\emptyset\ne\partial R''\subseteq D'_{r-1}=\partial z$, so $\partial R''=\partial z$; both are non-simple, and Lemma 3.2 gives $R''=z\in D'$. Contradiction.

**Shape of $R$ in rows N7–N10.** Write $z=\pi_1^{n_1}\uplus\pi_2^{n_2}$ with two different groups $\pi_1,\pi_2$ having the common colour $c$: $(\pi_1,\pi_2)=(cx,cz)$ in N7, $(c^2,cx)$ in N8 (with $n_1=j$, $n_2=\ell$), $(c^3,cx)$ in N9 and N10 (with $n_1=i$, $n_2=\ell$). $\pi_1$ and $\pi_2$ have no common divisor of degree two, so by Theorem 2.2 ${\downarrow}z\cong{\downarrow}\pi_1^{n_1}\times{\downarrow}\pi_2^{n_2}$.

- *(R1) $z$ has only pairs (N7, N8), or N9/N10 with $i=1$.* For pairs, $N(z)=z$; for $i=1$, $N(z)=\{c^2,c^2\}\uplus(cx)^\ell$ by rule (1). In both cases $N(z)$ consists of two different pairs with multiplicities $n_1',n_2'$ (equal to $n_1,n_2$, or $2,\ell$). By (N), $N(R)=g_1^{n_1'}g_2^{n_2'}$ for two different pairs $g_1,g_2$. Rule (2) was not applied in passing from $R$ to $N(R)$: it would have created members $u^2,uv$ from a member $u^2v$ adjacent to no other member, but all other members of $N(R)$, of which there are at least three, are $u^2$ or $uv$ and adjacent to $u^2v$. Rule (1) can only have turned a member $u^3$ into $u^2,u^2$ (the other cases create a member of size three or four), and only if all other members have $u$-degree at most one; two such members $u^3,w^3$ would leave no room for other members ($R=\{u^3,w^3\}$ has rank 4). Hence either $R=g_1^{n_1'}g_2^{n_2'}$, or one multiplicity, say $n_1'$, is 2 and $R=\{u^3\}\uplus g_2^{n_2'}$ with $g_2$ of $u$-degree at most one; then $n_2'=r-2\ge3$. In all cases ${\downarrow}R$ is the product of two chains of lengths $n_1',n_2'$ (the down-set of $\langle u^3\rangle$ is the chain $\emptyset<u^2<u^3$; $g_1,g_2$ and $u^3,g_2$ are not adjacent). Likewise ${\downarrow}z$ is the product of chains of lengths $n_1',n_2'$ (for $i=1$, ${\downarrow}\langle c^3\rangle$ is the chain $\emptyset<c^2<c^3$).
- *(R2) N9/N10 with $i\ge2$.* Rule (1) does not apply to $z$ (each $c^3$ has a fellow member $c^3$), so $N(z)=z$. By (N), $N(R)=(p^3)^iq^\ell$ with a gluing $\psi:N(R)\to z$, $\psi(p^3)=c^3$, $\psi(p^2)=c^2$, $\psi(q)=cx$; in particular $q\ne p^2$. Passing back from $N(R)$ to $R$: rule (2) would leave two different pair members $u^2,uv$ in $N(R)$, but all pair members of $N(R)$ equal $q$; rule (1) creating $u^2,u^3$ would need $u=p$ and $q=p^2$, and rule (1) creating $u^2,u^2v$ or $u^2,u^3v$ would leave a member of shape $(2,1)$ or $(3,1)$. So either $R=N(R)=(p^3)^iq^\ell$ with $q\ne p^2$ (normal form), or rule (1) turned one member $u^3$ into $u^2,u^2$, which forces $q=u^2$, $\ell=2$ and $u\ne p$: $R=\{(p^3)^i,u^3\}$, not in normal form.

**Rows N7, N8, N9.** Let $T'=\pi_1\cup\pi_2$ be the merged member ($cxz$, $c^2x$, $c^3x$), and $R_2'=z-\pi_1-\pi_2+T'$ the realization of $y'$ given by Lemma N.

*Step 1 (an element $F'$).* Choose $F'\in D'^-$ of rank $r-1$ below $R_2'$:
- if $R_2'$ still contains a pair member $m$ of $z$, put $F'=R_2'-m$; if $\pi_1,\pi_2$ are both pairs, take $m$ in the factor of larger multiplicity (either one if they are equal), and in N9 take $m=cx$ (possible when $\ell\ge2$);
- in N9 with $\ell=1$ (then $i\ge2$ as $r=2i+1\ge5$), put $F'=R_2'-c^3+c^2$, splitting one member $c^3$ of $R_2'$.

Then $F'$ has two lower covers $a',b'$ obtained from $T'$: removing the value of $\pi_2$ not in $\pi_1$ gives $a'$, and splitting $T'$ into $\pi_2$ and the rest gives $b'$ (in N7, N8 this means removing the other value; in N9 it is the split $c^3x\to\{c^2,cx\}$). Explicitly, with $m$ as chosen:
- N7, N8 and N9 with $\ell\ge2$: $a'=z-\pi_2-m$ and $b'=z-\pi_1-m$ in N7, N8, and $a'=z-cx-m$, $b'=z-c^3+c^2-m$ in N9;
- N9 with $\ell=1$: $a'=z-cx-c^3+c^2$, $b'=z-2c^3+2c^2$.

All of them are $<z$, hence lie in $J={\downarrow}z\setminus\{z\}$. But $F'\notin J$: $F'$ contains $T'$, which is larger than every member of $z$ and so packs into none. Put $F=\alpha^{-1}F'\in D$. It has rank $r-1$ and covers $a=\gamma^{-1}a'$ and $b=\gamma^{-1}b'$ (on $J$, $\alpha^{-1}=\gamma^{-1}$). If $F\le R$, then $F'=\alpha F=\gamma F\in J$, a contradiction. So it suffices to show $F\le R$, or $F\notin D$.

*Step 2 (the elements $a,b$).*

*Case (R1).* Coordinates: write elements of a product of two chains as pairs of levels. Let factor 2 be the one of larger length in ${\downarrow}z$; it contains $m$ in all cases of (R1) (in N9 with $i=1$, $m=cx$ and $\ell\ge3>2$). Removing $m$ and one of $\pi_1,\pi_2$, resp. stepping down in the factor of $c^3$, shows that $\{a',b'\}$ consists of the elements with levels $(n_1',n_2'-2)$ and $(n_1'-1,n_2'-1)$; only this set matters below, so we may name them $a'$ and $b'$ in this order. An isomorphism between products of two chains maps the set of elements whose down-set is a chain (the union of the two factor chains, meeting at the bottom) onto itself, branch to branch, and is determined by this; when the lengths differ, each factor goes to the factor of the same length. So, after naming the factors of ${\downarrow}R$ accordingly (the pair $g_2$ spans the factor corresponding to factor 2), $a=A\uplus g_2^{n_2'-2}$ and $b=A^-\uplus g_2^{n_2'-1}$, where $A$ is the full first factor ($g_1^{n_1'}$ or $u^3$) and $A^-$ the element one step below it ($g_1^{n_1'-1}$ or $u^2$); the factor of length 2 that is $\langle u^3\rangle$ is the shorter one. (If $n_1'=n_2'$, the two factors may be exchanged; the situation is symmetric.)

*Case (R2), $R=(p^3)^iq^\ell$ normal.* By Theorem 1.2 of [P5], $\gamma=\Psi\circ\alpha_0$, with $\Psi(f)=\psi(f)$ member by member, and $\alpha_0$ the identity except on a component $\langle p^3,p^3\rangle$ (that is, $i=2$); $q^\ell$ is not of any of the nine kinds. The down-set of $\langle p^3,p^3\rangle$ consists of $\emptyset,\{p^2\},\langle p^3\rangle,\{p^2,p^2\},\{p^3,p^2\},\{p^3,p^3\}$; its only non-trivial automorphism exchanges $\langle p^3\rangle$ and $\{p^2,p^2\}$ and fixes the rest. Hence:

| $R$ | $a$ | $b$ | $\delta(a)$ |
|---|---|---|---|
| $(p^3)^iq^\ell$, $\ell\ge2$ | $(p^3)^iq^{\ell-2}$ | $\{p^2\}\uplus(p^3)^{i-1}\uplus q^{\ell-1}$ | 4 |
| $(p^3)^iq$, $i\ge3$ | $\{p^2\}\uplus(p^3)^{i-1}$ | $\{p^2,p^2\}\uplus(p^3)^{i-2}\uplus\{q\}$ | 3 |
| $(p^3)^2q$ ($r=5$) | $\{p^2,p^3\}$ | $\{p^2,p^2,q\}$ or $\{p^3,q\}$ | 3 |

*Case (R2), $R=\{(p^3)^i,u^3\}$ with $u\ne p$, $\ell=2$.* Here $N(R)=(p^3)^i\uplus\{u^2,u^2\}$. Let $\theta:{\downarrow}N(R)\to{\downarrow}R$ be the canonical isomorphism of Proposition 5.5: the identity on the component $(p^3)^i$ and $\emptyset,\{u^2\},\{u^2,u^2\}\mapsto\emptyset,\{u^2\},\langle u^3\rangle$ on the other. By Theorem 1.2 of [P5], $\gamma\theta=\Psi\circ\alpha_0$ with a gluing $(p^3)^i\uplus(u^2)^2\to z$ sending $p^3\mapsto c^3$, $u^2\mapsto cx$, and $\alpha_0$ as before. Since $a'=z-2cx$ and $b'=z-c^3+c^2-cx$ (and $\alpha_0$ fixes the top and $\{p^3,p^2\}$),
$$a=(p^3)^i,\qquad b=\{p^2,u^2\}\uplus(p^3)^{i-1},\qquad W=p^{3i}u^3,\qquad\delta(a)=3.$$

*Step 3 (the element $F$).* $F$ covers $a$ and lies in $D$ with rank $r-1$, so by (F2) and Lemma 3.1, $F$ is $a$ plus a pair, or, when $\delta(a)=3$, $a$ plus one value added to a member. We list, for each case, the $F$ of this kind with $b\in\mathrm{LC}(F)$.

- *(R1).* $\delta(a)=4$, so $F=a+t$ with a pair $t$. Its lower covers are $a$, $A^-\uplus g_2^{n_2'-2}\uplus\{t\}$ and $A\uplus g_2^{n_2'-3}\uplus\{t\}$. The second equals $b$ if and only if $t=g_2$; the third contains $A$ and at most $n_2'-2$ copies of $g_2$, so it is not $b$. Hence $F=A\uplus g_2^{n_2'-1}\le R$.
- *(R2), first row.* $F=a+t$; the lower cover obtained from a member $p^3$ is $\{p^2\}\uplus(p^3)^{i-1}\uplus q^{\ell-2}\uplus\{t\}$, which is $b$ if and only if $t=q$; deleting a pair leaves $i$ members $p^3$. So $F=(p^3)^iq^{\ell-1}\le R$.
- *(R2), $\ell=1$ (second and third rows).* If $F=a+t$ with a pair $t$, the same comparison gives $t=q$ and $F\le R$ (for $b=\{p^3,q\}$: $F=\{p^2,p^3,q\}$). If $F$ is $a$ plus one value $w$: adding $w$ to $p^2$ gives $\{p^2w\}\uplus(p^3)^{i-1}$, whose lower covers other than $a$ are $\{pw\}\uplus(p^3)^{i-1}$ and $\{p^2w,p^2\}\uplus(p^3)^{i-2}$; the first is $b$ only for $b=\{p^3,q\}$ ($i=2$), exactly when $q=pw$; the second is not $b$, since it has $i$ members while $b=\{p^2,p^2,q\}\uplus(p^3)^{i-2}$ has $i+1$, and it contains no $p^3$ when $i=2$. Adding $w$ to a $p^3$ gives $\{p^2,p^3w\}\uplus(p^3)^{i-2}$, whose lower cover $\{p^2,p^2,pw\}\uplus(p^3)^{i-2}$ is $b$ exactly when $q=pw$; its other lower covers ($a$, $\{p^2,p^2w\}\uplus(p^3)^{i-2}$, $\langle p^3w\rangle\uplus(p^3)^{i-2}$, $\{p^2,p^3w,p^2\}\uplus(p^3)^{i-3}$) are not $b$. So, besides $F\le R$, only $q=pv$ with
$$F=\{p^2\}\uplus(p^3)^{i-2}\uplus\{p^3v\}\quad\text{or (for }i=2\text{)}\quad F=\{p^2v,p^3\}$$
remain. Then $W=p^{3i+1}v$, $C(F)$ misses $p,p$, and $\delta(F)=2$; by (F2), $F+\{p^2\}$ would be a realization of $y=\{(3p)^i,p+v\}$. The sums of $F+\{p^2\}$ are $\{2p,(3p)^{i-2},3p+v,2p\}$, resp. $\{2p+v,3p,2p\}$, with fewer than $i$ entries $3p$. So $F\notin D$, a contradiction.
- *(R2), $R=\{(p^3)^i,u^3\}$.* $\delta(a)=3$. If $F=a+t$, the lower cover from a $p^3$ is $\{p^2\}\uplus(p^3)^{i-1}\uplus\{t\}$, equal to $b$ if and only if $t=u^2$; so $F=(p^3)^i\uplus\{u^2\}\le R$. If $F=(p^3)^{i-1}\uplus\{p^3w\}$, its lower covers are $a$, $(p^3)^{i-1}\uplus\{p^2w\}$, $(p^3)^{i-1}\uplus\{p^2,pw\}$ and $(p^3)^{i-2}\uplus\{p^2,p^3w\}$; the only candidate for $b$ is the third, which needs $pw=u^2$, impossible as $u\ne p$. (Adding a value to $a$ cannot create the atom $u^2$, since $a$ contains no $u$.) So $F\le R$.

In every case $F\le R$ or $F\notin D$, which excludes rows N7–N9.

**Row N10, $z=(c^3)^i(cx)^\ell$, $W'=C-c+e$, $x+e=2c$.** The shape of $R$ is given by (R1) (with $i=1$) or (R2).
1. $f_1'=\{c^3,xe\}$ lies below the realization $z-cx+xe$, and $f_2'=\{c^2,cxe\}$ below $z-c^3-cx+c^2+cxe$. Both have content $c^3xe$ and sums $\{3c,2c\}$, so $f_1'\approx f_2'$; they have rank $3<r$ and are different.
2. $\alpha^{-1}$ is a lift of $\beta^{-1}$, so it is injective and maps fibres of $q'$ into fibres of $q$: $f_i=\alpha^{-1}f_i'$ are two different families of rank 3 with equal content and equal multisets of sums (Lemma 2.5).
3. The elements $\langle c^3\rangle$, $\langle c^2\rangle$, $\langle cx\rangle$, $\{c^2,cx\}$ lie in $J$, where $\alpha^{-1}=\gamma^{-1}$. The atom $xe$ is not in $J$ ($e\notin C(z)$); $h=\alpha^{-1}(xe)$ is an atom of $D$, different from $\gamma^{-1}(c^2)$ and $\gamma^{-1}(cx)$. Its colours are values of $W$.
4. $\{c^2,xe\}$ has the lower covers $c^2$ and $xe$, so $G=\alpha^{-1}\{c^2,xe\}$ covers $\gamma^{-1}(c^2)$ and $h$. The lower covers of $f_1'$ are $\langle c^3\rangle$ and $\{c^2,xe\}$, so $f_1$ covers $A=\gamma^{-1}\langle c^3\rangle$ and $G$. Among the lower covers of $f_2'$ is $\{c^2,cx\}$, so $f_2$ covers $\gamma^{-1}\{c^2,cx\}$.
5. For a family, rank $=$ content size $-$ number of members; so $f_1$ and $f_2$ have the same number of members.

From (R1) and (R2): in case (R2) normal, $\gamma^{-1}(c^2)=p^2$, $\gamma^{-1}(cx)=q$, $\gamma^{-1}\{c^2,cx\}=\{p^2,q\}$, $A\in\{\langle p^3\rangle,\{p^2,p^2\}\}$ (the second only for $i=2$), $q\ne p^2$, $W=p^{3i}\uplus C(q)^\ell$. In case (R2) with $R=\{(p^3)^i,u^3\}$ the same holds with $q=u^2$ and $W=p^{3i}u^3$. In case (R1) with $R=\{u^3\}\uplus g_2^\ell$ it holds with $p=u$, $q=g_2$, $A=\langle u^3\rangle$, $W=u^3\uplus C(g_2)^\ell$. In case (R1) with $R=g_1^2g_2^\ell$: $\gamma^{-1}(c^2)=g_1$, $\gamma^{-1}(cx)=g_2$, $A=\{g_1,g_1\}$. In all cases $q$ (resp. $g_2$) differs from $h$, and $p^2\in M$ whenever $p^3$ or $u^3$ is a class.

**(a) $A=\langle p^3\rangle$** (cases (R2) and $R=\{u^3\}\uplus g_2^\ell$). The rank-3 elements covering $\langle p^3\rangle$ are $\langle p^4\rangle$, $\langle p^3v\rangle$ and $\{p^3,m\}$; $f_1$ also covers $G$, which has the atom $h\ne p^2$ below it. $\langle p^4\rangle$ has only the atom $p^2$ below it. So $f_1=\langle p^3v\rangle$ with $h=pv$, or $f_1=\{p^3,h\}$.
- $f_1=\langle p^3v\rangle$: its content has four elements and its rank is 3, so $f_2$ has one member, the same content, hence $f_2=f_1$. Contradiction.
- $f_1=\{p^3,h\}$: $f_2$ has two members, content $p^3+h$ and sums $\{3p,\sigma h\}$, and covers $\{p^2,q\}$. By Lemma 3.1, $f_2=\{p^2,T\}$ with $q\subset T$, $|T|=3$, or $f_2=\{q,T\}$ with $p^2\subset T$, $|T|=3$.
  - $f_2=\{p^2,T\}$: then $T=p+h$ (as multisets) and $\{2p,p+\sigma h\}=\{3p,\sigma h\}$, so $\sigma h=2p$. If $p\in h$, then $h=p^2=\gamma^{-1}(c^2)$, excluded. So $h=vw$ with $v,w\ne p$, and $v\ne w$ (else $2v=2p$). Now $q\subset T=pvw$, $q\ne h$, so $q=pv$ or $q=pw$, say $q=pv$. In case (R2) normal, $W=p^{3i+\ell}v^\ell$, and in case $\{u^3\}\uplus g_2^\ell$, $W=p^{3+\ell}v^\ell$; neither contains $w$, but $h=vw$ is an atom of $D$. Contradiction. In the case $q=u^2$ ($u\ne p$), $q\subset pvw$ is impossible because $p,v,w$ are pairwise different.
  - $f_2=\{q,T\}$ with $T=p^2u'$: then $q+u'=p+h$ and $\{\sigma q,2p+u'\}=\{3p,\sigma h\}$. If $\sigma q=\sigma h$, then $u'=p$, so $q=h$; excluded. If $\sigma q=3p$: when $p\notin q$, the equation $q+u'=p+h$ gives $u'=p$ and $q=h$, excluded; when $p\in q$, then $q=pv$ with $v\ne p$ and $v=2p$, but $p^2\in M$ has sum $2p=v\in W$, against sum-freeness. (For $q=u^2$, $p\notin q$.)

**(b) $A=\{p^2,p^2\}$** (case (R2) with $i=2$). The rank-3 elements covering $\{p^2,p^2\}$ are $\{p^2,p^2,m\}$, $\{p^2,p^2v\}$ and $\langle p^4\rangle$; the last has no atom other than $p^2$ below it. So $f_1=\{p^2,p^2,h\}$, or $f_1=\{p^2,p^2v\}$ with $h=pv$.
- $f_1=\{p^2,p^2,h\}$: $f_2$ consists of three pairs, covers $\{p^2,q\}$, so $f_2=\{p^2,q,k\}$ with $q+k=p^2+h$ and $\{\sigma q,\sigma k\}=\{2p,\sigma h\}$. The pairs contained in $p^2+h$ other than $p^2$ and $h$ are of the form $ph_1$, $ph_2$ ($h=h_1h_2$). So $q=ph_j$ (as $q\ne p^2,h$), $k=ph_{3-j}$, and $\{p+h_j,p+h_{3-j}\}=\{2p,h_1+h_2\}$ forces $h_{3-j}=p$ or $h_j=p$, i.e. $q=h$ or $q=p^2$. Contradiction.
- $f_1=\{p^2,p^2v\}$: $f_2$ consists of a pair and a group of three with content $p^4v$ and sums $\{2p,2p+v\}$. The only such families are $\{p^2,p^2v\}=f_1$ and $\{pv,p^3\}$, whose sums $\{p+v,3p\}$ differ from $\{2p,2p+v\}$ as $v\ne p$. Contradiction.

**(c) $A=\{g_1,g_1\}$** (case (R1) with $R=g_1^2g_2^\ell$, $g_1=ab$, $a=b$ allowed, $g_2\ne g_1$). The rank-3 elements covering $\{g_1,g_1\}$ are $\{g_1,g_1,m\}$, $\{ab,abv\}$ and $\langle aabb\rangle$.
- $f_1=\langle aabb\rangle$: as in (a), $f_2$ would be simple and equal to $f_1$.
- $f_1=\{g_1,g_1,h\}$: $f_2=\{g_1,g_2,k\}$ with $g_2+k=g_1+h$ and $\{\sigma g_2,\sigma k\}=\{\sigma g_1,\sigma h\}$. Two different pairs with equal sums have no common value. If $\sigma g_2=\sigma g_1$, then $g_2$ has no value of $g_1$, so $g_2\subseteq h$ and $g_2=h$; if $\sigma g_2=\sigma h$, then $g_2$ has no value of $h$, so $g_2\subseteq g_1$ and $g_2=g_1$. Both are excluded.
- $f_1=\{ab,abv\}$ with $h\in\{av,bv\}$: $f_2$ has two members, content $a^2b^2v$, sums $\{a+b,a+b+v\}$, and covers $\{g_1,g_2\}$. $f_2=\{ab,T\}$ forces $T=abv$ and $f_2=f_1$. So $f_2=\{g_2,T\}$ with $ab\subset T$, $T=abw$, $g_2+w=abv$, $g_2\in\{av,bv\}$. For $g_2=av$ ($w=b$) the sums are $\{a+v,a+2b\}$, which equals $\{a+b,a+b+v\}$ only if $v=b$ (then $g_2=g_1$) or $b=0$; symmetrically for $g_2=bv$. Contradiction.

Every row is excluded, so $z=z_R$ is a realization of $y'$ with $\partial z_R=\alpha(\partial R)$. Different realizations have different lower covers (Lemma 3.2, as realizations are non-simple), so $R\mapsto z_R$ is injective, and $\alpha$ maps the collection $\{\partial R\}$ injectively into $\{\partial R'\}$. The second half of (H′) gives the same for $\alpha^{-1}$. The collections are finite, so $\alpha$ maps one onto the other, and Theorem 9.41(3) of [P6] extends $\alpha$. $\square$

## 4. Theorem C: a partition exists in normal form

**Theorem C.** Let $R\in U$ be in normal form, with at least two members and $\operatorname{rk}R=r\ge5$. Then every order isomorphism $\gamma:{\downarrow}R\setminus\{R\}\to J$ onto a down-closed $J\subseteq U$ admits a partition $R=A_0\uplus B_0$ satisfying (A) of Lemma A.

Throughout this section, *member* means a member of $R$ (with multiplicity: two equal members are two members), $g,h,k$ denote atoms (pairs), and $x<R$ is *bad* if $x$ is not simple and $\gamma x$ is simple. For $x<R$, $\gamma$ restricts to an isomorphism ${\downarrow}x\to{\downarrow}\gamma x$, so it preserves covers, the atoms below an element, and numbers of lower covers.

### 4.1 Reduction to three kinds of bad elements

**Lemma A′.** Let $R=A_0\uplus B_0$. If (A) fails, then some $x=a\uplus b$ with nonempty $a\le A_0$, $b\le B_0$ is bad and has one of the forms
- (E1) $x=\{g,h\}$ with $g\ne h$, $a=\{g\}$, $b=\{h\}$ (or the reverse), and $\gamma x=\langle u^2v\rangle$;
- (E2) $x=\{g,g\}$, $a=b=\{g\}$, and $\gamma x=\langle u^3\rangle$;
- (E3) $x=\{aaa,aa\}$ for a colour $a$, with $aaa$ inside a member on one side and $aa$ inside a member on the other side, and $\gamma x=\langle u^4\rangle$.

*Proof.* Take a bad $x=a\uplus b$ as in (A) of minimal rank. Every lower cover of $x$ is $a'\uplus b$ or $a\uplus b'$ (Lemma 3.1), which either lies on one side or is again of the form in (A), of smaller rank, hence not bad. So, as in the proof of Lemma A (induction over the elements below $x$), $\gamma(a'\uplus b)=\gamma a'\uplus\gamma b$ for all of them, and $\mathrm{LC}(\gamma x)=\mathrm{LC}(\gamma a\uplus\gamma b)$. As $\gamma x$ is simple and $\gamma a\uplus\gamma b$ is not, $(\gamma x,\gamma a\uplus\gamma b)$ is one of the twin pairs of Lemma 3.3(iv).
- If $\operatorname{rk}x=2$, $a,b$ are atoms; $\gamma x=\langle u^2v\rangle$ with $\gamma a\ne\gamma b$, or $\gamma x=\langle u^3\rangle$ with $\gamma a=\gamma b$, i.e. $a=b$.
- If $\operatorname{rk}x=3$, then $\{\gamma a,\gamma b\}=\{\langle u^3\rangle,\{u^2\}\}$, say $\gamma a=\langle u^3\rangle$, $\gamma b=\{u^2\}$. ${\downarrow}\langle u^3\rangle$ is a chain of length 2 with the atom $u^2$, so $a=\langle aaa\rangle$ (whose only atom is $aa$; then $b=\gamma^{-1}(u^2)=aa$), or $a=\{g,g\}$ with $\gamma g=u^2$, so $b=g$ and $x=\{g,g,g\}$, which has one lower cover while $\langle u^4\rangle$ has two. $\square$

Let $\Gamma$ be the graph whose vertices are the members, with an edge $K$–$K'$ ($K\ne K'$) whenever some bad element of the forms E1–E3 decomposes with $a$ inside $K$ and $b$ inside $K'$. By Lemma A′, if $\Gamma$ is disconnected, the union of the members of one component is an $A_0$ satisfying (A). **We show that $\Gamma$ is a matching, and that it has no edge if $R$ has two members.** This proves Theorem C.

### 4.2 Lemmas by hand

The elements of rank 3 of $U$ and their numbers of lower covers are: $\langle u^4\rangle$: 2; $\langle u^3v\rangle$: 3; $\langle u^2v^2\rangle$: 4; $\langle u^2vw\rangle$: 5; $\langle uvwt\rangle$: 7; $\{T,m\}$ with $|T|=3$, $|m|=2$: $1+{}$(number of different values of $T$); three pairs: 1, 2 or 3. We use this list repeatedly. All elements in this subsection have rank $3<r$.

**Lemma M.** If $\{g,h\}$ is bad and $g\ne h$, then $\{g,g,h\}\not\le R$ and $\{g,h,h\}\not\le R$.

*Proof.* $\{g,g,h\}$ has exactly two lower covers, $\{g,g\}$ and $\{g,h\}$, so $\gamma\{g,g,h\}$ covers $\langle u^2v\rangle$ and has exactly two lower covers. The elements covering $\langle u^2v\rangle$ are $\langle u^3v\rangle$ (three lower covers), $\langle u^2v^2\rangle$ (four), $\langle u^2vw\rangle$ (five) and $\{u^2v,m\}$ (three: $\langle u^2v\rangle$, $\{u^2,m\}$, $\{uv,m\}$). Symmetrically for $\{g,h,h\}$. $\square$

**Lemma T.** If $g,h,k$ are three different atoms with $\{g,h,k\}\le R$, at most one of $\{g,h\},\{g,k\},\{h,k\}$ is bad.

*Proof.* $Z=\gamma\{g,h,k\}$ has three lower covers. If $Z$ is simple, it is $\langle u^3v\rangle$, whose simple lower covers are $\langle u^3\rangle$ and $\langle u^2v\rangle$; but $\langle u^3\rangle$ covers one atom, while each of the three lower covers of $\{g,h,k\}$ covers two. If $Z=\{T,m\}$, its only simple lower cover is $\langle T\rangle$; three pairs have none. $\square$

**Lemma D (two copies).** If $\{g,g\}$ is bad, then $\{g,g,g\}\not\le R$, and for every atom $k\ne g$ with $\{g,g,k\}\le R$, $\{g,k\}$ is not bad.

*Proof.* $\{g,g,g\}$ has the single lower cover $\{g,g\}$, but each element covering $\langle u^3\rangle$ ($\langle u^4\rangle$, $\langle u^3v\rangle$, $\{u^3,m\}$) has at least two. The second claim is Lemma M. $\square$

**Lemma V.** Let $\{g,h\}$ be bad with $g\ne h$, let $g$ lie in a member $C\supseteq aab$ with $g\in\{aa,ab\}$, let $g'$ be the other one of $aa,ab$, and let $h$ lie in a member other than $C$. Then $\{aab,h\}$ and $\{g,g',h\}$ are not both $\le R$.

*Proof.* If $h=g'$, then $\{g,g',h\}=\{g,h,h\}\not\le R$ by Lemma M. So let $g,g',h$ be three different atoms, and suppose both elements are $\le R$. Put $G=\gamma\{g,h\}=\langle u^2v\rangle$. Both elements have three lower covers, one of which is $\{g,h\}$, and every one of their lower covers has two atoms below it. Of the elements covering $G$ with three lower covers ($\langle u^3v\rangle$ and $\{G,m\}$), $\langle u^3v\rangle$ has the lower cover $\langle u^3\rangle$ with one atom below it. So both images are of the form $\{G,m\}$, whose atoms are $u^2,uv,m$. Each element has the three atoms $g,g',h$ below it, and $\{\gamma g,\gamma h\}=\{u^2,uv\}$, so $m=\gamma g'$ in both cases. The two images coincide, contradicting injectivity. $\square$

**Lemma S (an E1 lemma).** Let $T$ be a group of size three contained in a member $C_i$, let $g\subset T$, let $h$ lie in a member $C_j\ne C_i$, let $g\ne h$, and suppose $\{g,h\}$ is bad. Then $T$ has shape $(2,1)$.

*Proof.* $E=\{T,h\}\le R$ has rank 3. Its lower covers are $\langle T\rangle$ and $\{t,h\}$ for the $n_2\in\{1,2,3\}$ different pairs $t\subset T$. $Z=\gamma E$ has $1+n_2$ lower covers, among them the simple element $\gamma\{g,h\}$ of rank 2, which covers the two different atoms $\gamma g,\gamma h$. Also ${\downarrow}\gamma\langle T\rangle\cong{\downarrow}\langle T\rangle$.
- If $T=aaa$ ($n_2=1$): $Z$ has two lower covers, one of them simple, so $Z$ is $\langle u^4\rangle$ or $\{w^3,m\}$ (three pairs have no simple lower cover). Its simple lower cover of rank 2 is $\langle u^3\rangle$ or $\langle w^3\rangle$, which covers only one atom. Contradiction.
- If $T$ has three different values ($n_2=3$): $Z$ has four lower covers and a simple one, so it is $\langle u^2v^2\rangle$ or $\{G,m\}$ with $G$ of three different values. For $\{G,m\}$ the only simple lower cover is $\langle G\rangle=\gamma\{g,h\}$, so $\gamma\langle T\rangle$ is one of the other lower covers $\{t',m\}$, which has at most two atoms below it, while $\langle T\rangle$ has three. For $\langle u^2v^2\rangle$ no lower cover has three atoms below it.

So $n_2=2$. $\square$

*Remark.* The hypothesis $g\ne h$ is necessary. For $R=\{aaa,aa,bb,bb\}$ (rank 5, in normal form) there is an isomorphism $\gamma$ of ${\downarrow}R\setminus\{R\}$ onto a down-closed subset of $U$ with $\gamma\{aa,aa\}$ simple, where one $aa$ lies in $aaa$ and the other is the member $aa$; it is the automorphism of the component ${\downarrow}\{aaa,aa\}$ exchanging $\langle aaa\rangle$ and $\{aa,aa\}$, times the identity. This is an E2 situation, treated by Lemmas D and P2. (Checked also by `finite_checks.py`.)

### 4.3 Lemmas using the finite statements (C1)–(C4)

The statements (C1)–(C4) below are proved by hand in [`handrank4.md`](handrank4.md), Theorem 3.4. That proof uses Lemmas S and V of Section 4.2 and nothing from this section.

For a family $y$, say that $x<y$ *can be simple in $y$* if some order isomorphism of ${\downarrow}y$ onto a down-closed subset of $U$ maps $x$ to a simple element, and that $x$ *can be simple in the proper part of $y$* if some order isomorphism of ${\downarrow}y\setminus\{y\}$ onto a down-closed subset does. If $x$ is bad and $x<y\le R$, then $x$ can be simple in the proper part of $y$ (restrict $\gamma$), and if moreover $y<R$, it can be simple in $y$. Being simple in $y$ implies being simple in the proper part. Colours are named $a,b,c,\ldots$; each statement is meant up to renaming colours.

- **(C1)** For each group $Q\in\{aaaa,aaab,aabb,aabc,abcd\}$ and each pair $h$ with colours among $a,\ldots,f$, no family $\{g,h\}$ with $g\ne h$ can be simple in the proper part of $\{Q,h\}$.
- **(C2)** The following elements cannot be simple in the following families $y$ (all of rank 4):
  - $\{aa,aa\}$ in $\{aab,aac\}$, $\{aab,aab\}$, $\{aaa,aab\}$, $\{aa,aabb\}$, $\{aa,aabc\}$, $\{aa,aaaa\}$;
  - $\{ab,ab\}$ in $\{T_1,T_2\}$ for $T_1,T_2\in\{aab,abb,abc,abd\}$ (up to renaming: $\{aab,aab\}$, $\{aab,abb\}$, $\{aab,abc\}$, $\{abc,abc\}$ and **$\{abc,abd\}$**), in $\{ab,abc,F\}$ for every pair $F$ (colours among $a,\ldots,e$), in $\{ab,aabb\}$, and in $\{ab,abcx\}$ for $x\in\{a,b,c,d\}$;
  - $\{aaa,aa\}$ in $\{aaa,aaa\}$, $\{aaa,aab\}$ and $\{aaa,aa,aa\}$.
- **(C3)** In the proper part of $y$: for $y=\{aa,ab,aab\}$, $\{aa,aa\}$ and $\{ab,ab\}$ are never simple at the same time; for $y=\{aa,ab,aaab\}$, $\{ab,ab\}$ is never simple; for $y=\{aa,bb,aaabbb\}$, neither $\{aaa,aa\}$ nor $\{bbb,bb\}$ is ever simple; for $y=\{ab,aaaab\}$, $\{ab,ab\}$ is never simple.
- **(C4)** In the proper part of $y=\{aa,Q\}$ with $Q\in\{aaaab,aaabb,aaabc\}$, $\{aaa,aa\}$ is never simple.

(C3) and (C4) are about proper parts because they are applied also when $y=R$. In (C2) the families are always strictly below $R$ (rank $4<r$).

**Lemma L (large members).** If $g$ lies in a member $C$ with $|C|\ge4$, $h$ in another member, and $g\ne h$, then $\{g,h\}$ is not bad.

*Proof.* Choose a subgroup $Q\subseteq C$ with $|Q|=4$ and $g\subseteq Q$. Then $\{Q,h\}\le R$ has rank 4, and $\{g,h\}$ would be simple in its proper part, against (C1) (after renaming, $Q$ is in the list and $h$ has colours among $a,\ldots,f$). $\square$

**Lemma P2 (twice the same atom).** Let $\{g,g\}$ be bad, with the two copies of $g$ inside two different members $K_1,K_2$. Then no third member contains $g$, neither $K_i$ contains $g$ twice (both by Lemma D, since otherwise $\{g,g,g\}\le R$), and, up to the order of $K_1,K_2$:
- if $g=aa$: $K_1=K_2=aaa$, or $K_1=aa$ and $K_2\in\{aa,aaa,aab,aaab\}$ ($b\ne a$);
- if $g=ab$ ($a\ne b$): $K_1=ab$ and $K_2\in\{ab\}\cup\{a^kb,ab^k:k\ge2\}$.

*Proof.* For subgroups $T_i\subseteq K_i$ containing $g$ and pairs $F$ inside other members, every family $y=\{T_1,T_2\}\uplus F$ of rank 4 is $<R$ and contains $\{g,g\}$, so $\{g,g\}$ can be simple in $y$.

*$g=aa$.* If both $K_i$ properly contain $aa$, each contains a group $aax_i$. By (C2) the pairs $(aab,aac)$, $(aab,aab)$, $(aaa,aab)$ are excluded, so every group $aax$ in $K_1$ or $K_2$ is $aaa$: both $K_i$ are powers of $a$ of size at least 3, and of size exactly 3 since four $a$ would contain $aa$ twice. So $K_1=K_2=aaa$. If $K_1=aa$, the groups $aaaa$, $aabb$, $aabc$ in $K_2$ are excluded by (C2), so every subgroup of size 4 of $K_2$ containing $aa$ is $aaab$. If $|K_2|\ge5$, the at least three values of $K_2$ outside one $aa$ would all have to pair up to $\{a,b\}$, which is impossible; so $K_2\in\{aa,aaa,aab,aaab\}$.

*$g=ab$.* If both $K_i$ properly contain $ab$, each contains a group $abx_i$ with $abx_i\in\{aab,abb,abc,abd\}$ up to renaming; all these combinations are excluded by (C2), including $\{abc,abd\}$. So, say, $K_1=ab$. If $K_2$ has a colour $c\notin\{a,b\}$: when $|K_2|\ge4$, $K_2$ contains a group $abcx$, excluded by (C2); when $K_2=abc$, $R=\{ab,abc,\ldots\}$ has rank at least 5, so there is a third member, which contains a pair $F$, and $\{ab,abc,F\}$ is excluded by (C2). So $K_2$ has only the colours $a,b$ and contains $ab$ once; $aabb\subseteq K_2$ is excluded by (C2) (and by Lemma D). Hence $K_2=a^kb$ or $ab^k$ with $k\ge1$. $\square$

**Lemma P3 ($\{aaa,aa\}$).** Let $\{aaa,aa\}$ be bad, with $aaa$ inside a member $K$ and $aa$ inside another member $K'$. Then $K$ is the only member containing $aaa$, $K'=aa$ is a pair, and no member other than $K,K'$ contains $aa$.

*Proof.* By (C2): a second member containing $aaa$ gives $\{aaa,aaa\}\le R$; a member other than $K$ containing $aab$ ($b\ne a$) gives $\{aaa,aab\}\le R$; so every member other than $K$ that contains $aa$ is the pair $aa$, and two of them give $\{aaa,aa,aa\}\le R$. In each case $\{aaa,aa\}$ could be simple in a family of rank 4 below $R$. $\square$

### 4.4 $\Gamma$ is a matching

**Lemma W (adjacency).** Let $C=aab$ be a member, and let $\{g,h\}$ be bad with $g\in\{aa,ab\}$, $g\ne h$, $g\subset C$ and $h$ inside a member $C_j\ne C$. Then $C_j$ is the only member adjacent to $C$, and every E1 edge at $C$ goes to $C_j$.

*Proof.* $R$ is in normal form, so by rule (2) $C$ is adjacent to some member. Let $C'\ne C$ be adjacent to $C$; they share $aa$ or $ab$, say $p$. If $C'\ne C_j$: for $p=g$, $\{g,g,h\}\le R$ contradicts Lemma M; for $p=g'$, $\{aab,h\}\le R$ and $\{g,g',h\}\le R$ contradict Lemma V. So $C'=C_j$. For another E1 edge at $C$, given by a bad $\{g_1,h_1\}$ with $g_1\subset C$ and $h_1$ in $C_k$, the same argument shows that $C_k$ is the only member adjacent to $C$, so $C_k=C_j$. $\square$

Now count the neighbours of each member in $\Gamma$.
- *A pair member $P=\{g\}$.* Two E1 edges to $C\ne C'$, with $h\subseteq C$, $h'\subseteq C'$: then $\{g,h,h'\}\le R$, against Lemma T if $h\ne h'$, and Lemma M if $h=h'$. An E1 edge to $C$ and an E2 edge (bad $\{g,g\}$, second copy in $K_2\ne C$): $\{g,g,h\}\le R$, against Lemma M. An E1 edge to $C$ and an E3 edge ($g=aa$, $aaa$ inside $K\ne C$): $\{aa,aa,h\}\le R$ ($aa$ from $P$ and from $K$), against Lemma M. An E2 and an E3 edge: by Lemma P3 the second copy of $aa$ lies in $K$. Two E2 edges: Lemma P2 (no third member contains $g$). Two E3 edges: Lemma P3. So $P$ has at most one neighbour.
- *A member $C$ of shape $(2,1)$, $C=aab$.* E3 needs $aaa\subseteq C$: none. Its E2 partners are pair members $aa$ or $ab$ (Lemma P2), and these are adjacent to $C$. If $C$ has an E1 edge, Lemma W makes all neighbours equal. Otherwise two different neighbours are the pair members $aa$ and $ab$ with $\{aa,aa\}$ and $\{ab,ab\}$ both bad; then $\{aa,ab,aab\}\le R$ has rank $4<r$, against (C3).
- *A member $abc$.* No E1 (Lemma S), no E2 (Lemma P2), no E3.
- *A member $aaa$.* No E1 (Lemma S). E2 partners: a pair $aa$ or another member $aaa$ (Lemma P2); E3 partners: a pair $aa$ (Lemma P3). Two different partners would give a third member containing $aa$ (against Lemma D for E2, Lemma P3 for E3), or a second member containing $aaa$ (against Lemma P3).
- *A member $M$ with $|M|\ge4$.* No E1 (Lemma L). By Lemmas P2 and P3, every E2 or E3 partner is a pair member $g\subset M$: for E2, $g=aa$ and $M=aaab$, or $g=ab$ and $M\in\{a^kb,ab^k\}$; for E3, $g=aa$ with $aaa\subseteq M$. Suppose $M$ has two different partners $P_1,P_2$.
  - *Same atom.* Two E2 partners $g$: three members contain $g$, against Lemma D. Two E3 partners $aa$: against Lemma P3. An E2 partner and an E3 partner, both $aa$, at different members: the E2 partner is a member other than $M$ and the E3 partner containing $aa$, against Lemma P3.
  - *Different atoms $g_1\ne g_2$.* An E2 partner $ab$ forces $M$ to have only the colours $a,b$ with one of them once; with a second partner $aa$ (E2 or E3) this gives $aaab\subseteq M$, and a second partner $ac$, $bc$ or $cc$ ($c\notin\{a,b\}$) is impossible. Two partners $aa$ and $bb$ ($a\ne b$) cannot both be E2 ($M=aaab$ contains no $bb$) and cannot be E2 and E3 ($M=aaab$ contains no $bbb$); so both are E3 and $aaabbb\subseteq M$. (Partners $bb$ and $ab$ with $M=ab^k$ are the same up to renaming.) So $\{aa,ab,aaab\}\le R$ with $\{ab,ab\}$ bad, or $\{aa,bb,aaabbb\}\le R$ with $\{aaa,aa\}$ bad, against (C3) (restrict $\gamma$ when the family is $<R$; when it equals $R$, (C3) applies to $\gamma$ itself).

So every member has at most one neighbour, and $\Gamma$ is a matching. If $R$ has at least three members, $\Gamma$ is disconnected.

### 4.5 Two members

Let $R=\{K_1,K_2\}$, $r\ge5$.
- E1: by Lemmas L and S both members have size 2 or shape $(2,1)$, so $r\le4$.
- E2 with $g=aa$: by Lemma P2, $r\le4$. E2 with $g=ab$: $R=\{ab,a^kb\}$ (or $ab^k$) with $k\ge4$; then $\{ab,aaaab\}\le R$, against (C3).
- E3: by Lemma P3, $R=\{aa,K\}$ with $aaa\subseteq K$ and $|K|=r\ge5$. Take a subgroup $Q\subseteq K$ with $|Q|=5$ and $aaa\subseteq Q$. If $Q=a^5$, then $\{aaa,aa,aa\}\le R$, against (C2). Otherwise $Q\in\{aaaab,aaabb,aaabc\}$ and $\{aa,Q\}\le R$, against (C4); when $r=5$ this family is $R$ itself, which is why (C4) is stated for the proper part.

So $\Gamma$ has no edge, and $\{K_1\}\mid\{K_2\}$ is a partition. This completes the proof of Theorem C. $\square$

## 5. Proof of Theorem 1 and Corollary 2

*Proof of Theorem 1.* By Theorem B it suffices to give, for every realization $R$ of $y$, an element $z\in U$ with $\mathrm{LC}(z)=\gamma_R(\partial R)$, and likewise for $y'$ and $\alpha^{-1}$. If $|y|=1$, the proof of Theorem B does not use (H′). If $|y|\ge2$, $R$ has at least two members (F1), and so has $N(R)$, which is in normal form and has rank $r$. Let $\theta:{\downarrow}N(R)\to{\downarrow}R$ be an isomorphism (Proposition 5.5 of [P5]); it maps $N(R)$ to $R$ and $\partial N(R)$ onto $\partial R$. Then $\tilde\gamma=\gamma_R\circ\theta$ is an order isomorphism of ${\downarrow}N(R)\setminus\{N(R)\}$ onto $J_R$. Theorem C gives a partition of $N(R)$ satisfying (A) for $\tilde\gamma$, and Lemma A gives $z$ with $\mathrm{LC}(z)=\tilde\gamma(\partial N(R))=\gamma_R(\partial R)$. The same argument applies to $y'$ and $\alpha^{-1}$. $\square$

*Proof of Corollary 2.* Induction on the rank $r$. Rank 0 is trivial, and for $1\le r\le4$ the statement is Proposition 1.1 ($r\le3$) and Theorem 4.1 ($r=4$) of [`handrank4.md`](handrank4.md). Let $r\ge5$ and let $\beta:[W,y]\to[W',y']$ preserve the marks. For a coatom $x$ of $[W,y]$, Proposition 9.40 gives reduced sum-free pairs of rank $r-1$ whose intervals are $[W,x]$ and $[W',\beta x]$ and whose diagrams are the parts of $\mathcal Q(W,y)$ and $\mathcal Q(W',y')$ over these intervals. An element $t$ of rank three of $[W,x]$ has the same lower interval and the same diagram over it in both descriptions, so its mark (defined by the smaller branch of that diagram) is the same; hence the restriction of $\beta$ preserves the marks, and by induction it lifts. Lifts are unique (Theorem 9.41(2)), so the lifts for different coatoms agree on overlaps, and by Theorem 9.41(3) $\beta$ has a lift over the proper part. By Theorem 1 it extends to the whole diagrams. $\square$

## 6. The finite computations (corroboration; not used in the proof)

The program `finite_checks.py` (Python, standard library only, about one second) checks (C1)–(C4) and two controls. For a given family $y$ it enumerates all order isomorphisms of ${\downarrow}y$, or of ${\downarrow}y\setminus\{y\}$, onto down-closed subsets of $U$, up to renaming the colours of the image:
- The non-empty elements of the source are processed in an order in which every element comes after its lower covers and after all atoms below it.
- An atom is sent to a pair of colours already used, of one used and one new colour, or of two new colours (equal or different), new colours being numbered in order of appearance.
- An element $f$ of rank at least 2 is sent to an unused $z$ with $\mathrm{LC}(z)=\gamma(\mathrm{LC}f)$ as sets. Such $z$ covers $\gamma f'$ for any lower cover $f'$ of $f$, so it is found among the upper covers of one of them.

This is exactly the set of such isomorphisms: equality of the sets of lower covers at every element makes $\gamma$ an isomorphism onto a down-closed set (as in the last step of Lemma A), and conversely every such isomorphism has this property.

**No bound on the colours of the image.** Atoms may always take new colours, so the image may use any number of colours. Above rank one no new colour is needed: every colour of $z$ lies in a pair inside a member of $z$, hence in an atom below $z$, and these atoms are images of atoms already processed. So the enumeration is complete without any bound.

**Why the letters $a,\ldots,f$ suffice on the source side.** Up to renaming, a group of size four is one of $aaaa,aaab,aabb,aabc,abcd$, and a pair added to it uses at most two further colours (C1). In (C2) a pair $F$ added to $\{ab,abc\}$ uses at most two colours besides $a,b,c$, so $a,\ldots,e$ cover all cases; the other families are listed completely. Each case used in Section 4 is a renaming of a listed family.

**What is checked.**
- Controls: the twins of Lemma 3.3(iv) are found ($\{aa,ab\}$, $\{aa,aa\}$, $\{aa,aaa\}$ can be simple in suitable families), and $\{aa,aa\}$ can be simple in the proper part of $\{aaa,aa,bb,bb\}$ (the remark after Lemma S).
- (C1) on 105 families (proper parts); (C2) on 33 families (whole down-sets); (C3) and (C4) on proper parts.
- Every expected result is an `assert`; the run ends with `ALL CHECKS PASSED`.

## 7. Dependencies

- [P5] (the paper on lower intervals): the packing model $U$; Lemmas 3.1, 3.2, 3.3(iv); the normal form (Definition 1.0′), Theorem 5.2, Lemma 5.3 and Proposition 5.5; gluings (Definition 1.0) and their local description; Theorems 1.1, 1.2 (which uses a finite computation of [P5]) and 2.2.
- [P6] (the paper on general intervals): Definition 2.4, Lemma 2.5, Theorem 4.1 with Corollary 4.2 (for $n=4,5,6$ by hand in [`handrank4.md`](handrank4.md), 3.2), Proposition 9.40, Theorem 9.41.
- [`handrank4.md`](handrank4.md): Proposition 1.1 and Theorem 4.1 (rank at most four), Theorem 3.3 and Theorem 3.4. It uses Lemmas A, A′, M, T, D, V, S, W of this text, whose proofs do not depend on it.
- [R13] (the referee report cited in [P6] for Theorem 9.46), Section 3: Lemma N.
- The finite statements (C1)–(C4) of Section 4.3, proved in [`handrank4.md`](handrank4.md), 3.3 (also checked by `finite_checks.py`).

No catalogue of intervals or of their isomorphisms is used.

## References

- [P5] *Intervals in the factorization posets: products, gluing, and the classification of isomorphic lower intervals* (the companion paper on lower intervals).
- [P6] *General intervals of the factorization posets: a sufficient condition, one block against several, and a conjecture*, `paper.md`, version 21; the results used here are in version 20.
- [R13] `../../reviews/ANS-323-codex-lifting-theorem.md` (its Section 3: the classification of the families with all lower covers in $D'$ that are not in $D'$).
