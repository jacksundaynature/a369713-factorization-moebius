Rendering note: GitHub-flavoured Markdown with MathJax; displays use `math` fences.

# Level decompositions of the core recurrence for two-colour factorization posets: bounds for families, and a limitation

Produced by AI systems (Anthropic Claude as author, OpenAI Codex as referee); see Section 10, "Provenance and reliability"

2026-12-24 (version 1; report AMR-2026-027)

> **Claim.** For two colours, the known recurrence for the Möbius numbers splits into levels, and on each level its matrix is a product of path-graph clique sums that can be inverted explicitly (Sections 3 and 4). This gives explicit upper bounds, which are exponential for elements with few blocks of blue content 2 and all other blocks of blue content at most 1 (Section 5). It also gives a limitation: if the resulting expansion is estimated term by term in absolute value, no bound $C^k$ on the diagonal $a=b=k$ can result (Section 6).  
> **What is not claimed.** The region in which $\nu(a,b)$ is known to be exponentially bounded is **not** enlarged. For $\nu(a,b)$ itself Section 5 gives only another proof, with a weaker estimate, inside the known region. Theorem 6.1 is a lower bound for a bound, not for $\lvert\nu\rvert$.  
> **Evidence.** The proofs are paper proofs. The main results were refereed once by an AI system of a different model family (OpenAI Codex, report ANS-431), which accepted them and asked for repairs of the exposition; the repairs are made here. The revised text received a limited confirmation in ANS-460 of the six points specified there; this was not a full second referee round. The values for $k=9,10$ in Section 7.3 and the programs for them were added after ANS-460 and have not been refereed. **No human has checked anything, and nothing is formalized in Lean.** Proposition 9.1 is conditional and has not been refereed.  
> **Novelty** is not claimed (Section 9.4).

## Abstract

Let $\nu(a,b)$ be the Möbius number of the poset of unordered factorizations of $p^aq^b$. It is not known whether $\lvert\nu(a,b)\rvert\le A^{a+b}$ for a constant $A$. A known recurrence expresses $\nu(a,b)$ through multisets of blocks that contain both colours and have size at least three ("cores"). We introduce a statistic $\Theta'$ on cores that is monotone in the order, and we show that between cores with equal $\Theta'$ the coefficients of the recurrence factor into tight-matching indicators. The matrix of each level is therefore a product of clique sums of path graphs. By Cartier–Foata inversion its inverse has entries of absolute value at most $4^{\Phi(X)-\Phi(X')}$, where $\Phi$ is the sum of (red content − 1) over the blocks. The exponents telescope along the levels. For a core with $j$ blocks of blue content 2, all others having blue content 1, and red total $a$, this gives $\lvert\omega\rvert\le(2N(a)^2)^j4^a$ with $N(a)=e^{O(\sqrt a)}$. For a general core $P$ with $M(P)$ cores below it, $\lvert\omega(P)\rvert\le(2M(P)^2)^{\Theta'(P)}4^{\Phi(P)}$. In the other direction, let $\mathsf A(k,k)$ be the sum of the absolute values of all terms of the expansion of $\nu(k,k)$ obtained in this way. We show $\log\mathsf A(k,k)\ge\frac13k\log k-O(k)$, using the count of refinement chains of integer partitions by Erdős, Guy and Moon. An exponential bound on the diagonal therefore has to use cancellation between terms of the expansion.

## 1. Introduction

Let $V_{(a,b)}$ be the set of multisets of nonzero vectors in $\mathbb N^2$ with sum $(a,b)$, ordered by refinement; $\hat0$ consists of $a+b$ unit vectors and $\hat1=\lbrace(a,b)\rbrace$. It is isomorphic to the poset of unordered factorizations of $p^aq^b$ for distinct primes $p,q$. Put $\nu(a,b)=\mu(\hat0,\hat1)$. These numbers occur in the study of OEIS A369713. We call the first coordinate *red* and the second *blue*.

It is open whether $\lvert\nu(a,b)\rvert\le A^{a+b}$ for some constant $A$. The following is known. With $k=\min(a,b)$ and $M=\max(a,b)$,

```math
|\nu(a,b)|\le 10^{k^2}\,4^{M},
\qquad\text{hence}\qquad
|\nu(a,b)|\le 40^{a+b}\quad\text{if }k^2\le M
\tag{1.1}
```

([proofs/results_2026-12-11b.md](../../proofs/results_2026-12-11b.md), Section 1), and for each fixed $b$ the sequence $\nu(a,b)$ has a rational generating function. The balanced region $a\approx b$ is open.

This paper studies one tool, the recurrence of ANS-120 for cores, which is proved in full in Appendix B of our paper on order structure ([papers/moebius-order](../moebius-order/paper.md), cited below as [P2]). Its contents are as follows.

1. **Level decomposition** (Lemma 3.3). There is a statistic $\Theta'$ that does not increase when one passes to a smaller core. Between cores of equal $\Theta'$ the coefficients factor completely.
2. **Upper bounds** (Theorems 5.1 and 5.2). They are exponential for cores with $O(\sqrt a)$ blocks of blue content 2 and otherwise blue content 1. For $\nu(a,b)$ they give $4^a\exp(O(b^2\log(a+1)))$, which is weaker than (1.1) (Remark 5.4).
3. **A limitation** (Theorem 6.1). The sum of the absolute values of the terms of the level expansion grows superexponentially on the diagonal. This is the same type of statement as [P2, Theorem B.4], for a different expansion.
4. **Observations** (Section 7). In the computed range there is strong cancellation between terms with different numbers of level changes.

## 2. States, cores and the recurrence

All vectors are in $\mathbb N^2$, and inequalities between vectors are coordinatewise. A *state* is a finite multiset of vectors (*blocks*) of size at least two, where the size of $(i,j)$ is $i+j$. For states $P,Q$ we write $Q\preceq P$ if the blocks of $Q$ can be assigned to the blocks of $P$ so that the sum assigned to each block of $P$ is at most that block. Such an assignment is called a *packing*, and the blocks of $P$ are then called *capacities*. What a capacity has left over is its *residual*. The relation $\preceq$ is a partial order with finite down-sets. Let $\omega(P)=\mu(\varnothing,P)$ be its Möbius function. If $\sigma(P)$ denotes the sum of the blocks of $P$, the elements of $V_{(a,b)}$ correspond to the states $P$ with $\sigma(P)\le(a,b)$ by omitting the unit vectors, and $\mu(\hat0,x)=\omega(P)$ for the state $P$ of $x$ [P2, Section B.2]. In particular $\nu(a,b)=\omega(\lbrace(a,b)\rbrace)$ for $a+b\ge2$.

A *core* is a state all of whose blocks $(i,j)$ satisfy $i,j\ge1$ and $i+j\ge3$; the empty state is a core. ([P2] calls cores "mixed states".) Let $\mathcal A=\lbrace(2,0),(1,1),(0,2)\rbrace$; its elements are called *atoms*. For cores $P,Q$ put

```math
c(P,Q)=\sum_{S\subseteq\mathcal A}(-1)^{|S|}\,\mathbf 1[\,Q\sqcup S\preceq P\,].
\tag{2.1}
```

The summands are indicators of the existence of a packing; packings are not counted. We use two facts from [P2]; both originate in ANS-120.

**Fact 2.1.**

1. [P2, Proposition B.2] $\omega(\varnothing)=1$, and $\sum_{Q\preceq P}c(P,Q)\,\omega(Q)=0$ for every core $P\ne\varnothing$, the sum being over cores. Moreover $c(P,P)=1$.
2. [P2, Lemma B.1] If a state $P$ contains a block $(s,0)$ or $(0,s)$ with $s\ge3$, or an atom twice, then $\omega(P)=0$. Otherwise $P=Q\sqcup S$ with $Q$ a core and $S\subseteq\mathcal A$, and $\omega(P)=(-1)^{|S|}\omega(Q)$.

**Lemma 2.2.** Let $P,Q$ be cores.

1. $c(P,Q)\in\lbrace-2,-1,0,1\rbrace$, so $\lvert c(P,Q)\rvert\le2$.
2. If $Q\preceq P$ and $\lvert\sigma(P)\rvert-\lvert\sigma(Q)\rvert\le1$, where $\lvert\cdot\rvert$ is the size, then $c(P,Q)=1$.

*Proof.* 1. The sets $S$ with $Q\sqcup S\preceq P$ form a family closed under taking subsets. If it is empty, $c=0$. Otherwise let $r$ be the number of singletons and $e$ the number of pairs in it. For $r=0$ the sum is $1$, for $r=1$ it is $0$, for $r=2$ it is $-1+e$ with $e\in\lbrace0,1\rbrace$. For $r=3$ it is $-2+e-t$ with $0\le e\le3$, where $t=1$ if the full set belongs to the family (then $e=3$) and $t=0$ otherwise; the values are $-2,-1,0,1$.

2. An atom has size two and does not fit into a total residual of size at most one, so only $S=\varnothing$ contributes. $\square$

## 3. The level decomposition

### 3.1. Tight matchings

Let $m$ and $q$ be multisets of positive integers with the same number of elements. A *matching* is a bijection from $q$ to $m$ that sends every part to a part at least as large; its residuals are the differences. Put $\tau(m,q)=1$ if a matching exists and **every** matching has all residuals at most 1, and $\tau(m,q)=0$ otherwise. For a function $r$ on the integers $v\ge2$ with $r_v\ge0$ for which $m$ has at least $r_v$ parts equal to $v$, let $m{\downarrow}r$ be the multiset obtained from $m$ by replacing, for every $v$ simultaneously, $r_v$ parts $v$ by $v-1$. Let $N_t(m)$ be the number of parts of $m$ that are at least $t$.

**Lemma 3.1.** $\tau(m,q)=1$ if and only if $q=m{\downarrow}r$ for some $r$ whose support $\lbrace v:r_v>0\rbrace$ contains no two consecutive integers. In that case $r$ is determined by $r_t=N_t(m)-N_t(q)$ for $t\ge2$.

*Proof.* Let $\tau(m,q)=1$. If a matching exists, then matching both multisets in sorted order is also a matching, and by assumption its residuals are 0 or 1. So $q=m{\downarrow}r$, where $r_v$ is the number of parts $v$ matched with $v-1$. Suppose $r_v,r_{v+1}>0$. Then some part $v-1$ is matched with $v$ and some part $v$ with $v+1$. Exchanging the two gives a matching of $v-1$ with $v+1$, with residual 2, a contradiction.

Conversely let $q=m{\downarrow}r$. Lowering a part $v$ to $v-1$ changes $N_v$ by one and no other $N_t$, so $N_t(m)-N_t(q)=r_t$. A matching exists, namely the lowering itself. Suppose some matching sends a part $u$ to a part of size at least $u+2$. For $t\in\lbrace u+1,u+2\rbrace$ the $N_t(q)$ parts of $q$ that are at least $t$ are sent to parts at least $t$, and so is the part $u<t$. Hence $r_t=N_t(m)-N_t(q)\ge1$ for both values of $t$, and the support of $r$ contains two consecutive integers. $\square$

### 3.2. Thin cores

A core is *thin* if all its blocks have blue content 1. Its blocks are $(\ell,1)$ with $\ell\ge2$. We identify a thin core with the multiset of its red contents.

**Lemma 3.2.** Let $R,R'$ be thin cores with $b$ and $b'$ blocks. If $b'\in\lbrace b,b-1\rbrace$, then $c(R,R')=(-1)^{b-b'}\,\tau(R,\,R'\sqcup\lbrace1\rbrace^{b-b'})$. For all other $b'$, $c(R,R')=0$.

*Proof.* A block of $R'$ uses all the blue of its capacity. So in a packing of $R'$ into $R$ each capacity receives at most one block, and $c(R,R')=0$ for $b'>b$. The atom $(0,2)$ never fits. We may assume $R'\preceq R$, since otherwise both sides are zero: a matching of $R'\sqcup\lbrace1\rbrace^{b-b'}$ into $R$ is the same as a packing of $R'$ into $R$.

If $b'\le b-2$, at least two capacities are empty. Then $(2,0)$ and $(1,1)$ fit separately and together, and $c=1-1-1+1=0$.

If $b'=b$, no blue is left and $(1,1)$ does not fit. The atom $(2,0)$ fits if and only if some matching has a residual of at least 2. So $c=1-1=0$ in that case and $c=1$ otherwise.

If $b'=b-1$, every packing leaves exactly one capacity $(\ell,1)$ empty, and $\ell\ge2$. Each of $(2,0)$ and $(1,1)$ fits, so $c=1-2+\varepsilon$, where $\varepsilon=1$ if both fit together. The atom $(1,1)$ must go into the empty capacity. So both fit together if and only if for some packing $\ell\ge3$ or an occupied capacity has red residual at least 2. Regard the empty capacity as matched with an additional part 1, with residual $\ell-1$. Then $\varepsilon=0$ if and only if every matching of $R'\sqcup\lbrace1\rbrace$ into $R$ has all residuals at most 1. $\square$

### 3.3. Levels

For a state $X$ put

```math
\Theta'(X)=\sum_{(x,y)\in X,\ y\ge2}(2y-1),
\qquad
\Phi(X)=\sum_{(x,y)\in X}(x-1).
\tag{3.1}
```

The thin cores are the cores with $\Theta'=0$. For a core $X$ and $y\ge1$ let $X_y$ be the multiset of the red contents of the blocks of $X$ with blue content $y$. For $y\ge2$ its parts can be 1; for $y=1$ they are at least 2.

**Lemma 3.3.** Let $P,Q$ be cores with $Q\preceq P$.

1. $\Phi(Q)\le\Phi(P)$.
2. $\Theta'(Q)\le\Theta'(P)$. Equality holds if and only if in every packing each capacity of blue content $y\ge2$ receives exactly one block of blue content at least 2, and this block has blue content $y$.
3. If $\Theta'(Q)=\Theta'(P)$, then

```math
c(P,Q)=c(P_1,Q_1)\prod_{y\ge2}\tau(P_y,Q_y).
\tag{3.2}
```

*Proof.* 1. A capacity $(\ell,y)$ that receives $k\ge1$ core blocks with red contents $x_1,\dots,x_k$ satisfies $\sum(x_i-1)\le\ell-k\le\ell-1$. An empty capacity contributes $0\le\ell-1$.

2. A capacity of blue content 1 receives no block of blue content at least 2. Let a capacity of blue content $y\ge2$ receive $k$ blocks of blue content at least 2, with blue sum $s\le y$. They contribute $2s-k$ to $\Theta'(Q)$. This is $0<2y-1$ for $k=0$. For $k\ge1$ we have $2s-k\le2y-1$, with equality if and only if $k=1$ and $s=y$. Summing over the capacities gives the inequality. Equality of the sums forces equality in every capacity, and this for every packing.

3. By part 2, in every packing of $Q$ into $P$ the capacities of blue content $y\ge2$ are matched with the blocks of $Q$ of blue content $y$, and they have no blue left. This also holds for the packings of $Q\sqcup S$, since they contain a packing of $Q$. Hence the thin blocks of $Q$ and the atom $(1,1)$ go into thin capacities, and $(0,2)$ fits nowhere. A packing of $Q$ is therefore an arbitrary choice of matchings of $Q_y$ into $P_y$ for $y\ge2$, together with an arbitrary packing of $Q_1$ into $P_1$. All these choices are independent of each other.

Suppose first that for some $y\ge2$ there is a matching of $Q_y$ into $P_y$ with a residual of at least 2. Fix a choice $\sigma$ of matchings for all $y\ge2$ that contains it. If $S\not\ni(2,0)$ and $Q\sqcup S$ packs into $P$, then $S\subseteq\lbrace(1,1)\rbrace$ lies in the thin capacities. We may replace the matchings of the packing by $\sigma$ without touching the thin capacities, and then add $(2,0)$ to the capacity with red residual at least 2. So $Q\sqcup S$ packs if and only if $Q\sqcup S\sqcup\lbrace(2,0)\rbrace$ does. The terms cancel in pairs and $c(P,Q)=0$. The right side of (3.2) is zero because $\tau(P_y,Q_y)=0$.

Suppose now that all matchings for all $y\ge2$ have residuals at most 1. Then $\tau(P_y,Q_y)=1$ for all $y\ge2$, and atoms can go only into thin capacities. So $Q\sqcup S\preceq P$ if and only if $Q_1\sqcup S\preceq P_1$, and $c(P,Q)=c(P_1,Q_1)$. $\square$

By part 2, two cores with the same value of $\Theta'$ but different numbers of blocks of some blue content $y\ge2$ are incomparable.

## 4. The inverse on a level

Fix a value $h$ of $\Theta'$ and let $K$ be the matrix $K(X,X')=c(X,X')$ whose rows and columns are the cores with $\Theta'=h$. It is unitriangular with respect to $\preceq$, and all down-sets are finite, so $K$ has a well-defined inverse of the same kind.

*Letters.* For $y\ge2$, $v\ge2$ and for $y=1$, $v\ge3$ let $L_{y,v}$ be the matrix with $L_{y,v}(X,X')=1$ if $X$ contains a block $(v,y)$ and $X'$ is obtained by replacing one such block by $(v-1,y)$, and 0 otherwise. Let $D$ be the matrix with $D(X,X')=1$ if $X'$ is obtained from $X$ by deleting one block $(2,1)$, and 0 otherwise. We say that $L_{y,v}$ has *site* $(y,v)$ and that $D$ has site $(1,2)$. Every letter lowers $\Phi$ by exactly one. Two sites are *adjacent* if they are $(y,v)$ and $(y,v\pm1)$ for the same $y$. Letters at different non-adjacent sites commute, because they affect disjoint sets of block types. The power $L_{y,v}^r$ lowers $r$ blocks. Put

```math
x_{(y,v)}=\sum_{r\ge1}L_{y,v}^{\,r},\qquad x_{(1,2)}=-D .
```

By Lemmas 3.1, 3.2 and 3.3(3),

```math
K=\sum_{I}\ \prod_{s\in I}x_s ,
\tag{4.1}
```

where $I$ runs over the finite sets of pairwise non-adjacent sites. Indeed, for $y\ge2$ Lemma 3.1 allows every site $v\ge2$, including the lowering of 2 to 1. For $y=1$ and $b'=b-1$ the additional part 1 of Lemma 3.2 means that exactly one block $(2,1)$ is deleted, with sign $-1$; for $b'=b$ nothing is lowered at site $(1,2)$. Since $r$ in Lemma 3.1 is unique, every nonzero entry arises exactly once.

A *trace* is a word in the letters up to exchanging neighbouring commuting letters.

**Theorem 4.1.** Let $X,X'$ be cores with $\Theta'(X)=\Theta'(X')$, and let $d$ be the number of thin blocks of $X$ minus that of $X'$. Then

```math
K^{-1}(X,X')=(-1)^{\Phi(X)-\Phi(X')-d}\ T(X,X'),
\qquad
0\le T(X,X')\le4^{\Phi(X)-\Phi(X')},
\tag{4.2}
```

where $T(X,X')$ is the number of traces that lead from $X$ to $X'$ and in which any two consecutive occurrences of the same letter $L_{y,v}$ are separated by an occurrence of a letter at an adjacent site. There is no such condition for $D$. For $X'\not\preceq X$ both sides are zero.

*Proof.* Put $y_s=-x_s$. Then (4.1) reads $K=\sum_C(-1)^{\lvert C\rvert}C$, the sum over the commuting sets $C$ of distinct letters $y_s$. The inversion formula of Cartier and Foata gives $K^{-1}=\sum_tt$, the sum over all traces in the letters $y_s$. (In the product of the two sums, a nonempty trace $t$ receives the coefficient $\sum_{C\subseteq\mathrm{Min}(t)}(-1)^{\lvert C\rvert}=0$, where $\mathrm{Min}(t)$ is the nonempty set of the letters that can be moved to the front.) The substitution of matrices is legitimate: every $y_s$ lowers $\Phi$ by at least one, so for a given row only finitely many terms are nonzero.

*Contraction of runs.* In a trace, call a maximal sequence of occurrences of $y_s$ with no occurrence of an adjacent site between them a run. Replacing each run by a single occurrence gives a trace in which consecutive occurrences of $y_s$ are separated by an adjacent site; we call such a trace reduced. Conversely, a reduced trace together with a positive length for each occurrence determines the original trace. So $K^{-1}$ is the sum over the reduced traces, with $y_s$ replaced by $\sum_{k\ge1}y_s^k$. At a site of a letter $L=L_{y,v}$ we have $y_s=-L/(1-L)$ as a formal power series in $L$, hence

```math
\sum_{k\ge1}y_s^k=\frac{y_s}{1-y_s}=-L .
```

At the site $(1,2)$ we have $y_s=D$ and $\sum_{k\ge1}y_s^k=D+D^2+\cdots$. These sums are expanded again: a reduced trace with a positive length at each occurrence of the site $(1,2)$ is the same as a trace in the letters $L_{y,v}$ and $D$ in which only $D$ may be repeated without a separating letter. Thus $K^{-1}$ is the sum over the traces described in the theorem, each with the sign $-1$ for every letter $L_{y,v}$.

*Sign.* Every such trace is a product of partial maps on states, so it contributes $\pm1$ to $K^{-1}(X,X')$ if it leads from $X$ to $X'$, and 0 otherwise. The total number of its letters is $\Phi(X)-\Phi(X')$, and $d$ of them are $D$.

*Bound.* The number $\alpha_s$ of letters at the site $s=(y,v)$ is determined by $X$ and $X'$, namely $\alpha_s=N_v(X_y)-N_v(X'_y)$, since a letter at this site lowers $N_v(X_y)$ by one and changes no other of these numbers. We have $\sum_s\alpha_s=\Phi(X)-\Phi(X')$. A trace is determined by the numbers $\alpha_s$ and its projections to the pairs of adjacent sites. For the pair $\lbrace s,s'\rbrace$ the projection is a word with $\alpha_s$ and $\alpha_{s'}$ occurrences. Each site belongs to at most two pairs, so

```math
T(X,X')\le\prod_{\{s,s'\}}\binom{\alpha_s+\alpha_{s'}}{\alpha_s}
\le\prod_{\{s,s'\}}2^{\alpha_s+\alpha_{s'}}
\le4^{\sum_s\alpha_s}. \qquad\square
```

**Corollary 4.2.** For a thin core $X$ with red total $a$ and $b$ blocks, $\omega(X)=(-1)^{a}\,T(X,\varnothing)$ and $\lvert\omega(X)\rvert\le4^{\Phi(X)}=4^{a-b}$.

*Proof.* All cores below a thin core are thin. So Fact 2.1(1) says that $K\omega$, on the level $\Theta'=0$, is the indicator of $\varnothing$, and $\omega(X)=K^{-1}(X,\varnothing)$. Here $\Phi(X)=a-b$ and $d=b$. $\square$

## 5. Upper bounds

For a core $P$ let $M(P)$ be the number of cores $Q\preceq P$.

**Theorem 5.1.** For every core $P$,

```math
|\omega(P)|\le\bigl(2M(P)^2\bigr)^{\Theta'(P)}\,4^{\Phi(P)} .
\tag{5.1}
```

**Theorem 5.2.** Let $P$ be a core with $j$ blocks of blue content 2, all other blocks having blue content 1, and with red total $a$. Then

```math
|\omega(P)|\le\bigl(2N(a)^2\bigr)^{j}\,4^{\Phi(P)},
\qquad
N(a)=\#\{(\lambda,\rho):|\lambda|+|\rho|\le a\}\le(a+1)^2e^{2\pi\sqrt{2a/3}},
\tag{5.2}
```

where $\lambda,\rho$ are integer partitions. In particular $\lvert\omega(P)\rvert\le4^{a}\exp\bigl(O(j(\sqrt a+\log(a+1)))\bigr)$. For fixed $j$ this is $4^{a+o(a)}$. If $j\le\kappa\sqrt a$ with a fixed $\kappa$, it is at most $C^a$ with $C$ depending only on $\kappa$.

*Proof of both theorems.* Let $h(X)=\Theta'(X)$ for Theorem 5.1. For Theorem 5.2 let $h(X)$ be the number of blocks of blue content 2. All cores below the $P$ of Theorem 5.2 have blue contents at most 2, and for them $h=\Theta'/3$. Let $M=M(P)$. We show

```math
|\omega(X)|\le(2M^2)^{h(X)}\,4^{\Phi(X)}\qquad(X\preceq P\text{ a core})
\tag{5.3}
```

by induction on $h(X)$. For $h(X)=0$ this is Corollary 4.2. Let $h(X)>0$. For every core $Z$ with $h(Z)=h(X)$, Fact 2.1(1) says that $\sum_{Z'}K(Z,Z')\omega(Z')=-\sum_Qc(Z,Q)\omega(Q)$, where $Z'$ runs over the level of $X$ and $Q$ over the cores with $Q\preceq Z$, $h(Q)<h(X)$; there are no others by Lemma 3.3(2). Hence

```math
\omega(X)=-\sum_{\substack{Z\preceq X\\ h(Z)=h(X)}}K^{-1}(X,Z)\sum_{\substack{Q\preceq Z\\ h(Q)<h(X)}}c(Z,Q)\,\omega(Q).
\tag{5.4}
```

By Theorem 4.1, Lemma 2.2(1) and the induction hypothesis, each summand has absolute value at most

```math
4^{\Phi(X)-\Phi(Z)}\cdot2\cdot(2M^2)^{h(X)-1}\,4^{\Phi(Q)}\ \le\ 2\,(2M^2)^{h(X)-1}\,4^{\Phi(X)},
```

because $\Phi(Q)\le\Phi(Z)$ by Lemma 3.3(1). There are at most $M^2$ pairs $(Z,Q)$. This proves (5.3), and Theorem 5.1 is the case $X=P$.

For Theorem 5.2 it remains to show $M(P)\le N(a)$ and to estimate $N(a)$. A core below $P$ is determined by the partitions formed by the red contents of its blocks of blue content 2 and of blue content 1, and their total is at most $a$. Let $p(n)$ be the number of partitions of $n$. It is nondecreasing, so $N(a)\le(a+1)^2p(a)^2$. For $t>0$,

```math
\log p(a)\le ta+\log\prod_{m\ge1}\frac1{1-e^{-tm}}\le ta+\frac{\pi^2}{6t},
```

and $t=\pi/\sqrt{6a}$ gives $p(a)\le e^{\pi\sqrt{2a/3}}$. The remaining assertions follow from $\Phi(P)\le a$. $\square$

**Corollary 5.3.** Let $x\in V_{(a,b)}$ be an element all of whose blocks have blue content at most 2, with at most $j$ blocks of blue content 2. Then $\lvert\mu(\hat0,x)\rvert\le(2N(a)^2)^j\,4^a$.

*Proof.* By Fact 2.1(2), $\mu(\hat0,x)$ is $0$ or $\pm\omega(Q)$, where $Q$ is the core formed by the blocks of $x$ that contain both colours and have size at least three. Apply Theorem 5.2 to $Q$. $\square$

**Remark 5.4 (the numbers $\nu(a,b)$; not a new region).** The core $\lbrace(a,b)\rbrace$ belongs to the family of Theorem 5.2 only for $b\le2$. For $b\ge2$ Theorem 5.1 applies with $\Theta'=2b-1$ and $\Phi=a-1$. A core below $\lbrace(a,b)\rbrace$ has at most $b$ blocks, since each contains blue. It is determined by the partition of its blue total $s\le b$ and a red content between 1 and $a$ for each part. So $M\le a^{b}\sum_{s\le b}p(s)$ (for $a\ge1$), $\log M\le b\log(a+1)+O(\sqrt b)$, and

```math
|\nu(a,b)|\le4^{a}\exp\bigl(O(b^2\log(a+1))\bigr)\qquad(a\ge1,\ b\ge2).
\tag{5.5}
```

This is exponential in $a+b$ when $b^2\log(a+1)=O(a+b)$. That range is smaller, by a logarithm, than the known range $b^2\le a$, and the known estimate (1.1) has the better exponent $O(b^2)$ in place of $O(b^2\log(a+1))$. So for $\nu(a,b)$ this is another proof of a weaker statement in the known range.

## 6. A limitation of the level expansion

Applying (5.4) repeatedly, until only thin cores are left, expresses $\omega(P)$ as a sum of products of entries $K^{-1}(X,Z)$, coefficients $c(Z,Q)$ and values $\omega$ of thin cores. We call this the *level expansion*. The sum of the absolute values of its terms is the function $\mathsf A$ defined on cores by $\mathsf A(Y)=\lvert\omega(Y)\rvert$ if $\Theta'(Y)=0$ and otherwise

```math
\mathsf A(Y)=\sum_{\substack{Z\preceq Y\\ \Theta'(Z)=\Theta'(Y)}}|K^{-1}(Y,Z)|\sum_{\substack{Q\preceq Z\\ \Theta'(Q)<\Theta'(Y)}}|c(Z,Q)|\,\mathsf A(Q).
\tag{6.1}
```

By induction $\lvert\omega\rvert\le\mathsf A$. If a function $B\ge0$ satisfies $B\ge\lvert\omega\rvert$ on thin cores and (6.1) with "$\ge$" in place of "$=$" and $B$ in place of $\mathsf A$, then $B\ge\mathsf A$, again by induction. The right side of (5.1) is an upper bound for $\mathsf A(P)$ as well, since the proof used only absolute values.

Let $f(n)$ be the number of maximal chains of the refinement order on the partitions of the integer $n$ (OEIS A002846), that is, of sequences of partitions from $(n)$ to $(1,\dots,1)$ in which each step splits one part into two. For $n=1,\dots,8$ the values are 1, 1, 1, 2, 4, 11, 33, 116.

**Fact 6.0 (Erdős, Guy, Moon 1975, Theorem 1).** There are constants $c_1,c_2>0$ with $c_1^n\,n^{n/2}<f(n)<c_2^n\,n^{n/2}$ for all $n\ge1$. (Their proof of the lower bound allows $c_1=\sqrt{2/e^3}>0.3155$ for all sufficiently large $n$; a smaller constant covers all $n$.)

Write $\mathsf A(a,b)=\mathsf A(\lbrace(a,b)\rbrace)$.

**Theorem 6.1.** For every $k\ge3$,

```math
\mathsf A(k,k)\ge f(\lfloor k/3\rfloor)^2,
\qquad\text{hence}\qquad
\log\mathsf A(k,k)\ge\tfrac13\,k\log k-O(k).
\tag{6.2}
```

*In particular there is no constant $C$ with $\mathsf A(k,k)\le C^k$ for all $k$.*

**Proposition 6.2.** Let $b\ge2$ and $1\le n\le\min(a,\lfloor b/2\rfloor)$. Then $\mathsf A(a,b)\ge f(n)$.

*Proof.* We first collect four facts.

(a) Keeping only $Z=Y$ in (6.1) gives $\mathsf A(Y)\ge\sum_Q\lvert c(Y,Q)\rvert\,\mathsf A(Q)$, the sum over $Q\preceq Y$ with $\Theta'(Q)<\Theta'(Y)$. Consequently, if there is a set of sequences $Y=Y_0,Y_1,\dots,Y_\ell=E$ of cores, pairwise different as sequences, with $Y_{i+1}\preceq Y_i$, $\lvert c(Y_i,Y_{i+1})\rvert=1$ and $\Theta'(Y_{i+1})<\Theta'(Y_i)$ for all $i$, then $\mathsf A(Y)$ is at least the number of these sequences times $\mathsf A(E)\ge\lvert\omega(E)\rvert$.

(b) *Lowering red.* Let $b\ge2$. The cores $Z\preceq\lbrace(a,b)\rbrace$ with the same $\Theta'$ are the $\lbrace(r,b)\rbrace$ with $1\le r\le a$. By (4.1) the matrix $K$ on them is $1+L$, where $L$ lowers $r$ by one. So $K^{-1}(\lbrace(a,b)\rbrace,\lbrace(r,b)\rbrace)=(-1)^{a-r}$. Comparing (6.1) for $(a,b)$ and for $(r,b)$ gives $\mathsf A(a,b)\ge\mathsf A(r,b)$.

(c) *Lowering blue.* For $b\ge3$, the step $\lbrace(r,b)\rbrace\to\lbrace(r,b-1)\rbrace$ has coefficient 1 by Lemma 2.2(2) and lowers $\Theta'$ by 2.

(d) *Splitting.* If a block is split into two blocks with the same sum and the result is a core, the coefficient is 1 by Lemma 2.2(2).

*Proof of Proposition 6.2.* By (b) and (c), $\mathsf A(a,b)\ge\mathsf A(n,b)\ge\mathsf A(n,2n)$. (For $n=1$, $b=2$ or $b=3$ is included; the state $\lbrace(1,2)\rbrace$ is a core.) Map a partition $\lambda$ of $n$ to the core with blocks $(\lambda_i,2\lambda_i)$. The map is injective. The splitting of a part $s+t$ into $s,t$ becomes a step as in (d), and it lowers $\Theta'$ by $(4s+4t-1)-(4s-1)-(4t-1)=1$. So the $f(n)$ maximal chains give $f(n)$ different sequences from $\lbrace(n,2n)\rbrace$ to $E=\lbrace(1,2)\rbrace^n$. By Step 1 of the proof of [P2, Theorem B.4], $\omega(E)=1$. (Directly: the cores below $E$ are $E_i=\lbrace(1,2)\rbrace^i$, $i\le n$. The atom $(2,0)$ does not fit, and an empty capacity admits $(1,1)$ or $(0,2)$ but not both. So $c(E,E_{n-1})=1-2=-1$, and for $i\le n-2$ both atoms fit together and $c(E,E_i)=1-2+1=0$. Hence $\omega(E_n)=\omega(E_{n-1})=\dots=1$.) Now apply (a).

*Proof of Theorem 6.1.* Let $N=\lfloor k/3\rfloor\ge1$, $x=(2,1)$ and $y=(1,2)$. By (b) and (c), $\mathsf A(k,k)\ge\mathsf A(3N,k)\ge\mathsf A(3N,3N)$. For partitions $\lambda,\kappa$ of $N$ let $\Psi(\lambda,\kappa)$ be the core with blocks $\lambda_ix$ and $\kappa_jy$. The map $\Psi$ is injective because $x,y$ are linearly independent. Consider the following sequences: first $\lbrace(3N,3N)\rbrace\to\lbrace Nx,Ny\rbrace$; then a maximal chain of refinements of $\lambda$ from $(N)$ to $(1,\dots,1)$ with $\kappa=(N)$ fixed; then a maximal chain of refinements of $\kappa$. The end is $E=\lbrace x\rbrace^N\sqcup\lbrace y\rbrace^N$. There are $f(N)^2$ such sequences, and they are different. All steps are splittings, so their coefficients are 1. It remains to check that every step lowers $\Theta'$.

- *First step.* $\Theta'$ is $6N-1$ before. After it is $(2N-1)+(4N-1)=6N-2$ if $N\ge2$, and $0+3=3$ if $N=1$, because $x$ is thin. The drop is 1 for $N\ge2$ and 2 for $N=1$.
- *Splitting $(i+j)x$ into $ix,jx$.* The blue contents are $i+j,i,j$. The drop is 1 if $i,j\ge2$, it is 2 if exactly one of $i,j$ is 1, and it is 3 if $i=j=1$.
- *Splitting $(i+j)y$ into $iy,jy$.* The drop is $(4(i+j)-1)-(4i-1)-(4j-1)=1$.

By Step 1 of the proof of [P2, Theorem B.4], $\omega(E)=1$. So (a) gives $\mathsf A(3N,3N)\ge f(N)^2$. Finally $2\log f(N)\ge N\log N-O(N)$ by Fact 6.0, and $N>k/3-1$. $\square$

*What Theorem 6.1 says.* It concerns bounds obtained by replacing all terms of the level expansion by their absolute values. It is not a lower bound for $\lvert\nu(k,k)\rvert$. It does not exclude estimates that group terms belonging to different levels before absolute values are taken, or estimates based on other expansions.

*Off the diagonal.* Let $m=\min(a,\lfloor b/2\rfloor)$. By Proposition 6.2, an inequality $\mathsf A(a,b)\le C^{a+b}$ on a set of pairs $(a,b)$ with $b\ge2$ requires $m\log m=O(a+b)$ on this set. If $b\le a$, this means $b\log b=O(a)$. Theorem 5.1 gives such an inequality when $b^2\log(a+1)=O(a+b)$. We do not know what happens in between.

*Relation to [P2, Theorem B.4].* That theorem gives the same kind of lower bound, along $k=3q(q+1)$, for the function $K$ obtained by iterating absolute values in the original recurrence, without levels. In the level expansion the matrices of the levels are inverted exactly, with signs, and absolute values are taken only afterwards. We do not know a general inequality between $\mathsf A$ and $K$, so neither theorem is a formal consequence of the other. The chains used here are those of the proof of Theorem B.4. The additional point is that each of their steps changes the level. Earlier observations of the same failure, without proof, are in ANS-123 (Section 2.5) and ANS-125 (Section 2.1; numerical).

## 7. Examples and observations

This section contains two small examples and results of computations. The computations are exact, but they cover small ranges only and prove nothing in general.

### 7.1. Two examples across levels

Let $U=(2,1)$, $V=(1,2)$, $W=(2,2)$. The factorization (3.2) holds only within a level, and nothing similar should be expected for $\omega$ or for transitions between levels:

- $c(\lbrace U,V\rbrace,\varnothing)=1-3+3=1$. Each atom fits, and so does each pair of atoms, but not all three; which capacity $(1,1)$ must use depends on the other atom.
- $\omega(\lbrace W,W\rbrace)=0$ and $\omega(\lbrace U,W,W\rbrace)=-1$. So $\omega$ is not multiplicative. The sign $-1$ also differs from $(-1)^{\text{rank}}$, because the rank of $\lbrace U,W,W\rbrace$ is $2+3+3=8$.

Both examples are from the referee report ANS-412 and are recomputed by `check_examples.py`.

### 7.2. The size of the absolute sum

| $k$ | $\nu(k,k)$ | $\mathsf A(k,k)$ | $K(k,k)$, from [P2, Section B.8] |
|---:|---:|---:|---:|
| 2 | −1 | 3 | 3 |
| 3 | −3 | 13 | 13 |
| 4 | −8 | 198 | 210 |
| 5 | −18 | 3,912 | 4,482 |
| 6 | −4 | 113,218 | 142,088 |
| 7 | 344 | 4,391,144 | 6,071,882 |
| 8 | 3,250 | 217,491,232 | 335,558,728 |

In this range $\mathsf A\le K$, and $K/\mathsf A$ is at most 1.55. At $k=8$ the ratio $\mathsf A/\lvert\nu\rvert$ is about 66,920. The lower bound of Theorem 6.1 is far below these values: for $k\le8$ it is 1.

The transitions between levels are not sparse. For $P=\lbrace(a,b)\rbrace$ the number of cores $Q\preceq P$ on lower levels with $c(P,Q)\ne0$, compared with the number $M(P)$ of all cores below $P$, is as follows.

| $(a,b)$ | (4,4) | (6,6) | (8,6) | (8,8) | (12,4) |
|---|---:|---:|---:|---:|---:|
| nonzero, lower levels | 12 | 74 | 155 | 375 | 115 |
| $M(P)$ | 27 | 163 | 360 | 892 | 324 |

### 7.3. Cancellation between different numbers of level changes

Let $p_{k,i}$ be the sum, with signs, of the terms of the level expansion of $\nu(k,k)$ that contain exactly $i$ level changes, that is, $i$ factors $c(Z,Q)$. Then $\nu(k,k)=\sum_ip_{k,i}$.

| $k$ | $p_{k,1},p_{k,2},\dots$ |
|---:|---|
| 3 | 1, −4 |
| 4 | 0, 11, −19 |
| 5 | 0, −22, 133, −129 |
| 6 | 0, 36, −638, 1,724, −1,126 |
| 7 | 0, −49, 2,514, −15,016, 25,076, −12,181 |
| 8 | 0, 60, −8,633, 105,840, −349,540, 414,089, −158,566 |

For $3\le k\le8$ the signs alternate, and from $k=5$ on the numbers are much larger than their sum. So there is strong cancellation between terms with different numbers of level changes. There is also strong cancellation among the terms with the same number of level changes: $\sum_i\lvert p_{8,i}\rvert=1{,}036{,}728$, while $\mathsf A(8,8)=217{,}491{,}232$. The first kind is not tied to the value 1 of a formal weight: for $p_8(z)=\sum_ip_{8,i}z^i$ the quotient of $\lvert p_8(z)\rvert$ and $\sum_i\lvert p_{8,i}\rvert z^i$ is

| $z$ | 1/4 | 1/2 | 3/4 | 1 | 5/4 | 3/2 | 2 |
|---|---:|---:|---:|---:|---:|---:|---:|
| quotient | 0.0322 | 0.0053 | 0.0025 | 0.0031 | 0.0004 | 0.0132 | 0.0562 |

We have no explanation. An earlier internal note claimed that the cancellation is special to $z=1$; its own table contradicted this, and the claim was withdrawn.

*Computation for $k=9,10$ (added after ANS-460; not checked by the referee).* The same pattern continues: the nonzero $p_{k,i}$ alternate in sign, and both kinds of cancellation are present.

| $k$ | $\nu(k,k)$ | $\sum_i\lvert p_{k,i}\rvert$ | $\mathsf A(k,k)$ |
|---:|---:|---:|---:|
| 9 | 20,880 | 23,110,050 | 13,219,291,708 |
| 10 | 117,708 | 596,948,774 | 965,850,672,968 |

Two differently written programs by the same author agree on all $p_{k,i}$, and on the corresponding absolute sums, for $3\le k\le10$.

## 8. Computations

All programs are in [`programs/`](programs/), use only the Python standard library and exact integers (floating point only for printed ratios), and were run one after another by `programs/run_all.py`. The outputs are in [`output/`](output/). `core.py` computes $\omega$ by Fact 2.1(1) with packings decided by exhaustive search; most other programs compare the statements of this paper with it. The program `second.py` uses neither `core.py` nor a packing search: it propagates weights from $\lbrace(k,k)\rbrace$ downwards, inverts the levels class by class from the kernels of Lemmas 3.1 and 3.2, and finds $c(Z,Q)$ by constructing all states that fit into $Z$. No proof depends on a computation.

| Program | What is checked | Range | Result |
|---|---|---|---|
| `check_examples.py` | Lemma 2.2, facts (b)–(d) and the drops in Section 6, $\omega(E)=1$, Section 7.1 | small cases listed in the output | all as stated |
| `thin_trace.py` | Corollary 4.2, by counting the traces | 195 thin cores with at most 6 blocks | 0 mismatches |
| `lemma_levelj.py` | Lemmas 3.1 and 3.3(3), blue contents at most 2 | size at most 17, 1 to 3 blocks of blue content 2, at most 3 thin blocks: 10,093 pairs | 0 and 0 mismatches |
| `lemma_Estar.py` | Lemma 3.3(2), (3), general blue contents | size at most 17, blue content at most 6, at most 5 blocks: 36,242 pairs of equal $\Theta'$ | 0 mismatches, 0 violations of monotonicity |
| `thmD_check_phi.py` | (5.4) against `core.py`; bound in Theorem 4.1 | 174 cores with 1 or 2 blocks of blue content 2 | 0 mismatches; largest quotient 1.0 |
| `selfcheck_P2.py` | bound in Theorem 4.1, blue contents up to 5; $\mathsf A\ge\lvert\omega\rvert$ | 27,236 pairs below six cores | largest quotient 1.0; 0 violations |
| `abs_chain.py`, `count_nonzero.py` | Section 7.2 | $k\le8$ | tables above |
| `signed_levels.py`, `cancellation.py` | Section 7.3 | $3\le k\le8$ | tables above; the sums agree with $\nu(k,k)$ |
| `graded.py`, `second.py`, `compare_second.py` | $p_{k,i}$ and the absolute sum of the terms with $i$ level changes, by two programs | $3\le k\le10$ | the two programs agree for all $k$ and $i$; the sums agree with $\nu(k,k)$, and for $k\le8$ with the tables above |
| `a2846.py` | $f(n)$ | $n\le40$ | agrees with the table of Erdős, Guy and Moon for $n\le16$; $f(40)=957642153188857990508390184814$ |
| `sqrt_loss.py` | Section 9.2 | 11 cores | table there |

Controls are programs with one deliberate error; they must report mismatches.

| Control | Error | Mismatches |
|---|---|---|
| `lj_ctrl1.py` | consecutive integers allowed in the support (Lemma 3.1) | 120 of 10,093 pairs |
| `lj_ctrl2.py` | the factor $\tau(P_2,Q_2)$ omitted in (3.2) | 2,750 of 10,093 pairs |
| `lE_ctrl.py` | all factors $\tau$ omitted in (3.2) | 819 of 2,766 pairs (size at most 13, blue content at most 4; without the error 0) |
| `second.py 6 ctrl1` | consecutive integers allowed in the support | $\sum_ip_{6,i}=68$ instead of $-4$ |
| `second.py 6 ctrl2` | the atom $(0,2)$ omitted in (2.1) | $\sum_ip_{6,i}=0$ instead of $-4$ |
| `check_examples.py`, item 4 | equal splittings counted with multiplicity | 3 chains instead of $f(4)=2$ |

*What the referee recomputed in ANS-431.* The referee wrote its own programs, which import nothing from ours, but it had read the proofs and `core.py` before, so this was not a blind check. For all 497 cores of size at most 13 with blue contents at most 5 it compared the definition of $\omega$ with the recurrence. It checked Lemma 3.3 and the bound in Theorem 4.1 on 3,551 pairs of equal $\Theta'$, the case of blue contents at most 2 on 1,687 pairs, Lemma 3.1 in 3,922 cases, and the bounds of Section 5 for these cores. It confirmed $\mathsf A(k,k)$ for $k\le5$ and $f(n)$ for $n\le20$. There were no mismatches, and its own broken controls were detected. **It did not certify our larger totals, the values $\mathsf A(k,k)$ for $k\ge6$, the values $f(n)$ for $n>20$, or the numbers in Sections 7.3 and 9.2**; these rest on our programs alone.

In ANS-460 the referee reran `signed_levels.py` for $3\le k\le8$, `abs_chain.py` at $(8,8)$, and `cancellation.py`. These reproduced the Section 7.3 tables for $k\le8$, $\sum_i\lvert p_{8,i}\rvert=1{,}036{,}728$, and $\mathsf A(8,8)=217{,}491{,}232$. These checks reused the author's programs and do not constitute an independent implementation. The values for $k=9,10$ and the programs `graded.py`, `second.py` and `compare_second.py` were added later and have not been seen by the referee.

## 9. Open points

### 9.1. What remains open

1. Whether $\lvert\nu(a,b)\rvert\le A^{a+b}$. This paper does not change the state of this question.
2. Whether, for cores with $j$ blocks of blue content 2 and all others of blue content 1, $\lvert\omega\rvert\le a^{O(j)}C^a$ with an absolute constant $C$. We conjecture this. For $j=O(\sqrt a)$ it follows from Theorem 5.2. It is open for larger $j$, where the factor $e^{O(j\sqrt a)}$ in (5.2) is no longer exponential in $a$.
3. For which pairs $(a,b)$ the function $\mathsf A(a,b)$ is exponentially bounded (end of Section 6).

### 9.2. Where the factor $e^{O(j\sqrt a)}$ comes from

In the proof of Theorem 5.2 every pair $(Z,Q)$ in (5.4) is estimated by the same number, and the pairs are counted by $N(a)^2$. A finer count would replace $N(a)^2$ by

```math
F(P)=\sum_{Z}\ \sum_{Q:\,c(Z,Q)\ne0}4^{\Phi(Q)-\Phi(Z)} ,
```

with $Z$ on the level of $P$ and $K^{-1}(P,Z)\ne0$, and $Q$ on lower levels. We computed $F$ for $P=\lbrace(3,2)\rbrace\sqcup R$ with $j=1$ and two kinds of thin $R$.

| red contents of $R$ | $a$ | $F(P)$ | $\lvert\omega(P)\rvert$ |
|---|---:|---:|---:|
| 2 | 5 | 7.00 | 3 |
| 2, 3 | 8 | 18.75 | 10 |
| 2, 3, 4 | 12 | 58.50 | 58 |
| 2, 3, 4, 5 | 17 | 195.94 | 694 |
| 2, 3, 4, 5, 6 | 23 | 688.97 | 18,669 |
| 2, 3, 4, 5, 6, 7 | 30 | 2,508.07 | 1,193,772 |
| 3 | 6 | 10.75 | 4 |
| 3, 3 | 9 | 18.88 | 7 |
| 3, 3, 3 | 12 | 27.16 | 11 |
| 3, 3, 3, 3 | 15 | 35.48 | 16 |
| 3, 3, 3, 3, 3 | 18 | 43.81 | 22 |

For the staircases $R=\lbrace2,3,\dots,L\rbrace$ the number of different parts is of order $\sqrt a$, and $F$ grows by a factor of 2.7 to 3.6 with each new part. For $R$ consisting of equal parts it grows about linearly. So in these examples the loss is present in this way of counting, but it is not visible in $\lvert\omega(P)\rvert$, which is much smaller than $4^{\Phi(P)}$.

### 9.3. A conditional improvement

**Proposition 9.1 (conditional; not refereed).** *Assume* that there are a constant $1\le C<4$ and a nondecreasing polynomial $\pi\ge1$ such that

```math
|K^{-1}(X,X')|\le\pi(a)\,C^{\Phi(X)-\Phi(X')}
\tag{9.1}
```

for all cores $X,X'$ of equal $\Theta'$ with blue contents at most 2, where $a$ is the red total of $X$. Then for every core $P$ as in Theorem 5.2

```math
|\omega(P)|\le\pi(a)^{j+1}\,\bigl(2N(a)^2\bigr)^{j}\,C^{\Phi(P)}\le4^{a}\,e^{O(j^2+1)},
```

with a constant in $O(\cdot)$ that depends only on $C$ and $\pi$.

**The assumption (9.1) is not proved.** Theorem 4.1 gives it only with $C=4$.

*Proof.* The induction for (5.3), with (9.1) in place of (4.2), gives $\lvert\omega(X)\rvert\le\pi(a)^{h(X)+1}(2M^2)^{h(X)}C^{\Phi(X)}$, which is the first inequality. For the second put $\delta=\log(4/C)>0$. The logarithm of the middle term divided by $4^a$ is at most $\gamma\bigl(j\sqrt a+(j+1)\log(a+1)+j+1\bigr)-\delta a$ with a constant $\gamma$. Here $\gamma j\sqrt a-\frac\delta2a\le\gamma^2j^2/(2\delta)$ and $\gamma(j+1)\log(a+1)-\frac\delta2a=O((j+1)\log(j+2))$, both uniformly in $a$. $\square$

### 9.4. Novelty

We make no claim of novelty. We searched the public files of this repository, where we found the related results cited above ([P2, Appendix B], ANS-119, ANS-120, ANS-123, ANS-125), and made a few web searches. The latter led to Erdős–Guy–Moon (1975), to Ehrenborg–Readdy (arXiv:1009.3976) on Möbius functions of partitions with restricted block sizes, and to the literature on the Cartier–Foata monoid. We did not find the decomposition of Section 3 or the bounds of Sections 5 and 6 there. The search was not exhaustive. The inversion method of Section 4 is classical, and ANS-119 uses the same kind of clique expansion and run contraction for the homogeneous part of a different recurrence.

## 10. Provenance and reliability

**All mathematics, programs and referee reports behind this paper were produced by AI systems. No human has verified any proof or computation. Nothing is formalized in Lean.**

- *Author: Anthropic Claude* (notes, programs, this text).
- *Referee: OpenAI Codex*, a different model family, in two reports and one limited confirmation (ANS-460). ANS-412 refereed the results on thin cores (Lemma 3.2, and Theorem 4.1 for thin cores with $X'=\varnothing$, hence Corollary 4.2). ANS-431 refereed the notes containing the other main results. Its verdict was to accept them, with clarifications of the proofs.
- *After the report.* This text was written from the notes and ANS-431. ANS-460 subsequently confirmed the signed Theorem 4.1, the Section 5 induction, the conditional labelling and isolation of Proposition 9.1, the comparison with (1.1), the Section 7.3 cancellation remark (for $k\le8$), and this review-status account. It was a limited confirmation, not a full second referee round.
- *After ANS-460.* We updated the review status as that report asked, and added the values for $k=9,10$ in Section 7.3 with their programs and the corresponding entries in Section 8. These additions have not been refereed. No statement or proof was changed.

| Here | Name in the notes and in ANS-431 | Status |
|---|---|---|
| Lemmas 2.2, 3.1, 3.3 | Lemmas E and E* and their ingredients | refereed by Codex (ANS-431) |
| Lemma 3.2, Corollary 4.2 | thin cores, Theorems A and B | refereed by Codex (ANS-412) |
| Theorem 4.1 | (E5), (P2) | refereed by Codex (ANS-431), which supplied the correct treatment of the letter $D$ |
| Theorem 5.1, Remark 5.4 | Theorem D″ | refereed by Codex (ANS-431) |
| Theorem 5.2, Corollary 5.3 | Theorems D and D′ | refereed by Codex (ANS-431), which supplied the induction (5.3) and with it a slightly better bound than D′ |
| Proposition 6.2, Theorem 6.1 | Theorem F and its improvement | refereed by Codex (ANS-431) |
| Section 7; Section 9.2 | — | computations; ANS-431 checks as stated in Section 8; ANS-460 additionally reproduced Section 7.3 for $k\le8$ and $\mathsf A(8,8)$ using the author's programs; $k=9,10$ not checked by the referee |
| Proposition 9.1 | — | conditional; **not refereed** |

*Repairs made in response to ANS-431.* (1) In the contraction of runs, the letter $D$ is treated separately; the notes had said that every run becomes a single letter. (2) The monotonicity of $\Phi$ is stated for cores. (3) The count of chains in the proofs of Section 5 is replaced by an induction. (4) The notes had said that $\nu(a,b)$ lies outside the family of Theorem 5.2; this is true only for $b\ge3$. (5) The hypotheses $n\ge1$, $b\ge2$ and $k\ge3$ in Section 6 are stated. (6) The numerical constant of Erdős, Guy and Moon is quoted for large $n$ only, and the scope of Theorem 6.1 is stated. (7) A heuristic remark on row sums is omitted. The independence of the choices in the proof of Lemma 3.3(3), the count behind (5.5), and the use of [P2, Lemma B.1] in Corollary 5.3 are now written out.

## References

- P. Cartier, D. Foata, *Problèmes combinatoires de commutation et réarrangements*, Lecture Notes in Mathematics 85, Springer, 1969; electronic re-edition with appendices, 2006.
- R. Ehrenborg, M. A. Readdy, *The Möbius function of partitions with restricted block sizes*, arXiv:1009.3976.
- P. Erdős, R. K. Guy, J. W. Moon, *On refining partitions*, J. London Math. Soc. (2) 9 (1975), 565–570.
- C. Krattenthaler, *The theory of heaps and the Cartier–Foata monoid*, appendix to the electronic re-edition of Cartier–Foata.
- OEIS, sequences A002846 and A369713.
- [P2] *Order structure and Möbius sign alternation of multiset-partition posets*, this repository, [papers/moebius-order/paper.md](../moebius-order/paper.md), Appendix B.
- Reports of this project: ANS-119, ANS-120, ANS-123, ANS-125 (in `reviews/` of this repository); ANS-412, ANS-431 and ANS-460 (referee reports on the results of this paper).
