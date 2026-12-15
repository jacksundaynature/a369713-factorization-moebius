Rendering note: GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

# Automorphisms and reconstruction of the factorization posets

Produced by AI systems (Anthropic Claude as author of the source reports and of this manuscript, Anthropic Claude and OpenAI Codex as referees of the source reports, Anthropic Claude as coordinator); see Section 11 'Provenance and reliability'

> Claim: for every multiset of mass at least six, every automorphism of its refinement poset $V_\lambda$ (equivalently, of the poset of unordered factorizations of $N=\prod p_i^{\lambda_i}$) is induced by a permutation of the colours (primes) with equal multiplicity, and this action is faithful; the five shapes of mass at most five where this fails are listed with their automorphism groups. In particular the refinement order on the partitions of an integer $n\ge6$ has no automorphism other than the identity. Moreover $V_\lambda$ determines $\lambda$, the only coincidence being $V_{(2)}\cong V_{(1,1)}$.  
> Evidence: computer-assisted proof. Sections 2–4, 5.1, 5.2, 6.1, 6.2 and 7.2 are paper proofs. The finite inputs are (i) the automorphism groups and rank vectors of the 29 shapes of mass at most six, (ii) the one-colour range $6\le n\le26$ of Theorem 5.2, partly replaced by six hand-checkable certificates (Table 5.1), and (iii) the multicolour residue of Theorem 6.4 (778 pairs, 74 not separated by the invariant $D$, 25 of mass at least seven separated by rank vectors). All of them are recomputed by the bundled standard-library verifier `verify/` (Section 8).  
> Replay: `python3 verify/run_all.py`: OVERALL PASS, 7 of 7 checks, 161 s, peak 206 MB (Python 3.9.6, one laptop, 2026-12-16 JST; `verification_summary.txt`).  
> Status: AI-produced; **no human has verified any proof or computation.** The source reports were refereed by AI systems: twice by Anthropic Claude (same model family as the author) and once by OpenAI Codex. The Codex referee found that one lemma of the source (Lemma 6.3(a) here) was false as stated; the repaired form is used throughout (Section 11.2). This consolidated manuscript has been refereed once, by Anthropic Claude ([ANS-249], same model family as the author, so not independent); no referee from another system has read it. No novelty is claimed beyond "not found in what we could access" (Section 1.3); in particular we have **not** read Ziegler's 1986 paper on the poset of partitions of an integer, and we do not know whether the one-colour statement is in it.

2026-12-16 (version 2, after one same-family AI review [ANS-249])

## Abstract

For a shape $\lambda=(\lambda_1,\ldots,\lambda_d)$ let $V_\lambda$ be the poset of partitions of the multiset $\lbrace 1^{\lambda_1},\ldots,d^{\lambda_d}\rbrace$ ordered by refinement; equivalently, the poset of unordered factorizations of $N=\prod_ip_i^{\lambda_i}$. Permutations of colours of equal multiplicity act on $V_\lambda$; call this group $G_\lambda$. We prove that $\operatorname{Aut}(V_\lambda)=G_\lambda$, acting faithfully, for every shape of mass $\lvert\lambda\rvert\ge6$, and that exactly five shapes of smaller mass are exceptional: $(1,1)$ (non-faithful action), $(2,1)$, $(3,1)$, $(4)$ (one extra involution each) and $(5)$ (automorphism group $(\mathbb Z/2)^2$). In particular the refinement poset of the partitions of an integer $n$ is rigid for every $n\ge6$. We also prove that the isomorphism type of $V_\lambda$ determines $\lambda$, except that $V_{(2)}\cong V_{(1,1)}$. The proof is a simultaneous induction on the mass. Removing a singleton block identifies the lower interval below each "singleton coatom" $\lbrace\lambda-e_i,e_i\rbrace$ with $V_{\lambda-e_i}$, and an element without singleton blocks is determined by its rank and the elements with singleton blocks below it; so everything reduces to showing that no other coatom has a lower interval isomorphic to some $V_\mu$. For one colour this is a counting inequality on partitions into four parts, valid for $n\ge27$; for several colours we use a local invariant $D$, the number of "square" corank-two elements below a coatom, which is at most three in every $V_\nu$ but at least four in the interval in question outside an explicit finite list. The finite parts (mass six, $6\le n\le26$ in one colour, the computation of $D$ on the 704 multicolour residual intervals of mass at most 26, and the rank vectors of the 25 of them of mass seven to ten that $D$ does not separate) are computer-assisted and recomputed by the bundled verifier.

## 1. Introduction

### 1.1. Definitions and notation

A *shape* is a nonincreasing tuple of positive integers $\lambda=(\lambda_1,\ldots,\lambda_d)$; $d=d(\lambda)$ is its number of colours and $N=\lvert\lambda\rvert=\sum_i\lambda_i$ its *mass*. We identify $\lambda$ with the vector $(\lambda_1,\ldots,\lambda_d)\in\mathbb N^d$; $e_i$ is the $i$-th unit vector. A *block* is a nonzero vector of $\mathbb N^d$; its mass is the sum of its coordinates. For a nonzero $v\in\mathbb N^d$, a *multiset partition* of $v$ is a finite multiset of blocks with sum $v$. The *shape* of a vector is the nonincreasing list of its nonzero coordinates.

$V_\lambda$ is the set of multiset partitions of $\lambda$, ordered by refinement: $\pi\le\pi'$ if the blocks of $\pi$ can be grouped so that the group sums are exactly the blocks of $\pi'$ (with multiplicity). It has a least element $\hat0=\lbrace e_1^{\lambda_1},\ldots,e_d^{\lambda_d}\rbrace$ (all singleton blocks) and a greatest element $\hat1=\lbrace\lambda\rbrace$. For a vector $v$ with zero coordinates, $V_v$ means the same construction, which is canonically isomorphic to $V_{\mathrm{shape}(v)}$. With distinct primes $p_i$, $V_\lambda$ is the poset of unordered factorizations of $\prod_ip_i^{\lambda_i}$ into factors larger than one, ordered by refinement; for $\lambda=(1^n)$ it is the partition lattice $\Pi_n$ and for $\lambda=(n)$ it is the refinement order on the partitions of the integer $n$ [Z86].

$b(\pi)$ is the number of blocks of $\pi$. A block of mass one is a *singleton* (it equals some $e_i$). For $\lambda_i\ge1$ the *singleton coatom* of colour $i$ is $c_i=\lbrace\lambda-e_i,\,e_i\rbrace$ (defined when $N\ge2$). A coatom with no singleton block is *non-singleton*; it has the form $\lbrace\alpha,\beta\rbrace$ with $\lvert\alpha\rvert,\lvert\beta\rvert\ge2$.

$G_\lambda$ is the group of permutations $g$ of $\lbrace1,\ldots,d\rbrace$ with $\lambda_{g(i)}=\lambda_i$ for all $i$; it is a product of symmetric groups $\prod_vS_{m_v}$, where $m_v=\#\lbrace i:\lambda_i=v\rbrace$. It acts on vectors by $(gv)_{g(i)}=v_i$, hence on blocks and on $V_\lambda$, by order automorphisms. We say $\operatorname{Aut}(V_\lambda)=G_\lambda$ when every automorphism is induced by an element of $G_\lambda$ and the action is faithful.

For $\lambda$ of mass $N$ and a property $X$ of shapes, "$X(N)$" means that $X$ holds for every shape of mass $N$. Throughout,

- **H1(M):** for every shape $\mu$ of mass $M$, every automorphism of $V_\mu$ is induced by an element of $G_\mu$;
- **H2(M):** for shapes $\mu\ne\mu'$ of mass $M$, $V_\mu\not\cong V_{\mu'}$.

**Labels.** *Proved* means a complete argument is written here. *Computer-assisted* means a proof whose finite part is an exact computation, which the bundled verifier recomputes from scratch (Section 8 says what, in which range, by which script). *Computation only* means a computation reported as evidence and never used as a premise.

### 1.2. Main results

**Theorem 1.1 (automorphisms; computer-assisted).**
(a) If $\lvert\lambda\rvert\ge6$, then $\operatorname{Aut}(V_\lambda)=G_\lambda$; that is, every automorphism of $V_\lambda$ is induced by a unique permutation of the colours preserving $\lambda$, and $\operatorname{Aut}(V_\lambda)\cong\prod_vS_{m_v}$.
(b) If $\lvert\lambda\rvert\le5$, then every automorphism of $V_\lambda$ is induced by $G_\lambda$ and $G_\lambda$ acts faithfully, except for exactly the following five shapes:

| $\lambda$ | $\lvert V_\lambda\rvert$ | $\lvert G_\lambda\rvert$ | $\operatorname{Aut}(V_\lambda)$ | the extra automorphisms |
|---|---:|---:|---|---|
| $(1,1)$ | 2 | 2 | trivial | $G_\lambda$ acts trivially (not faithful) |
| $(2,1)$ | 4 | 1 | $\mathbb Z/2$ | exchanges the atoms $\lbrace(2,0),(0,1)\rbrace$ and $\lbrace(1,1),(1,0)\rbrace$ |
| $(3,1)$ | 7 | 1 | $\mathbb Z/2$ | exchanges $\lbrace(2,0),(1,1)\rbrace$ and $\lbrace(1,0),(2,1)\rbrace$ |
| $(4)$ | 5 | 1 | $\mathbb Z/2$ | exchanges $2+2$ and $1+3$ |
| $(5)$ | 7 | 1 | $(\mathbb Z/2)^2$ | exchanges $2+3$ and $1+4$; exchanges $1+2+2$ and $1+1+3$ (independently) |

Part (b) is a finite computation (Section 7.1). Every non-identity automorphism listed is an involution; each generating one (one each for $(2,1)$, $(3,1)$, $(4)$, two for $(5)$) exchanges two elements of the same rank having the same lower and upper covers ("twins") and fixes everything else, and for $(5)$ the third one is their product.

**Theorem 1.2 (reconstruction; computer-assisted).** If $V_\lambda\cong V_{\lambda'}$ then $\lambda=\lambda'$, except that $V_{(2)}\cong V_{(1,1)}$ (both are two-element chains).

**Corollary 1.3 (one colour; computer-assisted).** For every $n\ge6$ the refinement poset of the partitions of the integer $n$ has only the identity automorphism. For $n=4,5$ its automorphism group is $\mathbb Z/2$, $(\mathbb Z/2)^2$; for $n\le3$ it is trivial.

**Corollary 1.4.** The poset of unordered factorizations of an integer $M>1$ determines the multiset of exponents in the prime factorization of $M$ (its prime signature), except that a prime square and a product of two distinct primes give isomorphic two-element chains. For $M$ with at least six prime factors counted with multiplicity, every automorphism of the poset is induced by a permutation of the prime divisors of $M$ preserving their exponents.

For $\lambda=(1^n)$, Theorem 1.1 reproduces the classical fact $\operatorname{Aut}(\Pi_n)\cong S_n$ (for $n\ge6$; the classical statement holds for $n\ge3$); this case is not claimed as new.

We also record a known fact from the source corpus, for completeness.

**Proposition 1.5 (self-duality; proved in [ANS-202, P5], refereed in [ANS-203, §13]).** $V_\lambda$ is self-dual if and only if it is rank-symmetric, if and only if $\lvert\lambda\rvert\le3$.

*Sketch.* By Proposition 2.2 below, $V_\lambda$ has $\binom d2+a$ atoms ($a=\#\lbrace i:\lambda_i\ge2\rbrace$) and $s(\lambda)$ coatoms (formula (2.1)); a direct comparison shows these differ when $N\ge4$, and posets of rank at most two are self-dual. The full argument is in [ANS-202, P5]. $\square$

### 1.3. Prior work and the limits of our literature check

- **The partition lattice.** That $\operatorname{Aut}(\Pi_n)\cong S_n$ for $n\ge3$ is classical and is described as well known and easy in the literature; the source report [ANS-242] recorded this from the description of an article on restricted partition lattices in the Journal of Algebraic Combinatorics ([JAC], DOI 10.1007/s10801-019-00917-3). **We have not opened that article and have not checked the passage**; we use nothing from it.
- **The poset of partitions of an integer.** The refinement order on the partitions of $n$ goes back to Birkhoff and was studied by Ziegler [Z86], who, according to the abstract and secondary sources, showed that it is not Cohen–Macaulay in general and that the Möbius function of its intervals does not alternate in sign. **We have not obtained the full text of [Z86]**; its abstract does not mention automorphisms. We therefore do not know whether Corollary 1.3, or something equivalent, is in [Z86] or in later literature. A human reader should check [Z86] before any priority is asserted.
- **Multiset partitions and factorizations.** The poset $V_\lambda$ appears as the poset of partitions of a multiset in Hersh–Kleinberg [HK09] (Möbius-function questions) and in the companion papers [P1, P2, P3] of this series. The companion papers use $G_\lambda\subseteq\operatorname{Aut}(V_\lambda)$ but do not claim equality.
- **Other refinement posets.** Automorphism groups have been determined for several relatives of $\Pi_n$: non-crossing partition lattices (dihedral groups), variants of the partition lattice (generalized wreath products), and posets of partitions arising from block structures (generalized wreath products of symmetric groups). We found these through search-result descriptions and abstracts only; none of them concerns multiset partitions or partitions of an integer.
- **Not found.** Bounded web searches on 2026-12-16 (JST) for the automorphism group of the integer-partition refinement poset, of the multiset partition lattice/poset, and for whether the factorization poset determines the prime signature, found no statement of Theorems 1.1 or 1.2 or Corollary 1.3. MathOverflow and Stack Exchange pages were excluded and not fetched. **These are bounded searches; no stronger novelty claim is made.**

### 1.4. Plan

Section 2 collects elementary facts. Section 3 proves the two structural lemmas (U: lower intervals of singleton coatoms; T: elements without singleton blocks are determined from below). Section 4 reduces both theorems to a condition (C′) on non-singleton coatoms. Section 5 proves (C′) for one colour and Section 6 for several colours. Section 7 runs the induction. Section 8 lists every computer-assisted step and the verifier. Section 9 explains which simpler approaches fail, Section 10 lists open problems, Section 11 records provenance and the refereeing history, Section 12 the references.

## 2. Elementary facts

**Proposition 2.1 (grading).** $V_\lambda$ is graded by $r(\pi)=N-b(\pi)$, of rank $N-1$; $\pi'$ covers $\pi$ if and only if $\pi'$ is obtained from $\pi$ by merging two blocks. Consequently $V_\lambda\not\cong V_{\lambda'}$ when $\lvert\lambda\rvert\ne\lvert\lambda'\rvert$.

*Proof.* If $\pi<\pi'$, the grouping defining the order has at least one group with two or more blocks; merging two blocks of such a group gives $\pi<\pi''\le\pi'$ with $b(\pi'')=b(\pi)-1$. Hence every cover is a binary merge, and every maximal chain from $\pi$ to $\pi'$ has $b(\pi)-b(\pi')$ steps. $\square$

**Proposition 2.2 (counts at the ends).** Let $N\ge2$.
(a) The atoms of $V_\lambda$ are $\hat0$ with two singletons $e_i,e_j$ ($i<j$) merged, and, when $\lambda_i\ge2$, $\hat0$ with two copies of $e_i$ merged. Hence there are $\binom d2+a$ atoms, $a=\#\lbrace i:\lambda_i\ge2\rbrace$.
(b) The coatoms are the elements $\lbrace\alpha,\lambda-\alpha\rbrace$ with $0<\alpha<\lambda$. The number of unordered splits $v=v_1+v_2$ of a nonzero vector $v$ into nonzero vectors is

```math
s(v)=\frac{P(v)-2+\varepsilon(v)}2,\qquad P(v)=\prod_i(v_i+1),\quad \varepsilon(v)=\begin{cases}1&\text{all }v_i\text{ even},\\0&\text{otherwise},\end{cases}
\tag{2.1}
```

since the $P(v)-2$ proper nonzero subvectors pair off under $u\mapsto v-u$ with one fixed point $v/2$ exactly when all coordinates are even. $V_\lambda$ has $s(\lambda)$ coatoms.
(c) If $N\ge3$, the singleton coatoms $c_i$ of distinct colours are distinct. (If $c_i=c_j$ with $i\ne j$ then $e_i=\lambda-e_j$, so $\lambda=e_i+e_j$ and $N=2$.) $\square$

**Proposition 2.3 (faithfulness).** $G_\lambda$ acts faithfully on $V_\lambda$ unless $\lambda=(1,1)$.

*Proof.* For $N\ge3$: if $g(i)=j\ne i$ then $g$ maps $c_i$ to $c_j\ne c_i$ (Proposition 2.2(c)). For $N\le2$: $G_{(1)}$ and $G_{(2)}$ are trivial, and for $(1,1)$ the swap fixes both elements of $V_{(1,1)}$. $\square$

**Proposition 2.4 (one atom).** If $\lvert\mu\rvert\ge3$ and $V_\mu$ has exactly one atom, then $\mu=(\lvert\mu\rvert)$.

*Proof.* $\binom d2+a=1$ forces $d=1,a=1$ or $d=2,a=0$; the latter is $(1,1)$, of mass two. $\square$

## 3. Two structural lemmas

Let $W\subseteq V_\lambda$ be the set of elements having at least one singleton block, and $F=V_\lambda\setminus W$. Merging never creates a singleton, so $F$ is an up-set. For $\pi\in V_\lambda$ put $L(\pi)=\lbrace\sigma\in W:\sigma\le\pi\rbrace$.

**Lemma 3.1 (U).** Let $N\ge2$ and $\lambda_i\ge1$, $\mu=\lambda-e_i$.
(a) $\pi\le c_i$ if and only if $\pi$ has a block equal to $e_i$.
(b) The map $\iota_i:V_\mu\to V_\lambda$, $\sigma\mapsto\sigma\uplus\lbrace e_i\rbrace$, is an isomorphism of $V_\mu$ onto the lower interval $[\hat0,c_i]$; it preserves rank.
(c) If $N\ge3$ and $j\ne i$ is a colour of $\lambda$, then $c'_j=\lbrace\mu-e_j,e_j\rbrace$ is a singleton coatom of $V_\mu$ and $\iota_i^{-1}\bigl([\hat0,c_i]\cap[\hat0,c_j]\bigr)=[\hat0,c'_j]$.

*Proof.* (a) If $\pi\le c_i$, the group of blocks of $\pi$ summing to $e_i$ consists of one block $e_i$. Conversely, if $\pi=\sigma\uplus\lbrace e_i\rbrace$, group all blocks of $\sigma$ together. (b) By (a) $\iota_i$ is a bijection onto $[\hat0,c_i]$, with inverse "delete one block $e_i$" (copies of $e_i$ are indistinguishable). If $\sigma\le\sigma'$, extend the grouping by the group $\lbrace e_i\rbrace$. If $\sigma\uplus\lbrace e_i\rbrace\le\sigma'\uplus\lbrace e_i\rbrace$, the group summing to the added block $e_i$ of the larger element is a single block $e_i$ of the smaller one; deleting both gives a grouping of $\sigma$ onto $\sigma'$. Ranks: $(N-1)-b(\sigma)=N-(b(\sigma)+1)$. (c) $\mu_j=\lambda_j\ge1$, and $\mu-e_j\ne0$ because $\lvert\mu\rvert\ge2$. For $j\ne i$, $\sigma\uplus\lbrace e_i\rbrace$ has a block $e_j$ if and only if $\sigma$ has; apply (a) in $V_\lambda$ and in $V_\mu$. $\square$

**Lemma 3.2 (T).** If $\pi,\pi'\in F$ have the same rank and $L(\pi)=L(\pi')$, then $\pi=\pi'$.

*Proof.* Let $k=b(\pi)=b(\pi')$. If $k=1$ both are $\hat1$. Let $k\ge2$, let $m(\cdot)$ denote the smallest mass of a block, let $B_0$ be a block of $\pi$ of mass $m(\pi)\ge2$, and $S=\pi\setminus\lbrace B_0\rbrace$ (as multisets). The element $\rho=S\uplus(B_0\text{ split into singletons})$ lies in $W$ and $\rho\le\pi$, so $\rho\in L(\pi)=L(\pi')$ and $\rho\le\pi'$. Group the blocks of $\rho$ according to the $k$ blocks of $\pi'$. At most $k-1$ groups contain a block of $S$, so $h\ge1$ groups consist of singletons of $B_0$ only; each is a block of $\pi'\in F$, of mass at least two, and their masses add up to at most $m(\pi)$. If $h\ge2$, each such block has mass at most $m(\pi)-2$. If $h=1$, each of the other $k-1$ groups contains exactly one block of $S$; if moreover the singleton group has mass $m(\pi)$, it contains all singletons of $B_0$, so it sums to $B_0$ and the other groups contain no singleton, i.e. $\pi'=\pi$. Hence $\pi'\ne\pi$ implies $m(\pi')<m(\pi)$. Exchanging the roles gives $m(\pi)<m(\pi')$, a contradiction. $\square$

**Corollary 3.3.** An automorphism $\psi$ of $V_\lambda$ that fixes $W$ pointwise is the identity.

*Proof.* $\psi$ preserves rank and maps $F$ to $F$. For $\pi\in F$, $L(\psi\pi)=\psi(L(\pi))=L(\pi)$, so $\psi\pi=\pi$ by Lemma 3.2. $\square$

Note that $W=\bigcup_i[\hat0,c_i]$ by Lemma 3.1(a), and that the proof of Lemma 3.2 uses the equal-rank hypothesis (to have $b(\pi')=k$).

## 4. Reduction to a condition on coatoms

Consider the following conditions on a shape $\lambda$ of mass $N$.

- **(C)** Every automorphism of $V_\lambda$ maps the set of singleton coatoms onto itself.
- **(C′)** For every non-singleton coatom $c$ of $V_\lambda$ and every shape $\mu$ of mass $N-1$, $[\hat0,c]\not\cong V_\mu$.

**Lemma 4.1.** (C′) implies (C). More precisely, under (C′) the singleton coatoms of $V_\lambda$ are exactly the coatoms $c$ for which $[\hat0,c]$ is isomorphic to some $V_\mu$, and this description is invariant under isomorphisms $V_\lambda\to V_{\lambda'}$ between shapes that both satisfy (C′).

*Proof.* By Lemma 3.1(b), $[\hat0,c_i]\cong V_{\lambda-e_i}$. A lower interval of a coatom has rank $N-2$, so it can only be isomorphic to some $V_\mu$ with $\lvert\mu\rvert=N-1$ (Proposition 2.1). $\square$

**Theorem 4.2 (reduction for automorphisms; proved).** Let $N\ge7$ and $\lvert\lambda\rvert=N$. Assume H1 for every shape $\mathrm{shape}(\lambda-e_i)$, and H2(N−1) for the comparison of the shapes $\mathrm{shape}(\lambda-e_i)$. If $\varphi\in\operatorname{Aut}(V_\lambda)$ maps the set of singleton coatoms onto itself, then $\varphi$ is induced by an element of $G_\lambda$. (For $d=1$ only H1 for $(N-1)$ is used.)

*Proof.* *Step 1 (colour permutation).* Write $\varphi(c_i)=c_{\pi(i)}$; $\pi$ is a permutation by Proposition 2.2(c). Then $V_{\lambda-e_i}\cong[\hat0,c_i]\cong[\hat0,c_{\pi(i)}]\cong V_{\lambda-e_{\pi(i)}}$, so by H2(N−1) the shapes of $\lambda-e_i$ and $\lambda-e_{\pi(i)}$ are equal (here $N-1\ge6$, so the exception $(2),(1,1)$ is irrelevant). Equal shapes have equal sums of squares of parts; deleting one from a part $u$ lowers $\sum_k\lambda_k^2$ by $2u-1$ (also when $u=1$). Hence $\lambda_i=\lambda_{\pi(i)}$, i.e. $\pi\in G_\lambda$, and $\pi$ acting on $V_\lambda$ maps $c_i$ to $c_{\pi(i)}$. Put $\psi=\pi^{-1}\varphi$; it fixes every $c_i$. (For $d=1$ there is one singleton coatom and this step is empty.)

*Step 2 (each interval $[\hat0,c_i]$ is fixed pointwise).* $\psi$ restricts to an automorphism of $[\hat0,c_i]$, so $\tau=\iota_i^{-1}\psi\iota_i\in\operatorname{Aut}(V_\mu)$, $\mu=\lambda-e_i$. By H1, $\tau$ is induced by a colour permutation $t$ of $\mu$ preserving $\mu$. If $d=1$, $t$ is trivial. If $d\ge2$: for each colour $j\ne i$, $\psi$ fixes $c_j$, so it preserves $[\hat0,c_i]\cap[\hat0,c_j]$; by Lemma 3.1(c), $\tau$ preserves $[\hat0,c'_j]$ and hence fixes its top $c'_j$. But $t$ maps $c'_j$ to $c'_{t(j)}$, and singleton coatoms of $V_\mu$ of distinct colours are distinct ($\lvert\mu\rvert\ge3$), so $t(j)=j$. Thus $t$ fixes all colours $j\ne i$, hence also colour $i$ if it occurs in $\mu$; $t$ is the identity and $\psi$ is the identity on $[\hat0,c_i]$. (Uniqueness of $t$ is not needed: the conclusion holds for any $t$ inducing $\tau$.)

*Step 3.* $\psi$ fixes $W=\bigcup_i[\hat0,c_i]$ pointwise, so $\psi=\mathrm{id}$ by Corollary 3.3, and $\varphi=\pi$. $\square$

**Lemma 4.3 (recovering a shape from its deletions).** Let $d\ge2$. The shape $\lambda$ is determined by $d$ and by the multiset $\lbrace\mathrm{shape}(\lambda-e_i):1\le i\le d\rbrace$.

*Proof.* Let $m_v$ be the number of parts of $\lambda$ equal to $v$, and $T_v$ the total number of parts equal to $v$ in all the shapes $\mathrm{shape}(\lambda-e_i)$. Deleting from a part $u$ removes one part $u$ and adds a part $u-1$ (when $u\ge2$), so for every $v\ge1$

```math
T_v=(d-m_v-m_{v+1})\,m_v+m_v(m_v-1)+m_{v+1}(m_v+1)=(d-1)\,m_v+m_{v+1}.
```

Since $m_v=0$ for large $v$, the values $m_v=(T_v-m_{v+1})/(d-1)$ are determined from the top down. $\square$

**Theorem 4.4 (reduction for reconstruction; proved).** Let $N\ge7$. Assume H2(N−1) and that every shape of mass $N$ satisfies (C′). Then H2(N) holds.

*Proof.* Let $\Phi:V_\lambda\to V_{\lambda'}$ be an isomorphism, $\lvert\lambda\rvert=\lvert\lambda'\rvert=N$. By Lemma 4.1 applied to both shapes, $\Phi$ maps singleton coatoms bijectively to singleton coatoms. So $d=d'$ (Proposition 2.2(c)), and there is a bijection $i\mapsto i'$ with $V_{\lambda-e_i}\cong V_{\lambda'-e_{i'}}$, hence $\mathrm{shape}(\lambda-e_i)=\mathrm{shape}(\lambda'-e_{i'})$ by H2(N−1). If $d=1$, $\lambda=(N)=\lambda'$; if $d\ge2$, $\lambda=\lambda'$ by Lemma 4.3. $\square$

So both theorems follow by induction once (C′) is known for every shape of mass at least seven. This is done in Sections 5 and 6.

## 5. Condition (C′) for one colour

For $\lambda=(n)$ the coatoms are $\lbrace a,n-a\rbrace$, $1\le a\le n/2$; the singleton coatom is $a=1$. For $a\ge2$ the interval $[\hat0,\lbrace a,n-a\rbrace]$ contains exactly one atom (that of $V_{(n)}$, the partition $2+1+\cdots+1$), so by Proposition 2.4 it can only be isomorphic to $V_{(n-1)}$ among the $V_\mu$ with $\lvert\mu\rvert=n-1\ge3$. Hence (C′) for $(n)$ is equivalent to

```math
[\hat0,\lbrace a,n-a\rbrace]\not\cong V_{(n-1)}\qquad(2\le a\le n/2).
\tag{5.1}
```

A partition $\pi$ of $n$ lies below $\lbrace a,n-a\rbrace$ if and only if some sub-multiset of its parts has sum $a$. Let

- $X(n,a)$ be the number of partitions of $n$ into exactly four parts having a sub-multiset with sum $a$ (the elements of rank $n-4$ of the interval), and
- $Y(n)=p_3(n-1)$, the number of partitions of $n-1$ into exactly three parts (the elements of rank $n-4$ of $V_{(n-1)}$).

An isomorphism in (5.1) would preserve rank, so $X(n,a)\ne Y(n)$ implies (5.1).

**Fact 5.1.** $p_3(m)=\lfloor(m^2+6)/12\rfloor$ for all $m\ge0$, and $\lvert p_3(m)-m^2/12\rvert\le1/3$.

*Proof.* Partitions $x\le y\le z$ of $m$ with $x\ge3$ correspond bijectively (subtract 2 from each part) to partitions of $m-6$ into three parts. Those with $x=1$ number $\lfloor(m-1)/2\rfloor$ and those with $x=2$ number $\lfloor(m-2)/2\rfloor-1$, for $m\ge4$. Hence $p_3(m)-p_3(m-6)=m-3$ for $m\ge6$. The right-hand side $f(m)=\lfloor(m^2+6)/12\rfloor$ satisfies the same recursion, because $(m^2+6)-((m-6)^2+6)=12(m-3)$, and $p_3(m)=f(m)$ for $m=0,\ldots,5$ (values $0,0,0,1,1,2$). Since $m^2\bmod12\in\lbrace0,1,4,9\rbrace$, $f(m)-m^2/12\in\lbrace0,-\tfrac1{12},-\tfrac13,\tfrac14\rbrace$. $\square$

**Theorem 5.2 ((C′) for one colour; computer-assisted, the finite part $6\le n\le26$ is computational).** For every $n\ge6$ and $2\le a\le n/2$, $[\hat0,\lbrace a,n-a\rbrace]\not\cong V_{(n-1)}$.

### 5.1. The case $a<n/2$, $n\ge27$: $X>Y$

The following three sets of four-part partitions of $n$ are pairwise disjoint and are counted by $X(n,a)$:

- $\mathcal A=\lbrace\lbrace a\rbrace\uplus\tau\rbrace$, $\tau$ a partition of $n-a$ into three parts; $\lvert\mathcal A\rvert=p_3(n-a)$ (remove one part $a$).
- $\mathcal C=\lbrace\tau\uplus\lbrace n-a\rbrace\rbrace$, $\tau$ a partition of $a$ into three parts; $\lvert\mathcal C\rvert=p_3(a)$ ($n-a>a$ is the unique largest part). No element of $\mathcal C$ has a part $a$ (parts of $\tau$ are at most $a-2$), so $\mathcal C\cap\mathcal A=\varnothing$.
- $\mathcal B'=\lbrace\lbrace p,a-p,s,n-a-s\rbrace: 1\le p\le a/2,\ 1\le s\le(n-a)/2\rbrace$ without a part equal to $a$. It is disjoint from $\mathcal A$ by definition, and from $\mathcal C$ because all its parts are smaller than $n-a$.

*The map $(p,s)\mapsto\lbrace p,a-p,s,n-a-s\rbrace$ is injective when $a\ne n-a$.* Write the multiset as $w,x,y,z$ with $w+x=a$, $y+z=n-a$. A different pairing of the four positions with sums $\lbrace a,n-a\rbrace$ is $\lbrace w,y\rbrace\lbrace x,z\rbrace$ or $\lbrace w,z\rbrace\lbrace x,y\rbrace$. If $w+y=a$ then $y=x$; if $x+z=a$ then $z=w$; if $w+z=a$ then $z=x$; if $x+y=a$ then $y=w$. In every case the pair with sum $a$ is the multiset $\lbrace w,x\rbrace$, and the other pair is the rest. So $p$ and $s$ are determined.

A part equal to $a$ occurs only for $s\in\lbrace a,n-2a\rbrace$, so $\lvert\mathcal B'\rvert\ge\lfloor a/2\rfloor(\lfloor(n-a)/2\rfloor-2)$, and

```math
X(n,a)\ \ge\ L(n,a)=p_3(n-a)+p_3(a)+\lfloor a/2\rfloor\bigl(\lfloor(n-a)/2\rfloor-2\bigr).
```

For $n\ge27$ and $2\le a<n/2$ we have $n-a\ge14$, so $\lfloor a/2\rfloor\ge(a-1)/2\ge0$ and $\lfloor(n-a)/2\rfloor-2\ge(n-a-5)/2\ge0$. With Fact 5.1,

```math
12\,(L-Y)\ \ge\ (n-a)^2+a^2-8+3(a-1)(n-a-5)-(n-1)^2-4\ =\ f(n,a):=a(n-a)-12a-n+2 .
```

$f$ is concave in $a$, so on $2\le a\le\lfloor(n-1)/2\rfloor$ its minimum is at an end: $f(n,2)=n-26\ge1$; for odd $n$, $f(n,\tfrac{n-1}2)=\tfrac{(n-1)(n-23)}4-n+2\ge(n-1)-n+2=1$; for even $n\ge28$, $f(n,\tfrac n2-1)=(\tfrac n2-1)(\tfrac n2-11)-n+2\ge3(\tfrac n2-1)-n+2=\tfrac n2-1>0$. Hence $X\ge L>Y$. $\square$

### 5.2. The case $a=n/2$, $n\ge12$ even: $X<Y$

A four-part partition with a sub-multiset of sum $a=n/2$ either has a part $a$ (sub-multisets of size one or three), and is then $\lbrace a\rbrace\uplus\tau$ with $\tau$ a partition of $a$ into three parts, or splits into two pairs with sum $a$ each, i.e. is an unordered pair (with repetition) of two-part partitions of $a$. With $k=\lfloor n/4\rfloor$,

```math
X(n,n/2)\le p_3(n/2)+\tbinom{k+1}2\le\frac{n^2}{48}+\frac13+\frac{n^2}{32}+\frac n8<\frac{(n-1)^2}{12}-\frac13\le Y(n),
```

where the strict inequality is, after multiplying by 96, $3n^2-28n-56>0$, true for $n\ge12$ ($40$ at $n=12$, increasing). $\square$

### 5.3. The finite range $6\le n\le26$ (computer-assisted)

Sections 5.1 and 5.2 leave $6\le n\le26$ with $a<n/2$, and $n\le10$ with $a=n/2$. The verifier (`check_onecolour`, part (2)) computes $X(n,a)$ exactly for all $6\le n\le26$, $2\le a\le n/2$, by enumerating the four-part partitions of $n$ and their subset sums, and finds $X\ne Y$ except for exactly nine pairs:

```math
(n,a)\in\lbrace(6,2),(6,3),(7,2),(7,3),(8,3),(8,4),(9,4),(10,3),(12,5)\rbrace .
```

In particular, for $13\le n\le26$ there is no exception. For the nine pairs:

- $(6,2),(6,3),(8,4)$: the interval has $3,1,2$ coatoms and $V_{(n-1)}$ has $2,2,3$ coatoms, respectively (coatoms of the interval are three-part partitions of $n$ with a part or a pair summing to $a$; coatoms of $V_{(n-1)}$ number $\lfloor(n-1)/2\rfloor$). For instance $[\hat0,\lbrace2,4\rbrace]$ in $V_{(6)}$ has the coatoms $1+1+4$, $1+2+3$, $2+2+2$, while $V_{(5)}$ has $1+4$, $2+3$.
- The other six pairs have equal rank vectors (that is why a finer invariant is needed). Table 5.1 gives, for each, one rank and an invariant that differs; it can be checked by hand. Here $\ell(\pi)$ is the number of lower covers, $\ell(\pi)=\sum_t\lfloor t/2\rfloor$ over the *distinct* part sizes $t$ of $\pi$ (splitting different part sizes gives different partitions; equal parts give the same ones), and is the same in the interval as in $V_{(n)}$ because the interval is a down-set. For $(7,3)$, $u(\pi)$ is the number of upper covers inside the interval (resp. inside $V_{(6)}$).

**Table 5.1 (hand-checkable non-isomorphism certificates).**

| $(n,a)$ | rank | elements of the interval at this rank | invariant there | elements of $V_{(n-1)}$ at this rank | invariant there |
|---|---:|---|---|---|---|
| $(7,2)$ | 4 | $1{+}1{+}5,\ 1{+}2{+}4,\ 2{+}2{+}3$ | $\ell$: $2,3,2$ | $1{+}5,\ 2{+}4,\ 3{+}3$ | $\ell$: $2,3,1$ |
| $(7,3)$ | 3 | $1{+}1{+}1{+}4,\ 1{+}1{+}2{+}3,\ 1{+}2{+}2{+}2$ | $(\ell,u)$: $(2,1),(2,3),(1,2)$ | $1{+}1{+}4,\ 1{+}2{+}3,\ 2{+}2{+}2$ | $(\ell,u)$: $(2,2),(2,3),(1,1)$ |
| $(8,3)$ | 5 | $1{+}2{+}5,\ 1{+}3{+}4,\ 2{+}3{+}3$ | $\ell$: $3,3,2$ | $1{+}6,\ 2{+}5,\ 3{+}4$ | $\ell$: $3,3,3$ |
| $(9,4)$ | 5 | $1{+}1{+}2{+}5,\ 1{+}1{+}3{+}4,\ 1{+}2{+}2{+}4,\ 1{+}2{+}3{+}3,\ 2{+}2{+}2{+}3$ | $\ell$: $3,3,3,2,2$ | $1{+}1{+}6,\ 1{+}2{+}5,\ 1{+}3{+}4,\ 2{+}2{+}4,\ 2{+}3{+}3$ | $\ell$: $3,3,3,3,2$ |
| $(10,3)$ | 7 | $1{+}2{+}7,\ 1{+}3{+}6,\ 2{+}3{+}5,\ 3{+}3{+}4$ | $\ell$: $4,4,4,3$ | $1{+}8,\ 2{+}7,\ 3{+}6,\ 4{+}5$ | $\ell$: $4,4,4,4$ |
| $(12,5)$ | 9 | $1{+}4{+}7,\ 1{+}5{+}6,\ 2{+}3{+}7,\ 2{+}5{+}5,\ 3{+}4{+}5$ | $\ell$: $5,5,5,3,5$ | $1{+}10,\ 2{+}9,\ 3{+}8,\ 4{+}7,\ 5{+}6$ | $\ell$: $5,5,5,5,5$ |

In each row the multisets of the invariant differ, so no rank-preserving bijection preserves covers, and the interval is not isomorphic to $V_{(n-1)}$. For $(7,3)$, for example: $1{+}1{+}1{+}4$ has lower covers $1{+}1{+}1{+}1{+}3$, $1{+}1{+}1{+}2{+}2$ and, inside the interval, the single upper cover $1{+}2{+}4$ (the merge $1{+}1{+}1{+}4\to1{+}1{+}5$ leaves the interval, as $1{+}1{+}5$ has no subset with sum 3). The certificates were taken from the referee report [ANS-248]; we recounted each by hand and the verifier recomputes the element lists and both invariants from the Hasse diagram and from the formula for $\ell$ (`check_onecolour`, part (4)). They replace the exhaustive isomorphism search of the source report [ANS-244] for these six pairs.

*Proof of Theorem 5.2.* Section 5.1 ($n\ge27$, $a<n/2$), Section 5.2 ($n\ge12$, $a=n/2$), and Section 5.3 for the rest. $\square$

**Remark 5.3.** Theorem 6.4 below also covers one colour whenever $n-a\ge14$ (as $s((m))=\lfloor m/2\rfloor$). We do not use it here. The pairs $(4,2)$ and $(5,2)$ are genuine isomorphisms $[\hat0,\lbrace2,n-2\rbrace]\cong V_{(n-1)}$; they produce the exceptions $(4)$ and $(5)$ of Theorem 1.1(b).

## 6. Condition (C′) for several colours

### 6.1. The invariant $D$

**Definition 6.1.** Let $P$ be a finite graded poset with a greatest element. For a coatom $c$ of $P$ let

```math
D_P(c)=\#\lbrace w<c:\ w\text{ has corank }2\text{ in }P\text{ and exactly two upper covers in }P\rbrace .
```

An isomorphism $P\to Q$ maps coatoms to coatoms and preserves $D$, so the multiset of the values $D_P(c)$ is an isomorphism invariant. We apply it with $P=V_\nu$ (coatoms have two blocks, the counted $w$ three blocks) and with $P=I=[\hat0,c]\subseteq V_\lambda$ for a coatom $c$ of $V_\lambda$ (coatoms of $I$ have three blocks, the counted $w$ four blocks, and upper covers are counted **inside** $I$).

**Lemma 6.2 (upper bound in $V_\nu$; proved).** For every shape $\nu$ and every coatom $c$ of $V_\nu$, $D_{V_\nu}(c)\le3$.

*Proof.* A corank-two element is $w=\lbrace x,y,z\rbrace$, with upper covers $\lbrace x+y,z\rbrace$, $\lbrace x+z,y\rbrace$, $\lbrace y+z,x\rbrace$. If $x,y,z$ are pairwise distinct these are distinct ($\lbrace x+y,z\rbrace=\lbrace x+z,y\rbrace$ forces $y=z$ or $x=0$). If all are equal there is one cover. So $w$ has exactly two upper covers if and only if $w=\lbrace x,x,z\rbrace$ with $z\ne x$; its covers are $\lbrace2x,z\rbrace$ and $\lbrace x,x+z\rbrace$, which are distinct. Such $w$ is determined by $x$. Let $c=\lbrace\gamma,\delta\rbrace$ and $w<c$; since $V_\nu$ is graded, $c$ is one of the two covers. If $c=\lbrace2x,z\rbrace$ then $2x\in\lbrace\gamma,\delta\rbrace$: at most two values of $x$. If $c=\lbrace x,x+z\rbrace$ then $x\in\lbrace\gamma,\delta\rbrace$ and the other block exceeds $x$ (coordinatewise $\ge$, not equal); this cannot hold for both choices: at most one value. So $D(c)\le3$. $\square$

The bound is per coatom: the total number of three-block elements with two upper covers is unbounded. For example (all counted by hand and by the verifier, `check_D` part (2)): $V_{(6)}$ has one such element ($1{+}1{+}4$) and $D$-values $0,1,1$ on its three coatoms; $V_{(4,4)}$ has seven (the repeated block $x\in\lbrace(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)\rbrace$) and $D$-values $0^3,1^6,2,3,3$, the value $3$ occurring at $\lbrace(0,2),(4,2)\rbrace$ and $\lbrace(2,0),(2,4)\rbrace$; $V_{(2,2,2)}$ has six and $D$-values $0^4,1^6,2^3$.

### 6.2. A lower bound in the intervals

**Lemma 6.3 (lower bound in $I$; proved).** Let $c=\lbrace\alpha,\beta\rbrace$ be a coatom of $V_\lambda$ with $\lvert\alpha\rvert,\lvert\beta\rvert\ge2$, and $I=[\hat0,c]$.

(a) Let $\alpha\ne\beta$. Call a split $\alpha=\alpha_1+\alpha_2$ (nonzero parts) *admissible* if $\alpha_1\ne\beta\ne\alpha_2$. An admissible split exists **unless $\alpha=3e_i$ and $\beta=2e_i$ for some colour $i$** (which happens only for $\lambda=(5)$). For every admissible split, $a=\lbrace\alpha_1,\alpha_2,\beta\rbrace$ is a coatom of $I$ with $D_I(a)\ge s(\beta)-3$.

(b) Let $\alpha=\beta$. For every split $\alpha=\alpha_1+\alpha_2$, $a=\lbrace\alpha_1,\alpha_2,\alpha\rbrace$ is a coatom of $I$ with $D_I(a)\ge s(\alpha)-1$.

*Proof.* The top of $I$ has two blocks, so the coatoms of $I$ have three blocks and its corank-two elements four. A three-block element $\pi$ lies in $I$ if and only if one of its blocks equals $\alpha$ or $\beta$: a grouping of three blocks into two nonempty groups has a group with one block, and if a block equals $\alpha$ the other two sum to $\beta$ (and symmetrically).

*Existence in (a).* At most one split of $\alpha$ has $\beta$ as a part, namely $\lbrace\beta,\alpha-\beta\rbrace$. So an admissible split exists if $s(\alpha)\ge2$. By (2.1), $s(\alpha)=1$ means $P(\alpha)+\varepsilon(\alpha)=4$, i.e. $\mathrm{shape}(\alpha)\in\lbrace(2),(1,1),(3)\rbrace$. For $(2)$ and $(1,1)$ the only split has two singleton parts, which differ from $\beta$ as $\lvert\beta\rvert\ge2$. For $\alpha=3e_i$ the only split is $\lbrace e_i,2e_i\rbrace$, which is admissible unless $\beta=2e_i$. Then $\lambda=\alpha+\beta=5e_i$.

*Bound in (a).* For each split $\beta=\beta_1+\beta_2$ put $w=\lbrace\alpha_1,\alpha_2,\beta_1,\beta_2\rbrace\in I$; distinct splits of $\beta$ give distinct $w$ (cancel $\alpha_1,\alpha_2$). The upper covers of $w$ in $V_\lambda$ are its six pairwise merges. Merging $\beta_1+\beta_2$ gives $a$. Merging $\alpha_1+\alpha_2$ gives $b=\lbrace\alpha,\beta_1,\beta_2\rbrace\in I$, and $b\ne a$ since $\alpha\notin\lbrace\alpha_1,\alpha_2,\beta\rbrace$. A crossed merge gives $\lbrace\alpha_i+\beta_j,\alpha_{3-i},\beta_{3-j}\rbrace$, which lies in $I$ only if one of its blocks is $\alpha$ or $\beta$: $\alpha_i+\beta_j=\alpha$ iff $\beta_j=\alpha_{3-i}$; $\alpha_i+\beta_j=\beta$ iff $\beta_{3-j}=\alpha_i$; $\alpha_{3-i}=\alpha$ is impossible and $\alpha_{3-i}=\beta$ is excluded by admissibility; $\beta_{3-j}=\beta$ is impossible; $\beta_{3-j}=\alpha$ is possible. So if the split of $\beta$ has none of $\alpha_1,\alpha_2,\alpha$ as a part, then $w$ has exactly the two upper covers $a\ne b$ in $I$, and $w<a$. A given value is a part of at most one split of $\beta$, so at most three splits are lost: $D_I(a)\ge s(\beta)-3$.

*(b).* For a split $\gamma=\lbrace\gamma_1,\gamma_2\rbrace\ne\lbrace\alpha_1,\alpha_2\rbrace$ of $\alpha$ put $w=\lbrace\alpha_1,\alpha_2,\gamma_1,\gamma_2\rbrace$. Its merges $\gamma_1+\gamma_2\to a$ and $\alpha_1+\alpha_2\to\lbrace\alpha,\gamma_1,\gamma_2\rbrace\ne a$ lie in $I$. A crossed merge $\alpha_i+\gamma_j$ lies in $I$ only if a block equals $\alpha$; $\alpha_{3-i}$ and $\gamma_{3-j}$ cannot, and $\alpha_i+\gamma_j=\alpha$ forces $\gamma_j=\alpha_{3-i}$, $\gamma_{3-j}=\alpha_i$, i.e. the same split. Distinct $\gamma$ give distinct $w$, so $D_I(a)\ge s(\alpha)-1$. $\square$

**Correction history.** The source report stated the existence in (a) without exception, with the false justification "$s(\alpha)=1$ implies $\lvert\alpha\rvert=2$"; the counterexample $\alpha=(3)$, $\beta=(2)$ and the repair above are due to the Codex referee [ANS-248]. The source verification checked the bound only for admissible splits and could not detect the error. Our verifier also checks existence (`check_D` part (4)): among all non-singleton coatoms of all shapes of mass at most twelve, the only orientation without an admissible split is $\alpha=(3),\beta=(2)$ in $V_{(5)}$.

**Theorem 6.4 ($D$ separates; proved).** Let $c=\lbrace\alpha,\beta\rbrace$ be a coatom of $V_\lambda$ with $\lvert\alpha\rvert,\lvert\beta\rvert\ge2$. If

- $\alpha\ne\beta$ and $\max(s(\alpha),s(\beta))\ge7$, or
- $\alpha=\beta$ and $s(\alpha)\ge5$,

then $[\hat0,c]$ is not isomorphic to $V_\nu$ for any shape $\nu$.

*Proof.* Name the blocks so that $s(\beta)\ge7$ in the first case. Since $s(2e_i)=1$, $(\alpha,\beta)\ne(3e_i,2e_i)$, so by Lemma 6.3(a) an admissible split exists and $I$ has a coatom with $D_I\ge s(\beta)-3\ge4$. In the second case Lemma 6.3(b) gives $D_I\ge s(\alpha)-1\ge4$. By Lemma 6.2 every coatom of every $V_\nu$ has $D\le3$. $\square$

### 6.3. The finite residue (computer-assisted)

By (2.1), $s(v)\le6$ if and only if $P(v)\le14$ (if $P(v)=14$ some coordinate is odd; $P(v)=15$ forces all coordinates even and $s=7$), and $s(v)\le4$ if and only if $P(v)\le10$. The shapes $v$ with $\lvert v\rvert\ge2$ and $P(v)\le14$ are exactly the 22 shapes

```math
(2),(3),\ldots,(13),\ (1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(2,2),(3,2),\ (1,1,1),(2,1,1)
```

(one colour: $m+1\le14$; two colours $a\ge b$: $b=1,a\le6$ or $b=2,a\le3$; three colours: $(1,1,1),(2,1,1)$; four colours give $P\ge16$). Since $P(v)\ge1+\lvert v\rvert$, every such $v$ has mass at most 13. So a coatom not covered by Theorem 6.4 is a pair $\lbrace\alpha,\beta\rbrace$ of vectors whose shapes are in this list (with $s(\alpha)\le4$ if $\alpha=\beta$), together with an "overlap pattern" saying which colours of $\beta$ coincide with colours of $\alpha$ (an injective partial map); there are finitely many, of total mass $N\le26$ and with at most six colours.

**Proposition 6.5 (computer-assisted).** Up to permutation of colours there are exactly 778 such pairs; 704 of them have $d(\lambda)\ge2$. Of these, exactly 74 have $\max_aD_I(a)\le3$, distributed by mass as $N=4{:}\,6$, $5{:}\,15$, $6{:}\,28$, $7{:}\,13$, $8{:}\,7$, $9{:}\,4$, $10{:}\,1$. For each of the 25 with $N\ge7$, the rank vector of $[\hat0,c]$ differs from the rank vector of $V_\nu$ for every shape $\nu$ of mass $N-1$.

The 25 pairs are (written as $\lambda$ and $\lbrace\alpha,\beta\rbrace$, colours in the order of $\lambda$):
$N=7$: $(3,3,1)\lbrace(0,3,1),(3,0,0)\rbrace$; $(4,2,1)\lbrace(0,2,1),(4,0,0)\rbrace$; $(4,3)\lbrace(0,3),(4,0)\rbrace$; $(4,3)\lbrace(1,3),(3,0)\rbrace$; $(5,1,1)\lbrace(0,1,1),(5,0,0)\rbrace$; $(5,2)\lbrace(0,2),(5,0)\rbrace$; $(5,2)\lbrace(1,1),(4,1)\rbrace$; $(5,2)\lbrace(1,2),(4,0)\rbrace$; $(5,2)\lbrace(2,1),(3,1)\rbrace$; $(6,1)\lbrace(1,1),(5,0)\rbrace$; $(6,1)\lbrace(2,0),(4,1)\rbrace$; $(6,1)\lbrace(2,1),(4,0)\rbrace$; $(6,1)\lbrace(3,0),(3,1)\rbrace$.
$N=8$: $(4,4)\lbrace(0,4),(4,0)\rbrace$; $(5,3)\lbrace(0,3),(5,0)\rbrace$; $(6,1,1)\lbrace(0,1,1),(6,0,0)\rbrace$; $(6,2)\lbrace(0,2),(6,0)\rbrace$; $(6,2)\lbrace(3,1),(3,1)\rbrace$; $(7,1)\lbrace(1,1),(6,0)\rbrace$; $(7,1)\lbrace(3,0),(4,1)\rbrace$.
$N=9$: $(6,3)\lbrace(0,3),(6,0)\rbrace$; $(7,1,1)\lbrace(0,1,1),(7,0,0)\rbrace$; $(7,2)\lbrace(0,2),(7,0)\rbrace$; $(8,1)\lbrace(1,1),(7,0)\rbrace$.
$N=10$: $(7,3)\lbrace(0,3),(7,0)\rbrace$.

*How it is computed* (`check_residual`). The 22 shapes are regenerated from the condition $P(v)\le14$, not taken from the list. For every ordered pair of them and every injective partial map from the colours of $\beta$ to those of $\alpha$ (unmatched colours new), the pair is formed, the case $\alpha=\beta$ with $s(\alpha)>4$ is dropped, and the result is canonicalized under colour permutations. For each pair with at least two colours, $D_I$ is computed for every coatom of $I$ by listing the three- and four-block elements of $I$ (as unions of a multiset partition of $\alpha$ and one of $\beta$) and their merges, keeping a merge if it lies in $I$ (some sub-multiset of blocks sums to $\alpha$). Rank vectors of the 25 intervals are computed by listing all their elements, and those of $V_\nu$ by listing all multiset partitions of $\nu$. The combinatorial computation of $D$ is cross-checked against $D$ read off the Hasse diagram for all 1,340 coatom intervals of all shapes of mass at most 8 (`check_D` part (1)). As further cross-checks (computation only), the singleton-coatom intervals of all shapes of mass 7–9 have the same rank vectors as $V_{\lambda-e_i}$ (268 positive controls), and a brute-force pass over all 2,622 non-singleton coatoms of all multicolour shapes of mass 7–9 (without identifying colour permutations) finds none with $\max D\le3$ whose rank vector equals that of some $V_\nu$.

**Corollary 6.6 ((C′) for all masses $N\ge7$; computer-assisted).** Every shape of mass $N\ge7$ satisfies (C′).

*Proof.* One colour: Theorem 5.2 and the reduction (5.1). Several colours: a non-singleton coatom is either covered by Theorem 6.4, or it is, up to colour permutation, one of the 704 multicolour pairs of Proposition 6.5. Those with $\max_aD_I(a)\ge4$ are not isomorphic to any $V_\nu$ by Lemma 6.2. Those with $\max_aD_I(a)\le3$ have mass at most 10, and those of mass $N\ge7$ are separated from every $V_\nu$ with $\lvert\nu\rvert=N-1$ by rank vectors; an isomorphism $[\hat0,c]\cong V_\nu$ forces $\lvert\nu\rvert=N-1$ (Lemma 4.1). $\square$

The mass-six coatoms are not needed: the induction starts at mass six. (At mass six, among multicolour shapes, there are four non-singleton coatom intervals with the rank vector of some $V_\nu$ [ANS-246]; also, in one colour, $(7,2),(7,3),(8,3)$ show that rank vectors alone would not suffice above mass six.)

## 7. The induction and the main theorems

### 7.1. The starting point (computer-assisted)

**Proposition 7.1.** (a) H1(6) and H2(6) hold; more precisely, for each of the 11 shapes of mass 6, $\lvert\operatorname{Aut}(V_\lambda)\rvert=\lvert G_\lambda\rvert$ and the 11 rank vectors are pairwise distinct. (b) For masses $1\le N\le5$ the automorphism groups are as in Theorem 1.1(b), and rank vectors of distinct shapes of the same mass are distinct except for $(2),(1,1)$.

*How it is computed* (`check_base`). For each of the 29 shapes of mass at most six, the Hasse diagram is built, and all automorphisms are enumerated exactly by an individualization–refinement backtracking search in which every leaf is checked against all edges. Independently of that search, an upper bound for $\lvert\operatorname{Aut}\rvert$ is computed by orbit–stabilizer along one individualization path (Section 8.2), and the two must agree. The colour permutations are applied and checked to be automorphisms. For the five exceptions every non-identity automorphism is checked to be an involution (so $\operatorname{Aut}(V_{(5)})\cong(\mathbb Z/2)^2$) and the moved elements are listed (Theorem 1.1(b)). The table of orders for mass six:

| $\lambda$ | $(6)$ | $(5,1)$ | $(4,2)$ | $(4,1,1)$ | $(3,3)$ | $(3,2,1)$ | $(3,1,1,1)$ | $(2,2,2)$ | $(2,2,1,1)$ | $(2,1^4)$ | $(1^6)$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\lvert V_\lambda\rvert$ | 11 | 19 | 29 | 38 | 31 | 52 | 74 | 66 | 92 | 135 | 203 |
| $\lvert\operatorname{Aut}\rvert=\lvert G_\lambda\rvert$ | 1 | 1 | 1 | 2 | 2 | 1 | 6 | 6 | 4 | 24 | 720 |

### 7.2. The induction

**Theorem 7.2 (computer-assisted).** H1(N) and H2(N) hold for every $N\ge6$.

*Proof.* Induction on $N$; the case $N=6$ is Proposition 7.1(a). Let $N\ge7$ and assume H1(N−1) and H2(N−1). By Corollary 6.6 every shape of mass $N$ satisfies (C′). Theorem 4.4 gives H2(N). By Lemma 4.1 every shape of mass $N$ satisfies (C), so Theorem 4.2 (whose hypotheses are H1(N−1) and H2(N−1)) shows that every automorphism of every $V_\lambda$, $\lvert\lambda\rvert=N$, is induced by $G_\lambda$: this is H1(N). $\square$

*Proof of Theorem 1.1.* (a) Theorem 7.2 and faithfulness (Proposition 2.3). (b) Proposition 7.1(b). $\square$

*Proof of Theorem 1.2.* Different masses: Proposition 2.1. Mass at most six: Proposition 7.1. Mass at least seven: Theorem 7.2. $\square$

*Proof of Corollary 1.3.* $G_{(n)}$ is trivial; Theorem 1.1. (The one-colour case uses only H1 for $(n-1)$ at each step, Theorem 5.2 and the base $n=6$; it does not depend on Section 6.) $\square$

*Proof of Corollary 1.4.* $V_\lambda$ is the factorization poset of $\prod_ip_i^{\lambda_i}$, and $G_\lambda$ permutes primes with equal exponents. $\square$

### 7.3. Direct confirmations (computation only)

**Remark 7.3.** Theorem 1.1 has been confirmed directly, independently of the induction, for all shapes of mass 7, 8 and 9 (67 shapes; the largest is $(1^9)$ with 21,147 elements): the upper bound of Section 8.2 equals $\lvert G_\lambda\rvert$, and the generators of $G_\lambda$ are checked to be automorphisms acting on the singleton coatoms as the corresponding transpositions (`check_aut_direct`). For one colour, the upper bound of Section 8.2 equals one for $6\le n\le30$, proving $\operatorname{Aut}(V_{(n)})=1$ (`check_onecolour` part (6)); the source referee [ANS-243] reported discreteness of the refined rank colouring for $6\le n\le46$. These are not used in any proof.

**Remark 7.4.** The source computations [ANS-242] also covered all shapes of mass at most 9 by two independent programs and 39 of the 42 shapes of mass 10, and found rank vectors to separate all shapes of mass at most 14 except $(2),(1,1)$. These are quoted as computation only and are not replayed.

## 8. Computer-assisted parts and the verifier

### 8.1. What is used as a premise

| Premise | Used in | Range | Script (part) |
|---|---|---|---|
| $\operatorname{Aut}$ orders and rank vectors, mass $\le6$ | Proposition 7.1, base of Theorem 7.2, Theorem 1.1(b), Theorem 1.2 for mass $\le6$ | all 29 shapes of mass 1–6 | `check_base` |
| $X(n,a)\ne Y(n)$ except nine pairs | Theorem 5.2, Section 5.3 | $6\le n\le26$, $2\le a\le n/2$ | `check_onecolour` (2) |
| coatom counts for $(6,2),(6,3),(8,4)$; Table 5.1 | Theorem 5.2, Section 5.3 | nine pairs: three coatom-count comparisons and six hand-checkable certificates | `check_onecolour` (3), (4) |
| the residue 778 / 704 / 74 / 25, and rank-vector separation of the 25 | Proposition 6.5, Corollary 6.6 | all residual pairs, mass $\le26$; the 25 have mass 7–10 | `check_residual` (1)–(3) |

Everything else in the verifier is a sanity check of a proved statement or an independent confirmation, and is labelled so in the header of each script: Lemma 3.1, Lemma 3.2, Lemma 4.3 and Proposition 2.3 (`check_lemmas`); Fact 5.1 and the inequalities of Sections 5.1–5.2 on $27\le n\le300$, with exact $X$ for $n\le80$ (`check_onecolour` (1), (5)); Lemma 6.2 on all $V_\nu$, $\lvert\nu\rvert\le12$, and the hand counts of Section 6.1; Lemma 6.3 on all non-singleton coatoms of mass $\le10$ (bounds) and $\le12$ (existence) (`check_D`); the brute-force cross-check of Section 6.3 and the positive controls (`check_residual` (4), (3)); the direct confirmations of Remark 7.3 (`check_aut_direct`, `check_onecolour` (6)); and a hygiene check of the folder (`check_audit`).

### 8.2. Methods

All programs are Python 3 with the standard library only and exact integer arithmetic; they were written for this paper (`verify/common.py` holds the shared code) and import nothing from the source reports. Elements of $V_\lambda$ are sorted tuples of blocks; the Hasse diagram is generated by merging pairs of blocks.

*Exact enumeration of automorphisms* (mass $\le6$). Colours start from the rank function and are refined to an equitable colouring of the Hasse digraph (a vertex's new colour is its old colour with the sorted multisets of colours of its upper and lower covers, renamed canonically). Vertices are individualized one at a time in both copies, and only pairs whose refinement traces agree are followed; every discrete leaf is checked against all edges.

*Upper bound* (mass $\le9$). Along a single path: pick the smallest nontrivial cell $C$ of the current refined colouring, a vertex $v\in C$, and count the $w\in C$ whose individualized refinement has the same trace as that of $v$. Every automorphism fixing the previously chosen vertices preserves the current colouring and maps $v$ into the counted set, so by orbit–stabilizer $\lvert\operatorname{Aut}\rvert$ is at most the product of the counts. The lower bound $\lvert G_\lambda\rvert$ comes from checking that the generators of $G_\lambda$ are automorphisms together with faithfulness. This method stores only the current colouring, so memory stays small: the source referee [ANS-247] reported a peak footprint of about 105 GB for an exhaustive method on $(1^8)$; here mass 9, including $(1^9)$, takes about 0.2 GB.

### 8.3. Running it

```sh
python3 verify/run_all.py      # from this folder; all seven checks
python3 verify/check_D.py      # one check
```

`run_all.py` prints one PASS/FAIL line per check with wall-clock seconds and peak resident memory, and writes `verification_summary.txt`. The recorded run is given there (one laptop, Python 3.9.6, 2026-12-16 JST; times are indicative only). The whole run is designed to stay under 30 minutes and 4 GB; ranges were chosen accordingly (Lemma 6.3's bounds to mass 10 rather than 12 as in the source; the brute-force cross-check of Section 6.3 to mass 9 rather than 10 as in [ANS-247]).

## 9. Remarks on the method

- **Why not start from the atoms.** $V_\lambda$ is not atomistic: in $V_{(4)}$ the elements $2{+}2$ and $1{+}3$ lie above the same (unique) atom, and they are exactly the exceptional twins. An automorphism fixing all atoms need not be trivial in general. Working from the top (singleton coatoms) instead makes the colour permutation appear automatically (Theorem 4.2, Step 1).
- **Why another invariant.** Counting alone fails: atoms and corank-one counts of non-singleton coatom intervals agree with those of $V_{\lambda-e_i}$ in infinite families (e.g. $\lambda=(m,1)$, $c=\lbrace(2,0),(m-2,1)\rbrace$ [ANS-246]), and in one colour full rank vectors agree for $(7,2),(7,3),(8,3),(9,4),(10,3),(12,5)$. The invariant $D$ works because in $V_\nu$ "square" corank-two elements are the special elements $\lbrace x,x,z\rbrace$, whereas in $[\hat0,\lbrace\alpha,\beta\rbrace]$ almost every pair (split of $\alpha$, split of $\beta$) gives one.
- **What the computer does.** Outside mass six, the computer is used only to cover finitely many explicit cases that the inequalities miss: one-colour masses $6\le n\le26$ (of which only nine pairs are not settled by a single count, and six of those carry hand certificates) and the 704 multicolour residual intervals of Proposition 6.5 (mass at most 26), of which the computed $D$ settles all but 74 and rank vectors settle the 25 of mass 7–10. A reader who wants to avoid the computer for the 25 intervals would need an invariant beyond $D$ for them; we did not look for one.

## 10. Open problems

1. Replace the residual computation of Proposition 6.5 by a uniform argument (for instance a refinement of $D$ using corank three).
2. Is $V_\lambda$ always determined by its rank vector, apart from $(2),(1,1)$? This holds for mass at most 14 by computation [ANS-242] and is not proved.
3. The six one-colour pairs of Table 5.1 have equal rank vectors with non-isomorphic posets. (Settled, not open: for $n\ge6$ and $2\le a\le n/2$, the interval $[\hat0,\lbrace a,n-a\rbrace]$ and $V_{(n-1)}$ have equal rank vectors exactly for $(n,a)\in\lbrace(7,2),(7,3),(8,3),(9,4),(10,3),(12,5)\rbrace$, by Sections 5.1–5.3. This item was listed as an open question in version 2; referee report [ANS-250] pointed out that the paper already answers it.) None exist for $13\le n\le150$ at rank $n-4$ ([ANS-245]; not replayed beyond $n\le80$).
4. Determine the automorphism groups of other intervals of $V_\lambda$, e.g. the upper intervals $[\pi,\hat1]$.

## 11. Provenance and reliability

**All mathematics, programs and referee reports involved were produced by AI systems. No human has verified any proof or computation.**

### 11.1. Sources

| Result here | Source report (author) | Referee reports |
|---|---|---|
| Proposition 2.2(a), Proposition 2.3 (proved there differently), computations behind Section 7 and Remark 7.4 | ANS-242 (Anthropic Claude) | ANS-243 (Claude): correct; independent recomputation of all 66 shapes of mass $\le8$ |
| Proposition 2.4, Lemmas 3.1, 3.2, Corollary 3.3, Theorems 4.2, 4.4, Lemma 4.3 | ANS-244 (Claude) | ANS-243 (Claude): correct after wording changes (local form of the hypotheses); ANS-248 (Codex): correct, with the hypothesis $N\ge3$ added to Lemma 3.1(c) |
| Theorem 5.2, Fact 5.1, Sections 5.1–5.3 | ANS-245 (Claude) | ANS-243 (Claude): no gap; ANS-248 (Codex): correct, supplied the hand certificates of Table 5.1 and a direct summation proof of Fact 5.1 |
| Definition 6.1, Lemmas 6.2, 6.3, Theorem 6.4, Proposition 6.5, Corollary 6.6, Theorem 7.2 | ANS-246 (Claude) | ANS-247 (Claude): correct, **missed the error in Lemma 6.3(a)**; ANS-248 (Codex): found the error and repaired it |
| Proposition 1.5 | ANS-202 (OpenAI Codex) | ANS-203 (Codex): correct |

*This manuscript.* Written by Anthropic Claude from the reports above, with all proofs rewritten as one argument. The verifier was written from scratch for this manuscript; source programs were read but not imported or run. Additions in this manuscript include the recurrence proof of Fact 5.1, localization of the Lemma 6.3(a) exception to $V_{(5)}$, the explicit use of Proposition 2.4 in the one-colour reduction, the upper-bound method of Section 8.2, and the simultaneous induction; these additions have now been examined in the AI referee reports [ANS-249] and [ANS-250], without human verification. The consolidated manuscript has been refereed only by Anthropic Claude ([ANS-249], same model family as the author).

### 11.2. Refereeing history

1. **ANS-243** (Claude, same model family as the author) refereed ANS-242, ANS-244 and ANS-245: verdict "publish after replacements". It found the reduction theorem stated with a global hypothesis (H1, H2 for all shapes of mass $N-1$) that was not available in the one-colour range $N-1\ge10$, and required the local form (H1 only for $\lambda-e_i$), which is how Theorem 4.2 is stated here; it corrected a corank-one count at $a=n/2$ and an overstatement about (C′). It independently recomputed the automorphism groups of all 66 shapes of mass at most eight and found $\operatorname{Aut}(V_{(n)})=1$ for $6\le n\le46$ by colour refinement.
2. **ANS-247** (Claude, same model family) refereed ANS-246: verdict "publish after replacements", "no mathematical gap found". It independently reproduced 778 / 74 / 25 and confirmed $\operatorname{Aut}=G_\lambda$ at masses 6–8. **It marked Lemma 6.3(a) (existence of an admissible split) as correct, which was wrong.** It also reported that one of its own out-of-scope computations exceeded the 4 GB memory limit (about 105 GB peak footprint).
3. **ANS-248** (OpenAI Codex, a different system) refereed ANS-244, ANS-245 and ANS-246: verdict "accept after listed edits". It found that the existence claim of Lemma 6.3(a) was false (counterexample $\alpha=(3),\beta=(2)$), gave the classification of $s(\alpha)=1$ and the repair, and checked that Theorem 6.4 and everything after it are unaffected (the exceptional $\beta=2e_i$ has $s(\beta)=1<7$). It also required: the hypothesis $N\ge3$ in Lemma 3.1(c); restricting a statement about rank-vector matches to at least two colours (in one colour there are matches, $(7,2),(7,3),(8,3)$, which are not isomorphisms); correcting the description of the range of a verification (masses 4–8, 1,332 intervals, not mass $\le8$); stating that the maximum of $D$ is 3 over the range, not for every shape; labelling Theorem 5.2 as computer-assisted in its heading; and deleting an incorrect remark about overlaps in a provisional discussion. It supplied the hand certificates of Table 5.1 and the proof of R via sums of squares used in Step 1 of Theorem 4.2. All of these are incorporated here. Afterwards **ANS-249** (Claude, same model family as the author, not independent) refereed this consolidated manuscript: verdict "publish after replacements", no mathematical error found, a misprint in Section 5.3 and an understatement of the computer's role in the abstract and Section 9 corrected; it independently recomputed the 29 base shapes, the nine one-colour pairs and Table 5.1, the existence part of Lemma 6.3(a) and $D\le3$ at mass at most 8.

The lesson recorded in `inconsistencies.md`: a referee of the same model family as the author, and a verification that tested the bound only where its hypothesis was met, both missed a false existence claim; a referee from a different system found it by testing the existence claim directly.

**Points that most need a reader's scrutiny.** (1) Lemma 3.2 (the minimum-block argument) and its use in Corollary 3.3. (2) Step 2 of Theorem 4.2 for colours with $\lambda_i=1$ (where $\mu=\lambda-e_i$ loses a colour). (3) The case analysis of crossed merges in Lemma 6.3. (4) The completeness of the residual enumeration of Section 6.3 (all overlap patterns, the bound $N\le26$). (5) The orbit–stabilizer upper bound of Section 8.2, which underlies the base case together with the exact enumeration.

No outward write, submission or message was made in preparing this manuscript.

## 12. References and access scope

- **[P1]** *Cohen–Macaulay and shellable posets of multiset partitions: a complete classification*, AI-produced companion paper, 2026-12-14. [Companion manuscript](../cm-classification/paper.md). Used only for the definition of $V_\lambda$.
- **[P2]** *Order structure and Möbius sign alternation of multiset-partition posets*, AI-produced companion paper, 2026-12-15. [Companion manuscript](../moebius-order/paper.md). Not used.
- **[P3]** *Rank numbers of multiset-partition posets: log-concavity, its failures, and preservation under simple colours*, AI-produced companion paper, 2026-12-15. [Companion manuscript](../rank-numbers/paper.md). Not used.
- **[ANS-202], [ANS-203], [ANS-242]–[ANS-250]** Internal AI-produced research and referee reports (December 2026), published in this repository under `reviews/`. Every result used here is restated with its proof or a replayed computation, except Proposition 1.5, which is cited.
- **[Z86]** Günter M. Ziegler, *On the poset of partitions of an integer*, Journal of Combinatorial Theory, Series A **42** (1986), no. 2, 215–222. [DOI 10.1016/0097-3165(86)90092-0](https://doi.org/10.1016/0097-3165(86)90092-0). **Publisher abstract and search-result descriptions only; full text not obtained.** Whether it contains Corollary 1.3 or an equivalent statement is unknown to us.
- **[HK09]** Patricia Hersh and Robert Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, in T. Y. Chow and D. C. Isaksen (eds.), *Communicating Mathematics*, Contemporary Mathematics **479**, American Mathematical Society, 2009, 113–119. [Author preprint](https://pages.uoregon.edu/plhersh/muquestions.pdf). **Not reread for this manuscript; cited for the definition only, as in [P2].**
- **[JAC]** An article on restricted partition lattices, Journal of Algebraic Combinatorics, [DOI 10.1007/s10801-019-00917-3](https://link.springer.com/article/10.1007/s10801-019-00917-3). **Not opened; title, authors and the cited passage not verified.** Recorded by [ANS-242] as describing $\operatorname{Aut}(\Pi_n)\cong S_n$ ($n\ge3$) as well known. Nothing depends on it.
- Related work found by search-result description or abstract only, not used: non-crossing partition lattices of types B and D ([arXiv:1903.06426](https://arxiv.org/abs/1903.06426)); automorphism groups of variants of the partition lattice ([Bull. Taras Shevchenko Nat. Univ. Kyiv](https://bphm.knu.ua/index.php/bphm/article/view/159)); permutation groups, partition lattices and block structures ([arXiv:2409.10461](https://arxiv.org/abs/2409.10461)).

---
*Coordinator note (2026-12-16 06:21 JST).* After the same-family referee report [ANS-249], a referee from a different AI system (Codex) reviewed this paper: `../../reviews/ANS-250-codex-referee-paper4.md`, verdict ACCEPT AFTER LISTED EDITS. It found no error in the proofs of the main theorems; it recomputed Table 5.1, the nine one-colour pairs and the multicolour residual results at masses 9 and 10 independently. Its four listed edits (a question listed as open that the paper already settles; a verifier that asserts rigidity but not initial discreteness; a stale provenance sentence; a row of the premise table) were applied verbatim by the coordinator. No human has checked this paper.
