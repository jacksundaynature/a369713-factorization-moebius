Rendering note: GitHub-flavoured Markdown with MathJax; displays use `math` fences.

# Order structure and Möbius sign alternation of multiset-partition posets

Produced by AI systems (OpenAI Codex as author, Anthropic Claude as referee, reviser and coordinator); see Section 'Provenance and reliability'

> Claim: complete lattice and characteristic-polynomial classifications, complete classifications of intervals of ranks two and three, and Möbius-sign classifications in the explicitly stated domains.  
> Evidence: general arguments are paper proofs; explicitly numbered finite propositions are computer-assisted and replayable. The Lean coverage is precisely the table in Section 10 (`lean/FactorizationOrder4.lean`, recompiled by the coordinator on 2026-12-15).  
> Replay: fast mode (default) 14 of 18 checks PASS in 232.13 seconds (Python 3.9.6), peak 150,568,960 bytes; it omits four checks, listed in Section 9.  Full mode: not run as one command (estimated about 37 minutes); the four omitted checks were each run individually and PASS; the longest took 886.3 seconds (peak 2,112,700,416 bytes), and the largest peak was 2,614,280,192 bytes. Memory stayed below four GB.  
> Status: AI-produced; no human verification. This is the revision after one AI referee report (Anthropic Claude, a model family different from the author's), which recommended minor revision; Claude also made the revision, and a second-round AI review of the changes (Claude, the same model family as the reviser) recommended acceptance after trivial edits. The unrestricted classification of all-interval sign alternation remains OPEN. Priority for the one-colour results is unresolved: they may be in Ziegler (1986), which we have not read (Section 1.2).

2026-12-15

## Abstract

For the refinement poset of partitions of a multiset, we classify latticehood and integral splitting of the characteristic polynomial. We distinguish global diamond conditions from their interval-wise counterparts and classify both. There are six rank-two interval types and exactly 1,421 rank-three types; the only disconnected rank-three proper part is a disjoint union of two hexagons. We distinguish Möbius sign alternation on all intervals, on lower intervals, and on upper intervals. For one colour these hold, respectively, exactly through mass nineteen, at every mass, and exactly through mass twenty-one. With at most four repeated colours, all-interval alternation is characterized by eight minimal forbidden shapes. The unrestricted classification is open. General reductions are proved, and the finite premises have a standalone exact Python verifier. Ziegler (1986) already studied integer partitions under refinement and showed that interval Möbius functions need not alternate in sign. We have not read his full text. The mass-nineteen two-hexagon example and the one-colour connectivity threshold are very probably his. The one-colour (A) threshold nineteen/twenty is also at risk of appearing there. No priority beyond “not found in what we could access” is claimed. All work is AI-produced and lacks human verification.

## 1. Conventions, scope, and prior work

We use the notation of [P1]. A nonempty shape is a decreasing list of positive integers $\lambda=(\lambda_1,\ldots,\lambda_s)$, of mass $n=\sum_i\lambda_i$. Its core $c(\lambda)$ is obtained by deleting the parts equal to one. Containment $\alpha\preceq\lambda$ means coordinatewise containment after sorting and padding with zeros, not dominance order. The notation $(2^m,1^k)$ denotes multiplicities of colours, not block sizes.

A block is a nonzero vector in $\mathbb N^s$. An element of $V_\lambda$ is a multiset of blocks of total content $\lambda$. We order from finer to coarser: $u\le v$ if the block occurrences of $u$ can be grouped so that their vector sums are exactly the blocks of $v$. Write $b(u)$ for the number of blocks. A vertical bar separates blocks; $a^2b\mid c$ has two blocks. In scalar examples integers are block sizes. We write $w^{[j]}$ for $j$ separate copies of a block $w$, and omit a zero-fold repetition.

The bottom is the multiset of colour units and the top is the single block $\lambda$. We use [P1, Proposition 2.1] for covers as binary merges and for

```math
r(u,v)=b(u)-b(v),\qquad \rho(u)=n-b(u).
\tag{1}
```

We also use [P1, Lemma 4.1] for the lower-interval embedding under containment, [P1, Lemma 4.2] for marked-block detachment, and [P1, Section 3] for the rank-two bound. These are cited rather than reproved. The empty shape is used only as an auxiliary one-element poset. Our arguments require no other internal report as a mathematical reference.

The dictionary $N=\prod_i p_i^{\lambda_i}$, with distinct primes $p_i$, identifies a vector block $w$ with $\prod_i p_i^{w_i}$ and $V_\lambda$ with unordered factorizations of $N$. Equivalently $V_\lambda=\Pi_n/S_\lambda$, where $S_\lambda=\prod_i S_{\lambda_i}$. This is an orbit **poset**. Its order complex is not generally the quotient space of the partition complex.

The ordinary incidence Möbius function satisfies

```math
\mu(u,u)=1,\qquad \mu(u,v)=-\sum_{u\le z<v}\mu(u,z)\quad(u<v).
\tag{2}
```

The equivalent upper recurrence sums $\mu(z,v)$ over $u<z\le v$. Put $s(u,v)=(-1)^{r(u,v)}\mu(u,v)$ and define

```math
\begin{aligned}
(A)&:\ s(u,v)\ge0\text{ for every }u\le v,\\
(B)&:\ s(\hat0,v)\ge0\text{ for every }v,\\
(C)&:\ s(u,\hat1)\ge0\text{ for every }u.
\end{aligned}
\tag{3}
```

A superscript $+$ means strict positivity, including the harmless diagonal value one. The official one-variable factorization Möbius function is the **upper** column. We reserve “proved” for an argument written here or explicitly imported from [P1], “computer-assisted” for exact finite premises replayed by the verifier, and “conjecture” for an unproved assertion.

| Source notation or convention | Convention here |
|---|---|
| Number of blocks written as a cardinality | $b(u)$ |
| Repeated singleton notation in examples | $w^{[j]}$ |
| Arithmetic factorization argument | $N$; mass is $n$ |
| Shape with simple colours removed | $c(\lambda)$, used only when preservation is proved |
| “Semimodular” for a nonlattice | Explicit global or total diamond condition, Section 4 |
| “Two groupings” in the hexagon examples | Two **pair-type** groupings; labelled occurrences can give more |

### 1.1. Main results

The principal statements are as follows; shapes are nonempty.

1. **Proved:** $V_\lambda$ is a lattice exactly for $(1^n)$ and $(2),(3),(4),(2,1),(2,2)$ (Theorem 3.1).
2. **Proved:** its characteristic polynomial splits completely over $\mathbb Z$ exactly for $(n),(1^n),(2,1),(2,2)$ (Theorem 6.1).
3. **Proved using [P1]:** rank-two intervals have one through six middle elements. **Computer-assisted:** there are exactly 1,421 rank-three types; their Möbius values are exactly $-41,-40,\ldots,0$ (Theorem 5.4).
4. **Computer-assisted:** every rank-three proper part is connected exactly when the shape avoids $(19),(9,2),(5,5),(5,2,2),(3,2,2,2)$ (Theorem 5.6).
5. **Computer-assisted:** for one colour, (A) holds exactly when $n\le19$, (B) holds for every $n$, and (C) holds exactly when $n\le21$ (Theorem 8.2).
6. **Computer-assisted:** with at most four repeated colours, (A) is equivalent to avoiding the eight shapes in Theorem 7.5. Arbitrarily many simple colours are allowed.

The global and total diamond classifications appear separately in Section 4. Strict (A) and strict (B) have a short unconditional classification in Section 7. We do not give a general classification of (B) or (C). The source reports' additional lower-strip and two-colour upper-column classifications are outside the theorem list of this paper; in particular no unbundled support-poset certificate is a hidden premise.

### 1.2. Literature and priority limitations

Ziegler studied integer partitions under refinement and disproved universal interval Möbius-sign alternation as well as universal Cohen–Macaulayness. **We have not obtained Ziegler's full text. We recommend that a human read the publicly available scan (Section 13, [Z86]) before any claim beyond consolidation is made.** What we can say without it is the following.

- *Very probably Ziegler's.* Secondary sources attribute the failure of Cohen–Macaulayness for $n\ge19$ to Ziegler, and Hersh–Kleinberg reproduce the mass-nineteen two-hexagon interval as classical. That example, and probably the one-colour connectivity threshold of Theorem 5.6 (connected exactly through mass eighteen), are therefore very likely in his paper.
- *At risk.* His abstract states that interval Möbius functions do not alternate in sign, so the paper contains an explicit wrong-sign interval at some mass. Given his bound of nineteen for Cohen–Macaulayness, a mass-twenty example is plausible. The one-colour (A) threshold (alternation exactly through mass nineteen, failure at twenty) may therefore already be in his paper. The upper-column threshold twenty-one is also unverified against his text.

The accessible abstract establishes the subject and the negative result, not a sharp threshold. An author-hosted scan exists. Its contents were not readable through the extraction available to the author, and neither the referee nor the reviser opened it. [Ziegler, publisher record](https://www.sciencedirect.com/science/article/pii/0097316586900920).

Hersh–Kleinberg describe the multiset orbit poset, explain the failure of product descriptions for lower intervals, and reproduce the classical mass-nineteen two-hexagon example. Their main formula concerns a multiplicative deformation $\mu'$, not the ordinary incidence function used here. The disconnected example has the correct rank-three Möbius sign; it is not a sign-failure example. [Hersh–Kleinberg, Sections 1–3](https://pages.uoregon.edu/plhersh/muquestions.pdf).

Mirzavaziri–Yaqubi give the ordinary upper-column formula in the presence of a simple prime, including pointed coarsening posets. Our simple-colour upper-column formula is their result. Their introduction's blanket assertion that any repeated prime destroys latticehood has the small exceptions listed in Theorem 3.1; this observation does not affect the simple-prime formula. [Mirzavaziri–Yaqubi, Theorems 1 and 6](https://arxiv.org/html/2611.18194v1).

Babson–Hersh prove a wedge-or-collapsible statement for the whole proper part of hook-shape posets; it is not an all-interval classification. [P1, Section 1.1] explains a qualified discrepancy between their numerical Proposition 5.1 and direct incidence calculations, and attributes its earlier observation to Krstic. We do not use that numerical criterion. [Babson–Hersh, Section 5](https://arxiv.org/html/math/0311265v2#S5).

Krstic's manuscript supplies earlier global topological obstructions and the value $-57$ at $(7,6)$. Those are prior results, not discoveries claimed here. This attribution is inherited from the source consultation documented in [P1]; the present work did not obtain and authenticate a new download. [Krstic, manuscript record](https://doi.org/10.5281/zenodo.24662811). The earlier public refutation of the bottom-to-top sign conjecture recorded in trureturing issue 31640 is also acknowledged. [Issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640).

The present literature check was made on 2026-12-15 JST. It included the exact Ziegler title; “multiset partitions” with “sign”, “19”, and “21”; searches restricted to trureturing issue 31640 and Left to Solve pull requests; direct consultation of the arXiv HTML sources above and the Hersh–Kleinberg preprint; and attempted access to OEIS A369713. The OEIS retrieval failed; the indexed Left to Solve search produced no relevant match. We also read [P1]'s literature account and the repository's “Prior work” section. These are bounded searches, not a repository-history or citation audit. The referee's web search on the same day found only the publisher abstract and secondary citations. **The classifications were not found in what we could access; no stronger novelty claim is made.**

## 2. Structural tools and the meaning of finite verification

Containment gives $V_\alpha\cong[\hat0,t]\subseteq V_\lambda$ for $\alpha\preceq\lambda$ by appending surplus singleton blocks [P1, Lemma 4.1]. It follows that latticehood, total diamond conditions, and assertions about all intervals pass down under containment. So do (A), (B), and their strict versions. The last assertion uses preservation of the bottom under this embedding. It does not apply to (C).

We shall repeatedly use the actual grouping order. Lower intervals are not generally products: below $2\mid2$ in $V_{(4)}$ there are three elements, whereas $V_{(2)}\times V_{(2)}$ has four. Upper intervals also depend on additive relations between initial block values, not just their multiplicities. The correct union-of-grouping-images description and a counterexample to the latter shortcut are in [P1, Proposition 3.1].

For a strict interval, the reduced Euler characteristic of its open-interval order complex is $\mu(u,v)$. One direct proof is to expand the inverse of the zeta matrix as the finite geometric series in its strictly triangular part: a term counts strict chains with the alternating sign. This is exactly the augmented face-count formula. In particular, a Cohen–Macaulay interval over $\mathbb Q$ has

```math
s(u,v)=\dim_{\mathbb Q}\widetilde H_{r(u,v)-2}(\Delta(u,v);\mathbb Q)\ge0.
\tag{4}
```

The augmented empty-complex convention is that of [P1]; rank-one intervals have Möbius value $-1$. Consequently [P1, Theorem B] implies (A) for every $(2^m,1^k)$. We use only the all-twos part of that theorem: Cohen–Macaulayness over $\mathbb Q$ of every $(2^m,1^k)$. [P1] proves this part on paper, while the rest of its Theorem B is computer-assisted. This is a cited infinite theorem, not an extrapolation from our finite checks.

Every finite input used below is a numbered Proposition with a certificate specification. For small order tables the certificate is an explicit finite list of shapes or endpoints together with the expected outcome; the verifier reconstructs all order relations rather than trusting a stored adjacency matrix. For the rank-three census, small equality-pattern representatives are accompanied by an exact closure test proving their exhaustiveness. Historical logs alone are never treated as proof certificates.

## 3. Latticehood

**Theorem 3.1 (proved).** The following are equivalent:

```math
\begin{aligned}
&V_\lambda\text{ is a lattice};\\
&\lambda=(1^n)\text{ or }\lambda\in\{(2),(3),(4),(2,1),(2,2)\};\\
&\lambda\text{ contains none of }(5),(3,1),(2,1,1).
\end{aligned}
\tag{5}
```

*Proof.* The three excluded shapes have the following witnesses.

| Shape | Two elements | Two common upper covers |
|---|---|---|
| $(5)$ | $1\mid1\mid3,\ 1\mid2\mid2$ | $1\mid4,\ 2\mid3$ |
| $(3,1)$ | $a\mid a\mid ab,\ a\mid a^2\mid b$ | $a\mid a^2b,\ a^2\mid ab$ |
| $(2,1,1)$ | $a\mid b\mid ac,\ a\mid ab\mid c$ | $a\mid abc,\ ab\mid ac$ |

The two upper bounds in each row are distinct and both cover each of the two elements. A least upper bound cannot lie strictly between an element and either cover; hence it cannot exist. Lower-interval containment propagates the failure.

A nonsquarefree avoiding shape has at most two colours because it avoids $(2,1,1)$. With one colour its multiplicity is at most four. With two colours, avoidance of $(3,1)$ makes both multiplicities at most two. This leaves $(2,1)$ and $(2,2)$.

The squarefree case is the ordinary partition lattice. The cases $(2)$ and $(3)$ are chains, and $(2,1)$ is the Boolean lattice of rank two. The poset $V_{(4)}$ is a Boolean diamond above its unique atom, with a new minimum below that atom, and is a lattice. In $V_{(2,2)}$ the atoms are $AA,AB,BB$, named by the merged pair. Its coatoms have atom sets

```math
\begin{array}{c|c}
a^2b\mid b&\{AA,AB\}\\
ab^2\mid a&\{AB,BB\}\\
a^2\mid b^2&\{AA,BB\}\\
ab\mid ab&\{AB\}.
\end{array}
\tag{6}
```

Every pair of distinct atoms has exactly one common coatom. Every pair of distinct coatoms has at most one common atom. Their joins and meets, and those of incomparable atom–coatom pairs, therefore exist. This proves the remaining positive case. The three excluded shapes form an antichain, and each proper subshape is on the positive list. $\square$

**Proposition 3.2 (computer-assisted supplementary audit).** The five nonsquarefree positive cases and the three minimal negative cases in Theorem 3.1 have the stated lattice status. The characteristic polynomials of $(2,1),(2,2),(3,1),(2,1,1)$ are respectively

```math
(t-1)^2,\quad(t-1)^3,\quad t^3-2t^2+2t-1,\quad t^3-4t^2+6t-3.
\tag{7}
```

*Certificate and verification.* `small_order_checks` in `verify/verify.py` enumerates these eight posets by binary merges, tests a least common upper bound for every pair, and performs incidence inversion for the displayed polynomials. Its explicit inputs are also recorded in `certificates/small_order.json`. This audit corroborates the written proof; it is not a replacement for the containment argument.

## 4. Global and total diamond conditions

The **global upper diamond condition** says that distinct covers $x,y$ of $z$ have a common upper cover. The **global lower diamond condition** is its dual. A **total** upper or lower diamond condition requires the corresponding condition in every closed interval. For the upper condition this means the common cover must lie below every specified common upper bound, with a suitable cover allowed to depend on that bound. These definitions apply even when the poset is not a lattice.

**Theorem 4.1 (proved).** Every $V_\lambda$ has the global upper diamond condition. The global lower diamond condition holds exactly for

```math
(n),\quad(n,1)\quad(n\ge1),\qquad (1^n)\quad(1\le n\le3).
\tag{8}
```

*Proof.* Label the occurrences of a common lower element. Two distinct covers merge different pairs. If the pairs are disjoint, perform both merges; if they intersect, merge their union of three occurrences. The result covers both given covers by block count.

For the lower condition, the shapes $(2,2),(2,1,1),(1^4)$ have coatom pairs

```math
a^2\mid b^2,\ ab\mid ab;\qquad
a^2\mid bc,\ ab\mid ac;\qquad
ab\mid cd,\ ac\mid bd,
\tag{9}
```

respectively. In each case no feasible pair type lies inside a block of both coatoms, so they have no common atom. The posets have rank three, and the required lower cover would have to be an atom. The global lower condition passes to lower intervals, so these obstructions propagate. Avoiding them leaves exactly the stated families.

In a one-colour shape, or a shape $(n,1)$, two lower covers of an element split one block each. If different occurrences are split, do both splits. If the same block $B$ is split, choose the pure-colour side when $B$ is marked, and a smaller side when $B$ is pure. The two distinct choices have sizes $i<j$. Replacing $B$ by $a^i,a^{j-i},B-a^j$ gives three nonzero blocks and a common lower cover. In the remaining squarefree cases there are at most three letters, and the assertion is immediate from the rank-at-most-two poset. $\square$

**Proposition 4.2 (computer-assisted finite diamond inputs).** The following positive bases satisfy the total condition specified. A fork is an unordered pair of distinct covers of a common lower element, or its dual; a fork–bound pair also specifies a common upper, respectively lower, bound.

| Shape | Elements | Direction | Forks | Fork–bound pairs |
|---|---:|---|---:|---:|
| $(7)$ | 15 | Upper | 19 | 60 |
| $(4,2)$ | 29 | Upper | 82 | 237 |
| $(2,2,2)$ | 66 | Upper | 342 | 1,116 |
| $(7)$ | 15 | Lower | 19 | 97 |
| $(4,1)$ | 12 | Lower | 16 | 43 |
| $(1,1,1)$ | 5 | Lower | 3 | 3 |

The following shapes fail the indicated total condition:

```math
\begin{array}{c|l}
\text{upper}&(8),(5,1),(4,1,1),(3,3),(3,2,1),(2,2,1,1),\\
\text{lower}&(8),(5,1),(2,2),(2,1,1),(1^4).
\end{array}
\tag{10}
```

*Certificate and verification.* `certificates/small_order.json` specifies the bases, counts, and negative shapes. `small_order_checks` constructs each poset and examines every fork and every common bound. For an upper fork $x,y$, it intersects their cover sets and tests whether one of those common covers is below the designated bound. It reverses the relation for the lower test. Thus the check is for total diamonds, not just global ones. These finite exhaustive tests constitute the finite proof of this proposition.

**Theorem 4.3 (computer-assisted).** The total upper condition holds exactly for

```math
\lambda=(a,1^j),\quad 1\le a\le3,
\quad\text{or}\quad
\lambda\preceq(7),(4,2),\text{ or }(2,2,2).
\tag{11}
```

The total lower condition holds exactly for $(n)$ with $n\le7$, $(n,1)$ with $n\le4$, and $(1^n)$ with $n\le3$.

*Proof.* Total conditions pass to intervals, so Proposition 4.2 proves every exclusion and the finite positive down-sets. In $(a,1^j)$ with $a\le3$, fix any two elements $z\le v$; we show that the grouping of $z$ into $v$ is unique up to equal occurrences. Every block of $z$ containing a simple colour has a forced destination among the blocks of $v$. After assigning these blocks, the remaining pure blocks have total mass at most three. If all are units, residual capacities determine their assignment up to identical occurrences. Otherwise a block of size at least two has at most one possible destination: two such residual capacities would require total mass at least four. The leftover units are again forced. Thus the grouping of $z$ into $v$ is unique up to permutations of equal occurrences of $z$ and of equal slots of $v$. Now let $x\ne y$ be covers of $z$ with a common upper bound $v$ (this is a fork–bound pair in any interval containing them), and fix one grouping $g$ of $z$ into $v$. The cover $x$ merges two blocks of $z$, and $x\le v$, so some grouping of $z$ into $v$ puts a pair of occurrences with these two values into one fibre. By uniqueness, that grouping differs from $g$ by a value-preserving permutation of the occurrences of $z$ and of the slots of $v$. Applying this permutation, we obtain a pair $P_x$ of occurrences with the merged values of $x$ inside one fibre of the same $g$. Choose $P_y$ in the same way for $y$. The two merges use different value pairs, since $x\ne y$, so $P_x\ne P_y$. If $P_x$ and $P_y$ are disjoint, perform both merges. Otherwise they share one occurrence, lie in one fibre of $g$, and we merge their union of three occurrences. In either case the result covers $x$ and $y$ by block count, and it lies below $v$ because all merges stay inside fibres of $g$. This is the required common cover below $v$.

For completeness, the avoidance calculation is short. With at least four colours, upper avoidance forces at most one repeated colour and its multiplicity at most three: two repeats force $(2,2,1,1)$, and a multiplicity four forces $(4,1,1)$. With three colours, two repeats and a multiplicity three force $(3,2,1)$; the other possibilities are the just-proved hook family and $(2,2,2)$. With two colours, a second multiplicity at least three forces $(3,3)$; a first multiplicity at least five forces $(5,1)$; all remaining cases lie under $(4,2)$ or in the hook family. With one colour, avoid $(8)$.

For lower avoidance, $(1^4)$ permits at most three colours, and $(2,1,1)$ then leaves only $(1,1,1)$ in length three. In length two, $(2,2)$ forces the second part to be one and $(5,1)$ bounds the first by four. Length one is bounded by seven. This gives exactly the stated lower list. $\square$

The adjective “global” is essential in Theorem 4.1. In particular, its universal upper statement is compatible with all the negative total-upper cases above.

## 5. Intervals of ranks two and three

**Theorem 5.1 (proved using [P1]).** There are exactly six rank-two interval types. If there are $m$ middle elements, then

```math
1\le m\le6,\qquad \mu(u,v)=m-1.
\tag{12}
```

*Proof.* The bound and sharp examples are proved in [P1, Section 3]. A rank-two interval is determined by its antichain of middle elements. The recurrence gives $-(1-m)=m-1$. The sharp examples use seeds $1,1,1$ and $1,1,3$ for widths one and two; for widths three through six use seeds $1,2,4$ and successively adjoin the spectators $3,5,6$ to both endpoints. `small_order_checks` reconstructs all six examples, as specified in `certificates/small_order.json`. $\square$

### 5.1. A finite reduction for rank three

Arbitrary common nonsingleton blocks cannot simply be cancelled, so we set out the reduction in full. It has four steps:

- a presentation of an interval by labelled set partitions (Lemma 5.2A);
- a normal form for the groupings that occur, together with a rule for discarding spectators (Lemma 5.2);
- a transfer principle for equality data (Lemma 5.2B);
- the finite comparison lists for rank three.

The labels 5.2A and 5.2B were added in revision so that the numbering of all other statements is unchanged.

**Labelled presentation.** Fix $u\le v$. Label the block occurrences of $u$ by a finite set $O$ and write $x(o)$ for the value (a nonzero vector) of $o\in O$. For a set partition $\pi$ of $O$ write $x(B)=\sum_{o\in B}x(o)$ for a block $B$, and $x(\pi)$ for the multiset of its block sums. A *grouping* of $u$ into $v$ is a partition $\sigma$ with $x(\sigma)=v$, together with a value-preserving bijection from its blocks (*fibres*) to the block occurrences (*slots*) of $v$. Put

```math
\mathcal G_x=\lbrace\sigma\in\Pi(O):x(\sigma)=v\rbrace,\qquad
\mathcal D_x=\lbrace\pi\in\Pi(O):\pi\le\sigma\ \text{for some}\ \sigma\in\mathcal G_x\rbrace.
```

**Lemma 5.2A (interval presentation; proved).** The map $\pi\mapsto x(\pi)$ sends $\mathcal D_x$ onto $[u,v]$. For $\pi,\pi'\in\mathcal D_x$, $x(\pi)\le x(\pi')$ holds exactly when some $\pi''\in\mathcal D_x$ satisfies $\pi\le\pi''$ and $x(\pi'')=x(\pi')$. Consequently, let $x'$ be a second assignment of nonzero values to $O$, fix $\sigma_0\in\mathcal G_x$, and put $u'=x'(\hat0_O)$ and $v'=x'(\sigma_0)$, where $\hat0_O$ is the partition into singletons. Suppose that

- (T1) $\mathcal G_{x'}=\mathcal G_x$, where $\mathcal G_{x'}$ is defined with $v'$ in place of $v$; and
- (T2) for all blocks $B,B'$ of members of $\mathcal D_x$, $x(B)=x(B')$ holds if and only if $x'(B)=x'(B')$.

Then $[u,v]\cong[u',v']$.

*Proof.* Let $u\le z\le v$. A grouping of $u$ into $z$ is a partition $\pi$ with $x(\pi)=z$. Following it by a grouping of $z$ into $v$ coarsens $\pi$ to a member of $\mathcal G_x$. Hence every partition representing an element of $[u,v]$ lies in $\mathcal D_x$, and the map is onto. Conversely $u\le x(\pi)\le x(\sigma)=v$ whenever $\pi\le\sigma\in\mathcal G_x$.

If $x(\pi)\le x(\pi')$, group the blocks of $\pi$ according to a grouping of $x(\pi)$ into $x(\pi')$. This gives a coarsening $\pi''$ of $\pi$ with $x(\pi'')=x(\pi')$, and $\pi''\in\mathcal D_x$ by the first paragraph. The converse is clear.

Two partitions have the same image exactly when some bijection between their blocks matches equal sums. By (T1), $\mathcal D_x=\mathcal D_{x'}$, since $\mathcal D$ is defined from $\mathcal G$ alone. By (T2), the relation "same image" and the relation in the second sentence of the lemma are the same for $x$ and $x'$. The identity map of $\mathcal D_x$ therefore induces an order isomorphism between the two quotients. $\square$

**Configurations.** A *configuration* consists of three pieces of data:

- a finite set $A$ of *active leaves* with nonzero values;
- a partition $P_0$ of $A$ into $q$ blocks, the *active slots*, whose values are the block sums;
- finitely many *spectators* $j$, each with a value $w_j$, a source occurrence $s_j$ and a slot $t_j$.

Its lower endpoint consists of the leaf values and the spectator values, and its upper endpoint of the active slot values and the spectator values. Thus $O=A\sqcup\lbrace s_j\rbrace$, and $\sigma_0$ consists of the blocks of $P_0$ together with the singletons $\lbrace s_j\rbrace$. Its rank is $r=|A|-q$. The configuration satisfies **(N)** if no leaf value equals an active slot value.

Every interval is a configuration satisfying (N). Choose $\sigma_0\in\mathcal G_x$ with the largest possible number of singleton fibres, and call those fibres, with their slots, the spectators. Suppose a leaf had the value of an active slot. The slot is not the leaf's own, since that fibre has at least two nonzero members. So we could place the leaf alone in that slot and substitute the slot's former inputs for it in its old fibre. This would increase the number of singleton fibres, a contradiction. The rank of the configuration is $b(u)-b(v)$, as it should be.

A *normalized forest* of a configuration is a rooted forest with the following properties:

- its leaves are the elements of $A$, its roots are the active slots, and its remaining vertices are some of the spectators, called *disturbed*;
- every nonleaf vertex has at least two children;
- the value of every nonleaf vertex equals the sum of the values of its children; a spectator vertex has value $w_j$.

Its partition $\sigma_F$ of $O$ has one fibre for each nonleaf vertex, namely the set of its children; a disturbed spectator counts here through its source $s_j$. In addition, $\sigma_F$ has the singleton $\lbrace s_j\rbrace$ for each undisturbed (*fixed*) spectator.

An *abstract forest* of $(A,P_0)$ is a rooted forest with leaf set $A$ whose roots carry the blocks of a partition $P$ of $A$ with $x(P)=x(P_0)$, in which every nonleaf vertex has at least two children. Equivalently, it is such a $P$ together with a laminar family of subsets of its blocks, each member of size at least two and a proper subset of its block. Each nonroot nonleaf vertex $y$ receives the value $x(L_y)$ of the leaf set $L_y$ below it. For a value $w$ let $M_w$ be the largest number of nonroot nonleaf vertices of value $w$ in an abstract forest.

**Lemma 5.2 (normalized forests and spectator retention; proved).** Consider a configuration satisfying (N).

1. For every $\sigma\in\mathcal G_x$ there is a value-preserving permutation $\alpha$ of $O$ such that $\alpha(\sigma)=\sigma_F$ for a normalized forest $F$. Conversely $\sigma_F\in\mathcal G_x$ for every normalized forest $F$.
2. In a normalized forest, the value of each vertex is the sum of the leaf values below it. Let $\pi\le\alpha^{-1}(\sigma_F)$ and let $B$ be a block of $\pi$. Then either $\alpha(B)=\lbrace s_j\rbrace$ for a fixed spectator, and $x(B)=w_j$; or $\alpha(B)$ is a set of siblings in $F$, and $x(B)=x(L)$, where $L\subseteq A$ is the disjoint union of the leaf sets below the members of $\alpha(B)$.
3. If $F$ has $d$ disturbed spectators, then

```math
r=|A|-q=\sum_{\text{nonleaf vertices }y}\bigl(\text{number of children of }y-1\bigr)\ge q+d .
\tag{13}
```

In particular $q\le r$ and $d\le r-q$. Forgetting which spectators are used, $F$ is an abstract forest.

4. Let $N_w$ be the number of spectators of value $w$ and put $m_w=\min(N_w,M_w)$. Delete $N_w-m_w$ spectators of each value $w$; call the result $C$ and the deleted multiset $e$. Then $z\mapsto z+e$ is an isomorphism from the interval of $C$ onto the interval of the configuration.

*Proof.* (1) Fix a grouping with underlying partition $\sigma$. Among all pairs consisting of a value-preserving permutation of $O$ and a value-preserving permutation of the slots, choose one for which the relabelled grouping has the largest number of fixed spectators. A spectator $j$ is fixed if its slot $t_j$ receives exactly $\lbrace s_j\rbrace$. Suppose that some slot $t$, other than the slot of a fixed spectator, receives a single occurrence $o$. There are three cases.

- If $t$ is active and $o\in A$, then (N) fails.
- If $t$ is active and $o=s_j$, then $w_j$ is the value of $t$. Exchanging the slots $t$ and $t_j$ fixes $j$. It unfixes nothing, since $t_j$ did not receive $s_j$.
- If $t=t_i$ for a spectator $i$ that is not fixed, then $x(o)=w_i$ and $o\ne s_i$. Exchanging the source occurrences $o$ and $s_i$ fixes $i$. A fixed spectator $m\ne i$ is unaffected: its fibre $\lbrace s_m\rbrace$ contains neither $o$, which lies in the fibre of $t_i$, nor $s_i$.

Each case contradicts maximality. Hence every slot that does not belong to a fixed spectator receives at least two occurrences.

Now identify $s_j$ with $t_j$ for every spectator $j$ that is not fixed, and give every source occurrence the slot that receives it as its parent. Every vertex other than an active slot has exactly one parent. A parent's value is the sum of at least two nonzero values, so it has strictly larger total mass than each of its children. Hence there are no cycles. The result is a normalized forest $F$ with $\alpha(\sigma)=\sigma_F$. The converse holds because each fibre of $\sigma_F$ sums to its slot value.

(2) By induction from the leaves: the children of a vertex have disjoint subtrees. A block of $\pi$ is contained in a fibre of $\alpha^{-1}(\sigma_F)$, and $\alpha$ preserves values.

(3) There are $|A|+d$ nonroot vertices and $q+d$ nonleaf vertices; count edges. The inequality holds because every nonleaf vertex has at least two children.

(4) We first record three facts.

- (i) $M_w$ is defined from abstract forests. These involve only $A$ and $P_0$ and no availability constraint, so $M_w$ is the same for $C$ and for the configuration, and does not depend on $N$.
- (ii) Let $u\le y\le v$, and take groupings $u\to y$ and $y\to v$. A value-preserving permutation of the sources of $u$ relabels only the first grouping. A value-preserving permutation of the slots of $v$ relabels only the second. Neither changes $y$. The relabelling in (1), applied to the composite grouping, therefore lifts to the chain through $y$. The same holds for a chain $u\to y\to y'\to v$: the source permutation acts on the first step and the slot permutation on the last.
- (iii) Let $j$ be a spectator that is fixed in the composite. Then the block of $y$ containing $s_j$ contains nothing else, and it is the only block of $y$ sent to $t_j$. Thus $w_j$ occurs in $y$ as a separate block, untouched in both steps. In a longer chain it stays a separate block throughout.

The map $z\mapsto z+e$ preserves order, by fixing the extra spectators, and it is injective by cancellation of multisets.

*Surjectivity.* Let $y\in[u,v]$. By (ii) we may assume that the composite of $u\to y\to v$ is $\sigma_F$ for a normalized forest $F$. Its disturbed spectators of value $w$ are actual spectators, so there are at most $N_w$ of them. Since $F$ is an abstract forest, there are also at most $M_w$. Hence at least $N_w-m_w$ spectators of value $w$ are fixed. Spectators of equal value are interchangeable, so we may take $e$ to consist of fixed spectators. By (iii), deleting them from the chain gives $y=z+e$ with $z$ in the interval of $C$.

*Order reflection.* Suppose $z+e\le z'+e$. Apply the same argument to a chain $u\to z+e\to z'+e\to v$. Deleting fixed spectators of total content $e$ gives a chain in $C$ through $z_1$ and $z_1'$ with $z_1+e=z+e$ and $z_1'+e=z'+e$. Cancellation gives $z_1=z$ and $z_1'=z'$, so $z\le z'$. $\square$

**Rank three.** Let $r=3$. Since $q\ge1$ and every root has at least two children, the active-fibre profiles are exactly $(4)$, $(3,2)$ and $(2,2,2)$, with four, five or six active leaves. (N) forces every partition $P$ with $x(P)=x(P_0)$ to have the same profile, because a singleton block would be a leaf with a slot value. The laminar families give the following spectator data.

- Profile $(4)$: the families are empty, a pair, a triple, two disjoint pairs, or a pair inside a triple. Thus $M_w\ge1$ exactly when $w$ is a pair or triple sum. Moreover $M_w=2$ exactly when two complementary pairs both have sum $w$, that is, when some pair has sum $w$ and $2w$ is the total. A pair inside a triple has strictly smaller value than the triple.
- Profile $(3,2)$: the only nonempty family is a single pair inside the triple block. Thus $M_w=1$ exactly when $w$ is the sum of a pair inside the triple of some admissible $P$; otherwise $M_w=0$.
- Profile $(2,2,2)$: $M_w=0$ for every $w$.

After Lemma 5.2(4), every retained spectator value $w$ equals $x(L_w)$ for the leaf set $L_w$ of a disturbed vertex. This $L_w$ is a pair or a triple in profile $(4)$, and a pair in profile $(3,2)$. The census enumerates exactly these candidates with multiplicities $0,\ldots,M_w$.

**Lemma 5.2B (signature transfer; proved).** Take two configurations of rank three on the same $A$, $P_0$ and spectator set, with leaf values $x$ and $x'$. Each spectator value is given as $w_j=x(L_j)$ and $w'_j=x'(L_j)$ for one leaf set $L_j$ as above. Suppose that both configurations satisfy (N), and that $x(S)=x(T)$ holds exactly when $x'(S)=x'(T)$ for every pair of disjoint nonempty $S,T\subseteq A$ in the following list:

- profiles $(4)$ and $(3,2)$: $|S|,|T|\le3$;
- profile $(2,2,2)$: $|S|=|T|\in\lbrace1,2\rbrace$.

Then the two intervals are isomorphic.

*Proof.* Consider any rooted forest with leaf set $A$, the $q$ active slots as roots, some spectators as its other vertices, and at least two children at every nonleaf vertex. The edge count (13) uses only this shape, not the values. It forces the root leaf sets to have sizes $4$, or $3$ and $2$, or $2,2,2$, according to the profile. It also forces the spectator vertices to have leaf sets of size two or three in profile $(4)$, of size two in profile $(3,2)$, and to be absent in profile $(2,2,2)$. The given sets $L_j$ have the same sizes. Hence in every comparison below the two sides are values $x(L)$ and $x(L')$ for leaf sets $L,L'$ of the following kind:

- in profile $(4)$, a set of size at most three, or the whole of $A$, which occurs only as a root or a full root fibre;
- in profile $(3,2)$, a set of size at most three, since roots are a triple and a pair;
- in profile $(2,2,2)$, a set of size at most two.

Cancelling the common part of $L$ and $L'$ gives disjoint $S,T$ with $x(L)=x(L')$ exactly when $x(S)=x(T)$. If one side becomes empty, equality holds only when both are empty, by positivity. If $L=A$ and $L'\ne A$, the two are unequal for both assignments. We now check the hypotheses of Lemma 5.2A.

*(T1).* First, the value-preserving permutations of $O$ are the same for $x$ and $x'$. Indeed the values of sources are $x(\lbrace a\rbrace)$ and $x(L_j)$, so equality between them is a listed comparison. Second, the normalized forests are the same. A candidate forest, of the shape described at the start of the proof, satisfies its content equations exactly when, for every nonleaf vertex $y$, the value of $y$ equals $x(L_y)$; this is an induction from the leaves. The value of $y$ is $x(L_j)$ for a spectator and $x$ of a block of $P_0$ for a root, so the condition is again a listed comparison. Lemma 5.2(1) holds for both assignments, because both satisfy (N). Hence $\mathcal G_x=\mathcal G_{x'}$.

*(T2).* By Lemma 5.2(2), every block $B$ of a member of $\mathcal D_x$ has $x(B)=x(L_B)$ and $x'(B)=x'(L_B)$ for the same leaf set $L_B$: a union of sibling subtrees, or $L_j$ for a fixed spectator. The permutation $\alpha$ preserves both assignments, and the forest is common to both. So (T2) reduces to listed comparisons, with one exception in profile $(2,2,2)$: a single leaf against a disjoint pair. There, every block of size two is a full fibre of some $\alpha^{-1}(\sigma_F)$, so its value is an active slot value. By (N), a leaf never equals such a block, for either assignment. This comparison therefore has the same, negative, outcome on both sides. Lemma 5.2A gives the isomorphism. $\square$

**Comparison lists.** The comparisons in Lemma 5.2B, written as differences of subset sums, are the following.

| Profile | Required comparisons of subset sums |
|---|---|
| $(4)$ | All differences of two leaf subsets of sizes one to three |
| $(3,2)$ | All differences of two leaf subsets of sizes one to three, including a pair against its complementary triple |
| $(2,2,2)$ | Pair–pair |

For $(4)$ and $(3,2)$ these differences, after cancellation, are exactly the disjoint pairs of Lemma 5.2B. For $(2,2,2)$, a pair–pair difference is either a disjoint pair–pair comparison or, after cancelling a shared leaf, a leaf–leaf comparison.

The original manuscript omitted the comparison of a pair with its complementary triple in profile $(3,2)$. This is the case of two equal active targets. The written argument for that omission was incomplete. In this revision we added these comparisons and reran the closure test and the census; the counts are in Proposition 5.3. The number of rank-three types did not change.

**Scalar representatives.** Let $V$ be a finite set of nonzero nonnegative vector values. A generic strictly positive rational linear functional preserves every relevant equality on $V$ and creates no new one. Indeed, the finitely many forbidden equalities define proper hyperplanes, and a nonempty open positive cone is not covered by them. Scaling gives positive integer leaf weights. Apply this to the comparisons of Lemma 5.2B and to the finitely many inequalities expressing (N). The result is a scalar configuration that satisfies (N) and has the same signature. By Lemma 5.2B it has an isomorphic interval. Hence scalar equality signatures suffice in arbitrary dimension.

**Translation in profile $(2,2,2)$.** A pair-only signature does not record whether a leaf equals a disjoint pair. The verifier therefore translates the six scalar leaves of each representative by the same integer $M$ greater than the largest leaf. Translation preserves leaf equalities and pair–pair equalities, since both sides of each change by the same amount. Afterwards, every pair sum exceeds every leaf, so the translated representative satisfies (N). The original configuration satisfies (N) by normalization. By Lemma 5.2B, the singleton–pair data that the translation discards are irrelevant: in this profile, every block of size two of an interval element is a whole fibre and so has a target value, and (N) excludes a leaf with a target value.

**Conclusion of the reduction.** Let $[u,v]$ be any rank-three interval. Apply Lemma 5.2(4), and project to scalars as above. Sort the leaves, and let $E$ be the row space spanned by the true comparisons, in gap coordinates. The closure test of Section 5.2 shows that $E$ is one of the certified row spaces. The certified representative has exactly the same true comparisons, after translation in profile $(2,2,2)$. Give it the same $P_0$ and the same spectator leaf sets $L_j$. Lemma 5.2B shows that its interval is isomorphic to $[u,v]$. Finally, the census enumerates this configuration, for two reasons:

- the target filter removes exactly the targets that violate (N), and (N) is a listed comparison;
- the spectator candidates and caps listed above are computed from the representative, and the transfer preserves them.

The verifier then builds each interval graph directly from the scalar endpoints by merges and splits; it does not assume that the forest parametrization is injective.

### 5.2. Exact census and its certificate

**Proposition 5.3 (computer-assisted exhaustive census).** For the comparison lists of Section 5.1, the following exact finite census holds.

| Profile | Feasible equality signatures | Rank-preserving isomorphism types |
|---|---:|---:|
| $(4)$ | 36 | 1,270 |
| $(3,2)$ | 659 | 160 |
| $(2,2,2)$ | 296 | 4 |
| Union | Profiles overlap | **1,421** |

There are 57,309 enumerated endpoint configurations. The catalogue has exactly one disconnected type, $C_6\sqcup C_6$. If a type has $a$ atoms, $b$ coatoms, and $e$ incidences between them, then

```math
\mu=a+b-e-1.
\tag{14}
```

The Möbius values occurring are exactly $-41,-40,\ldots,0$. There are at most 25 atoms and at most 25 coatoms, with both maxima attained. Every catalogue representative has scalar mass at most 168 and at most fourteen lower blocks. These are bounds on the supplied representatives, not results of scanning all masses through 168.

*Certificate and exhaustive verification.* `certificates/patterns4.json`, `patterns5.json`, and `patterns6.json` contain one positive integer leaf tuple for each signature. The file `patterns5.json` was regenerated in revision for the enlarged $(3,2)$ list; the original version had 406 representatives. The program that generated it is not part of the package. Nothing depends on it, because the closure test below proves that the supplied set is complete. `certificates/rank3_catalog.json` contains the graph and scalar endpoints for each type. The checker does all of the following.

First sort the leaves and fix their equality multiplicities. Write the distinct leaf values as successive sums of positive gaps $g_1,\ldots,g_d$. Every relevant comparison is an integer row equation $hg=0$. The true equalities at a representative determine a rational row space $E$, computed by exact reduced row echelon form. The representative is strictly positive in gap coordinates and lies on exactly the comparison hyperplanes in that row space.

For every multiplicity composition, check that the zero row space is present. For each supplied row space and each comparison row $h$, check that adjoining $h$ either gives another supplied row space or has no positive kernel. This is an exhaustive closure test: every realizable equality space is reached by adjoining its true comparisons one at a time, with all intermediate spaces feasible. Generic points of a feasible kernel avoid the other finitely many hyperplanes, so no further signatures are omitted.

Feasibility is exact. The system $Eg=0$, $g>0$ is equivalent, after positive scaling, to $Eh=-E\mathbf1$, $h\ge0$. If a nonnegative solution exists, its support can be reduced to linearly independent columns: on a dependent support move along a kernel vector, in one direction, until a coordinate becomes zero. Repeat, then extend those columns to a column basis. Enumerating column bases and solving the square rational systems therefore decides feasibility. The checker performs 107, 11,402, and 2,286 proper row-space-extension tests, respectively; none uses floating point.

Next enumerate all admissible active target groupings and every spectator choice described above. For each resulting scalar interval, obtain candidate atoms by one merge of the lower endpoint. Obtain candidate coatoms by one split of an upper block. An incidence exists exactly when a second merge of the atom produces the coatom. Isolated candidates are removed. This constructs precisely the interval's two middle ranks.

Finally, exact rank-preserving graph canonicalization identifies equal types. The routine refines ordered vertex cells by neighbour counts, branches on every vertex of a nonsingleton cell, and takes the least final encoding. It skips only vertices with identical full neighbourhoods, whose transposition is an automorphism. Hence it is exact, not a hash test. Every supplied representative is reconstructed by the same definition-based merge/split procedure, and the canonical sets must agree without duplicate catalogue entries. Counts, Möbius values, extrema, and connected components are recomputed. These steps prove the finite proposition. $\square$

*Supplementary bounded checks (computer-assisted evidence, not part of the proof).* The census above takes three steps from the written argument of Section 5.1: the spectator candidates and caps, the transfer of an interval to the representative of its signature, and the translation in profile $(2,2,2)$. The check `rank3_reduction` (fast mode) and `rank3_reduction_full` (full mode) test these steps on bounded ranges, independently of the closure test. It also tests the final conclusion directly.

- (i) For every leaf tuple with values at most $9,7,6$ in profiles $(4),(3,2),(2,2,2)$ (full mode: $11,8,7$) and every target without a leaf collision, it enumerates all abstract forests. It checks that the resulting $M_w$ coincide with the candidates and caps the census enumerates.
- (ii) For every spectator choice with multiplicities at most $M_w$, it builds the interval graph and checks that its canonical form is in the catalogue. It also builds the graph of the certified representative with the same $P_0$ and spectator leaf sets, and checks that the two canonical forms agree. This tests Lemma 5.2B directly. The bounded ranges reach all 36 signatures of profile $(4)$, but only 188 of the 659 signatures of $(3,2)$ and 90 of the 296 of $(2,2,2)$ (full mode: 261 and 132).
- (iii) In profile $(2,2,2)$ it checks that translating the leaves by two different large constants leaves the canonical form unchanged.
- (iv) For the empty and the full spectator choices, it adds one further occurrence of every value from $1$ to one more than the total leaf mass whose multiplicity already equals $M_w$. It checks that the canonical form is unchanged, as Lemma 5.2(4) predicts.
- (v) Independently of any reduction, it enumerates every rank-three interval of $V_{(n)}$ for $3\le n\le20$ and of nine small vector shapes. Full mode covers $n\le28$ and six further shapes; together these include the shapes of all five disconnected witnesses of Proposition 5.5. It checks that every canonical form is in the catalogue.

The recorded counts are in `verification_summary.txt`. These are finite tests on the stated ranges. The general statements remain the paper proofs of Lemmas 5.2A, 5.2 and 5.2B.

**Theorem 5.4 (computer-assisted).** All rank-three intervals, in every number of colours and every mass, have exactly the 1,421 types in Proposition 5.3. Their signed Möbius values are nonnegative. A disconnected rank-three proper part is always two disjoint hexagons, with $\mu=-1$.

*Proof.* By the conclusion of Section 5.1 (Lemmas 5.2A, 5.2 and 5.2B, the scalar projection and the translation), every rank-three interval is isomorphic to an interval enumerated in the exhaustive census of Proposition 5.3. Conversely every catalogue entry is realized by its checked scalar endpoints. For the Möbius formula, each atom contributes $-1$; each coatom contributes its degree minus one. Summing at the top gives $a+b-e-1$. The census verifies the stated range. For two hexagons, $(a,b,e)=(6,6,12)$ and the result is $-1$. $\square$

### 5.3. Exactly which shapes have disconnected rank-three intervals

**Proposition 5.5 (computer-assisted seed exclusion and witnesses).** Let $b_1,b_2,b_3$ be distinct nonnegative integer vectors; let $p,q$ have disjoint supports and $h=p+q\ne0$. Suppose all six vectors $b_i+p,b_i+q$ are nonzero. If

```math
2(b_1+b_2+b_3)+3h\preceq(18),\ (8,4),\text{ or }(4,4,4),
\tag{15}
```

then some source $b_i+p$ or $b_i+q$ equals some target $b_j+b_k+h$, $j<k$.

The following five intervals have proper part $C_6\sqcup C_6$.

| Shape | Lower endpoint | Upper endpoint |
|---|---|---|
| $(19)$ | $1\mid2\mid2\mid3\mid5\mid6$ | $4\mid7\mid8$ |
| $(9,2)$ | $a\mid a^2\mid a^2\mid a^3\mid b\mid ab$ | $a^4\mid a^2b\mid a^3b$ |
| $(5,5)$ | $a\mid a^2\mid b\mid b^2\mid ab\mid ab$ | $ab^2\mid a^2b\mid a^2b^2$ |
| $(5,2,2)$ | $a\mid b\mid c\mid a^2\mid ab\mid ac$ | $abc\mid a^2b\mid a^2c$ |
| $(3,2,2,2)$ | $b\mid c\mid d\mid ab\mid ac\mid ad$ | $abc\mid abd\mid acd$ |

*Certificate and verification.* The exact bounds and endpoints are recorded in `certificates/disconnected.json`. For each coordinate bound $L$, `disconnected_checks` enumerates $0\le h_j\le\lfloor L_j/3\rfloor$, the distinct seed triples with total coordinate at most $\lfloor(L_j-3h_j)/2\rfloor$, and all assignments of each positive coordinate of $h$ wholly to $p$ or wholly to $q$. After removing zero sources, there are respectively six, two, and six candidate configurations. Every one has a source–target collision. The five interval graphs are independently rebuilt by merges and compared with two disjoint bipartite six-cycles. Their closed sizes are fourteen, their rank counts are $(1,6,6,1)$, and their Möbius values are $-1$.

**Theorem 5.6 (computer-assisted).** Every rank-three proper part in $V_\lambda$ is connected if and only if $\lambda$ avoids

```math
(19),\quad(9,2),\quad(5,5),\quad(5,2,2),\quad(3,2,2,2).
\tag{16}
```

Equivalently, its core is contained in $(18),(8,4)$, or $(4,4,4)$, or is an arbitrary all-twos shape; the empty core is included.

*Proof.* First examine an individual normalized forest from Lemma 5.2. Before equal vector outcomes are identified, its grouping image is a rank-three product of partition lattices. Its proper part is connected: any two atoms have a join of rank at most two, so the atom–coatom incidence graph is connected. The rank-preserving image remains connected.

A forest with a spectator shares an atom with the forest obtained by flattening its spectator subtrees: merge two active leaves beneath a deepest spectator. In profile $(4)$ the flattened active grouping is unique. In profile $(3,2)$ any two active groupings share an atom. If their distinguished pairs intersect, the complementary triples share two leaves; if the pairs are disjoint, one distinguished pair lies in the other's complementary triple. Either way a common pair merge joins the images. Therefore a disconnected interval must have profile $(2,2,2)$.

In that profile distinct pair-type matchings cannot share a pair type. Suppose two matchings share a pair type. The shared pair may consist of different labelled occurrences with equal values; after a value-preserving relabelling, it is the same labelled pair. Removing it leaves two pairings of four leaves with the same two target values. No source equals a target, by normalization (N). Under this hypothesis, the rank-two two-pair uniqueness argument in [P1, Section 3] shows that their remaining pair types agree, so the two matchings have the same pair types. By Theorem 5.4 the disconnected graph has exactly two hexagonal components. Each is supplied by a matching with three different pair types; a repeated pair type would give fewer than three atoms in its image. Choose a matching in each component and label occurrences compatibly. Their union is a six-cycle: a two-cycle would be a shared pair type, and two disjoint even cycles on six vertices would include a two-cycle.

Label cyclic source values $v_1,\ldots,v_6$, with matchings $12,34,56$ and $23,45,61$. Equality of adjacent edge sums would produce a shared pair type, so equal target sums match opposite edges. Thus

```math
v_1+v_2=v_4+v_5,\quad
v_3+v_4=v_6+v_1,\quad
v_5+v_6=v_2+v_3.
\tag{17}
```

It follows that $v_1-v_4=v_3-v_6=v_5-v_2$. Taking positive and negative coordinate parts of this difference yields disjointly supported $p,q$, and the sources become $b_i+p,b_i+q$ for three nonnegative seeds. The seeds are distinct and $h=p+q$ is nonzero: equality of two seeds, or $p=q=0$, would give a common pair type in the two matchings. The active content is

```math
\nu=2(b_1+b_2+b_3)+3h\preceq\lambda,
\tag{18}
```

and the targets are $b_i+b_j+h$. No active target equals an active source by normalization.

Every positive coordinate of $\nu$ is at least two, and one is at least three. Four or more positive coordinates force $(3,2,2,2)$. With three coordinates, avoidance of $(5,2,2)$ bounds $\nu$ by $(4,4,4)$. With two, avoidance of $(9,2)$ and $(5,5)$ bounds it by $(8,4)$. With one, avoidance of $(19)$ bounds it by $(18)$. Proposition 5.5 rules out all three remaining cases. Thus disconnectedness forces a listed obstruction. The five checked witnesses and containment give the converse.

The equivalent positive description follows by the same coordinate count. These five exclusions form an antichain; deleting or decreasing any coordinate avoids the list, so they are containment-minimal. $\square$

The mass-nineteen example therefore proves a failure of local connectivity, while satisfying $(-1)^3\mu=1$. It does not contradict the all-interval sign threshold in Section 8. **Attribution.** Hersh–Kleinberg reproduce this example as classical, and secondary sources attribute the failure of Cohen–Macaulayness for $n\ge19$ to Ziegler [Z86]. The example, and probably the one-colour part of Theorem 5.6 (connected exactly through mass eighteen), are therefore very likely in Ziegler's paper. We have not read that paper (Section 1.2) and claim no priority for them.

## 6. Integral splitting of the characteristic polynomial

For a nonempty shape define

```math
\chi_\lambda(t)=\sum_{z\in V_\lambda}\mu(\hat0,z)t^{b(z)-1}.
\tag{19}
```

Its degree is $n-1$. Complete splitting over $\mathbb Z$ means that all roots are integers, with multiplicity; the constant polynomial one counts as split.

**Theorem 6.1 (proved).** Complete integral splitting holds exactly for

```math
\lambda=(n),\quad(1^n),\quad(2,1),\quad(2,2).
\tag{20}
```

The formulas in the positive cases are

```math
\chi_{(1)}(t)=1,\quad
\chi_{(n)}(t)=t^{n-2}(t-1)\ (n\ge2),\quad
\chi_{(1^n)}(t)=\prod_{i=1}^{n-1}(t-i),\quad
\chi_{(2,1)}(t)=(t-1)^2,\quad
\chi_{(2,2)}(t)=(t-1)^3.
\tag{21}
```

*Proof.* Let $s,a,b$ count colours of multiplicity one, at least two, and at least three, respectively, and put $d=s+a$.

We first obtain the forced roots coming from simple colours. For a set $T$ of simple colours, let $F_T(t)$ be the sum defining $\chi$ restricted to partitions separating all colours in $T$. Fix $i\in T$ and a further simple colour $v$. Merging the blocks containing $i,v$ is an order-preserving closure map $c$. For a fixed point $y$, $c(x)\le y$ if and only if $x\le y$. Every such $y$ lies above the nonminimum atom joining $i,v$. Hence

```math
\sum_{c(x)\le y}\mu(\hat0,x)=0.
\tag{22}
```

Induction over the fixed-point poset gives zero for each individual fibre sum $\sum_{c(x)=y}\mu(\hat0,x)$. If $y$ separates $T$, its nonfixed preimages separate $T\cup\lbrace v\rbrace$ and have one extra block. Thus the contribution to $F_T$ where $v$ joins the block of this particular $i$ is $-F_{T\cup\lbrace v\rbrace}/t$. These cases are disjoint as $i$ varies. We obtain

```math
F_T(t)=\left(1-\frac{\#T}{t}\right)F_{T\cup\{v\}}(t),\qquad
\chi_\lambda(t)=\prod_{i=1}^{s-1}(t-i)R_\lambda(t),\quad R_\lambda\in\mathbb Z[t].
\tag{23}
```

For $s=0$ or $1$ use an empty product. Polynomiality follows because separation of all $s$ simple colours requires at least $s$ blocks.

Assume $n\ge3$ and write the first three coefficients as $1,-A,E$. Atoms are feasible unordered pair types, so $A=\binom d2+a$. A rank-two endpoint has one triple block or two double blocks. A triple of distinct colours contributes two to its lower Möbius value; a triple with one repeated colour contributes one; a pure triple contributes zero. Two different double-block types contribute one when simultaneously feasible; identical types contribute zero. Among pairs of distinct atom types, infeasibility occurs exactly for two mixed pairs sharing a simple colour, or a pure pair and a mixed pair sharing a colour occurring exactly twice. Therefore

```math
\begin{aligned}
A&=\binom d2+a,\\
E&=2\binom d3+a(d-1)+\binom A2
-s\binom{d-1}{2}-(a-b)(d-1),\\
D:=E-\binom A2&=-\binom d3+a\binom{d-1}{2}+b(d-1).
\end{aligned}
\tag{24}
```

If all roots are integers, Vieta's formulas imply that their sum of $\binom r2=r(r-1)/2$ is $-D$. Subtracting the forced roots $1,\ldots,s-1$ leaves

```math
0\le\sum_{R_\lambda(r)=0}\binom r2=-D-\binom s3,
\tag{25}
```

where roots are counted with multiplicity. The inequality is valid even for negative integer roots. But the hockey-stick identity gives

```math
D+\binom s3
=\sum_{j=s}^{d-1}\left(\binom{d-1}{2}-\binom j2\right)+b(d-1).
\tag{26}
```

All terms on the right are nonnegative. It is positive if $a\ge2,d\ge3$: the range includes $j=d-2$ and its summand is $d-2>0$. It is also positive if $b\ge1,d\ge2$. These cases cannot split.

Apart from one-colour and squarefree shapes, the possibilities left are $(2,2)$ and $(2,1^s)$. For the latter, equality holds in the inequality, so every residual integer root must be zero or one. The residual degree is two, whereas its root sum is $A-\binom s2=s+1$. This is impossible for $s\ge2$, leaving only $(2,1)$.

For one colour and $n\ge2$, there is a unique atom and every nonminimum element lies above it. Möbius recurrence gives bottom values $1,-1$, and zero elsewhere, yielding the displayed formula. For squarefree shapes, the forced roots exhaust the degree. For $(2,1)$ the first two coefficients and $\chi(1)=0$ give $(t-1)^2$; for $(2,2)$ the coefficients are $1,-3,3$, and $\chi(1)=0$ gives $(t-1)^3$. The case $n=1$ is immediate. $\square$

The minimal nonsplitting shapes are $(3,1)$ and $(2,1,1)$, by this classification. This is a conclusion within the shape family, not an assertion that polynomial splitting passes to intervals. For instance $[1\mid1\mid1\mid4,7]\cong V_{(3,1)}$ lies in $V_{(7)}$: the block containing the original four is recognizable because all remaining content has mass three. The ambient polynomial splits, whereas the interval polynomial does not.

## 7. Three sign conditions and the four-colour classification

### 7.1. Simple colours and strict signs

**Theorem 7.1 (proved using [P1]).** Adjoining a simple colour preserves (A), (B), $A^+$, and $B^+$ in both directions. Every shape with a simple colour satisfies $C^+$.

*Proof.* Fix a simple colour $x$. In an interval $[u,v]$, let $B_z$ be its unique marked block. If $B_u=B_v$, delete this fixed block; the result is an interval in a coordinatewise smaller unmarked shape. Deletion reflects order because the marked source must go to the identical marked target and cannot absorb any positive block. If the marked block grows and the rank is at least two, the detachment lemma [P1, Lemma 4.2] and reduced Euler characteristic give

```math
\mu(u,v)=-\sum_{a\in\mathcal A}\mu(a,v),\qquad
s(u,v)=\sum_{a\in\mathcal A}s(a,v),
\tag{27}
```

where $\mathcal A$ is the set of distinct eligible atoms obtained by merging $B_u$ with one other initial block. It is nonempty: a witnessing endpoint grouping must merge the marked block with something. In rank one the same formula has the single term $a=v$ and gives $-1$. Strong induction over the rank of **all** intervals in the enlarged shape proves both weak and strict (A), using the fixed-block case and containment for the smaller shapes. The reverse directions are containment.

For (B) there is a more specific formula. If the marked block of $v$ is $x+b$, put $t=\sum b_i$ and let $q$ be $v$ with the block $x+b$ removed. Iterating the same recurrence from the singleton bottom, the marked block absorbs exactly the content $b$ as successive singleton colours. Every ordering of those colours is eligible because the remaining units refine $q$. There are $t!/\prod b_i!$ such words. After the last absorption the marked block is fixed and can be deleted. Thus

```math
\mu_{V_{(\lambda,1)}}(\hat0,v)
=(-1)^t\frac{t!}{\prod_i b_i!}\,
\mu_{V_{\lambda-b}}(\hat0,q).
\tag{28}
```

The rank difference between the two lower intervals is $t$, and the multinomial factor is positive. Lower-interval containment proves the forward implications for weak and strict (B); keeping $x$ separate proves the reverse implications. An empty residual shape has Möbius value one.

Finally let $u$ have $k$ blocks and let the distinct unmarked block values have multiplicities $m_1,\ldots,m_h$. At the global top the marked recurrence continues until everything is absorbed. It counts all orderings of the unmarked multiset, giving the known simple-prime formula

```math
\mu(u,\hat1)=(-1)^{k-1}\frac{(k-1)!}{m_1!\cdots m_h!}.
\tag{29}
```

The formula includes $k=1$ and $2$, and its magnitude is positive. This is the formula of [MY26]; the argument also follows from [P1, Proposition 4.4]. $\square$

In particular, (C) is not containment-hereditary: the checked value $\mu_{V_{(7,6)}}(\hat0,\hat1)=-57$ has the wrong even-rank sign, whereas $(7,6,1)$ satisfies $C^+$ by Theorem 7.1. The value $-57$ is prior work, as explained in Section 1.2.

**Corollary 7.2 (proved).** For every shape,

```math
A^+(\lambda)\ \Longleftrightarrow\ B^+(\lambda)
\ \Longleftrightarrow\ c(\lambda)\in\{\varnothing,(2)\}.
\tag{30}
```

*Proof.* A multiplicity at least three contains the three-element chain $V_{(3)}$, whose bottom-to-top value is zero. Two repeated colours contain the lower three-element chain below $ab\mid ab$ in $V_{(2,2)}$, also with value zero. Thus strict (B), and hence strict (A), excludes both possibilities. Conversely the one-element and two-element starting posets have strict signs, and Theorem 7.1 adjoins any number of simple colours. $\square$

### 7.2. Finite sign inputs

**Proposition 7.3 (computer-assisted positive maxima).** Every interval in each of the following posets has a nonnegative signed Möbius value.

| Shape | Elements | Strict intervals |
|---|---:|---:|
| $(19)$ | 490 | 58,459 |
| $(11,4)$ | 2,876 | 606,621 |
| $(5,4,4)$ | 13,528 | 3,697,221 |
| $(7,2,2,2)$ | 22,699 | 6,556,665 |
| $(6,4,2,2)$ | 79,921 | 45,763,158 |
| $(5,4,3,2)$ | 113,773 | 74,024,304 |
| $(4,4,4,2)$ | 127,750 | 86,261,132 |

*Certificate and verification.* `certificates/sign_positive.json` gives the shapes and exact counts. For each shape, `positive_check` generates every element by binary merges of its singleton bottom. Its transitive closure gives every principal lower ideal. After cancelling fixed singleton blocks and canonically renaming coordinates, it computes one full upper Möbius column for each distinct residual lower-ideal presentation and tests every sign. These reductions are explicit rank-preserving order isomorphisms; checking one representative covers every omitted column (Section 9.1). The verifier separately counts all strict intervals before lower-ideal reduction and asserts the displayed totals. Diagonal intervals contribute one. No historical summary is substituted for the replay.

**Proposition 7.4 (computer-assisted obstructions).** Each following interval has the indicated wrong-sign value.

| Shape | Lower endpoint | Upper endpoint | Rank | $\mu$ | Closed size |
|---|---|---|---:|---:|---:|
| $(20)$ | $1^{[5]}\mid3^{[5]}$ | $8\mid12$ | 8 | $-2$ | 178 |
| $(12,2)$ | $a^{[6]}\mid(a^2)^{[3]}\mid b^{[2]}$ | $a^5b\mid a^7b$ | 9 | $5$ | 363 |
| $(5,5)$ | $\hat0$ | $a^2b^2\mid a^3b^3$ | 8 | $-2$ | 187 |
| $(8,2,2)$ | $\hat0$ | $a^2b\mid a^3c\mid a^3bc$ | 9 | $1$ | 338 |
| $(7,3,2)$ | $\hat0$ | $a^2b\mid a^2bc\mid a^3bc$ | 9 | $12$ | 434 |
| $(6,3,3)$ | $\hat0$ | $abc\mid a^2bc\mid a^3bc$ | 9 | $3$ | 503 |
| $(3,3,3,3)$ | $\hat0$ | $(abcd)^{[3]}$ | 9 | $2$ | 635 |
| $(5,4,4,2)$ | $b^{[2]}\mid(ab)^{[2]}\mid c^{[2]}\mid(ac)^{[2]}\mid d\mid ad$ | $(abc)^{[3]}\mid abd\mid acd$ | 5 | $1$ | 40 |

For the last interval the rank counts and the rankwise sums of $\mu(u,z)$ are

```math
(1,6,13,13,6,1),\qquad (1,-6,11,-7,0,1).
\tag{31}
```

*Certificate and verification.* `certificates/sign_witnesses.json` gives every endpoint as a list of nonnegative vectors and its expected Möbius value. `sign_witnesses` checks total content, enumerates all coarsenings of the lower endpoint through the required rank, retains exactly the elements below the upper endpoint, and performs incidence inversion. It also reconstructs the separate lower-row sums just displayed. The same file includes the two encoding seeds in Section 8 and the previously known $(7,6)$ value; those are checked by the same procedure.

*Remark.* Five of the eight intervals have lower endpoint $\hat0$: those for $(5,5)$, $(8,2,2)$, $(7,3,2)$, $(6,3,3)$ and $(3,3,3,3)$. They are therefore also failures of (B) for these shapes, and by containment for every shape containing one of them. The $(5,5)$ case is formalized in Lean (Section 10). This paper does not classify (B).

### 7.3. Classification and minimality

**Theorem 7.5 (computer-assisted).** Suppose $c(\lambda)$ has at most four parts. Then (A) holds exactly when $\lambda$ contains none of

```math
\mathcal F_A=\{(20),(12,2),(5,5),(8,2,2),(7,3,2),(6,3,3),
(3,3,3,3),(5,4,4,2)\}.
\tag{32}
```

Equivalently, the core is empty or is contained in one of the seven positive maxima of Proposition 7.3. All eight excluded shapes are genuinely containment-minimal failures, including when arbitrary simple colours are allowed.

*Proof.* The negative implication is Proposition 7.4 and containment. For the positive implication delete simple colours using Theorem 7.1. An avoiding one-part core is at most $(19)$. An avoiding two-part core is at most $(11,4)$: $(12,2)$ bounds the first part and $(5,5)$ bounds the second.

For a core with at least three parts, $(8,2,2)$ bounds its largest part by seven; $(3,3,3,3)$ permits at most three parts exceeding two. If the largest is seven, $(7,3,2)$ forces the second to be two. If it is six, the second is at most four and $(6,3,3)$ forces the third to be two. These cases lie under $(7,2,2,2)$ and $(6,4,2,2)$. If the largest is five, the second is at most four. A third part four permits no fourth part by $(5,4,4,2)$, giving the maximum $(5,4,4)$; otherwise the core lies under $(5,4,3,2)$. If the largest is at most four, it lies under $(4,4,4,2)$. Proposition 7.3, containment, and simple-colour preservation prove the positive implication.

The eight exclusions form an antichain under containment. Any proper core subshape of one of them avoids all eight, so the positive implication applies. If a decreased part becomes one, delete that simple colour first. Thus every proper shape below an exclusion is positive, proving actual minimality, not merely minimality in a bounded scan. $\square$

**Corollary 7.6 (computer-assisted).** For two repeated colours $a\ge b\ge2$,

```math
A(a,b,1^k)\quad\Longleftrightarrow\quad a\le11\text{ and }b\le4.
\tag{33}
```

In particular, lower-column positivity, whole-poset topology, and all-interval positivity must not be identified with one another.

### 7.4. The exact unrestricted gap

**Proposition 7.7 (proved reduction; unresolved conclusion).** The eight obstructions in Theorem 7.5 give a complete classification for an unrestricted number of repeated colours if and only if all four families

```math
(7,2^m),\qquad(6,4,2^m),\qquad
(5,4,3,2^m),\qquad(4,4,4,2^m)
\tag{34}
```

satisfy (A) for every $m\ge0$.

*Proof.* Repeat the preceding case distinction without the length-four restriction. The one- and two-part cases still lie below $(19)$ or $(11,4)$. The isolated three-part case $(5,4,4)$ is already checked. Every remaining avoiding core lies under a member of one of these four families. Conversely, every member of all four families avoids $\mathcal F_A$. Heredity gives both implications. $\square$

**OPEN.** None of the four universal assertions is proved here. This package certifies $m\le3$ for the first family, $m\le2$ for the second, and $m\le1$ for the last two, by Proposition 7.3 and containment. The already refereed source computation also reports the first family through $m=4$; this extra case is not replayed here and is not a premise. [P1] proves the all-twos subfamily in every length, but it does not settle these four families. The unrestricted classification of (A) is therefore not closed.

There is nevertheless a finite obstruction set in principle. By Higman's theorem, finite words over the well-quasi-ordered set $\mathbb N$ are well-quasi-ordered under subsequence domination. On decreasing sequences this order equals coordinatewise containment: an increasing index map has $f(i)\ge i$, so $\alpha_i\le\lambda_{f(i)}\le\lambda_i$; the converse uses the identity map. Hence any antichain of shapes is finite. The failures of (A) and (B) are upward closed, so each has finitely many minimal obstructions. This existence result gives no effective cutoff and does not prove that the currently known list for (A) is complete. [Higman](https://doi.org/10.1112/plms/s3-2.1.326).

## 8. The complete one-colour answer

**Proposition 8.1 (computer-assisted one-colour inputs).** Every upper interval in $V_{(n)}$ has the required sign for $1\le n\le21$. For each $22\le n\le45$, the table below gives a wrong-sign upper interval with lower endpoint $1^{[m_1]}\mid2^{[m_2]}\mid3^{[m_3]}\mid4^{[m_4]}$ and upper endpoint $(n)$.

| $n$ | $(m_1,m_2,m_3,m_4)$ | Rank | $\mu$ |
|---:|---|---:|---:|
| 22 | $(5,4,3,0)$ | 11 | $1220$ |
| 23 | $(3,4,4,0)$ | 10 | $-154$ |
| 24 | $(2,5,4,0)$ | 10 | $-61$ |
| 25 | $(2,4,5,0)$ | 10 | $-2$ |
| 26 | $(2,4,4,1)$ | 10 | $-248$ |
| 27 | $(2,4,3,2)$ | 10 | $-1594$ |
| 28 | $(2,3,4,2)$ | 10 | $-1568$ |
| 29 | $(1,4,4,2)$ | 10 | $-300$ |
| 30 | $(1,3,5,2)$ | 10 | $-287$ |
| 31 | $(1,6,6,0)$ | 12 | $-1121$ |
| 32 | $(1,5,7,0)$ | 12 | $-546$ |
| 33 | $(1,7,6,0)$ | 13 | $3872$ |
| 34 | $(1,6,7,0)$ | 13 | $3448$ |
| 35 | $(1,5,8,0)$ | 13 | $1499$ |
| 36 | $(1,4,9,0)$ | 13 | $124$ |
| 37 | $(1,6,8,0)$ | 14 | $-8155$ |
| 38 | $(1,5,9,0)$ | 14 | $-3302$ |
| 39 | $(1,4,10,0)$ | 14 | $-450$ |
| 40 | $(2,5,0,7)$ | 13 | $3079$ |
| 41 | $(3,3,0,8)$ | 13 | $3309$ |
| 42 | $(2,4,0,8)$ | 13 | $1492$ |
| 43 | $(3,2,0,9)$ | 13 | $596$ |
| 44 | $(2,3,0,9)$ | 13 | $293$ |
| 45 | $(3,3,0,9)$ | 14 | $-7600$ |

There are also two vector seeds:

```math
\begin{aligned}
\mu\bigl(a^{[8]}\mid(a^2)^{[3]}\mid b^{[2]},\ a^{14}b^2\bigr)&=-208,\qquad r=12,\\
\mu\bigl(a^{[6]}\mid(a^2)^{[4]}\mid b\mid ab,\ a^{15}b^2\bigr)&=559,\qquad r=11.
\end{aligned}
\tag{35}
```

*Certificate and verification.* `scalar_checks` enumerates the complete posets for $1\le n\le21$ and inverts their upper columns. It also checks all intervals of $(19)$, already included in Proposition 7.3. `certificates/scalar_negative.json` contains the 24 rows above; `scalar_negative` constructs every coarsening of each lower endpoint and inverts the upper column. The two seeds are in `certificates/sign_witnesses.json`; their closed sizes, also checked, are 1,474 and 1,570. These checks exhaust the stated positive ranges and the explicitly listed negative intervals, not all negative ambient posets.

**Theorem 8.2 (computer-assisted, with a direct proof for (B)).** For every $n\ge1$,

```math
A(n)\iff n\le19,\qquad B(n)\text{ holds for every }n,\qquad
C(n)\iff n\le21.
\tag{36}
```

All three strict versions hold exactly for $n\le2$.

*Proof.* Proposition 7.3 supplies (A) at nineteen; containment gives all smaller masses. Proposition 7.4 gives the wrong-sign interval at twenty, and containment propagates it to every larger mass.

For (B), when $n\ge2$, the unique atom is $\alpha=2\mid1^{[n-2]}$. Every nonminimum element lies above it: a nonsingleton block contains two units that may be merged first. Starting with values $1$ at bottom and $-1$ at $\alpha$, induction in the incidence recurrence gives zero at every other endpoint. All these values have the required weak sign. For $n\ge3$ the top value is zero, excluding each strict condition. At $n=1,2$ every interval has strict sign.

For (C), Proposition 8.1 covers $n\le21$ positively and $22\le n\le45$ negatively. We must propagate to all larger masses without using the false heredity assertion for (C).

For total vector content bounded by $(a,b)$, scalar encoding

```math
(i,j)\longmapsto i+t j\qquad(t>a)
\tag{37}
```

is injective. Indeed $i+tj=i'+tj'$ with $0\le i,i'\le a<t$ forces both coordinates equal. Every grouped sum obeys these bounds, so the encoding preserves and reflects every grouping and identifies the corresponding upper coarsening posets. Applied to the two verified seeds, it gives

```math
\begin{aligned}
W_t&=1^{[8]}\mid2^{[3]}\mid t^{[2]},
&\mu(W_t,(14+2t))&=-208\quad(t\ge15),\\
Z_t&=1^{[6]}\mid2^{[4]}\mid t\mid(t+1),
&\mu(Z_t,(15+2t))&=559\quad(t\ge16).
\end{aligned}
\tag{38}
```

The ranks remain twelve and eleven, so the signs remain wrong. The first family covers every even $n\ge44$, the second every odd $n\ge47$. Together with the table through forty-five they cover every $n\ge22$, including forty-six via the even family. This proves the full upper-column threshold. $\square$

For comparison, the one-colour lattice threshold is four, the local-connectivity threshold in rank three is eighteen, and [P1] gives Cohen–Macaulayness and shellability through fourteen. These different thresholds concern different properties. No one-colour novelty is asserted. The local-connectivity threshold eighteen and the mass-nineteen example are very probably in Ziegler [Z86], and the (A) threshold nineteen/twenty is at risk of being there too (Section 1.2).

## 9. Certificates, algorithms, and reproducibility

The package has one dependency-free core file, `verify/verify.py`, and one sequential runner, `verify/run_all.py`. The runner has two modes:

```sh
python3 verify/run_all.py          # fast mode (default), target under ten minutes
python3 verify/run_all.py --full   # every check
```

| Check | Fast mode | Full mode |
|---|---|---|
| `recurrence`, `small_order`, `rank3`, `rank3_reduction`, `disconnected`, `scalar_positive`, `sign_witnesses`, `scalar_negative`, `boundary`, `audit` | yes | yes |
| `positive_19`, `positive_11_4`, `positive_5_4_4`, `positive_7_2_2_2` | yes | yes |
| `positive_6_4_2_2`, `positive_5_4_3_2`, `positive_4_4_4_2` | **no** | yes |
| `rank3_reduction_full` (wider ranges of the supplementary checks) | **no** | yes |

Fast mode therefore does **not** verify the three largest positive maxima of Proposition 7.3, $(6,4,2,2)$, $(5,4,3,2)$ and $(4,4,4,2)$. Those three are verified only in full mode. Theorem 7.5 and Corollary 7.6 depend on them, through Proposition 7.3, for cores below these three shapes. Fast mode names the omitted checks as NOT RUN and never counts them as passed. Every other finite premise of the paper is in fast mode.

The runner executes the checks in fresh processes, prints one PASS/FAIL line for each and a final OVERALL line, and records the complete results. Fast mode writes `verification_summary.txt`, and full mode writes `verification_summary_full.txt`. Each line reports elapsed seconds and the child's peak resident memory from the standard-library resource interface. These are measured peaks, not an operating-system-enforced memory limit. A Python interpreter with `int.bit_count` (3.10 or later) gives the intended performance; the core also has a slower population-count fallback for Python 3.9. No Lean, compiled helper, third-party package, network service, or source-report program is needed to run the checks.

### 9.1. Exact arithmetic and coverage

Vector blocks are encoded in radix $1+\max_i\lambda_i$. No sum of blocks can carry, because every coordinate remains bounded by the total content. Thus integer addition is precisely vector addition, with no loss of information. Scalar integer-partition examples use their actual scalar weights instead.

All full posets are generated from the singleton bottom by binary merges and deduplicated as sorted tuples. This is exhaustive because every grouping factors into binary merges [P1]. Directed reachability gives the full order relation. An interval-specific check generates all merge layers to the required depth and retains exactly predecessors of its specified top.

Möbius columns are computed from $\mu(u,v)=-\sum_{u<z\le v}\mu(z,v)$. One implementation groups equal computed coefficients into bitsets: the required sum is the coefficient times the number of already-computed comparable elements in each group. For short sums it iterates the individual bits instead. For many distinct coefficients it stores the binary digits of the positive and negative coefficient magnitudes in separate bitplanes: summing a coefficient over a set is exactly the sum of $2^j$ times the population count of its positive $j$th plane, minus the corresponding negative count. This needs only logarithmically many planes and is an integer identity, not packed arithmetic with carries. None of these approaches approximates the values.

For the large positive cases, each principal lower ideal is renumbered locally. Two further exact reductions are used. First, remove singleton blocks from an upper endpoint, then canonically rename its remaining colour coordinates. Appending the removed singleton occurrences is an order isomorphism onto the original lower ideal, by the same singleton cancellation used in [P1, Lemma 4.1]. Hence endpoints with identical canonical residual block multisets have isomorphic lower ideals, preserving every interval rank and Möbius value. The checker verifies one column for each residual key; it still counts **all** strict intervals in the original poset separately. This includes ordinary equal-colour symmetry as a special case and also identifies some lower ideals whose residual shapes are different labellings of the same shape.

Second, if all occurrences of a colour in a lower endpoint lie in a single block, then throughout its upper interval that coordinate is either zero or its total multiplicity. Dividing that coordinate by its total gives a marked coordinate equal to one, preserving and reflecting all vector sums. When this block grows before the chosen upper endpoint, Theorem 7.1's marked recurrence computes the value by summing only the eligible marked covers. The verifier selects these covers by disappearance of the old marked block; that block is unique because it carries the entire coordinate. If no such growing marked coordinate is available, it uses the ordinary incidence recurrence. Values are processed from coarser to finer endpoints, so every summand is already computed. This acceleration uses the independently proved detachment lemma, not an assumption of sign alternation.

The `recurrence` check compares the shortcut with ordinary incidence inversion on every applicable interval in $(4,1),(3,2,1),(2,2,2),(5,3),(4,4)$, and also compares every coefficient actually computed by the accelerated full-column routine on those shapes with the ordinary recurrence. The logical soundness of the general shortcut is the marked-coordinate argument just given. No packed-integer arithmetic, floating point, or probabilistic identity test is used in the delivered checker.

### 9.2. Dependency table

| Finite proposition | Certificate | Executed check |
|---|---|---|
| 3.2; finite audit of 5.1 | `certificates/small_order.json` | `small_order` |
| 4.2 | `certificates/small_order.json` | `small_order` |
| 5.3 | `certificates/patterns4.json`, `patterns5.json`, `patterns6.json`, `rank3_catalog.json` | `rank3` |
| Bounded tests of Section 5.1 (evidence, not premises) | the same files | `rank3_reduction`; `rank3_reduction_full` (full mode) |
| 5.5 | `certificates/disconnected.json` | `disconnected` |
| 7.3 | `certificates/sign_positive.json` | Seven `positive_*` checks; three of them in full mode only |
| 7.4; $(7,6)$ value | `certificates/sign_witnesses.json` | `sign_witnesses` |
| 8.1, positive range | `certificates/scalar_positive.json` | `scalar_positive` |
| 8.1, 24 scalar witnesses | `certificates/scalar_negative.json` | `scalar_negative` |
| 8.1, two encoding seeds | `certificates/sign_witnesses.json` | `sign_witnesses` |

The optional `boundary` check enumerates all decreasing cores with at most four parts between two and twenty and checks the avoidance/down-set equivalence and immediate-predecessor minimality. It corroborates the case distinction in Theorem 7.5; the written case distinction, not an arbitrary mass cutoff, proves the infinite statement. The `audit` check verifies manifests, required files, and source-level Markdown conventions. It is not a mathematical proof checker.

`certificate_manifest.json` records byte counts and SHA-256 hashes. The pattern files for profiles $(4)$ and $(2,2,2)$ are reduced to positive representatives from the earlier independently written referee census. The file for $(3,2)$ was regenerated in revision (Section 5.2). The graph catalogue is the earlier author's catalogue and is unchanged. The present checker was written anew and imports neither program. It validates pattern completeness, graph realizability, and graph equality; inherited data are not trusted solely on their provenance. Sign and small-order inputs are explicit shapes and endpoints transcribed from the statements, and every claimed value is recomputed.

**Recorded runs of the revised package** (Python 3.9.6, by the reviser, 2026-12-15):

- fast mode: `python3 verify/run_all.py` ran 14 of 18 checks, all PASS, in 232.13 seconds. The peak was 150,568,960 bytes. `rank3` took 50.5 seconds and `rank3_reduction` 146.2 seconds. The latter tested 119,748 spectator configurations (137 target choices with two equal active targets in profile $(3,2)$), 124,340 retention cases, 1,784 translations, and 51,759 directly enumerated intervals of 27 shapes (267 distinct types, all in the catalogue). The four omitted checks are reported as NOT RUN.
- full mode: a single `--full` run was **not** made. The measured times add up to about 37 minutes under Python 3.9, which exceeded the 30-minute budget of this revision. Instead, each of the four full-only checks was run individually with `python3 verify/verify.py <check>`, and all PASS. The times and peaks were: `positive_6_4_2_2` 340.7 s and 1,089,110,016 bytes; `positive_5_4_3_2` 886.3 s and 2,112,700,416 bytes; `positive_4_4_4_2` 337.6 s and 2,614,280,192 bytes; `rank3_reduction_full` 397.7 s and 48,889,856 bytes. The last tested 312,955 configurations (224 with two equal active targets), 295,505 retention cases, 4,378 translations, and 863,834 directly enumerated intervals of 41 shapes (558 types, all in the catalogue). Their outputs are in `verification_full_only_individual.txt`; no file `verification_summary_full.txt` has been produced yet. Under Python 3.12 the first version's three large checks took 748 seconds in total, so a full run there should take well under 30 minutes, but that has not been measured.

The complete per-check results are in `verification_summary.txt` (fast) and `verification_full_only_individual.txt` (the individual runs). No check was dropped to meet the time target. The checks that are not in fast mode are listed above and are reported as NOT RUN there. The first version's recorded run, of 16 checks under Python 3.12, took 782.604 seconds.

## 10. Machine-checked scope

The declarations below are in namespace `OMA.S_oeis_a369713` in the repository's `lean/FactorizationOrder4.lean`. That file extends `lean/FactorizationOrder3.lean`: its first 4,150 lines are unchanged, and it has 5,327 lines in total. The arithmetic-to-shape dictionary is $N=\prod_i p_i^{\lambda_i}$, vector addition corresponding to multiplication. Containment after matching colour labels corresponds to divisibility. This dictionary is explained mathematically; no new Lean equivalence was checked for this paper.

**Authorship and compilation.** The fourth-stage file `FactorizationOrder4.lean` was written by Anthropic's Claude. The coordinator recompiled it on 2026-12-15 with exit code 0, and every `#print axioms` listed only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The earlier stages were recompiled on 2026-12-14 with the same outcome. The source and its README were inspected for this paper, but **no Lean process was run for this manuscript**. The compilation claim is attributed to the coordinator's reported run, not to the Python verifier. No human has read the Lean files.

Every declaration name below was checked by text search to occur exactly once as a declaration in `FactorizationOrder4.lean`. The statements of the rows added in revision were compared word for word with `lean/README.md`. Three names from the earlier table, `intervalMoebius_simple_prime_signed_recurrence`, `bottomAlternating_of_dvd`, and `follows_simple_prime_signed_card`, are present in the Lean file but not listed in that README.

| Paper statement | Lean declaration | Exact formalized scope |
|---|---|---|
| Squarefree correspondence, Sections 1 and 3 | `squarefreeFactorizationOrderIso` | Order isomorphism between squarefree factorization and set-partition posets |
| Covers and ranks imported from [P1] | `factorization_covBy_iff_elementaryMerge`, `factorization_covBy_card`, `factorization_covBy_rank` | Binary merges are exactly covers; factor count drops by one; arithmetic rank increases by one |
| Containment tool, Section 2 | `containmentOrderIso`, `containmentOrderIso_moebius` | Positive divisor's factorization poset is a specified lower interval, and interval Möbius values agree |
| Theorem 3.1 | `hasAllJoins_iff_latticeNumber`, `hasAllMeets_iff_latticeNumber` | For positive $N$, all binary joins, respectively meets, exist exactly for squarefree $N$, $p^2,p^3,p^4,p^2q,p^2q^2$ with distinct prime labels; includes $N=1$ |
| Forbidden-pattern formulation of 3.1 | `no_forbidden_iff_latticeNumber` | Equivalent absence of divisors of types $p^5,p^3q,p^2qr$, with the required distinctness of primes |
| Official upper-column convention | `followsMoebius_eq_intervalMoebius` | A function satisfying the official recurrence at $x$ equals the ordinary $\mu(x,\hat1)$ |
| Growing marked-block recurrence, 7.1 | `intervalMoebius_simple_prime_recurrence`, `intervalMoebius_simple_prime_signed_recurrence` | A prime occurring once and a changing marked factor; recurrence over distinct marked covers, including rank one |
| Fixed marked-block deletion, 7.1 | `intervalMoebius_delete_qFactor` | Equal marked factors at both endpoints can be deleted without changing the interval Möbius value |
| Weak (A) preservation, 7.1 | `intervalAlternating_of_dvd`, `intervalAlternating_simple_prime_iff` | Weak all-interval signs descend to positive divisors and are unchanged by adjoining a simple prime |
| Weak (B) preservation, 7.1 | `bottomAlternating_of_dvd`, `bottomAlternating_simple_prime_iff` | The corresponding lower-column assertions; no unrestricted classification is formalized |
| Simple-prime upper-column signs, 7.1 | `follows_simple_prime_signed_card`, `follows_simple_prime_strict_sign` | Signed count of factor-ordering words and strict positivity of every upper-column signed value |
| Theorem 5.1 bound | `rank_two_interval_bounds`, `six_middle_example` | Between one and six middles, with a concrete width-six example |
| Theorem 5.1 value | `intervalMoebius_rank_two`, `six_middle_interval_moebius` | Rank-two value is the number of middles minus one; the concrete width-six value is five |
| Theorem 4.1, global upper diamond | `factorization_upper_diamond` | Two distinct covers of a common element have a common cover |
| Theorem 4.1, lower obstruction $(2,2)$ | `factorization_36_not_lower_semimodular` | In the factorization poset of $36=2^2 3^2$ there are distinct $x,y$ covered by a common $z$ such that no element is covered by both $x$ and $y$ |
| (14) in Proposition 5.3 and Theorem 5.4 | `intervalMoebius_rank_three` | For every rank-three interval, $\mu$ equals the number of atoms plus the number of coatoms, minus one, minus the sum over atoms of the number of middle elements between the atom and the top. This is the general identity, not the census |
| Proposition 5.5, witness $(9,2)$ | `hexagon_interval_disconnected` | The interval from $2\cdot4\cdot4\cdot8\cdot3\cdot6$ to $16\cdot12\cdot24$ in $2^9 3^2$ has rank three, $\mu=-1$, and a proper part split by a comparability-closed predicate taking both values. Disconnectedness only, not the $C_6\sqcup C_6$ shape and not the classification |
| Proposition 7.4, witness $(5,4,4,2)$ | `alternation_failure_5442`, `alternation_failure_5442_card`, `not_intervalAlternating_5442` | The interval from $3\cdot3\cdot6\cdot6\cdot5\cdot5\cdot10\cdot10\cdot7\cdot14$ to $30\cdot30\cdot30\cdot42\cdot70$ has rank five and $\mu=1$. It has 39 elements strictly above the lower endpoint and up to the upper one (closed size 40). Hence all-interval alternation fails for $2^5 3^4 5^4 7^2$ |
| Proposition 7.4, witness $(5,5)$ | `bottom_alternation_failure_7776`, `not_intervalAlternating_7776`, `not_bottomAlternating_7776` | The interval from the prime factorization of $7776=2^5 3^5$ to $36\cdot216$ has rank eight and $\mu=-2$. Hence both all-interval alternation (A) and lower-interval alternation (B) fail for $2^5 3^5$ |
| Method for the finite witnesses | `certValid_moebius` | A certificate checked inside Lean by `decide +kernel` gives the values of the official `intervalMoebius` |

**Not formalized here:**

- the rank-three forest normalization, the signature transfer, equality-signature completeness, and the 1,421-type census;
- the disconnected-shape classification (only one witness, $(9,2)$, is formalized, as disconnectedness);
- the characteristic-polynomial classification;
- the total diamond classifications (only the global upper diamond and the lower obstruction at $36$ are formalized);
- the finite sign computations, except the two explicit obstructions $(5,4,4,2)$ and $(5,5)$; in particular the $(A)$-threshold witness at $(20)$, the other five obstructions, the seven positive maxima, and the upper-column witnesses are not formalized;
- either one-colour threshold, and the eight-obstruction theorem.

The strict (A)/(B) preservation proof and classification are paper arguments, not asserted as Lean declarations. The imported topological conclusions from [P1] are not formalized by this file. Python certificate checks are exact computations, not Lean proofs of their implementations.

## 11. Limitations and open problems

1. **Unrestricted (A) is OPEN.** The exact missing assertions are the four infinite families in Proposition 7.7. Finiteness of the obstruction set does not identify it.
2. **General (B) and (C) are not classified in this paper.** In particular (C) cannot be characterized by upward propagation of its failing shapes. The one-colour upper threshold uses explicit encodings, not a heredity argument. The additional closed-domain results in the source reports would require their own fully bundled finite inputs, and the support-poset input where applicable, before inclusion here.
3. **Conceptual proofs for the finite maxima remain desirable.** The seven sign-positive maxima and the rank-three census are exhaustive computations. The general reductions explaining why they suffice are separate paper proofs. Neither is replaced by checking a large but arbitrary mass range.
4. **Priority remains unresolved.** We have not obtained Ziegler's full text. An author-hosted scan is public, but its contents were not readable through the author's extraction, and the referee and the reviser did not open it. The mass-nineteen two-hexagon example and the one-colour connectivity threshold are very probably in Ziegler's paper. The one-colour (A) threshold nineteen/twenty is at risk of being there as well (Section 1.2). A human should read the scan. The statements of source reports that the full text was unavailable describe their access history, not a claim that no public scan exists.
5. **Formalization and presentation have limits.** No classification outside the explicit Lean table is machine-proved. Markdown was audited at source level; no hosted visual preview was performed. Numerical replay does not certify the general proofs, literature attribution, or rendering on every client. The bounded tests of Section 5.1 (`rank3_reduction`) are evidence for the reduction, not a proof of it.

The unrefereed five-repeated-colour extension is not used or included as a theorem. Removing every mention of that prospective extension leaves all statements and proofs unchanged.

## 12. Provenance and reliability

**All mathematics, proofs, programs, and referee reports involved in this package were produced by AI systems. No human has verified any proof or computation.**

The systems had the following roles:

- *Author: OpenAI Codex.* It wrote the first version of this manuscript, the verifier, and the certificates. It drew on source reports that had been reviewed in separate runs of the same model family.
- *Referee: Anthropic Claude (model Opus 5.5).* It wrote one adversarial referee report on the first version, at the coordinator's request, and recommended minor revision. The referee belongs to a model family different from the author's. It recomputed many finite claims with its own standard-library code, which imports nothing from the author's verifier. It found no false statement and no wrong number. It found a written gap in Section 5.1. This is not human peer review.
- *Reviser: Anthropic Claude.* It made this revision. In particular it wrote Lemmas 5.2A and 5.2B and the expanded Lemma 5.2, enlarged the $(3,2)$ comparison list, regenerated `patterns5.json`, and added the checks `rank3_reduction` and `rank3_reduction_full` and the fast/full split of the runner. The reviser is the same model family as the referee. The same referee reviewed the changes once more (a second round, same model family as the reviser) and recommended acceptance after trivial edits; this is not independent or human review.
- *Coordinator: Anthropic Claude.* It recompiled the Lean files. The fourth-stage file `FactorizationOrder4.lean` was written by Claude; the coordinator recompiled it on 2026-12-15 (exit code 0, standard axioms only).

Separately written code provides useful computational redundancy, but it is not independent human peer review.

**Referee round.** The required revisions of the referee report and our responses are as follows.

| Required revision | Response | Where |
|---|---|---|
| 1. Prove that the restricted comparison lists determine the interval graph, including incidences; treat a pair against its complementary triple (two equal upper blocks) in profile $(3,2)$ | We wrote a presentation lemma for whole intervals, covering all elements and the order and hence incidences, and a signature-transfer lemma. We adopted the referee's alternative for $(3,2)$: we added the complementary pair/triple comparisons and reran the closure test and the census. The signatures for $(3,2)$ rose from 406 to 659 and the configurations from 37,773 to 57,309. The type counts are unchanged at 160 and 1,421 | Section 5.1, Lemmas 5.2A and 5.2B; Proposition 5.3 |
| 2. Justify discarding singleton–pair data in profile $(2,2,2)$ | Every block of size two is a whole fibre with a target value, and (N) excludes a leaf with a target value; this is written into the proof of Lemma 5.2B and the translation paragraph | Section 5.1 |
| 3. Lemma 5.2, last paragraph: make (i)–(iii) explicit | Lemma 5.2(4) and its proof now state (i)–(iii): $M_w$ is defined from abstract forests without availability; the two exchange moves lift through chains; fixed spectators are separate blocks throughout | Lemma 5.2 |
| 4. Update Section 10 to `FactorizationOrder4.lean` | Done: seven new rows, the revised "Not formalized" list, and the attribution of authorship and compilation | Section 10 |
| 5. Attribute the mass-nineteen example and the one-colour connectivity threshold to Ziegler as probable prior work; strengthen the risk for (A); recommend a human reading | Done | Abstract; Sections 1.2, 5.3, 8, 11 |
| 6. Record the AI referee report without implying human review | Done | Status box; this section; README |
| 7. Rendering hazards | Fixed the escaped braces and the number sign in inline mathematics; the audit now rejects them | Sections 5.1, 6, 7.1; `audit` |

We also adopted the referee's optional suggestions, with one exception:

- the (B) remark after Proposition 7.4;
- the consistent-realization sentence in Theorem 4.3;
- the no-collision hypothesis in the proof of Theorem 5.6;
- the part of [P1, Theorem B] that is used, in Section 2.

The exception is the referee's own direct full-column check of (C) for $22\le n\le38$. It is not replayed here, so we do not cite it as a result of this package.

In response to the referee's remark that the verifier took three steps of Section 5.1 on trust, we added the bounded tests of Section 5.2. Those tests are evidence, not proof.

**Earlier history.** This paper consolidates previously reviewed source results. The order-property and rank-three reports had an independent computational census. The sign-alternation report had a separately written incidence audit of the finite positive maxima and obstructions. The present manuscript nevertheless reconstructs every finite premise it uses with its own standalone checker. Earlier source audit totals outside the displayed dependency table are not silently inherited as new verification results. The companion `inconsistencies.md` records the reconciliation with the source reports made for the first version.

The most delicate steps for a reader are the following:

- the interval presentation and the spectator normalization with its order-reflection argument (Lemmas 5.2A and 5.2);
- the signature transfer and the closure checker (Lemma 5.2B, Section 5.2);
- the forced-root/fibre-sum argument and the integer-root obstruction (Theorem 6.1);
- the marked-block lower-column formula (Theorem 7.1);
- the marked-coordinate acceleration and the lower-ideal identifications in incidence inversion (Section 9.1).

Successful runs do not remove the need to inspect those arguments and implementation details.

No outward write, submission, message to an author, or publication was made in preparing this manuscript. Resource measurements use each checking process's own standard-library resource report.

## 13. References and access scope

- **[P1]** *Cohen–Macaulay and shellable posets of multiset partitions: a complete classification*, AI-produced companion paper, 2026-12-14. [Companion manuscript](../cm-classification/paper.md). **Supplied manuscript, README, certificate descriptions, and relevant proof sections consulted.** Its two-round AI review and coordinator changes are documented in its README. Used for exactly the lemmas and all-twos conclusion identified in this paper.
- **[Z86]** Günter M. Ziegler, *On the poset of partitions of an integer*, Journal of Combinatorial Theory, Series A **42** (1986), no. 2, 215–222. [DOI 10.1016/0097-3165(86)90092-0](https://doi.org/10.1016/0097-3165(86)90092-0). **Publisher abstract and secondary accounts read; full published mathematical text not obtained.** The [author-hosted preprint scan](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/001PREPRINT.pdf) resolved to a fourteen-page PDF. Its contents were not readable through the author's extraction, and the referee and the reviser did not open it. The mass-nineteen example and the one-colour connectivity threshold are very probably in this paper, and the one-colour (A) threshold may be (Section 1.2). **A human should read this scan.**
- **[HK09]** Patricia Hersh and Robert Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, in T. Y. Chow and D. C. Isaksen (eds.), *Communicating Mathematics*, Contemporary Mathematics **479**, American Mathematical Society, 2009, 113–119. [Author preprint](https://pages.uoregon.edu/plhersh/muquestions.pdf). **Accessible full text consulted for Sections 1–3; published pagination inherited from [P1]'s bibliographic audit.**
- **[MY26]** Madjid Mirzavaziri and Daniel Yaqubi, *The Möbius function of factorizations with a simple prime factor*, arXiv:2611.18194v1, 13 November 2026. [Full text](https://arxiv.org/html/2611.18194v1). **Accessible HTML consulted, especially the introduction and Theorems 1 and 6.**
- **[BH05]** Eric Babson and Patricia Hersh, *Discrete Morse functions from lexicographic orders*, Transactions of the American Mathematical Society **357** (2005), no. 2, 509–534. [arXiv:math/0311265v2](https://arxiv.org/html/math/0311265v2), 22 August 2018. **Accessible HTML consulted for Section 5; the detailed numerical discrepancy is cited through [P1], not used as an input.**
- **[K26]** Aleksandar Krstic, *The Poset of Partitions of a Multiset Is Not Always a Wedge of Top-Dimensional Spheres*, preprint and data, 2026. [Zenodo record](https://doi.org/10.5281/zenodo.24662811). **Historical source consultation in [P1] only; no new authenticated full-text download or data audit here.**
- **[H52]** Graham Higman, *Ordering by Divisibility in Abstract Algebras*, Proceedings of the London Mathematical Society, third series, **2** (1952), 326–336. [DOI 10.1112/plms/s3-2.1.326](https://doi.org/10.1112/plms/s3-2.1.326). **Standard well-quasi-order theorem used; original article retrieval failed in this run.** The application to decreasing shapes is proved in Section 7.4.
- **[T26]** the-omega-institute/trureturing, issue 31640, *Open problem (preregistration): refute the sign clause of Mirzavaziri–Yaqubi Conjecture 8*, opened 19 November 2026. [Issue text](https://github.com/the-omega-institute/trureturing/issues/31640). **Public issue text read for prior attribution and the preprint link; its computational claims are not premises of this paper.**
- **[O]** OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, [A369713](https://oeis.org/A369713). **Direct retrieval attempted on 2026-12-15 JST and failed; consulted through the supplied repository's prior-work discussion.** No classification is attributed to this sequence entry.
