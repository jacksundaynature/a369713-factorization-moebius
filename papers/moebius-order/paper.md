Rendering note: GitHub-flavoured Markdown with MathJax; displays use `math` fences.

# Order structure and Möbius sign alternation of multiset-partition posets

Produced by AI systems (OpenAI Codex as author, Anthropic Claude as referee, reviser and coordinator); see Section 'Provenance and reliability'

> Claim: complete lattice and characteristic-polynomial classifications, complete classifications of intervals of ranks two and three, and Möbius-sign classifications in the explicitly stated domains. An appendix extends the (A) classification to at most five repeated colours or core mass at most fourteen. Appendix B, on two colours, proves that one recurrence for the Möbius numbers gives no exponential bound when it is estimated term by term in absolute value, and compares the mass of its inverse coefficients with the mass of the upper Möbius column.  
> Evidence: general arguments are paper proofs; explicitly numbered finite propositions are computer-assisted and replayable. The Lean coverage is precisely the table in Section 10 (`lean/FactorizationOrder5.lean` and `lean/FactorizationOrder5_p16.lean`, each recompiled once by the coordinator on 2026-12-15; they supersede `lean/FactorizationOrder4.lean`). The appendix rests on large computer audits that were recomputed by an AI referee but are **not** replayed by the bundled verifier (Section A.7).  
> Replay: after the appendix was added, fast mode (default) ran 19 of 23 checks, all PASS, in 260.38 seconds (Python 3.9.6), peak 152,371,200 bytes; it omits four checks, listed in Section 9. Full mode on the package before the appendix (18 checks): 18 of 18 PASS in 2,150.6 seconds, peak 2,614,722,560 bytes (coordinator's run); full mode has not been rerun since the five appendix checks were added, and those five checks are all in fast mode. Memory stayed below four GB.  
> Status: AI-produced; no human verification. This is the revision after one AI referee report (Anthropic Claude, a model family different from the author's), which recommended minor revision; Claude also made the revision, and a second-round AI review of the changes (Claude, the same model family as the reviser) recommended acceptance after trivial edits. The appendix (added 2026-12-15) collects results refereed by AI after that review; the appendix itself was refereed once by an AI (Claude, the same model family as its writer), which recommended acceptance after trivial edits; those edits were applied by the coordinator. Here and in Sections 9, 11 and 12, “the appendix” means this first appendix (Sections A.1–A.8). Appendix B (added 2026-12-24) was written by Claude from two reports of OpenAI Codex, each refereed once by Claude; the text was refereed once by a separate run of Codex, which asked for one change of wording, which was made. This is not independent or human review. The unrestricted classification of all-interval sign alternation remains OPEN. Priority for the one-colour results is unresolved: they may be in Ziegler (1986), which we have not read (Section 1.2).

2026-12-15

2026-12-24 (version 2: Appendix B is new. No statement, number or proof of Sections 1–13 or of the first appendix changed.)

## Abstract

For the refinement poset of partitions of a multiset, we classify latticehood and integral splitting of the characteristic polynomial. We distinguish global diamond conditions from their interval-wise counterparts and classify both. There are six rank-two interval types and exactly 1,421 rank-three types; the only disconnected rank-three proper part is a disjoint union of two hexagons. We distinguish Möbius sign alternation on all intervals, on lower intervals, and on upper intervals. For one colour these hold, respectively, exactly through mass nineteen, at every mass, and exactly through mass twenty-one. With at most four repeated colours, all-interval alternation is characterized by eight minimal forbidden shapes. An appendix extends this characterization to at most five repeated colours or core mass at most fourteen, using large computer audits that were recomputed by an AI referee but are not replayed by our verifier, and narrows, without settling, the four remaining infinite families. A second appendix concerns the size of the Möbius numbers for two colours, for which no exponential bound is known: it proves that iterating absolute values through one known recurrence cannot give such a bound. The unrestricted classification is open. General reductions are proved, and the finite premises have a standalone exact Python verifier. Ziegler (1986) already studied integer partitions under refinement and showed that interval Möbius functions need not alternate in sign. We have not read his full text. The mass-nineteen two-hexagon example and the one-colour connectivity threshold are very probably his. The one-colour (A) threshold nineteen/twenty is also at risk of appearing there. No priority beyond “not found in what we could access” is claimed. All work is AI-produced and lacks human verification.

## 1. Conventions, scope, and prior work

We use the notation of [P1]. A nonempty shape is a decreasing list of positive integers $\lambda=(\lambda_1,\ldots,\lambda_s)$, of mass $n=\sum_i\lambda_i$. Its core $c(\lambda)$ is obtained by deleting the parts equal to one. Containment $\alpha\preceq\lambda$ means coordinatewise containment after sorting and padding with zeros, not dominance order. The notation $(2^m,1^k)$ denotes multiplicities of colours, not block sizes.

A block is a nonzero vector in $\mathbb N^s$. An element of $V_\lambda$ is a multiset of blocks of total content $\lambda$. We order from finer to coarser: $u\le v$ if the block occurrences of $u$ can be grouped so that their vector sums are exactly the blocks of $v$. Write $b(u)$ for the number of blocks. A vertical bar separates blocks; $a^2b\mid c$ has two blocks. In scalar examples integers are block sizes. We write $w^{[j]}$ for $j$ separate copies of a block $w$, and omit a zero-fold repetition.

The bottom is the multiset of colour units and the top is the single block $\lambda$. We use [P1, Proposition 2.1] for covers as binary merges and for

```math
r(u,v)=b(u)-b(v),\qquad \rho(u)=n-b(u).
\tag{1}
```

We also use [P1, Lemma 4.1] for the lower-interval embedding under containment, [P1, Lemma 4.2] for marked-block detachment, and [P1, Section 3] for the rank-two bound. These are cited rather than reproved. The empty shape is used only as an auxiliary one-element poset. Our arguments require no other internal report as a mathematical reference. (The Appendix, which no result of Sections 1–13 uses, relies on computations recorded in internal reports; see Section A.8.)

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
7. **Appendix, computer-assisted with inputs not replayed here:** the same equivalence holds with at most five repeated colours, or with core mass at most fourteen (Theorem A.1). The appendix also proves several reductions of the remaining four families; these do not settle them.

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

**OPEN.** None of the four universal assertions is proved here. This package certifies $m\le3$ for the first family, $m\le2$ for the second, and $m\le1$ for the last two, by Proposition 7.3 and containment. The already refereed source computation also reports the first family through $m=4$; this extra case is not replayed here and is not a premise. The Appendix records AI-refereed computations, not replayed by the bundled verifier, that raise these ranges to $m\le5$, $m\le3$, $m\le2$ and $m\le2$, together with reductions of the remaining problem (Section A.5). [P1] proves the all-twos subfamily in every length, but it does not settle these four families. The unrestricted classification of (A) is therefore not closed.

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
| `extension_boundary`, `extension_templates`, `extension_fibre`, `extension_double_detachment`, `extension_burnside` (Appendix) | yes | yes |

Fast mode therefore does **not** verify the three largest positive maxima of Proposition 7.3, $(6,4,2,2)$, $(5,4,3,2)$ and $(4,4,4,2)$. Those three are verified only in full mode. Theorem 7.5 and Corollary 7.6 depend on them, through Proposition 7.3, for cores below these three shapes. Fast mode names the omitted checks as NOT RUN and never counts them as passed. Every other finite premise of Sections 1–13 is in fast mode. The large audits used by the Appendix are in neither mode (Section A.7). The checks for Appendix B are a separate program, `verify/verify_absolute.py`, which the runner does not call; see Section B.8.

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
| Appendix: case distinctions of A.1, class condition of A.8 | `certificates/extension.json` | `extension_boundary` |
| Appendix: template counts (A.3), element counts in A.2 and A.12 | `certificates/extension.json` | `extension_templates` |
| Appendix: table of Theorem A.6 | `certificates/extension.json` | `extension_burnside` |
| Appendix: tests of (A.1) and (A.5) (evidence, not premises) | `certificates/extension.json` | `extension_fibre`, `extension_double_detachment` |

The optional `boundary` check enumerates all decreasing cores with at most four parts between two and twenty and checks the avoidance/down-set equivalence and immediate-predecessor minimality. It corroborates the case distinction in Theorem 7.5; the written case distinction, not an arbitrary mass cutoff, proves the infinite statement. The `audit` check verifies manifests, required files, and source-level Markdown conventions. It is not a mathematical proof checker.

`certificate_manifest.json` records byte counts and SHA-256 hashes. The pattern files for profiles $(4)$ and $(2,2,2)$ are reduced to positive representatives from the earlier independently written referee census. The file for $(3,2)$ was regenerated in revision (Section 5.2). The graph catalogue is the earlier author's catalogue and is unchanged. The present checker was written anew and imports neither program. It validates pattern completeness, graph realizability, and graph equality; inherited data are not trusted solely on their provenance. Sign and small-order inputs are explicit shapes and endpoints transcribed from the statements, and every claimed value is recomputed.

**Recorded runs of the revised package** (Python 3.9.6, by the reviser, 2026-12-15):

- fast mode: `python3 verify/run_all.py` ran 14 of 18 checks, all PASS, in 232.13 seconds. The peak was 150,568,960 bytes. `rank3` took 50.5 seconds and `rank3_reduction` 146.2 seconds. The latter tested 119,748 spectator configurations (137 target choices with two equal active targets in profile $(3,2)$), 124,340 retention cases, 1,784 translations, and 51,759 directly enumerated intervals of 27 shapes (267 distinct types, all in the catalogue). The four omitted checks are reported as NOT RUN.
- full mode: a single `--full` run was **not** made. The measured times add up to about 37 minutes under Python 3.9, which exceeded the 30-minute budget of this revision. Instead, each of the four full-only checks was run individually with `python3 verify/verify.py <check>`, and all PASS. The times and peaks were: `positive_6_4_2_2` 340.7 s and 1,089,110,016 bytes; `positive_5_4_3_2` 886.3 s and 2,112,700,416 bytes; `positive_4_4_4_2` 337.6 s and 2,614,280,192 bytes; `rank3_reduction_full` 397.7 s and 48,889,856 bytes. The last tested 312,955 configurations (224 with two equal active targets), 295,505 retention cases, 4,378 translations, and 863,834 directly enumerated intervals of 41 shapes (558 types, all in the catalogue). Their outputs are in `verification_full_only_individual.txt`; at the time of the revision no file `verification_summary_full.txt` had been produced (see the last item below). Under Python 3.12 the first version's three large checks took 748 seconds in total, so a full run there should take well under 30 minutes, but that has not been measured.

- after the appendix (Python 3.9.6, by the appendix author, 2026-12-15): fast mode ran 19 of 23 checks, all PASS, in 260.38 seconds, peak 152,371,200 bytes. The five appendix checks took 25.7 seconds together. The output was appended to `verification_summary.txt`, after the earlier fast run.
- full mode on the package before the appendix: the coordinator later ran `python3 verify/run_all.py --full` once, with 18 of 18 checks PASS in 2,150.6 seconds and peak 2,614,722,560 bytes; the output is `verification_summary_full.txt`. Full mode has not been rerun since the appendix checks were added.

The complete per-check results are in `verification_summary.txt` (fast) and `verification_full_only_individual.txt` (the individual runs). No check was dropped to meet the time target. The checks that are not in fast mode are listed above and are reported as NOT RUN there. The first version's recorded run, of 16 checks under Python 3.12, took 782.604 seconds.

## 10. Machine-checked scope

The declarations below are in namespace `OMA.S_oeis_a369713` in the repository's `lean/FactorizationOrder5.lean`, except four marked (p16), which are only in `lean/FactorizationOrder5_p16.lean`. `FactorizationOrder5.lean` has 14,003 lines. It contains every declaration of the fourth-stage file `lean/FactorizationOrder4.lean` (whose first 4,150 lines are those of `lean/FactorizationOrder3.lean`), and its first 5,030 lines are identical to those of the fourth-stage file. Only the proofs of `altCert_valid` and `botCert_valid` were replaced, with unchanged statements, by a row-by-row check. The fourth-stage file needs more than 6 GB of memory to compile as a whole; `FactorizationOrder5.lean` compiles in about five minutes with a peak of about 5.2 GB and supersedes it. `FactorizationOrder5_p16.lean` (9,037 lines) is self-contained, repeating the definitions it needs, and holds the all-interval certificate for $p^{16}$; it compiles in about ten minutes with a peak of about 5.5 GB. These times and peaks are as reported in `lean/README.md`. The arithmetic-to-shape dictionary is $N=\prod_i p_i^{\lambda_i}$, vector addition corresponding to multiplication. Containment after matching colour labels corresponds to divisibility. This dictionary is explained mathematically; no new Lean equivalence was checked for this paper.

**Authorship and compilation.** The fifth-stage files `FactorizationOrder5.lean` and `FactorizationOrder5_p16.lean` were written by Anthropic's Claude. The coordinator recompiled each of them once on 2026-12-15 with `lake env lean`: exit code 0, no error, and every `#print axioms` listed only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (a few print `choice` under `open Classical`, the same axiom). The fourth-stage file, also written by Claude, had been recompiled on 2026-12-15, and the earlier stages on 2026-12-14, with the same outcome. The source and its README were inspected for this paper, but **no Lean process was run for this manuscript**. The compilation claim is attributed to the coordinator's reported run, not to the Python verifier. No human has read the Lean files.

Every declaration name below was checked by text search to occur exactly once as a declaration in `FactorizationOrder5.lean`, or, for the names marked (p16), in `FactorizationOrder5_p16.lean`. The statements of the rows for the fifth stage were compared word for word with the last section of `lean/README.md`. Three names from the earlier table, `intervalMoebius_simple_prime_signed_recurrence`, `bottomAlternating_of_dvd`, and `follows_simple_prime_signed_card`, are present in the Lean file but not listed in that README.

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
| Theorem 5.1, every width | `rank_two_middles_realized` | For each $m$ with $1\le m\le6$ there are $n$ and a rank-two interval of the factorization poset of $n$ with exactly $m$ middle elements. Widths one to five are realized in $2^3,2^5,2^7,2^{10},2^{15}$, not by the seeds used in the proof of Theorem 5.1; width six is `six_middle_example` |
| Proposition 3.2 and Theorem 6.1, the shape $(3,1)$ | `rankPoly_24`, `rankPoly_24_not_split`, `rankPoly_prime_cube_mul` | `rankPoly` is the sum of $\mu(\hat0,z)t^{b(z)-1}$, that is (19). For $24=2^3\cdot3$, and for $p^3q$ with distinct primes $p,q$, it equals $t^3-2t^2+2t-1$ and is not a product of monic linear factors over $\mathbb Z$. Only this minimal nonsplitting shape is formalized |
| Proposition 7.4 and Theorem 8.2, the witness $(20)$ | `alternation_failure_2p20`, `alternation_failure_2p20_card`, `not_intervalAlternating_2p20`, `not_intervalAlternating_of_prime_pow_twenty_dvd` | The interval from $2\cdot2\cdot2\cdot2\cdot2\cdot8\cdot8\cdot8\cdot8\cdot8$ to $2^8\cdot2^{12}$ in $2^{20}$ (the witness of Proposition 7.4) has rank eight and $\mu=-2$, with 177 elements strictly above the lower endpoint (closed size 178). Hence (A) fails for $2^{20}$, and for every positive $n$ divisible by $p^{20}$ with $p$ prime |
| Theorem 8.2, positive side of (A), partial | `intervalAlternating_2p12`, `intervalAlternating_prime_pow_le_12`, `intervalAlternating_prime_pow_summary_le_12`; (p16) `intervalAlternating_2p16`, `intervalAlternating_prime_pow_le_16`, `intervalAlternating_prime_pow_summary_le_16` | (A) holds for $p^k$ for every prime $p$ and $k\le12$, respectively $k\le16$; the summary forms add that (A) fails for $k\ge20$. The paper's threshold is $n\le19$; the cases $p^{17},p^{18},p^{19}$, which the paper obtains from the computer-assisted Proposition 7.3 for $(19)$, are **not** formalized |
| Theorem 7.1 for one repeated colour | `intervalAlternating_prime_pow_mul_squarefree_le_12`; (p16) `intervalAlternating_prime_pow_mul_squarefree_le_16` | (A) holds for $p^km$ for every prime $p$, $k\le12$, respectively $k\le16$, and every squarefree $m$ not divisible by $p$ |
| Theorem 8.2, failure of (C) at mass 22 | `upper_alternation_failure_2p22`, `upper_alternation_failure_2p22_card`, `not_topAlternating_2p22`, `not_topAlternating_prime_pow_22` | The interval from $2\cdot2\cdot2\cdot2\cdot2\cdot2\cdot4\cdot4\cdot8\cdot8\cdot8\cdot8$ to the top $2^{22}$ has rank eleven and $\mu=148$, with 690 elements strictly above the lower endpoint. Hence (C) fails for $p^{22}$ for every prime $p$. This is not the mass-22 row of Proposition 8.1, which has $\mu=1220$. Because (C) is not hereditary, nothing is formalized for $n\ge23$, nor the positive side $n\le21$ |
| Proposition 7.4 with containment, $(5,5)$ and $(5,4,4,2)$ | `not_intervalAlternating_of_55_dvd`, `not_bottomAlternating_of_55_dvd`, `not_intervalAlternating_of_5442_dvd` | For distinct primes, (A) and (B) fail for every positive $n$ divisible by $p^5q^5$, and (A) fails for every positive $n$ divisible by $p^5q^4r^4s^2$ |
| Relabelling of colours | `intervalMoebius_orderIso` | An order isomorphism between two factorization posets preserves interval Möbius values; it is used to transfer the results above from powers of $2,3,5,7$ to arbitrary distinct primes |
| Method for the finite witnesses | `certValid_moebius`, `certFast_valid` | A certificate checked inside Lean by `decide +kernel` gives the values of the official `intervalMoebius`; `certFast_valid` derives the same certificate predicate from the compact row-by-row format used in the fifth stage |

**Not formalized here:**

- the rank-three forest normalization, the signature transfer, equality-signature completeness, and the 1,421-type census;
- the disconnected-shape classification (only one witness, $(9,2)$, is formalized, as disconnectedness);
- the characteristic-polynomial classification (only the shape $(3,1)$, that is $p^3q$, is formalized);
- the total diamond classifications (only the global upper diamond and the lower obstruction at $36$ are formalized);
- the finite sign computations, except the three obstructions $(5,4,4,2)$, $(5,5)$ and $(20)$, the upper-column witness for $p^{22}$, and the one-colour positive range $p^k$ with $k\le16$; in particular the other five obstructions, the positive maxima of Proposition 7.3 other than these one-colour cases (including $(19)$), the upper-column witnesses for $23\le n\le45$, and the two encoding seeds are not formalized;
- the one-colour thresholds as stated in Theorem 8.2: for (A) Lean proves the cases $k\le16$ and $k\ge20$ but not $p^{17},p^{18},p^{19}$; for (C) it proves only the failure at $p^{22}$, not the positive side $n\le21$ and not the failures for $n\ge23$; and the eight-obstruction theorem;
- everything in the Appendix.

The strict (A)/(B) preservation proof and classification are paper arguments, not asserted as Lean declarations. The imported topological conclusions from [P1] are not formalized by this file. Python certificate checks are exact computations, not Lean proofs of their implementations.

## 11. Limitations and open problems

1. **Unrestricted (A) is OPEN.** The exact missing assertions are the four infinite families in Proposition 7.7. Finiteness of the obstruction set does not identify it. The Appendix narrows the gap (known ranges, normal forms, and necessary conditions on a minimal failure) but does not close it.
2. **General (B) and (C) are not classified in this paper.** In particular (C) cannot be characterized by upward propagation of its failing shapes. The one-colour upper threshold uses explicit encodings, not a heredity argument. The additional closed-domain results in the source reports would require their own fully bundled finite inputs, and the support-poset input where applicable, before inclusion here.
3. **Conceptual proofs for the finite maxima remain desirable.** The seven sign-positive maxima and the rank-three census are exhaustive computations. The general reductions explaining why they suffice are separate paper proofs. Neither is replaced by checking a large but arbitrary mass range.
4. **Priority remains unresolved.** We have not obtained Ziegler's full text. An author-hosted scan is public, but its contents were not readable through the author's extraction, and the referee and the reviser did not open it. The mass-nineteen two-hexagon example and the one-colour connectivity threshold are very probably in Ziegler's paper. The one-colour (A) threshold nineteen/twenty is at risk of being there as well (Section 1.2). A human should read the scan. The statements of source reports that the full text was unavailable describe their access history, not a claim that no public scan exists.
5. **Formalization and presentation have limits.** No classification outside the explicit Lean table is machine-proved. Markdown was audited at source level; no hosted visual preview was performed. Numerical replay does not certify the general proofs, literature attribution, or rendering on every client. The bounded tests of Section 5.1 (`rank3_reduction`) are evidence for the reduction, not a proof of it.
6. **No exponential bound is known for two colours.** It is not known whether $|\mu(\hat0,\hat1)|\le A^{a+b}$ in $V_{(a,b)}$ for a constant $A$. Appendix B excludes one way of using one recurrence, and says nothing about the size of the Möbius numbers themselves; the open points are listed in Section B.7.

The five-repeated-colour extension, which had not been refereed when the main text was written, has since been refereed by AI and is now presented in the Appendix. No statement or proof of Sections 1–13 uses it: removing the Appendix and every reference to it leaves all main-text statements and proofs unchanged. The same is true of Appendix B.

## 12. Provenance and reliability

**All mathematics, proofs, programs, and referee reports involved in this package were produced by AI systems. No human has verified any proof or computation.**

The systems had the following roles:

- *Author: OpenAI Codex.* It wrote the first version of this manuscript, the verifier, and the certificates. It drew on source reports that had been reviewed in separate runs of the same model family.
- *Referee: Anthropic Claude (model Opus 5.5).* It wrote one adversarial referee report on the first version, at the coordinator's request, and recommended minor revision. The referee belongs to a model family different from the author's. It recomputed many finite claims with its own standard-library code, which imports nothing from the author's verifier. It found no false statement and no wrong number. It found a written gap in Section 5.1. This is not human peer review.
- *Reviser: Anthropic Claude.* It made this revision. In particular it wrote Lemmas 5.2A and 5.2B and the expanded Lemma 5.2, enlarged the $(3,2)$ comparison list, regenerated `patterns5.json`, and added the checks `rank3_reduction` and `rank3_reduction_full` and the fast/full split of the runner. The reviser is the same model family as the referee. The same referee reviewed the changes once more (a second round, same model family as the reviser) and recommended acceptance after trivial edits; this is not independent or human review.
- *Coordinator: Anthropic Claude.* It recompiled the Lean files. The fifth-stage files `FactorizationOrder5.lean` and `FactorizationOrder5_p16.lean`, which Section 10 cites, were written by Claude; the coordinator recompiled each once on 2026-12-15 (exit code 0, standard axioms only). They supersede the fourth-stage file `FactorizationOrder4.lean`, also written by Claude and recompiled on 2026-12-15, which needs more than 6 GB of memory to compile as a whole. Section 10 was updated to the fifth stage on 2026-12-15 by Claude; this update has not been refereed.
- *Appendix.* Added on 2026-12-15. The original extension report is by OpenAI Codex, and its referee report is by a separate Codex run; the reduction results are by Claude and were refereed by Claude; the appendix was written by Claude, together with the five verifier checks `extension_*` and `certificates/extension.json`. The appendix itself was refereed once by an AI (Claude, the same model family as its writer), which recommended acceptance after trivial edits; those edits were applied by the coordinator. This is not independent or human review. Details are in Section A.8.
- *Appendix B.* Added on 2026-12-24. The results come from two reports by OpenAI Codex, each refereed once by Claude. The appendix and the program `verify/verify_absolute.py` were written by Claude. The text was refereed once by a separate run of Codex, which found the numbered statements and proofs correct, reran the program with identical output, and asked for one change of wording, which was made. The remaining edits made for publication (links, notation, and one sentence of Section B.8 brought into line with that change) were not refereed. This is not independent or human review. The sources are listed in Section B.9.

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

## Appendix: the classification of (A) beyond four repeated colours

> Status of this appendix. It was added on 2026-12-15, after the main text had been refereed. Its content comes from three internal reports: an extension report written by OpenAI Codex [R200], refereed by a separate Codex run [R212]; a report on the four infinite families written by Anthropic Claude [R217], refereed by Claude [R219]; and an unrefereed note on failed approaches, also by Claude [R221]. The appendix itself was written by Claude and was refereed once by an AI (Claude, the same model family as its writer), which recommended acceptance after trivial edits; those edits were applied by the coordinator. This is not independent or human review. No statement, number or proof of Sections 1–13 depends on it. The large finite audits on which Theorem A.1 rests are **not** replayed by the bundled verifier (Section A.7).

Throughout, shapes, containment, the core $c(\lambda)$, $b(u)$, $r(u,v)$, $s(u,v)$ and the conditions (A) and (B) are as in Section 1, and $\mathcal F_A$ is the list (32). For a multiset $W$ of nonzero blocks, $U(W)$ denotes the poset of its coarsenings, that is, the upper set of $W$ in $V_\lambda$ for the content $\lambda$ of $W$. For a content $(\kappa,2^m)$ we *distinguish* $m$ colours of multiplicity two, called the doubled colours; the coordinates of $\kappa$ are the core coordinates. In the families below, $\kappa$ collects the colours of multiplicity at least three. For a block $w$, $\pi(w)$ is its projection to the core coordinates.

### A.1. The statement and the finite inputs

**Theorem A.1 (computer-assisted; rests on Proposition A.2, which is not replayed here).** Suppose that $c(\lambda)$ has at most five parts, or that $c(\lambda)$ has mass at most $14$. Then (A) holds for $V_\lambda$ exactly when $\lambda$ contains none of the eight shapes of $\mathcal F_A$. Arbitrarily many simple colours are allowed, and the eight shapes remain containment-minimal failures.

*Proof.* Failure for shapes containing a member of $\mathcal F_A$ is Proposition 7.4 with containment, in every domain; minimality is Theorem 7.5. For the positive direction delete the simple colours by Theorem 7.1.

*At most five parts.* Repeat the case distinction of Theorem 7.5 without the length-four restriction. One and two parts lie below $(19)$ or $(11,4)$. With at least three parts, $(8,2,2)$ bounds the largest part by seven and $(3,3,3,3)$ allows at most three parts above two. Largest part seven forces all other parts to be two; largest part six forces the shape below $(6,4,2,\ldots)$; largest part five with a third part four forbids a fourth part, giving $(5,4,4)$, and otherwise the shape lies below $(5,4,3,2,\ldots)$; a largest part at most four gives $(4,4,4,2,\ldots)$. With at most five parts, every avoiding core therefore lies below one of

```math
(19),\ (11,4),\ (5,4,4),\ (7,2^4),\ (6,4,2^3),\ (5,4,3,2^2),\ (4,4,4,2^2).
\tag{A.0}
```

The first three are Proposition 7.3. The last four lie below the shapes $(7,2^5)$, $(6,4,2^3)$, $(5,4,3,2^2)$, $(4,4,4,2^2)$ of Proposition A.2. Containment completes this case.

*Core mass at most 14.* By the first case only cores with at least six parts remain. Six parts use mass twelve before any part exceeds two, so these cores are exactly

```math
(2^6),\quad(3,2^5),\quad(4,2^5),\quad(3,3,2^4),\quad(2^7).
```

The all-twos theorem [P1, Theorem 5.1] (the part of [P1, Theorem B] used in Section 2) gives (A) for $(2^6)$ and $(2^7)$. The shapes $(3,2^5)$ and $(4,2^5)$ lie below $(7,2^5)$, and $(3,3,2^4)$ is audited directly in Proposition A.2. $\square$

*Verification of the combinatorial steps.* The check `extension_boundary` enumerates all 33,649 cores with at most five parts, each between two and nineteen, and confirms that exactly 104 of them, including the empty core, avoid $\mathcal F_A$, and that these are exactly the cores below a member of (A.0). A part of at least twenty contains $(20)$, so this enumeration covers every core with at most five parts. The check also confirms the list of five cores of mass at most fourteen with at least six parts.

**Proposition A.2 (computer-assisted; recorded by [R200], recomputed by [R212]; not replayed by the bundled verifier).** Every interval of each of the following posets has a nonnegative signed Möbius value.

| Shape | Elements | Upper-endpoint orbit representatives | Strict intervals | Violations |
|---|---:|---:|---:|---:|
| $(7,2^5)$ | 12,466,025 | 186,125 | 60,401,147,408 | 0 |
| $(6,4,2^3)$ | 1,862,725 | 380,481 | 4,405,416,506 | 0 |
| $(5,4,3,2^2)$ | 2,721,664 | 1,455,576 | 7,271,637,739 | 0 |
| $(4,4,4,2^2)$ | 3,074,371 | 290,759 | 8,532,783,462 | 0 |
| $(3,3,2^4)$ | 1,622,191 | 53,107 | 1,873,779,679 | 0 |

The five audits cover 82,484,764,794 strict intervals in total.

*How the evidence was obtained.* The audits in [R200] use a compiled engine (`orbit_batch.cpp` and related programs, in the repository folder `scripts/moebius-sign/followup-200/`). It enumerates vector partitions as sorted multisets of block vectors and builds each strict principal ideal from binary block splits. It computes $\mu(u,v)=-1-\sum_{u<w<v}\mu(w,v)$ for one upper endpoint in each orbit of the colour permutations that preserve the content. Lower endpoints are grouped into orbits of the stabilizer of $v$; the orbit-summed recurrence is divided by the orbit size, and the division is asserted to be exact. The strict-interval counts are therefore expanded by exact orbit weights; not every symmetric copy was computed separately. All arithmetic is integral, with signed 128-bit accumulators, and every conversion to 64 bits is asserted. Two audits were run in disjoint segments and assembled; the assemblers compared all overlapping records.

The referee [R212] wrote its own engines, which build each principal ideal as products of vector partitions of the upper blocks rather than by binary splits. It recomputed all five audits and the companion lower-interval audit, and compared all 4,280,250 retained upper-orbit records with the submitted ones; they agree. It checked its optimized engines against a separate full-interval Python computation on all 41 repeated-colour cores of mass at most ten (2,165,827 strict intervals). It also audited five further mass-fourteen shapes, $(4,2^5)$, $(4,3,3,2^2)$, $(4,4,2^3)$, $(5,3,2^3)$ and $(6,2^4)$, with another 2,823,038,240 strict intervals and no violation. The referee's programs are not in the repository.

The bundled verifier recomputes only the element counts in the second column, by the generating function $\prod_{0<w\le\lambda}(1-x^w)^{-1}$ (check `extension_templates`). In the same reports the shape $(5,4,4,2^2)$ was audited for (B) only; it fails (A), since it contains $(5,4,4,2)$, and it is not used here.

**Consequences.** Proposition A.2 and containment prove (A) for $(7,2^m)$ with $m\le5$, $(6,4,2^m)$ with $m\le3$, and $(5,4,3,2^m)$ and $(4,4,4,2^m)$ with $m\le2$. By Theorem A.1, a minimal failure of (A) not in $\mathcal F_A$, if one exists, has at least six repeated colours and core mass at least fifteen. If its largest core part is seven, all its other core parts are two, so it has at least seven repeated colours. Proposition A.12 below adds every shape whose core lies below $(3,2^6)$.

The source report [R200] also classifies (B) in the same domain, with a six-shape list. That classification uses the support-poset input that this paper excludes (Section 1.1), and it is not part of this appendix.

### A.2. A Möbius fibre-sum identity for doubled colours

Fix a content $(\kappa,2^m)$ and a lower endpoint $W$. Form a graph whose vertices are the block occurrences of $W$. A doubled colour lying in two different blocks gives an edge between them, labelled by the colour; a doubled colour occurring twice in one block gives a loop there. Vertices without edges or loops are the pure-core blocks. Build a new multiset $W'$ as follows.

1. Keep every pure-core block.
2. In every loop-free connected component with exactly two vertices, replace all the parallel doubled colours of the component by one new doubled colour (a *marker*), keeping the core parts of both vertices.
3. In every other component containing a doubled colour, replace each vertex by a unit of its own new simple colour, dropping its core part.

Let $L$ be the nonnegative linear substitution that fixes the core coordinates, sends a marker to the sum of the doubled coordinates of its component, and sends a new simple colour to the whole original block at its vertex. Then $L(W')=W$, and $W'$ has content $(\kappa',2^{m'},1^f)$ with $\kappa'\le\kappa$ coordinatewise, where $m'$ is the number of loop-free two-vertex components. Blockwise substitution gives an order-preserving map $q:U(W')\to U(W)$ with $b(q(a))=b(a)$.

**Theorem A.3 (proved; [R200, Theorem 2]).** For every $v\in U(W)$,

```math
\mu_{U(W)}(W,v)=\sum_{a\in U(W'),\ q(a)=v}\mu_{U(W')}(W',a),
\tag{A.1}
```

and every summand belongs to an interval of rank $b(W)-b(v)$.

*Proof.* The map $q$ is onto: apply a grouping of the occurrences of $W$ to the corresponding occurrences of $W'$. It preserves the number of blocks because every block of $W'$ has a nonzero image.

Fix $z>W$ and put $C_z=\lbrace p\in U(W'):p>W',\ q(p)\le z\rbrace$. We show that $C_z$ is contractible. Index the blocks of $z$; a grouping of $W$ into $z$ assigns each vertex of the graph to an indexed block. Compare two such assignments $f,g$. For an edge $ab$, the two units of its colour must reach the same target blocks, so $\lbrace f(a),f(b)\rbrace=\lbrace g(a),g(b)\rbrace$ as multisets; a loop forces its vertex to keep its target. If a vertex changes target, propagating along edges shows that its component is loop-free and bipartite, that $f$ sends one side to one target and the other side to another, and that $g$ exchanges the two. Every ambiguity is therefore such a switch.

*Case 1: no component with at least three vertices switches.* Every new simple colour has a fixed target. The doubled-coordinate totals of $z$ fix the totals of every marker in each target, and after subtracting the fixed contributions of the new simple colours the core totals are fixed too. Hence $q^{-1}(z)$ is a single element $a_z$. Every $p\in C_z$ extends to a lift of $z$ by composing groupings, so $p\le a_z$, and $C_z$ has a maximum.

*Case 2: some component with at least three vertices switches.* One side of it contains two distinct vertices $x,y$, and these lie in a common target block in every assignment producing $z$. They are distinct simple colours in $W'$. Let $M$ be $W'$ with these two singleton blocks merged, and for $p\in C_z$ let $F(p)$ merge the blocks of $p$ containing them (leaving $p$ unchanged if they already coincide). Because the two colours are simple, $F$ is well defined and order-preserving, and the forced common target gives $q(F(p))\le z$. The comparisons $p\le F(p)\ge M$, with $M\in C_z$, contract $C_z$. No lattice property is used.

Now $C_z\cup\lbrace W'\rbrace$ is an order ideal of $U(W')$, so contractibility gives $\sum_{p:\,q(p)\le z}\mu_{U(W')}(W',p)=1-\chi(\Delta C_z)=0$. Put $e(y)=\sum_{q(p)=y}\mu_{U(W')}(W',p)$. Rank preservation gives $q^{-1}(W)=\lbrace W'\rbrace$, so $e(W)=1$, and the identity just proved says $\sum_{W\le y\le z}e(y)=0$ for $z>W$. These are the defining recurrences (2) of $\mu_{U(W)}(W,\cdot)$. $\square$

**Corollary A.4 (proved; conditional double-colour lemma).** Suppose (A) holds for $(\kappa,2^{m-1})$. Then every interval $[W,v]$ of $V_{(\kappa,2^m)}$ in which some block of $W$ contains at least two units of the doubled colours has the correct sign.

*Proof.* Equality $m'=m$ holds exactly when every doubled colour forms its own single-edge component, that is, when every block of $W$ contains at most one doubled unit. Under the hypothesis $m'\le m-1$, and $(\kappa',2^{m'},1^f)$ is contained in $(\kappa,2^{m-1},1^f)$. Containment and Theorem 7.1 give (A) there, and (A.1) is a sum of terms of one rank and the correct sign. $\square$

Hence a first failure of (A) in $V_{(\kappa,2^m)}$, as $m$ increases, has a lower endpoint in which every block contains at most one doubled unit. We call such a lower endpoint *normal*. If every coordinate of $\kappa'$ is at most two, the source in (A.1) is an all-twos-and-ones shape, and [P1, Theorem 5.1] gives the sign of $[W,v]$ unconditionally. Corollary A.4 does not prove that adjoining a doubled colour preserves (A).

*Verification.* The check `extension_fibre` constructs $W'$ and $L$ for every lower endpoint with a block containing two doubled units in $(3,2,2)$, $(4,2,2)$, $(3,3,2)$, $(3,2,2,2)$, $(3,3,2,2)$ and $(2,2,2,2)$: 6,071 lower endpoints, with 279,368 strict intervals in the posets $U(W)$ and 282,858 in the posets $U(W')$. It checks surjectivity, preservation of block numbers and (A.1) at every $v$. These totals agree with those of the referee's independent program [R212]. This is a test of a proved identity, not a premise.

### A.3. Normal endpoints and finitely many templates

In a normal lower endpoint each doubled colour $x$ occurs in two different blocks. It is an *undecorated pair* $\lbrace x,x\rbrace$, a *half-decorated pair* $\lbrace x+a,x\rbrace$ with $a\ne0$, or a *fully decorated pair* $\lbrace x+a,x+b\rbrace$ with $a,b\ne0$; here $a,b$ are core vectors. Every normal lower endpoint therefore has the form

```math
W_{T,b}=\lbrace c_1,\ldots,c_s\rbrace\ \sqcup\ \bigsqcup_{i=1}^{t}\lbrace x_i+a_i,\ x_i+b_i\rbrace\ \sqcup\ \bigsqcup_{i=t+1}^{t+b}\lbrace x_i,\ x_i\rbrace,
\qquad \sum_j c_j+\sum_{i\le t}(a_i+b_i)=\kappa,
\tag{A.2}
```

with nonzero core vectors $c_j$, nonnegative core vectors $a_i,b_i$ with $a_i+b_i\ne0$, and distinct doubled colours $x_i$. The *template* $T$ is the data $(c_j)$ and $(a_i,b_i)$, up to exchanging $a_i$ with $b_i$ and relabelling doubled colours. The number $b$ of undecorated pairs is not part of $T$.

**Proposition A.5 (proved; [R200, Section 3]).** Put $K=\lvert\kappa\rvert$. Every template has $s+t\le K$, so for fixed $\kappa$ there are finitely many templates. The following are equivalent:

1. (A) holds for $(\kappa,2^m)$ for every $m\ge0$;
2. for every template $T$, every $b\ge0$ and every $v\ge W_{T,b}$, the signed value $s(W_{T,b},v)$ is nonnegative.

For a nonzero core vector $c$ let $h(c)=\bigl(\prod_j(c_j+1)+\epsilon(c)\bigr)/2$, where $\epsilon(c)=1$ if every $c_j$ is even and $0$ otherwise; it counts unordered decompositions $c=a+b$ into nonnegative vectors. Then the number of templates with $t$ decorated pairs is the coefficient of $z^t$ in

```math
T_\kappa(z)=[x^\kappa]\prod_{0<c\le\kappa}(1-x^c)^{-1}(1-zx^c)^{-h(c)} .
\tag{A.3}
```

*Proof.* Each pure-core block and each decorated pair uses at least one core unit, which gives $s+t\le K$. The implication from 1 to 2 is immediate. For the converse induct on $m$: normal lower endpoints of $V_{(\kappa,2^m)}$ are of the form (A.2) with $t+b=m$, and Corollary A.4 handles the others. In (A.3) the first factor chooses the pure-core blocks and the second chooses a multiset of decorated pair types of content $c$; the involution $a\leftrightarrow c-a$ on ordered decompositions has a fixed point exactly when every coordinate of $c$ is even, which gives $h(c)$. $\square$

| Core $\kappa$ | $K$ | Templates |
|---|---:|---:|
| $(7)$ | 7 | 233 |
| $(6,4)$ | 10 | 28,133 |
| $(5,4,3)$ | 12 | 1,916,320 |
| $(4,4,4)$ | 12 | 2,203,809 |

For instance $T_{(7)}(z)=15+58z+74z^2+50z^3+23z^4+9z^5+3z^6+z^7$. The number of normal lower endpoints of $V_{(\kappa,2^m)}$ up to permutations of the doubled colours is the sum of the coefficients of $z^0,\ldots,z^m$, and it stabilizes once $m\ge K$.

*Verification.* The check `extension_templates` evaluates (A.3) by exact power-series products, reproduces the four totals and $T_{(7)}$, and compares (A.3) with a direct enumeration of normal lower endpoints up to doubled colours for $\kappa=(3)$, $m=1,2,3$ (9, 12 and 13) and $\kappa=(4)$, $m=2$ (26).

**The limitation is essential.** The number $b$ of undecorated pairs, and with it the set of upper endpoints, is unbounded. Finiteness of the templates gives no finite cutoff for the intervals, and no reduction of that kind is proved here.

### A.4. An exact correction for splitting doubled colours

Split some doubled colours of $\lambda$ into pairs of distinct simple colours, and let $G=(C_2)^k$ exchange the members of the $k$ selected pairs. Then $V_\lambda$ is the orbit poset of the split poset, and the quotient map $q$ preserves ranks. Let $I=(u,v)$ be an open interval of $V_\lambda$ and $P=q^{-1}(I)$ its full preimage, a $G$-invariant poset that in general is not a single interval. For a nonempty chain $C$ of $I$ let $\ell(C)$ be its number of elements and $o(C)$ the number of $G$-orbits of chains of $P$ mapped onto $C$. Put

```math
E(I)=\frac1{\lvert G\rvert}\sum_{g\in G}\widetilde\chi\bigl(\Delta(P^g)\bigr),
\qquad
\mu(u,v)=E(I)+\sum_{\varnothing\ne C\subseteq I}(-1)^{\ell(C)}\bigl(o(C)-1\bigr).
\tag{A.4}
```

**Theorem A.6 (proved; [R200, Theorem 4]).** The identity on the right of (A.4) holds.

*Proof.* The action preserves ranks, which are distinct along a chain, so an element fixing a chain setwise fixes it pointwise; the chains fixed by $g$ are the chains of $P^g$ with its induced order. A chain of $P$ maps to a chain of $I$ of the same length. Burnside's lemma, applied to the chains of each length, gives $E(I)=-1+\sum_{C}(-1)^{\ell(C)-1}o(C)$. Also $\mu(u,v)=\widetilde\chi(\Delta I)=-1+\sum_C(-1)^{\ell(C)-1}$. Subtracting gives (A.4). $\square$

This does not identify the order complex of the orbit poset with a quotient of an order complex. For the three failures of Proposition 7.4 in which a doubled colour is appended, split that colour into $x,y$ and let $\tau$ exchange them:

| Shape | Split colour | $\widetilde\chi(\Delta P)$ | $\widetilde\chi(\Delta P^\tau)$ | $E(I)$ | Correction | $\mu(u,v)$ |
|---|---|---:|---:|---:|---:|---:|
| $(12,2)$ | $b$ | $-102$ | $-4$ | $-53$ | $58$ | $5$ |
| $(8,2,2)$ | $c$ | $-6$ | $0$ | $-3$ | $4$ | $1$ |
| $(5,4,4,2)$ | $d$ | $-1$ | $-1$ | $-1$ | $2$ | $1$ |

For $(5,4,4,2)$ the numbers of chains with one to four elements are $(38,180,264,120)$ in $I$, $(76,364,528,240)$ in $P$, and zero in $P^\tau$, which is empty. The excess orbit counts are $(0,2,0,0)$: two excess orbits of two-element chains turn $E(I)=-1$ into $\mu=1$. All three lower endpoints are normal, with at most one unit of the split colour in each block, so Corollary A.4 does not exclude them; their failure is carried by the excess lift orbits. The $(5,4,4,2)$ example also shows that a failure can occur even when every block value of the lower endpoint occurs at most twice.

*Verification.* The check `extension_burnside` builds each interval, its full preimage and the fixed subposet with the induced order, counts chains by length, and recomputes every entry of the table and the chain counts above.

### A.5. Reduction of the unrestricted problem to the four families

By Proposition 7.7 the eight shapes classify (A) in general exactly when the four families (34) satisfy (A) for every $m$. The ranges now known are listed after Proposition A.2.

**Why Corollary A.4 does not close the induction.** For a normal $W$ every component of the graph of Section A.2 is a single edge, so $W'=W$, $m'=m$, and (A.1) is a tautology. The obstruction is real: the lower endpoint $a^{[6]}\mid(a^2)^{[3]}\mid b\mid b$ of the $(12,2)$ witness in Proposition 7.4 is normal, with $b$ an undecorated pair, and $\mu=5$ at rank nine. So adjoining an undecorated pair does not preserve signs for a general core; a proof for the four families must use a property of their cores.

*Minimal-counterexample framework.* Let $\mathcal Q$ be the class of shapes avoiding $\mathcal F_A$. Suppose (A) fails in $\mathcal Q$, and choose a failing shape of minimal core mass. By Theorem 7.1, Proposition 7.7 and Theorem A.1 it is $(\kappa,2^m)$ with $\kappa$ contained in $(7)$, $(6,4)$, $(5,4,3)$ or $(4,4,4)$, at least six repeated colours and core mass at least fifteen. Among its failing intervals choose $[W,v]$ with the fewest undecorated pairs in $W$. By Corollary A.4, $W$ is normal.

**Lemma A.7 (proved; fixed blocks; [R217, Lemma A]).** Let $[W,v]$ be an interval of $V_{(\kappa,2^m)}$.

1. If some block of $v$ is a single unit $x$ of a doubled colour, then $[W,v]$ is isomorphic to an interval of $V_{(\kappa,2^{m-1},1)}$.
2. If $x$ is an undecorated pair of $W$ and $x^2$ is a block of $v$, then $[W,v]$ is the product of $[W_0,v_0]$ with a two-element chain, where $W_0,v_0$ omit the $x$-blocks; hence $\mu(W,v)=-\mu(W_0,v_0)$, an interval of $V_{(\kappa,2^{m-1})}$.

In both cases (A) for the smaller content gives the correct sign.

*Proof.* (1) A block of $v$ equal to the unit $x$ can only be the image of a block of $W$ equal to $x$, and the same holds at every intermediate element; deleting this block preserves and reflects groupings, as in the fixed-block case of Theorem 7.1, and $x$ becomes simple. (2) The block $x^2$ of $v$ is the union of the two singleton $x$-blocks of $W$. Every element of the interval has either $x\mid x$ or $x^2$, and the remaining blocks form an arbitrary element of $[W_0,v_0]$; the two parts group independently. $\square$

Call a vector $c$ occurring among the nonzero core projections $\pi(w)$, $w\in W$, a *core value* of $W$, and call the blocks with $\pi(w)=c$ its $c$-blocks. A core value $c$ is *isolated* if any two sub-multisets $S,T$ of the blocks of $W$ with equal vector sums contain the same number of $c$-blocks. It is *$v$-isolated* if this holds whenever, in addition, the common sum lies below some block of $v$.

**Lemma A.8 (proved; isolated-value recoding; [R217, Lemma B]).** Let $c$ be a $v$-isolated core value of $W$ with $n$ $c$-blocks. Let $W^\ast$ replace the core part $c$ of each $c$-block by one unit of a new colour $\gamma$, and let $L$ send $\gamma$ to $c$ and fix the other coordinates. Then blockwise substitution by $L$ is an isomorphism from $[W^\ast,v^\ast]$ onto $[W,v]$, where $v^\ast$ is the unique lift of $v$. The content of $W^\ast$ is $(\kappa-nc)\oplus(n)\oplus2^m$, and its core mass is smaller than that of $(\kappa,2^m)$ when $\lvert c\rvert\ge2$. If $c$ is isolated, $U(W^\ast)\cong U(W)$.

*Proof.* Call a vector *feasible* if it is the sum of a sub-multiset of the blocks of $W^\ast$ and its image under $L$ lies below a block of $v$. If two feasible vectors have equal images, their source sub-multisets have equal sums in $W$ below a block of $v$; by $v$-isolation they contain the same number $k$ of $c$-blocks, so both vectors have $\gamma$-coordinate $k$, and their remaining coordinates agree. Thus $L$ is injective on feasible vectors. Every $z\in[W,v]$ lifts by transporting a grouping $W\to z$; its blocks are feasible, so the lift is unique. If $z\le z'$, transporting a grouping blockwise gives feasible sums mapped to the blocks of $z'$, which by injectivity are the blocks of the lift of $z'$. Conversely, if $q(z^\ast)\le v$, transporting a grouping $q(z^\ast)\to v$ to $z^\ast$ gives feasible sums mapped to the blocks of $v$, which are therefore the blocks of $v^\ast$; so the preimage of $[W,v]$ is $[W^\ast,v^\ast]$. For isolated $c$ omit "below a block of $v$". The core mass falls by at least $n\lvert c\rvert-n$ when $n\ge2$ and by at least $\lvert c\rvert$ when $n=1$. $\square$

**Corollary A.9 (proved; dissociated cores).** If the distinct sub-multisets of the multiset of core values of $W$ have distinct sums, and every core value occurs at most twice, then recoding all values at once gives $U(W)\cong U(W')$ with $W'$ of content $(2^M,1^F)$. Hence every interval $[W,v]$ is Cohen–Macaulay over $\mathbb Q$ by [P1, Theorem 5.1], and in particular has the correct sign, for every number of undecorated pairs.

*Proof.* Equal images of two feasible lifted vectors give equal sums in $W$, which by dissociation contain the same multiset of core values and hence have equal new coordinates. Recoding all values simultaneously avoids the issue that after one recoding a coordinate can drop below three. $\square$

*Class condition (computer-assisted, finite; replayed).* Inside the framework, Lemma A.8 needs the recoded shape to lie in $\mathcal Q$. For each of the 18 cores with all parts at least three contained in one of $(7),(6,4),(5,4,3),(4,4,4)$, each vector $c$ with $\lvert c\rvert\ge2$ and each $n\ge1$ with $nc$ below the core, the parts of size at least three of $(\kappa-nc)\oplus(n)$ lie below one of the four family cores. There are 894 such triples. The check `extension_boundary` recomputes this; the count agrees with [R219].

Consequently a minimal failing interval $[W,v]$ satisfies: (i) $W$ is normal; (ii) no doubled unit is a block of $v$, and no undecorated pair $x$ of $W$ has $x^2$ as a block of $v$; (iii) no core value of $W$ of mass at least two is $v$-isolated. Undecorated pairs do not affect absolute isolation, so the absolute form of (iii) depends on the template only. In the table, *fully isolated* means isolated in this absolute sense, and a core value is *core-isolated* if the isolation condition already holds for sub-multisets of the multiset of core values; a core-isolated value is isolated, since equal block sums have equal sums of core projections. The numbers of templates left by the absolute form of (iii) are as follows (computer-assisted, exact enumeration; not replayed by the bundled verifier).

| Core $\kappa$ | Templates | Core multisets | Core multisets without a core-isolated value of mass at least two | Templates without a fully isolated value of mass at least two |
|---|---:|---:|---:|---:|
| $(3)$ | 13 | 3 | 1 | 6 |
| $(7)$ | 233 | 15 | 5 | 101 |
| $(6,4)$ | 28,133 | 323 | 113 | 14,192 |
| $(5,4,3)$ | 1,916,320 | 6,014 | 464 | 305,187 |
| $(4,4,4)$ | 2,203,809 | 6,721 | 1,696 | 875,984 |

The last column for $(5,4,3)$ and $(4,4,4)$ comes from one implementation, by the referee [R219]; the other entries were computed by two different algorithms [R217, R219]. For $(7)$ the five surviving core multisets are $1^7$, $2\cdot1^5$, $2^2\cdot1^3$, $3\cdot1^4$ and $3\cdot2\cdot1^2$.

Now let $x$ be an undecorated pair of $W$ and write $W=W_0\sqcup\lbrace x,x\rbrace$. The *attaching elements* $a_\beta$ add $x$ to one block $\beta$ of $W_0$ and keep the other $x$ as a singleton, one for each distinct block value $\beta$. The *crossing elements* $c_{\beta,\beta'}$ add $x$ to two different block occurrences $\beta,\beta'$ of $W_0$, with equal results identified. Let $\mathcal A_x(v)$ and $\mathcal X_x(v)$ be the sets of these elements that lie below $v$.

**Proposition A.10 (proved; double detachment; [R217, Proposition C]).** Assume $r(W,v)\ge3$, that no block of $v$ is the unit $x$, and that $x^2$ is not a block of $v$. Then

```math
\mu(W,v)=-\sum_{a\in\mathcal A_x(v)}\mu(a,v)-\sum_{c\in\mathcal X_x(v)}\mu(c,v).
\tag{A.5}
```

This generalizes the construction in the proof of [P1, Lemma 5.5]. There the lower endpoint is the bottom of $V_{(2^m)}$ and the conclusion is a homology comparison; here $W_0$ is an arbitrary multiset over an arbitrary core and the conclusion is an explicit Möbius identity. The double detachment, the four kinds of exceptional elements and the cancellation below are taken from that proof.

*Proof.* For $z\in[W,v]$ let $d(z)$ remove both units of $x$ from their blocks, keep the nonzero remainders, and add two singleton blocks $x$. Composing grouping witnesses shows that $d$ is order-preserving and idempotent, with $W\le d(z)\le z$. The set $E=\lbrace z\in(W,v]:d(z)=W\rbrace$ consists of the elements in which only the units of $x$ have been attached: $\alpha$ (block $x^2$) and the $a_\beta$, of rank one above $W$, and $t_\beta$ (block $x^2+\beta$) and the $c_{\beta,\beta'}$, of rank two. Then $E\cup\lbrace W\rbrace$ is a down-set. Put $D_0=(W,v)\setminus E$. Since $r\ge3$, $v\notin E$, so $q_0=d(v)\ne W$; and $q_0<v$ because no unit of $x$ is a singleton block of $v$. For $z\in D_0$ we have $d(z)\in D_0$ and $d(z)\le q_0\in D_0$, so the comparisons $z\ge d(z)\le q_0$ contract $\Delta D_0$. Since $D_0\cup\lbrace v\rbrace$ is an up-set of $[W,v]$, adjoining a new bottom to it gives $\sum_{z\in D_0\cup\lbrace v\rbrace}\mu(z,v)=-\widetilde\chi(\Delta D_0)=0$, and the recurrence (2) in its upper form gives $\mu(W,v)=-\sum_{e\in E}\mu(e,v)$.

If the two units of $x$ lie in different blocks of $v$, then $\alpha$ and the $t_\beta$ are not below $v$, and this is (A.5). Otherwise the block of $v$ containing $x^2$ is $x^2+p$ with $p\ne0$. In $[\alpha,v]$ every $x$-coordinate is $0$ or $2$; halving it makes $x^2$ a uniquely marked unit whose block grows, and $r(\alpha,v)\ge2$. Formula (27) of Theorem 7.1 gives $\mu(\alpha,v)=-\sum_\beta\mu(t_\beta,v)$, so the terms of $\alpha$ and the $t_\beta$ cancel. $\square$

*Verification.* The check `extension_double_detachment` tests (A.5) at every triple $(W,v,x)$ meeting the hypotheses in $(3,2)$, $(4,2)$, $(5,2)$, $(6,2)$, $(8,2)$, $(2,2,2)$, $(3,2,2)$, $(4,2,2)$, $(3,3,2)$, $(5,2,2)$ and $(3,2,2,2)$ (36,677 triples, the number reported by [R219]) and in $(4,4,2)$, $(7,2,2)$ and $(3,3,2,2)$ (another 117,657). It also recomputes the decomposition of the $(12,2)$ witness, $5=-(19+36)-(-19-32-9)$: the attaching terms have the correct sign and are outweighed by three crossing terms.

**Corollary A.11 (proved; constraints on a minimal failure).** In the framework above the failing interval also satisfies: (iv) $r(W,v)\ge3$; (v) for every undecorated pair $x$ of $W$, $\mathcal X_x(v)\ne\varnothing$ and

```math
\sum_{c\in\mathcal X_x(v)}\lvert\mu(c,v)\rvert>\sum_{a\in\mathcal A_x(v)}\lvert\mu(a,v)\rvert .
```

*Proof.* Ranks one and two have $\mu=-1$ and $\mu=j-1\ge0$, where $j\ge1$ is the number of middle elements, by Theorem 5.1 of this paper. Each attaching and crossing element is a lower endpoint with fewer undecorated pairs in the same poset, or a non-normal one, so by minimality all of them have the correct sign. The attaching elements have rank one above $W$ and the crossing elements rank two, so (A.5) gives $s(W,v)=\sum_a\lvert\mu(a,v)\rvert-\sum_c\lvert\mu(c,v)\rvert$, which is negative. $\square$

No pair is removed by this; it is only a necessary condition. There is also no uniform margin: whenever $\mu(W,v)=0$ the two sums in (v) are equal, and such intervals are common. In the eleven small shapes of the verification above, 1,970 of the 36,677 tested triples have $\mu(W,v)=0$. For $(12,2)$ the ratio of the two sums is $60/55$.

**Proposition A.12 (computer-assisted; recorded by [R217]; checked by program reading and small-case comparison in [R219]; not rerun by the referee and not replayed here).** Every interval of $V_{(3,2^6)}$ has a nonnegative signed Möbius value. The poset has 14,160,253 elements and 47,054 upper-endpoint orbit representatives under the permutations of the six doubled colours. The audit covers 35,315,725,381 strict intervals, with no violation, 222,066,862 zero values, and largest absolute Möbius value 227,032,200.

The audit used the engine of Proposition A.2 with only the time alarm changed (folder `scripts/moebius-sign/families-217/`). The referee read the program, confirmed that every column was fully evaluated, and compared it with a naive all-interval computation on $(3,2,2)$, $(4,2,2)$, $(3,2,2,2)$, $(12,2)$ and $(5,5)$; all seven compared fields agree, and the known violations of $(12,2)$ and $(5,5)$ are found. The element count is recomputed by the bundled check `extension_templates`. The shape $(3,2^6)$ has seven repeated colours and core mass fifteen, so neither part of Theorem A.1 covers it. By containment and Theorem 7.1, (A) holds for every shape whose core lies below $(3,2^6)$; for the subfamily $(3,2^m)$ of $(7,2^m)$ the range rises to $m\le6$.

**What a minimal failure must look like.** Combining the above, a minimal failure of (A) in the four families is an interval $[W,v]$ of $V_{(\kappa,2^m)}$, with $\kappa$ below $(7)$, $(6,4)$, $(5,4,3)$ or $(4,4,4)$, core mass at least fifteen and at least six repeated colours, such that:

1. $W$ is normal and no core value of mass at least two is $v$-isolated; in particular its template is among those counted in the last column above;
2. no doubled unit is a block of $v$, and no undecorated pair $x$ has $x^2$ as a block of $v$;
3. $r(W,v)\ge3$, and for every undecorated pair the crossing terms strictly dominate the attaching terms in (A.5);
4. the shape is not contained in $(3,2^6)$, $(7,2^5)$, $(6,4,2^3)$, $(5,4,3,2^2)$ or $(4,4,4,2^2)$.

What is missing is a mechanism that bounds the crossing terms. Templates with no undecorated pair still occur for $m\le\lvert\kappa\rvert$, for example in $(7,2^6)$ and $(7,2^7)$; they form a finite set that has not been verified.

### A.6. Approaches that did not work (unrefereed)

The following negative findings are from [R221], which has **not been refereed**. They are recorded so that the routes are not retried blindly, and they are not used anywhere.

- *A pairing that ignores the core.* Any injection or sign-reversing involution between crossing and attaching terms that does not use the core would give $\sum\lvert\mu(c,v)\rvert\le\sum\lvert\mu(a,v)\rvert$ for every core. The $(12,2)$ witness has $60>55$, so any such pairing must use a property of the four family cores that $(12)$ lacks. None was found.
- *Splitting a separated undecorated pair.* If the two units of $x$ lie in blocks $x+p_1$ and $x+p_2$ of $v$, recolouring them as two simple colours, following $v$, does not preserve $\mu$. On random intervals of rank at least three, 36 of 150 in $(7,2,2)$ and 21 of 125 in $(5,3,2)$ changed value; examples in $(7,2,2)$ are $57\to60$, $-11\to-14$ and $43\to50$, and in $(5,3,2)$ the absolute value decreased from 8 to 7, so not even a one-sided bound holds. The discrepancy is the correction of Theorem A.6.
- *Iterating (A.5).* Expanding a crossing element by (A.5) for another undecorated pair produces new crossing terms of the same kind. Two levels of expansion on small examples showed no telescoping.
- *Closed forms in $b$.* Along natural families of upper endpoints in which every undecorated pair is placed identically, the values of $s$ at the bottom of $V_{(7,2^b)}$ for $b=0,\ldots,4$ were, for example, $0,3,0,800,23186$ and $0,2,6,618,19048$. No recurrence was found. One special family fits the formula $(b-1)!\,(b+k-1)!/k!$ for the upper endpoint with blocks $a^kx_1\cdots x_b$ and $x_1\cdots x_b$ in $V_{(k,2^b)}$, in every computed case ($k\le5$ and $k=7$, small $b$). This is a conjecture from data, not a proved formula, and it does not bear on the sign question.
- *Direct verification of the templates without undecorated pairs.* For $\kappa=(7)$ and seven half-decorated pairs the coarsening poset $U(W)$ is estimated at about $10^8$ elements before symmetry (the analogous posets with $2,\ldots,6$ half-decorated pairs have 15, 191, 3,715, 99,340 and 3,447,741 elements). This is beyond the four-gigabyte limit of the available engines.

### A.7. What is proved, what is computer-assisted, and what is open

| Statement | Status | Finite input replayed by the bundled verifier |
|---|---|---|
| Theorem A.1 | Computer-assisted | Case distinction and the mass-fourteen list (`extension_boundary`); the audits of Proposition A.2 are not replayed |
| Proposition A.2 | Computer-assisted, recomputed by an AI referee with separate programs | Element counts only (`extension_templates`) |
| Theorem A.3, Corollary A.4 | Proved | Test on six small shapes (`extension_fibre`), evidence only |
| Proposition A.5 and the template counts | Proved; counts exact | All four totals, $T_{(7)}$ and four direct enumerations (`extension_templates`) |
| Theorem A.6 and its three examples | Proved; examples computer-assisted | All table entries (`extension_burnside`) |
| Lemmas A.7, A.8, Corollary A.9 | Proved | The class condition of Lemma A.8 (`extension_boundary`); Lemma A.8 itself is not tested here |
| Counts of templates after Lemma A.8 | Computer-assisted, exact | Not replayed |
| Proposition A.10, Corollary A.11 | Proved | Test on fourteen small shapes and the $(12,2)$ decomposition (`extension_double_detachment`), evidence only |
| Proposition A.12 | Computer-assisted; program read by an AI referee, not rerun | Element count only |
| (A) for the four families for all $m$ | **OPEN** | — |
| Section A.6 | Unrefereed negative findings and one conjecture | Not replayed |

Of the finite inputs of this appendix, the bundled verifier recomputes the case distinctions, the class condition, the template counts, the element counts of the audited shapes and the three correction tables, and it tests the identities (A.1) and (A.5) on small shapes. It does **not** recompute the large audits of Propositions A.2 and A.12, the template counts after Lemma A.8, or the computations of Section A.6. Those rest on the original programs in the repository folders `scripts/moebius-sign/followup-200/` and `scripts/moebius-sign/families-217/`, on the independent recomputation by the referee of [R212] (whose programs are not in the repository), and, for Proposition A.12, on the program reading and small-case comparison in [R219].

### A.8. Provenance of the appendix

The appendix was added on 2026-12-15. The extension and its proofs (Theorems A.1, A.3, A.6, Corollary A.4, Proposition A.5, Proposition A.2) were reported by OpenAI Codex [R200] and refereed by a separate Codex run [R212], which found every proved statement correct and recomputed all finite claims independently; the author and that referee belong to the same model family. The reduction to minimal failures (Lemmas A.7, A.8, Corollary A.9, Proposition A.10, Corollary A.11, Proposition A.12) was reported by Anthropic Claude [R217] and refereed by Claude [R219], again the same model family, with no statement found wrong. Section A.6 is from an unrefereed Claude note [R221]. The appendix itself was written by Claude and was refereed once by an AI (Claude, the same model family as its writer), which recommended acceptance after trivial edits; those edits were applied by the coordinator. This is not independent or human review. No human has checked any of it. The searches recorded in [R200], made on 2026-12-14 JST, did not find a resolution of the remaining families; no claim beyond "not found in what we could access" is made.

**Internal reports cited in the appendix** (in the repository folder `reviews/`):

- **[R200]** `ANS-200-codex-sign-alternation-double-colours.md`, OpenAI Codex, 2026-12-14. [Report](../../reviews/ANS-200-codex-sign-alternation-double-colours.md).
- **[R212]** `ANS-212-codex-referee-200-201.md`, referee report on [R200] by a separate OpenAI Codex run, 2026-12-15. [Report](../../reviews/ANS-212-codex-referee-200-201.md).
- **[R217]** `ANS-217-claude-sign-families.md`, Anthropic Claude, 2026-12-15. [Report](../../reviews/ANS-217-claude-sign-families.md).
- **[R219]** `ANS-219-claude-referee-217.md`, referee report on [R217] by Anthropic Claude, 2026-12-15. [Report](../../reviews/ANS-219-claude-referee-217.md).
- **[R221]** `ANS-221-claude-sign-families-round2.md`, Anthropic Claude, 2026-12-15, unrefereed. [Report](../../reviews/ANS-221-claude-sign-families-round2.md).

## Appendix B. Two colours: an absolute-value recurrence, and the mass of the inverse coefficients

*Status.* Produced by AI systems; no human has checked it. The results come from two reports by OpenAI Codex (ANS-396, ANS-398), each refereed once by Anthropic Claude, which found the numbered statements correct and asked for changes of wording. This text was written by Claude with those changes, and it contains full proofs. The text was then refereed once by a separate run of Codex (ANS-413), which judged every numbered statement and proof of Sections B.2–B.7 correct and asked for one change of wording in Section B.1, which has been made. Codex is also the author of the two reports, so this is not an independent review. The proofs are paper proofs; nothing in this appendix is formalized in Lean. No result of Sections 1–13 or of the first appendix uses it.

### B.1. The question and the results

Let $\nu(a,b)=\mu(\hat0,\hat1)$ in $V_{(a,b)}$, and let

```math
\mathcal M(a,b)=\sum_{u\in V_{(a,b)}}|\mu(u,\hat1)|
\tag{B.1}
```

be the absolute mass of the upper column, so that $\mathcal M(a,b)$ is the value of OEIS A369713 at $p^aq^b$ for distinct primes $p,q$. It is not known whether $|\nu(a,b)|\le A^{a+b}$ for some constant $A$. We allow all $a,b\ge0$ here, not only decreasing pairs. ANS-120 gives a recurrence for $\nu(a,b)$ that runs only over multisets of blocks that contain both colours and have size at least three (Section B.2). This appendix proves three facts about it.

1. If every term of **this recurrence** is replaced by its absolute value, the resulting bound for $|\nu(k,k)|$ admits no upper bound $C^k$ valid for all $k\ge2$, with a constant $C$. The same conclusion holds if all contributions of smaller total content are first evaluated exactly and the triangle inequality is then iterated at every state of $\mathcal C_{(k,k)}$. The superexponential lower bounds proved in Theorem B.4 hold along $k=3q(q+1)$.
2. If instead the terms of equal total content are first summed with their signs, one obtains $\nu(a,b)$ as a sum of products (coefficient) × (source). The absolute mass $L(a,b)$ of the coefficients satisfies (B.2) below (Theorems B.6 and B.7).
3. Consequently, an exponential bound for the coefficients alone would already give $|\nu(a,b)|\le A^{a+b}$. Estimating coefficients and sources separately is therefore not easier than the original problem (Section B.6).

```math
L(a,b)\le\mathcal M(a,b)\le L(2a+b,a+2b),
\qquad
\log\max\{1,L(a,b)\}\le\tfrac49\,n\log n+O(n),\quad n=a+b.
\tag{B.2}
```

Fact 1 concerns one recurrence. It is not a statement about absolute-value methods in general, and it says nothing about the size of $\nu(k,k)$ itself. Section B.7 lists what is not covered and what remains open.

### B.2. The recurrence

*States.* All vectors are in $\mathbb N^2$, and $|v|=v_1+v_2$. Let $\mathcal P$ be the set of finite multisets of vectors of size at least two, including $\varnothing$. For $P\in\mathcal P$ let $\sigma(P)$ be the sum of its vectors and $b(P)$ their number. Write $Q\preceq P$ if the blocks of $Q$ can be assigned to the blocks of $P$ so that the sum assigned to each block of $P$ is at most that block in both coordinates.

If $\sigma(P)\le(a,b)$ in both coordinates, adding $(a,b)-\sigma(P)$ colour units to $P$ gives an element $\widehat P$ of $V_{(a,b)}$, and every element of $V_{(a,b)}$ is $\widehat P$ for exactly one such $P$. We have $\widehat Q\le\widehat P$ if and only if $Q\preceq P$: in a grouping of $\widehat Q$ into $\widehat P$ a unit block of $\widehat P$ receives one unit, so the blocks of $Q$ go to blocks of $P$, and conversely the capacity left free by $Q$ is filled by units, whose numbers agree because the totals agree. Hence $\preceq$ is a partial order with finite down-sets. Put

```math
\omega(P)=\mu_{\mathcal P}(\varnothing,P),\qquad\text{so that}\qquad
\nu(a,b)=\omega(\{(a,b)\})\quad(a+b\ge2).
\tag{B.3}
```

The number $\sum_{v\in P}(|v|-1)$ is the rank of $\widehat P$; we call it the rank of $P$.

Let $\mathcal A=\lbrace(2,0),(1,1),(0,2)\rbrace$. A **mixed state** is an element of $\mathcal P$ all of whose blocks $(i,j)$ satisfy $i,j\ge1$ and $i+j\ge3$. The empty state is included. Let $\mathcal C$ be the set of mixed states. (In the reports they are called cores; here that word is used for shapes.)

**Lemma B.1 (ANS-120, Theorems 1 and 2).** Let $P\in\mathcal P$ and $z\in\mathcal A$.

1. If $z\notin P$, then $\omega(P\sqcup\lbrace z\rbrace)=-\omega(P)$. If $z\in P$, then $\omega(P\sqcup\lbrace z\rbrace)=0$.
2. If $P$ contains $(s,0)$ or $(0,s)$ with $s\ge3$, then $\omega(P)=0$.

*Proof.* 1. The only block of size at least two that fits into $z$ is $z$ itself. Therefore the states $Q\preceq P\sqcup\lbrace z\rbrace$ are of two disjoint kinds: the $Q\preceq P$ with $z\notin Q$, and the $R\sqcup\lbrace z\rbrace$ with $R\preceq P$. (If $Q$ contains $z$ and the added block receives a copy of $z$, delete this copy. If the added block receives nothing, then $Q\preceq P$; delete any copy of $z$ from $Q$.) We use induction on the rank of $P$. Let $\Sigma$ be the sum of $\omega(Q)$ over $Q\preceq P$ with $z\notin Q$. The values of $\omega$ below the nonempty state $P\sqcup\lbrace z\rbrace$ add up to zero, so

```math
0=\Sigma+\sum_{R\prec P}\omega(R\sqcup\{z\})+\omega(P\sqcup\{z\}).
```

By induction $\omega(R\sqcup\lbrace z\rbrace)$ is $-\omega(R)$ if $z\notin R$ and $0$ if $z\in R$. If $z\notin P$, the middle sum is $-(\Sigma-\omega(P))$, which gives $\omega(P\sqcup\lbrace z\rbrace)=-\omega(P)$. If $z\in P$, the middle sum is $-\Sigma$, which gives $\omega(P\sqcup\lbrace z\rbrace)=0$.

2. By symmetry let $P=P_0\sqcup\lbrace(s,0)\rbrace$, and put $P'=P_0\sqcup\lbrace(2,0)\rbrace\prec P$. We use induction on the rank. Let $Q\prec P$ with $\omega(Q)\ne0$. By induction and part 1, $Q$ has no one-coloured block of size at least three, and at most one block $(2,0)$. In an assignment of $Q$ to $P$ the block $(s,0)$ receives only blocks $(i,0)$, hence nothing or one block $(2,0)$. So $Q\preceq P'$. Conversely, every $Q\preceq P'$ satisfies $Q\prec P$. Hence $\omega(P)=-\sum_{Q\prec P}\omega(Q)=-\sum_{Q\preceq P'}\omega(Q)=0$, because $P'\ne\varnothing$. $\square$

So $\omega$ vanishes except at the states $Q\sqcup S$ with $Q\in\mathcal C$ and $S\subseteq\mathcal A$ a set, and there

```math
\omega(Q\sqcup S)=(-1)^{|S|}\omega(Q).
\tag{B.4}
```

**Proposition B.2 (ANS-120, (19)–(20)).** For $P,Q\in\mathcal C$ put

```math
c(P,Q)=\sum_{S\subseteq\mathcal A}(-1)^{|S|}\,\mathbf 1[Q\sqcup S\preceq P].
\tag{B.5}
```

Then $\omega(\varnothing)=1$, and for every nonempty $P\in\mathcal C$

```math
\omega(P)=-\sum_{Q\in\mathcal C,\ Q\prec P}c(P,Q)\,\omega(Q).
\tag{B.6}
```

*Proof.* In $\sum_{R\preceq P}\omega(R)=0$ only the terms $R=Q\sqcup S$ of (B.4) can be nonzero. Group them by $Q$. If $Q\sqcup S\preceq P$ then $Q\preceq P$, and for $Q=P$ only $S=\varnothing$ is possible, because $\sigma(P)+\sigma(S)\le\sigma(P)$ forces $S=\varnothing$. $\square$

We shall also need the sum of $\omega$ over all mixed states of given content.

**Lemma B.3 (ANS-120, (8)).** If $a,b\ge1$, then

```math
\sum_{Q\in\mathcal C,\ \sigma(Q)=(a,b)}\omega(Q)=\mathbf 1[a=b]-(-1)^{a+b}\min(a,b).
\tag{B.7}
```

*Proof.* Let $H(X,Y)=\sum_{Q\in\mathcal C}\omega(Q)X^{\sigma(Q)_1}Y^{\sigma(Q)_2}$. The sum of $\mu(\hat0,u)$ over $V_{(a,b)}$ is $1$ for $a+b\le1$ and $0$ otherwise. By (B.4), with the factor $1/((1-X)(1-Y))$ for the added units,

```math
H(X,Y)\,\frac{(1-X^2)(1-XY)(1-Y^2)}{(1-X)(1-Y)}=1+X+Y,
\qquad
H(X,Y)=\frac1{1-XY}-\frac{XY}{(1+X)(1+Y)(1-XY)}.
```

For $a,b\ge1$ the coefficient of $X^aY^b$ in the last fraction is $\sum_{i=0}^{\min(a,b)-1}(-1)^{(a-1-i)+(b-1-i)}=(-1)^{a+b}\min(a,b)$. $\square$

### B.3. Taking absolute values in this recurrence

Replacing every term of (B.6) by its absolute value leads to

```math
K(\varnothing)=1,\qquad K(P)=\sum_{Q\in\mathcal C,\ Q\prec P}|c(P,Q)|\,K(Q)\quad(P\ne\varnothing).
\tag{B.8}
```

By induction $|\omega(P)|\le K(P)$. The function $K$ is the least one obtainable in this way: if $B\ge0$ on $\mathcal C$ satisfies $B(\varnothing)\ge1$ and

```math
B(P)\ge\sum_{Q\in\mathcal C,\ Q\prec P}|c(P,Q)|\,B(Q)\qquad(P\ne\varnothing),
\tag{B.9}
```

then $B\ge K$, again by induction. A positive reweighting of the states does not change this, once the weights are removed from the final bound.

We also consider a sharper procedure. Fix $t=(a,b)$ with $a,b\ge1$, $a+b\ge3$, let $\mathcal C_t=\lbrace P\in\mathcal C:\sigma(P)=t\rbrace$, and for $P\in\mathcal C_t$ put

```math
g_t(P)=-\sum_{Q\in\mathcal C,\ Q\prec P,\ \sigma(Q)\ne t}c(P,Q)\,\omega(Q).
\tag{B.10}
```

Every $Q$ in this sum has a smaller total content. If $Q\preceq P$ and $\sigma(Q)=\sigma(P)$, all capacity is used, so $Q\sqcup S\preceq P$ only for $S=\varnothing$, and

```math
c(P,Q)=1\qquad(Q\preceq P,\ \sigma(Q)=\sigma(P)).
\tag{B.11}
```

Thus (B.6) reads $\omega(P)=g_t(P)-\sum\omega(Q)$, the sum being over $Q\prec P$ with $Q\in\mathcal C_t$. Suppose that all $g_t(P)$ are known exactly, and that the triangle inequality is then applied at every state of $\mathcal C_t$. This gives the bound $|\omega(P)|\le K_t(P)$, where

```math
K_t(P)=|g_t(P)|+\sum_{Q\in\mathcal C_t,\ Q\prec P}K_t(Q)\qquad(P\in\mathcal C_t).
\tag{B.12}
```

**Theorem B.4.** For $q\ge1$ let $N=q(q+1)$ and $A_q=q!\prod_{j=1}^{q-1}(j!)^2$. For $t=(3N,3N)$,

```math
K(\{t\})\ge A_q^2\qquad\text{and}\qquad K_t(\{t\})\ge A_q^2.
\tag{B.13}
```

Consequently, along $k=3q(q+1)$, $q\to\infty$, both $\log K(\lbrace(k,k)\rbrace)$ and $\log K_{(k,k)}(\lbrace(k,k)\rbrace)$ are at least $(\frac13-o(1))k\log k$. In particular, no function $B$ as in (B.9) satisfies $B(\lbrace(k,k)\rbrace)\le C^{k}$ for all $k\ge2$ with a constant $C$.

The proof has three steps. Let $x=(2,1)$, $y=(1,2)$, and let $P_{r,s}$ be the state with $r$ copies of $x$ and $s$ copies of $y$.

*Step 1: $\omega(P_{r,s})=1$ for all $r,s\ge0$.* Blocks of mixed states have size at least three, so such a block fits into $x$ or $y$ only if it is equal to it. The mixed states below $P_{r,s}$ are therefore the $P_{i,j}$ with $i\le r$, $j\le s$. When $P_{i,j}$ is placed, $d=r-i$ blocks $x$ and $e=s-j$ blocks $y$ are free. The block $x$ admits $(2,0)$ and $(1,1)$, the block $y$ admits $(0,2)$ and $(1,1)$, and no block admits two elements of $\mathcal A$. Hence $c(P_{r,s},P_{i,j})$ equals

- $1$ for $(d,e)=(0,0)$;
- $1-2=-1$ for $(d,e)=(1,0)$ or $(0,1)$;
- $1-3+3=1$ for $(d,e)=(1,1)$: each single element and each pair fits, the triple does not;
- $1-2+1=0$ if one of $d,e$ is $0$ and the other is at least $2$;
- $0$ if $d,e\ge1$ and $d+e\ge3$: every subset of $\mathcal A$ fits.

So $\omega(P_{r,s})=\omega(P_{r-1,s})+\omega(P_{r,s-1})-\omega(P_{r-1,s-1})$ for $(r,s)\ne(0,0)$, where terms with a negative index are omitted. The value $1$ follows by induction.

*Step 2: many paths of equal content.* Let $I_N$ be the set of partitions of the integer $N$ ordered by merging parts, and let $S_N$ be the number of saturated chains of $I_N$ from $1^N$ to $(N)$. For $\lambda,\kappa\in I_N$ let $\Phi(\lambda,\kappa)$ be the state with blocks $\lambda_ix$ and $\kappa_jy$. It belongs to $\mathcal C_t$, and $\Phi$ is injective because $x,y$ are linearly independent. Take two saturated chains of $I_N$. Perform the merges of the first on the multiples of $x$, then those of the second on the multiples of $y$, and finally merge $Nx$ and $Ny$. This is a chain in $\mathcal C_t$ from $P_{N,N}$ to $\lbrace t\rbrace$. The two chains of $I_N$ can be read off from it, so there are at least $S_N^2$ such chains.

Expanding (B.8), $K(\lbrace t\rbrace)$ is the sum over all chains $\varnothing=Q_0\prec\dots\prec Q_\ell=\lbrace t\rbrace$ in $\mathcal C$ of the products of the numbers $|c(Q_i,Q_{i-1})|$. By (B.11) the steps constructed above have coefficient $1$. Hence $K(\lbrace t\rbrace)\ge S_N^2K(P_{N,N})\ge S_N^2|\omega(P_{N,N})|=S_N^2$.

For $K_t$, note that $P_{N,N}$ is minimal in $\mathcal C_t$, since a state of the same total fills every block of $P_{N,N}$, and blocks of mixed states fitting into $x$ or $y$ are equal to them. So $g_t(P_{N,N})=\omega(P_{N,N})=1$ and $K_t(P_{N,N})=1$. The same chains give $K_t(\lbrace t\rbrace)\ge S_N^2$.

*Step 3: $S_N\ge A_q$ (the construction of ANS-116, Theorem 4).* Let $\rho$ be a Young diagram with $\ell$ nonempty rows inside the $q\times q$ square. Let $\Lambda(\rho)$ be the partition of $N$ with parts $\rho_1+1,\dots,\rho_\ell+1$ and $N-|\rho|-\ell$ parts equal to $1$. This number is nonnegative because $|\rho|+\ell\le q\ell+\ell\le N$. Adding a cell to an existing row merges a part $1$ with the corresponding part; adding a cell that starts a new row merges two parts $1$. The parts $1$ needed are present, because the larger diagram satisfies the same inequality. The parts greater than $1$ determine $\rho$, so different sequences of diagrams give different chains. The full square gives the partition with $q$ parts $q+1$, from which we continue by a fixed chain to $(N)$. If the cells $(i,j)$ of the square are added in order of increasing $i+j$, with any order inside each antidiagonal, all intermediate sets are Young diagrams. The antidiagonals have lengths $1,2,\dots,q-1,q,q-1,\dots,1$, which gives $A_q$ sequences.

This proves (B.13). Since $\log j!=j\log j+O(j)$, we have $\log A_q=q^2\log q+O(q^2)$. With $k=3q(q+1)$, $k\log k=6q^2\log q+O(q^2)$, and $2\log A_q=(\frac13-o(1))k\log k$. The last assertion follows from $B\ge K$. $\square$

*Remark (what the failure consists of).* The bound (B.12) fails because the triangle inequality is **iterated** through $\mathcal C_t$. A single application at the top is not excluded. By (B.7), applied to $t=(k,k)$, it reads

```math
|\nu(k,k)|\le(k-1)+\sum_{Q\in\mathcal C,\ \sigma(Q)=(k,k),\ b(Q)\ge2}|\omega(Q)|\qquad(k\ge2).
\tag{B.14}
```

ANS-120 (27) asks for a constant $B$ such that, for every $n$, the sum of $|\omega(Q)|$ over all mixed states $Q$ with at least two blocks and $|\sigma(Q)|=n$ is at most $B^n$. This would imply $|\nu(a,b)|\le A^{a+b}$. It is neither proved nor refuted, and Theorem B.4 does not bear on it.

### B.4. Summing the terms of equal content with signs

On $\mathcal C_t$ the relation $Q\preceq P$ means that the blocks of $Q$ can be grouped so that the sums are exactly the blocks of $P$. Every state above a mixed state is mixed. So for $P\in\mathcal C_t$ the interval from $P$ to $T=\lbrace t\rbrace$ is the same in $\mathcal C_t$ and in $V_t$, and $\mu(P,T)$ has only one meaning.

**Proposition B.5 (inversion).** With $g_t$ as in (B.10),

```math
g_t(P)=\sum_{Q\in\mathcal C_t,\ Q\preceq P}\omega(Q),
\qquad
\nu(a,b)=\sum_{P\in\mathcal C_t}\mu(P,T)\,g_t(P).
\tag{B.15}
```

*Proof.* The first formula is (B.6) rewritten with (B.11). Möbius inversion on the finite poset $\mathcal C_t$ gives $\omega(P)=\sum_{Q\preceq P}\mu(Q,P)g_t(Q)$, and $P=T$ is the second formula. $\square$

Define the mass of the coefficients

```math
L(a,b)=\sum_{P\in\mathcal C_{(a,b)}}|\mu(P,\{(a,b)\})|,
\tag{B.16}
```

with $L(a,b)=0$ if $\mathcal C_{(a,b)}$ is empty or $(a,b)=(0,0)$.

**Theorem B.6.** For all $a,b\ge0$ with $a+b\ge1$,

```math
L(a,b)\le\mathcal M(a,b)\le L(2a+b,a+2b).
\tag{B.17}
```

*Moreover, $\nu(a,b)$ is a single coefficient:* $\nu(a,b)=\mu(P_{a,b},\lbrace(2a+b,a+2b)\rbrace)$.

*Proof.* The left inequality holds because $L(a,b)$ is a part of the sum (B.1). For the right one let $F(i,j)=(2i+j,i+2j)=ix+jy$. This map is additive. It is injective, since its determinant is $3$. If $(i,j)\ne(0,0)$, both coordinates of $F(i,j)$ are positive and their sum is $3(i+j)\ge3$, so $F(i,j)$ is a block of a mixed state. For $u\in V_{(a,b)}$ let $F(u)$ be the multiset of the images of its blocks.

We show that $F$ is an isomorphism from the interval $[u,\hat1]$ onto $[F(u),\lbrace F(a,b)\rbrace]$. A state above $F(u)$ arises by grouping the blocks of $F(u)$. The sum over a group $G$ of blocks of $u$ is $\sum_{w\in G}F(w)=F(\sum_{w\in G}w)$. Hence the state is $F(v)$, where $v\ge u$ is the result of the same grouping of $u$. As $F$ is injective on vectors, it is injective on multisets of vectors, so $v$ is unique: no two different states above $u$ acquire the same image by a coincidence of sums. The same argument applied to $v$ and $v'$ in place of $u$ and $v$ shows that $v\le v'$ if and only if $F(v)\le F(v')$.

Therefore $\mu(F(u),\lbrace F(a,b)\rbrace)=\mu(u,\hat1)$. Different $u$ have different images, all in $\mathcal C_{F(a,b)}$, so $\mathcal M(a,b)$ is a part of the sum defining $L(2a+b,a+2b)$. For $u=\hat0$ the image is $P_{a,b}$, which is the last assertion. $\square$

The proof uses only that $F$ is additive and injective and maps nonzero vectors to blocks of mixed states. The map $i\mapsto(2i,i)$ from $\mathbb N$ to $\mathbb N^2$ has these properties as well. So, with $S(m)=\sum_{\lambda\vdash m}|\mu_{I_m}(\lambda,(m))|$,

```math
S(m)\le L(2m,m)\qquad(m\ge1).
\tag{B.18}
```

A formula for all the coefficients $\mu(P,T)$ would thus contain formulas for all values $\nu(a,b)$ and for all upper Möbius values of integer partitions.

### B.5. An upper bound for the coefficients

**Theorem B.7.** Let $t=(a,b)$ and $n=a+b$.

1. The number of mixed states satisfies

```math
|\mathcal C_t|\le\exp\bigl(3(\zeta(3)/4)^{1/3}\,n^{2/3}\bigr)\qquad(n\ge1).
\tag{B.19}
```

2. If $P\in\mathcal C_t$ has $r\ge2$ blocks, then

```math
|\mu(P,T)|\le\min\Bigl\{\tfrac12\,r!\,(r-1)!,\ \ 2^{r-2}(2n)^{4(r-1)/3}\Bigr\}.
\tag{B.20}
```

3. $\log\max\lbrace1,L(a,b)\rbrace\le\frac49n\log n+O(n)$, with an absolute implied constant.

*Proof.* 1. There are $m-1$ vectors $(i,j)$ with $i,j\ge1$ and $i+j=m$. So $|\mathcal C_t|$ is at most the coefficient of $z^n$ in $\prod_{m\ge3}(1-z^m)^{-(m-1)}$, and for every $s>0$ at most the value of this product at $z=e^{-s}$ multiplied by $e^{ns}$. The logarithm of the product at $e^{-s}$ is

```math
\sum_{k\ge1}\frac1k\sum_{m\ge3}(m-1)e^{-skm}
\le\sum_{k\ge1}\frac1k\cdot\frac{e^{-sk}}{(1-e^{-sk})^2}
\le\sum_{k\ge1}\frac1{k(sk)^2}=\frac{\zeta(3)}{s^2},
```

because $e^{-h}/(1-e^{-h})^2=(2\sinh(h/2))^{-2}\le h^{-2}$. For $s=(2\zeta(3)/n)^{1/3}$ the sum $ns+\zeta(3)/s^2$ equals $\frac32ns=3(\zeta(3)/4)^{1/3}n^{2/3}$.

2. By Philip Hall's formula $\mu(P,T)$ is the sum of $(-1)^\ell$ over the chains $P=P_0\prec\dots\prec P_\ell=T$, so $|\mu(P,T)|$ is at most the number of these chains. Each is contained in a saturated chain. A saturated chain has $r-2$ interior elements, so it contains $2^{r-2}$ chains with the endpoints $P$ and $T$. It remains to count saturated chains. Each step merges two blocks.

A state with $j$ blocks allows at most $\binom j2$ merges, so there are at most $\prod_{j=2}^r\binom j2=r!(r-1)!/2^{r-1}$ saturated chains. This gives the first bound; it is the argument of ANS-071, Section 6.

For the second bound let $d$ be the number of different blocks that occur in a state of the chain. For real $h>0$ there are at most $h^2/2$ vectors $(i,j)$ with $i,j\ge1$ and $3\le i+j\le h$, since their number is $H(H-1)/2-1$ if $H=\lfloor h\rfloor\ge3$, and $0$ otherwise. With $h=\sqrt d$, at most $d/2$ of the $d$ different blocks have size at most $\sqrt d$. So at least $d/2$ of them have a larger size, and $n\ge\frac d2\sqrt d$, that is, $d\le(2n)^{2/3}$. The result of a merge depends only on the two vectors merged, so there are at most $d(d+1)/2\le d^2\le(2n)^{4/3}$ different results at each step. There are $r-1$ steps.

3. Every block has size at least three, so $r\le n/3$. By the second bound in (B.20), for every $P\in\mathcal C_t$

```math
\log\max\{1,|\mu(P,T)|\}\le\frac n3\Bigl(\frac43\log(2n)+\log2\Bigr)=\frac49\,n\log n+O(n).
```

The sum over the states of $\mathcal C_t$ adds at most $O(n^{2/3})$ by (B.19). $\square$

*Comparison with earlier bounds.* For the full poset, $|V_{(a,b)}|\le\exp(4(a+b)^{2/3})$ was proved in ANS-110 (Theorem 5). The bound (B.19) has the same form; its constant is $3(\zeta(3)/4)^{1/3}=2.01\ldots$, for mixed states only. With (B.17), Theorem B.7 gives

```math
\log\mathcal M(a,b)\le\tfrac43\,m\log m+O(m),\qquad m=a+b.
\tag{B.21}
```

The first bound in (B.20), applied to all of $V_{(a,b)}$ as in ANS-071, Section 6, together with ANS-110 gives the constant $2$ in place of $\frac43$. None of these bounds is exponential, and we do not claim that the constants are best possible.

### B.6. Why separate estimates do not simplify the problem

By (B.15), $|\nu(a,b)|\le\sum_P|\mu(P,T)||g_t(P)|$, and exponential bounds for all coefficients and for all sources $g_t(P)$ would be sufficient, because the number of terms is subexponential. The condition on the coefficients, however, is already as strong as the target:

**Corollary B.8.**

1. There is a constant $C$ with $L(a,b)\le C^{a+b}$ for all $a,b$ if and only if there is a constant $C'$ with $\mathcal M(a,b)\le C'^{a+b}$ for all $a,b$ with $a+b\ge1$. The same holds with $a=b=k$ on both sides.
2. If $|\mu(P,T)|\le C^{|t|}$ for all $t$ and all $P\in\mathcal C_t$, then $|\nu(a,b)|\le C^{3(a+b)}$ for all $a,b$ with $a+b\ge1$. No information on the sources is needed.

*Proof.* 1. If $L(a,b)\le C^{a+b}$ always, then $\mathcal M(a,b)\le L(2a+b,a+2b)\le C^{3(a+b)}$. The converse is the left inequality in (B.17). For $a=b=k$ the pair $(2a+b,a+2b)$ is $(3k,3k)$. 2. This is the last assertion of Theorem B.6. $\square$

Only the exponential growth of $L$ and $\mathcal M$ is compared here. At the same argument the two numbers are far apart, for example $L(3,3)=2$ and $\mathcal M(3,3)=66$.

A proof that first bounds the coefficients exponentially and then the sources would therefore have solved the original problem in its first step. In this sense the separation is not a reduction. A bound for the weighted sum

```math
A(a,b)=\sum_{P\in\mathcal C_t}|\mu(P,T)|\,|g_t(P)|
\tag{B.22}
```

is also at least as strong as the target, but we do not know whether it implies an exponential bound for $\mathcal M$. Since $A(a,b)$ has at most $\exp(O(n^{2/3}))$ terms, it is exponentially bounded if and only if its largest term is.

### B.7. Scope and open points

Theorem B.4 concerns the recurrence (B.6) with the coefficients (B.5), and two ways of using it: the functions $B$ of (B.9), and the iteration (B.12). It does not concern other recurrences for $\nu$, estimates that group terms of (B.6) before taking absolute values, estimates that use exact values or signs inside $\mathcal C_t$, or the single step (B.14). It gives a lower bound for a bound, not for $|\nu(k,k)|$.

The following remain open. It is not known whether $|\nu(a,b)|\le A^{a+b}$ for a constant $A$, or whether $\mathcal M(a,b)$, equivalently $L(a,b)$, is exponentially bounded; the second statement implies the first, and we do not know the converse. It is not known whether $A(a,b)$ is exponentially bounded, or whether ANS-120 (27) holds; either would imply the first statement. If $A(a,b)$ is not exponentially bounded, a proof along (B.15) must use cancellation between different states $P$, and we have no candidate for a suitable grouping. Finally, we have no characterization of the states with $\mu(P,T)=0$. States consisting of $r\ge3$ equal blocks have this property, because the interval above them is $I_r$, which has a single atom different from its top; no other examples occur for $1\le a,b\le10$ or for $a=b\le14$ (computation).

### B.8. Computations

The values below were computed from the definitions with exact integers ([`verify/verify_absolute.py`](verify/verify_absolute.py); output in [`verify/verify_absolute.out`](verify/verify_absolute.out)). They check the ingredients of the proofs. They do not show the growth in Theorem B.4, which is asymptotic.

| $k$ | $\nu(k,k)$ | $K(\lbrace(k,k)\rbrace)$ | $K_{(k,k)}(\lbrace(k,k)\rbrace)$ | right side of (B.14) | $A(k,k)$ | $L(k,k)$ | $\lvert\mathcal C_{(k,k)}\rvert$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | −1 | 3 | 1 | 1 | 1 | 1 | 1 |
| 3 | −3 | 13 | 3 | 3 | 3 | 2 | 2 |
| 4 | −8 | 210 | 8 | 8 | 8 | 5 | 5 |
| 5 | −18 | 4,482 | 26 | 26 | 22 | 12 | 11 |
| 6 | −4 | 142,088 | 130 | 88 | 72 | 32 | 25 |
| 7 | 344 | 6,071,882 | 1,318 | 856 | 532 | 92 | 55 |
| 8 | 3,250 | 335,558,728 | 14,268 | 8,612 | 4,166 | 267 | 120 |

| $k$ | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|
| $\lvert\mathcal C_{(k,k)}\rvert$ | 258 | 547 | 1,144 | 2,365 | 4,830 | 9,761 |
| $L(k,k)$ | 800 | 2,431 | 7,493 | 23,387 | 73,643 | 234,141 |

The values of $K$ in the first table were already published, as numerical evidence, in ANS-125 (Section 2.1); Theorem B.4 proves superexponential growth along $k=3q(q+1)$. Further checks: (B.6) and the first formula in (B.15) at every state, and (B.7) and the second formula in (B.15), for $a=b=k\le8$; (B.17), the isomorphism in its proof and the last assertion of Theorem B.6 for 14 pairs $(a,b)$ from $(1,0)$ to $(3,3)$; (B.20) for all states with $a=b\le14$; Step 1 for $r,s\le6$; and the values 1, 11, 39,700, 71,158,660,160 of $S_2,S_6,S_{12},S_{20}$ against the values 1, 2, 24, 3,456 of $A_1,\dots,A_4$. The program also contains controls: with one coefficient changed in sign, with the set $S=\mathcal A$ omitted in (B.5), or with the non-injective map $(i,j)\mapsto(2i+2j,2i+2j)$ in place of $F$, the corresponding check fails, as it should.

### B.9. Sources

All reports are in `reviews/` of this repository.

- [ANS-071](../../reviews/ANS-071-codex-blind-attack.md), Section 6: elementary chain bounds for upper Möbius values.
- [ANS-110](../../reviews/ANS-110-codex-block-sum-quotient.md), Theorem 5 (refereed in [ANS-114](../../reviews/ANS-114-codex-referee-of-ANS-110.md)): $|V_{(a,b)}|\le\exp(4(a+b)^{2/3})$.
- [ANS-116](../../reviews/ANS-116-codex-nonshellable.md), Theorem 4 (refereed in [ANS-117](../../reviews/ANS-117-codex-referee-of-ANS-116.md)): the lower bound for the number of saturated chains.
- [ANS-120](../../reviews/ANS-120-codex-source-recurrence.md) (refereed in [ANS-123](../../reviews/ANS-123-claude-referee-of-ANS-120.md)): Lemma B.1, Proposition B.2, Lemma B.3, and the sufficient condition (27).
- [ANS-123](../../reviews/ANS-123-claude-referee-of-ANS-120.md), Section 2.5: the remark, without proof, that iterating absolute values through (B.6) meets a superexponential number of chains.
- [ANS-125](../../reviews/ANS-125-claude-rows-and-amplitude.md), Section 2.1: numerical values of $K$.
- [ANS-396](../../reviews/ANS-396-codex-balanced.md) ([referee report](../../reviews/ANS-396-claude-referee.md)): Theorem B.4; the remark on a single application of the triangle inequality is from the referee report.
- [ANS-398](../../reviews/ANS-398-codex-signed-fixed-total.md) ([referee report](../../reviews/ANS-398-claude-referee.md)): Proposition B.5, Theorems B.6 and B.7 and part 1 of Corollary B.8; the observation in part 2, that a bound for the coefficients alone is enough, is from the referee report.
- [ANS-413](../../reviews/ANS-413-codex-appendixB.md): referee report on this appendix.

We searched this repository for earlier versions of Theorems B.4 and B.6 and Proposition B.5 and found none. The external searches described in ANS-396 and ANS-398 were not exhaustive. We make no claim of novelty.
