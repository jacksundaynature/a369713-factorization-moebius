Rendering note: this file uses GitHub-flavoured Markdown with MathJax.

# Cohen–Macaulay and shellable posets of multiset partitions: a complete classification

Produced by AI systems (OpenAI Codex as author and referee, Anthropic Claude as coordinator); see Section 'Provenance and reliability'

> Claim: we classify which multiset-partition posets have the stated local topology and shellability.  
> Evidence: only the order-theoretic facts listed in Section 9 are machine-checked in Lean (recompiled by the coordinator on 2026-12-14); no topological theorem is formalized; finite cases are computer-assisted; the general arguments are paper proofs.  
> Status: no human verification of any proof or computation.

2026-12-14

## Abstract

We classify the refinement posets of partitions of a multiset by Cohen–Macaulayness and shellability. Delete the multiplicities equal to one from a shape. Integral Cohen–Macaulayness, Cohen–Macaulayness in characteristic two, homotopy Cohen–Macaulayness, and shellability are equivalent: the remaining shape must be contained coordinatewise in $(14)$, $(7,3)$, or $(3,3,3)$. CL-shellability has the same criterion with $(3,3,3)$ replaced by $(3,3,2)$. In characteristic zero or odd characteristic there are exactly six minimal forbidden shapes. The infinite positive family in that classification consists of shapes with multiplicities at most two; we prove an integral annihilator bound for every interval in this family. General proofs establish containment heredity and preservation under adjoining a simple colour. Finite base cases are computer-assisted, with explicit certificate specifications and separate author/referee coverage. The poset for $(3,3,3)$ is shellable but is CL-shellable in neither direction. The one-colour threshold is fourteen. The full text of Ziegler's 1986 article was unavailable, so priority for that threshold is unresolved. All work is AI-generated and has not been verified by a human.

## 1. Introduction and main results

A shape is a finite decreasing list $\lambda=(\lambda_1,\ldots,\lambda_s)$ of positive integers. Its mass is $n=\sum_i\lambda_i$. Let $V_\lambda$ be the poset of partitions of a multiset having $\lambda_i$ occurrences of colour $i$, ordered from finer to coarser partitions. It is the orbit poset $\Pi_n/S_\lambda$, where $S_\lambda=\prod_i S_{\lambda_i}$. If $N=\prod_i p_i^{\lambda_i}$ for distinct primes $p_i$, replacing a block by the product of its prime labels identifies $V_\lambda$ with the poset of unordered factorizations of $N$ into factors greater than one.

Our concern is a local topological property: every interval, not just the whole proper part, must have the required homology or connectivity. This distinction is essential even for one colour, where the whole proper part is contractible for $n\ge3$, although the poset eventually fails Cohen–Macaulayness.

Write $c(\lambda)$ for the shape obtained by deleting all parts equal to one. Write $\mu\preceq\lambda$ for coordinatewise containment after sorting and padding with zeros. This is not dominance order.

**Theorem A (computer-assisted classification).** For every nonempty shape $\lambda$, the following are equivalent:

1. $V_\lambda$ is Cohen–Macaulay over $\mathbb Z$.
2. $V_\lambda$ is Cohen–Macaulay over $\mathbb F_2$.
3. $V_\lambda$ is homotopy Cohen–Macaulay.
4. $c(\lambda)$ is contained in at least one of $(14),(7,3),(3,3,3)$, with the empty core included.
5. $\lambda$ contains none of

   ```math
   (15),\quad(8,2),\quad(4,4),\quad(4,2,2),\quad(2,2,2,2). \tag{1}
   ```

**Theorem B (computer-assisted classification).** Let $K$ be a field of characteristic zero or odd characteristic. Then $V_\lambda$ is Cohen–Macaulay over $K$ if and only if $\lambda$ contains none of

```math
(15),\quad(9,2),\quad(5,4),\quad(5,2,2),\quad(4,3,2),\quad(3,2,2,2). \tag{2}
```

Equivalently, its core is contained in one of

```math
(14),\quad(8,3),\quad(3,3,3),\quad(4,4),\quad(4,2,2), \tag{3}
```

or is an arbitrary all-twos shape $(2^m)$; the empty core is included. In fact every positive case is CM over $\mathbb Z[1/2]$.

**Theorem C (computer-assisted classification).** The poset $V_\lambda$ is shellable if and only if it satisfies Theorem A. It is CL-shellable if and only if

```math
c(\lambda)\preceq(14),\ (7,3),\ \text{or }(3,3,2). \tag{4}
```

Thus precisely the shapes $(3,3,3,1^k)$ are shellable but not CL-shellable among the integral CM shapes. They are also not dual CL-shellable.

Theorem A is proved in Section 4, Theorem B in Section 5, and Theorem C in Section 6. Every theorem depending on a finite input is labelled computer-assisted. The general reductions and the all-twos theorem are mathematical proofs, not extrapolations from finite experiments. Section 8 and Appendix B specify the finite inputs and their current packaging status.

### 1.1. Prior work and priority limitations

Ziegler disproved universal Cohen–Macaulayness of the integer-partition refinement posets and universal alternation of their interval Möbius functions. The accessible abstract does not specify a sharp CM threshold. Hibi's contemporary account, §4.5 and p. 117, attributes shellability for $n=9,10$ and non-CM for $n\ge19$ to Ziegler; the smaller positive cases were already known. These are sufficient ranges, not a statement that $19$ is the first failure. [Ziegler's record](https://doi.org/10.1016/0097-3165(86)90092-0), [Hibi](https://doi.org/10.1017/S0027763000002567).

Babson–Hersh, Theorem 5.1, establishes a wedge-of-top-spheres or collapsible homotopy type for the whole proper part of a hook-shape orbit poset. It does not establish CM or shellability of every hook poset. Their Question 1.1 asks about a global wedge property. For the numerical criterion we consulted the accessible HTML of **arXiv:math/0311265v2 (22 August 2018)**, §5.7, Proposition 5.1. For hook shapes it states “$\mu_P(\hat0,\hat1)=0$ if and only if $\lambda_1>3(l(\lambda)-1)$”, with $l(\lambda)$ the length of the shape. [Babson–Hersh, consulted v2](https://arxiv.org/html/math/0311265v2#S5.SS7).

Here is the complete direct incidence computation for $(4,1)$, using letters $a,b$. The list is exhaustive: the unique $b$-block is $a^j b$, $0\le j\le4$, and its complement is an ordinary partition of $4-j$ copies of $a$.

| Element $z$ | $\mu(\hat0,z)$ |
|---|---:|
| $a\mid a\mid a\mid a\mid b$ | $1$ |
| $a^2\mid a\mid a\mid b$ | $-1$ |
| $ab\mid a\mid a\mid a$ | $-1$ |
| $a^3\mid a\mid b$ | $0$ |
| $a^2\mid a^2\mid b$ | $0$ |
| $a^2b\mid a\mid a$ | $1$ |
| $ab\mid a^2\mid a$ | $1$ |
| $a^4\mid b$ | $0$ |
| $a^3b\mid a$ | $-1$ |
| $ab\mid a^3$ | $0$ |
| $a^2b\mid a^2$ | $-1$ |
| $a^4b$ | $1$ |

Starting with $\mu(\hat0,\hat0)=1$, apply $\mu(\hat0,z)=-\sum_{y<z}\mu(\hat0,y)$ to the grouping order. The eleven proper predecessors of the top have values summing to $-1$, so $\mu(\hat0,\hat1)=1$. The quoted criterion gives zero since $4>3(2-1)$. Thus, **under our reading of the statement the two disagree; we may be misreading a convention; the qualitative theorem of that paper is not affected**. No stronger conclusion about that paper is intended. This discrepancy is not our observation: Krstic's manuscript [K26], subsection “Hooks”, already notes it, with the same value at $(4,1)$.

Hersh–Kleinberg explicitly explains why lower intervals need not be products and studies a multiplicative deformation $\mu'$ of the ordinary Möbius function; its Theorem 3.1 is not a CM classification. Mirzavaziri–Yaqubi determines ordinary upper-interval Möbius values in the simple-prime case, including pointed vector coarsening posets, but does not assert the homotopy or local classifications proved here. [Hersh–Kleinberg](https://plhersh.math.ncsu.edu/muquestions.pdf), [Mirzavaziri–Yaqubi](https://arxiv.org/html/2611.18194).

Krstic's main theorem (labelled `thm:main` in the consulted TeX source) gives explicit integral chain/cochain obstructions for the whole proper parts at $(4,4)$ and $(5,4)$, answering the global wedge question negatively. Those obstructions are prior results, not discoveries of this paper. The supplied manuscript also reports finite homology data and the Möbius value $-57$ at $(7,6)$; it does not give the classifications (1)–(4). For this attribution we read the manuscript and data in a local copy of DOI 10.5281/zenodo.24662811: **we read the source files of the Zenodo record; the referee run could not retrieve it**. The statements just attributed are confined to that material. Reading those data is not a new verification of them, and they do not substitute for the all-interval proofs below. [Krstic's manuscript record](https://doi.org/10.5281/zenodo.24662811).

The quotient space $|\Delta(\bar\Pi_n)|/G$ is generally different from the order complex $|\Delta(\overline{\Pi_n/G})|$. Donau's distinguished-element matching gives a wedge theorem for the former, for $G\le S_1\times S_{n-1}$. It does not by itself give a theorem for the latter. We prove the required detachment directly on multiset partitions, and prove separately the two quotient comparisons used in Section 5. [Donau, Corollary 5.4](https://arxiv.org/html/1204.2693v4).

**Novelty limitation.** We did not find these classifications in the literature we could access; we could NOT obtain the full text of Ziegler (1986) and therefore cannot exclude that the one-colour threshold $n\le14$ is stated there; secondary sources (Hibi 1987; Babson–Hersh; Hersh–Kleinberg) quote only non-CM for $n\ge19$ and shellability for $n\le10$. More precisely, Hibi supplies the positive endpoint information, whereas Babson–Hersh and Hersh–Kleinberg repeat the negative bound. No stronger priority claim is intended anywhere in this paper.

The author search on 2026-12-14 JST included the exact Ziegler title and DOI; multiset partitions with CM and shellability; arXiv; OEIS A369713; web-index searches restricted to the trureturing repository and Left to Solve pull requests. OEIS and trureturing issue 31640 concern factorization Möbius questions, not these classifications. Direct access to the named Left to Solve pull request and to the Ziegler full-text record failed. The search was not an exhaustive repository-history or citation audit. [OEIS A369713](https://oeis.org/A369713), [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640).

## 2. Definitions, conventions, and elementary tools

### 2.1. Vectors and grouping

Represent a block by its nonzero vector in $\mathbb N^s$. An element of $V_\lambda$ is a finite multiset of such vectors whose sum is $\lambda$. A vertical bar separates blocks; thus $a^2b\mid c$ means the vector multiset $\{(2,1,0),(0,0,1)\}$. In one-colour examples, integers denote block sizes, not multiplicities of different colours.

For vector multisets $u,v$, define $u\le v$ when the occurrences of $u$ can be partitioned into nonempty groups whose vector sums, with multiplicity, are exactly $v$. Occurrences may be labelled while specifying a witness, but the resulting element is an unlabelled multiset. Write $b(u)$ for its number of blocks. The bottom consists of singleton colour units; the top is the single block $\lambda$.

**Proposition 2.1 (proved: covers and rank).** The grouping relation is a partial order. Its covers are precisely binary merges of two block occurrences. For a strict interval,

```math
r(u,v)=b(u)-b(v),\qquad \dim\Delta(u,v)=r(u,v)-2. \tag{5}
```

Here $\Delta(u,v)$ means the order complex of the open interval.

*Proof.* Reflexivity uses singleton groups and transitivity composes groupings. If $u\le v$, then $b(u)\ge b(v)$, with equality only when every group is a singleton, hence $u=v$. This proves antisymmetry. Every grouping is a sequence of binary merges. If the block-count drop exceeds one, the first such merge supplies a strict intermediate element. A drop of one cannot have an intermediate element. Every saturated chain therefore has the length asserted in (5). Its proper vertices number $r-1$, proving the dimension. $\square$

For a fixed initial multiset $W$, write $\mathcal U(W)$ for its coarsening poset. Its bottom is $W$, its top is $\{\sum W\}$, and $[u,\hat1]_{\mathcal U(W)}=\mathcal U(u)$.

### 2.2. Topological conventions

For a bounded poset $P$, write $\bar P=P\setminus\{\hat0,\hat1\}$. Complexes include the empty face. The complex with no vertices is $\{\varnothing\}$, of dimension $-1$, with augmented reduced homology $\widetilde H_{-1}=R$. Its join with a complex is that complex. We use the simplicial suspension $\Sigma X=S^0\ast X$ and its geometric realization (the unreduced suspension for a nonempty realization). Thus $\Sigma\{\varnothing\}=S^0$, a two-point complex, and every suspension shifts augmented reduced homology up by one. A zero-fold wedge of positive-dimensional spheres is a point. A wedge of $t$ zero-spheres has $t+1$ points. The notation $S^{-1}$ is only the augmented empty-complex convention. A one-element bounded poset is declared CM, homotopy-CM, shellable and CL-shellable; we do not apply formula (5) to coincident endpoints.

We use coefficients $R=\mathbb Z,\mathbb Z[1/2]$, or a field. A finite pure complex $X$ is **CM over $R$** if for every face $F$, including the empty face,

```math
\widetilde H_i(\operatorname{lk}_X F;R)=0\quad\text{for }i<\dim\operatorname{lk}_X F. \tag{6}
```

A bounded graded poset is CM when its proper-part order complex is CM. Equivalently every strict interval satisfies vanishing below the dimension in (5). Indeed links of chains are joins of the open gaps, and the augmented tensor description of join chains proves sufficiency. Over these principal ideal domains, a finite free complex with homology only in top degree has free top homology and splits up to chain homotopy; consequently no extra lower Tor terms occur in a join. Necessity follows by taking a chain saturated outside the chosen gap.

**Homotopy-CM** replaces the vanishing in (6) by $(\dim\operatorname{lk}F-1)$-connectivity. Negative connectivity has the usual conventions: $(-1)$-connected means nonempty, and $(-2)$-connected imposes no condition. The interval characterization follows because a chain link is the join of its open interval gaps, and joins of an $a$-connected and a $b$-connected space are $(a+b+2)$-connected, with the augmented empty complex acting as the join unit. Necessity follows by saturating the chain outside one gap. For the alternative wedge argument, a finite $d$-complex with integral homology concentrated in degree $d\ge2$ must also be **simply connected** before Section 2.3 applies. Homotopy-CM supplies this hypothesis since it gives $(d-1)$-connectivity. Connectedness alone is insufficient. Connected graphs are wedges of circles; nonempty zero-dimensional complexes and the augmented dimension $-1$ case use the separate conventions above.

We call only the whole proper part **integrally clean** if its reduced integral homology vanishes below $n-3$. This does not impose any link condition. It is strictly weaker than CM.

A pure $d$-complex is **shellable** if its facets can be ordered $F_1,\ldots,F_t$ so that, for $j>1$, the intersection of $2^{F_j}$ with the union of preceding facets is pure of dimension $d-1$. For $d=0$ this intersection is $\{\varnothing\}$. We call a bounded poset shellable when its proper-part complex is shellable. Shellability passes to links and joins; a pure shellable complex is homotopy-CM. One way to see the last assertion is to attach the facets in shelling order: a proper union of ridges of a simplex is a ball, and the whole boundary is a sphere. These attachments give a wedge of top-dimensional spheres, and the link shellings give the same statement for every link.

A **CL-labelling** assigns labels to covers with a chosen saturated root below their lower endpoint, consistently on common rooted initial segments. In every rooted interval it has a unique weakly increasing maximal chain, and that chain is lexicographically first. Existence is CL-shellability. An EL-labelling is the special case with labels independent of the root. We use the standard equivalence of CL-shellability with a recursive atom ordering (RAO).

Here is the precise recursive definition. For rank at most one there is no requirement. An ordering $a_1,\ldots,a_t$ of the atoms of $[u,v]$ is an RAO if:

* each $[a_j,v]$ has an RAO in which all atoms lying above an earlier $a_i$ occur first;
* if $i<j$ and $a_i,a_j\le y$, there are $k<j$ and a cover $a_j\lessdot z$ such that $a_k<z\le y$.

A recursive coatom ordering (RCO) is an RAO of the dual. RAO and RCO are distinct requirements. The equivalence with CL is the Björner–Wachs theorem; this standard equivalence is used, not reproved. [Björner–Wachs](https://doi.org/10.1090/S0002-9947-1983-0690055-6).

### 2.3. Heredity and tools used in the proofs

**Proposition 2.2 (proved: interval heredity).** CM, homotopy-CM, shellability, CL-shellability and dual CL-shellability pass to closed intervals.

*Proof.* For the first two this follows from the interval characterization. For shellability, adjoin the endpoints to obtain the full order complex, a join with an edge. Choose saturated chains from bottom to $u$ and from $v$ to top; their union has link exactly $\Delta(u,v)$. Links of shellable complexes are shellable: restrict a shelling to the facets containing the face, then delete that face, suppressing repetitions. For CL, fix a root to $u$ and restrict the labelling. Its unique increasing chains on rooted subintervals remain the same chains. Dualize for the last assertion. $\square$

We also use the following standard finite-complex tools. Pointwise comparable poset maps induce homotopic maps of order complexes. A nonempty contractible subcomplex can be collapsed to a point by a homotopy equivalence, since its inclusion is a CW cofibration; this does not assert an elementary simplicial collapse. Quillen's fibre lemma says that an order-preserving map with contractible inverse images of all principal lower ideals is a homotopy equivalence; there is a dual upper-ideal version. Finally, Hurewicz and homological Whitehead imply that a simply connected finite $d$-complex with reduced integral homology only in degree $d\ge2$ is a wedge of $d$-spheres. To apply this last fact, successively apply Hurewicz to obtain $(d-1)$-connectivity, represent a basis of $H_d$ by spheres, and apply homological Whitehead to their wedge map. Connected graphs and the augmented conventions handle lower dimensions. [Wachs, Sections 3–5](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf).

## 3. The structure of intervals

**Proposition 3.1 (proved).** Let the distinct initial vector types in $u$ be $w_1,\ldots,w_s$, with multiplicities $m_i$. Then $[u,\hat1]\cong\mathcal U(u)$. If the upper endpoint has indexed block occurrences $v_1,\ldots,v_t$, form all nonnegative integral matrices $A=(a_{ij})$ satisfying

```math
\sum_j a_{ij}=m_i,\qquad \sum_i a_{ij}w_i=v_j. \tag{7}
```

Let $W_j(A)$ have $a_{ij}$ copies of $w_i$. As a set with the actual grouping order,

```math
[u,v]=\bigcup_A\operatorname{image}\left(\prod_{j=1}^t\mathcal U(W_j(A))\xrightarrow{\ \uplus\ }V_\lambda\right). \tag{8}
```

The maps can fail to be injective, and their images can overlap.

*Proof.* A point in an image coarsens $u$ and refines $v$. Conversely, compose occurrence groupings witnessing $u\le z$ and $z\le v$. The resulting assignment of the original occurrences to upper slots gives (7), and the blocks of $z$ within each slot give a preimage in (8). The upper-interval assertion is the same statement without upper restrictions. $\square$

Two tempting replacements for (8) are false.

* **False:** lower intervals are products of the partition posets of their upper blocks. Below $2\mid2$ in $V_{(4)}$ the only elements are $1\mid1\mid1\mid1$, $2\mid1\mid1$, and $2\mid2$. The proposed product $V_{(2)}\times V_{(2)}$ has four elements: splitting either indexed copy gives the same middle element after forgetting the slots.
* **False:** an upper interval depends only on multiplicities of its block types. Above $a\mid b\mid ab\mid x$ in $V_{(2,2,1)}$ there are fourteen elements, whereas four independent types give $\Pi_4$, with fifteen. Of the fifteen partitions of four labelled initial blocks, precisely the partitions $\{a,b\}\mid\{ab,x\}$ and $\{a,b,x\}\mid\{ab\}$ produce the same vector multiset $ab\mid abx$; the other images are distinct. Additive relations among initial vectors matter.

The second bullet uses the word “partitions” of the four initial objects, not exclusively pair partitions: its two displayed groupings have group sizes $2+2$ and $3+1$.

For completeness, rank-two open intervals consist of one through six isolated vertices. Here is a proof that includes additive coincidences. In the free abelian group on nonzero vector values, denote a multiset by its occurrence-count vector and a basis vector by $e_w$. A merge of values $p,q$ changes that vector by $e_{p+q}-e_p-e_q$. A two-step grouping either merges three source occurrences successively or merges two disjoint pairs. In the first case its net change is

```math
e_T-e_x-e_y-e_z,\qquad T=x+y+z.
```

In the second case it is

```math
e_{p+q}+e_{r+s}-e_p-e_q-e_r-e_s.
```

All vectors are nonzero and nonnegative, so a sum has strictly larger total mass than either summand. Hence a positive term can cancel a negative term in the second expression only across the two pairs: for example $p+q=r$. Both cross-cancellations cannot occur, since they would force a strictly increasing cycle of masses. After the one possible cancellation the expression becomes $e_{p+q+s}-e_p-e_q-e_s$, exactly the triple form. This statement concerns equal vector values, not cancellation of arbitrary blocks in an order witness.

If the reduced net change has four negative occurrences and two positive occurrences, no alternative grouping can be a successive triple merge or have cross-cancellation. Its four source values and two target sums are therefore fixed. For two different pairings, relabel the sources so that the equal multisets of target sums are $\{x+y,z+w\}=\{x+z,y+w\}$. Matching these two sums in either order forces $y=z$ or $x=w$ by vector cancellation. Thus the two pair types coincide, and only the two choices of first pair can yield middle elements.

Otherwise the reduced change is the triple form, whose negative multiset is exactly $\{x,y,z\}$ and whose positive value is $T$. A successive triple grouping can first merge any of the three complementary pairs. An independent-pair grouping representing this same change must have precisely the cross-cancellation described above. Its uncancelled sources are the same three occurrences $x,y,z$; its extra source is a spectator equal to the sum of a complementary pair. Its first merge either merges that complementary pair, already counted, or merges the spectator with the omitted seed. There are at most three of the latter choices. Each pair of vector values determines a unique resulting multiset, even when equal occurrences admit several labelled choices. This proves the upper bound six. Gradedness gives at least one middle. Scalars $1,1,1$ and $1,1,3$ give one and two; scalars $1,2,4$ with zero, one, two, or three spectators from $3,5,6$ give three through six. This bound is not needed for the classifications; Section 9 records its historical Lean counterpart.

## 4. Integral, characteristic-two, and homotopy classification

### 4.1. Containment

**Lemma 4.1 (proved; Lemma 1).** If $\mu\preceq\lambda$, then $V_\mu$ is isomorphic to a lower interval in $V_\lambda$.

*Proof.* Align the coordinates and let $E$ be the multiset containing $\lambda_i-\mu_i$ singleton units of colour $i$. Set $t=\{\mu\}\uplus E$. Then

```math
V_\mu\longrightarrow[\hat0,t],\qquad p\longmapsto p\uplus E \tag{9}
```

is a bijection. A refinement of $t$ must contain the reserved singleton occurrences, and deleting that many gives its inverse. It preserves order by appending singleton groups. To reflect order, a target singleton can only come from an identical singleton source; cancel the reserved source–target pairs in any grouping witness. This argument does not permit cancellation of arbitrary common nonsingleton blocks. For the empty shape, use the one-element interval at bottom. $\square$

Together with Proposition 2.2, this propagates all positive properties downward and all their failures upward under containment.

### 4.2. Simple colours on arbitrary intervals

**Lemma 4.2 (proved; detachment).** In an interval $[u,v]$ having a colour $x$ of total multiplicity one, let $B_z$ be the unique $x$-block of $z$ and $w=B_u$. If $B_u\ne B_v$, let $A$ be its atoms obtained by merging $w$ with one other initial block. For rank at least two,

```math
\Delta(u,v)\simeq\bigvee_{a\in A}\Sigma\Delta(a,v). \tag{10}
```

Only atoms below $v$ are included.

*Proof.* Define

```math
d(z)=(z\setminus\{B_z\})\uplus\{w\}\uplus\{B_z-w\}, \tag{11}
```

omitting the last block when it is zero. A grouping from $u$ to $z$ identifies the occurrence of $w$ uniquely by its $x$-coordinate. Separating it shows $u\le d(z)\le z\le v$. This is a function of vector multisets, not a choice of grouping. Its $x$-block is $w$, so $d^2=d$.

For monotonicity, in a grouping $z\le z'$, suppose the marked group consists of $B_z,C_1,\ldots,C_h$. After detachment keep $w$ separate and group $B_z-w,C_1,\ldots,C_h$ to obtain $B_{z'}-w$. The other groups are unchanged. Equal vector values remain separate occurrences; none is discarded. Thus $d(z)\le d(z')$.

If $z>u$ and $d(z)=u$, detachment has increased the block count by at most one. Therefore $z$ is an atom, and it must merge $w$ with another block. Conversely each such atom detaches to $u$. All other proper elements form a subposet $D$ on which $d$ is a descending closure. Its image has maximum $q=d(v)$. Since the marked block grows, $q$ is one rank below $v$; for rank at least two, $u<q<v$. Hence $\Delta D$ is nonempty and contractible.

Every chain not wholly in $D$ contains exactly one atom of $A$. Its remaining vertices form a chain in $(a,v)$, wholly in $D$. Consequently $\Delta(u,v)$ is obtained by attaching the cones $a\ast \Delta(a,v)$ along their bases to $\Delta D$. Collapse this common contractible subcomplex. The result is the wedge of suspensions (10). For rank two, $D$ consists of the single fixed-block atom $q$, and the result is $|A|+1$ points, agreeing with the augmented suspension convention. Rank one has an empty proper part and is handled separately. $\square$

**Lemma 4.3 (proved; Lemma 2).** For $R$ as in Section 2,

```math
V_{(\mu,1)}\text{ is CM over }R\quad\Longleftrightarrow\quad V_\mu\text{ is CM over }R. \tag{12}
```

The same equivalence holds for homotopy-CM. If $e$ annihilates every below-top integral interval homology group of every $V_\nu$ with $\nu\preceq\mu$, it does so after adding a simple colour as well.

*Proof.* The only-if direction follows from Lemma 4.1. For the if direction fix an arbitrary interval in $V_{(\mu,1)}$. If $B_u=B_v=w$, every intermediate marked block is $w$: its vector is bounded coordinatewise between equal endpoints. Deleting this block gives an interval in the shape of the remaining content, say $\nu\preceq\mu$. The inverse appends $w$. A grouping between fixed-block elements must send the unique marked occurrence to itself and cannot add any positive unmarked vector, so deletion also reflects order. Lemma 4.1 and heredity apply.

In the growing-block case use strong induction on interval rank and (10). Each $[a,v]$ has rank one less. A suspension shifts homology by one; finite wedges give direct sums, preserving the annihilator. For homotopy, the induction produces wedges of the prescribed top-dimensional spheres: fixed-block intervals are either connected graphs, discrete sets, or simply connected homologically concentrated complexes by homotopy-CM; Section 2.3 gives their wedge models. Suspensions of these wedge models are wedges one dimension higher. The low ranks were treated in Lemma 4.2. Hence each interval satisfies the homotopy-CM criterion. $\square$

**Proposition 4.4 (proved; global pointed theorem).** Suppose $W$ has $k\ge3$ blocks and exactly one block has a marked coordinate equal to one, all others having that coordinate zero. If the distinct unmarked vector types have multiplicities $c_1,\ldots,c_s$, then

```math
\Delta\overline{\mathcal U(W)}\simeq\bigvee^{(k-1)!/\prod_i c_i!}S^{k-3}. \tag{13}
```

In particular a shape of mass $n\ge3$ with $\lambda_j=1$ has a wedge of $(n-1)!/\prod_{i\ne j}\lambda_i!$ spheres of dimension $n-3$ as its whole proper part.

*Proof.* At the global top the marked block always grows when $k\ge2$. The atoms in (10) are indexed by distinct unmarked vector values $b$; the marked block $w+b$ determines $b$, so these atoms are distinct. After that merge the unmarked multiset has one occurrence of $b$ removed. Induction from $k=2$, where there is one augmented sphere, gives a sphere count satisfying $M(c)=\sum_{i:c_i>0}M(c-e_i)$. Counting multiset words by first letter gives $M(c)=(\sum c_i)!/\prod c_i!$. No independence of the unmarked vectors is assumed. $\square$

### 4.3. Five negative finite inputs

**Proposition 4.5 (computer-assisted; integral obstruction certificates).** The following five rank-six intervals have exactly the displayed reduced integral homology; all groups not displayed vanish. Their prescribed dimension is four.

| Shape | Lower endpoint $u$ | Upper endpoint $v$ | $\widetilde H_3$ | $\widetilde H_4$ | Closed size |
|---|---|---|---|---|---:|
| $(4,4)$ | $\hat0$ | $a^2b^2\mid a^2b^2$ | $\mathbb Z/2$ | $0$ | 43 |
| $(4,2,2)$ | $\hat0$ | $a^2bc\mid a^2bc$ | $(\mathbb Z/2)^2$ | $\mathbb Z^4$ | 64 |
| $(2,2,2,2)$ | $\hat0$ | $abcd\mid abcd$ | $(\mathbb Z/2)^6$ | $\mathbb Z^{15}$ | 117 |
| $(8,2)$ | $a\mid a\mid a\mid a\mid a^2\mid a^2\mid b\mid b$ | $a^4b\mid a^4b$ | $\mathbb Z/2$ | $\mathbb Z^6$ | 57 |
| $(15)$ | $1\mid1\mid1\mid2\mid2\mid2\mid3\mid3$ | $7\mid8$ | $\mathbb Z$ | $\mathbb Z^{23}$ | 77 |

Here is a checkable boundary specification on the **unreduced order complexes**, before any dominated-vertex deletion. Boundary ranks include the augmentation $\partial_0:C_0\to\mathbb Z$. Unlisted nonzero Smith factors are units.

| Shape | $(f_0,f_1,f_2,f_3,f_4)$ | $(\operatorname{rank}\partial_0,\ldots,\operatorname{rank}\partial_4)$ over $\mathbb Q$ | Nonunit Smith factors |
|---|---|---|---|
| $(4,4)$ | $(41,307,841,953,379)$ | $(1,40,267,574,379)$ | one $2$ in $\partial_4$ |
| $(4,2,2)$ | $(62,578,1827,2301,995)$ | $(1,61,517,1310,991)$ | two $2$'s in $\partial_4$ |
| $(2,2,2,2)$ | $(115,1325,4682,6312,2856)$ | $(1,114,1211,3471,2841)$ | six $2$'s in $\partial_4$ |
| $(8,2)$ | $(55,513,1645,2112,932)$ | $(1,54,459,1186,926)$ | one $2$ in $\partial_4$ |
| $(15)$ | $(75,924,3522,5056,2406)$ | $(1,74,850,2672,2383)$ | none |

*Certificate criterion.* Enumerate all vector multisets between the endpoints by grouping, enumerate their chains, orient them by increasing rank, and use the alternating vertex-deletion boundary. For a finite free chain complex,

```math
\operatorname{rank}H_i=f_i-\operatorname{rank}\partial_i-\operatorname{rank}\partial_{i+1}. \tag{14}
```

Moreover the torsion in $H_i$ equals the torsion in $\operatorname{coker}\partial_{i+1}$: the quotient of that cokernel by $H_i$ is $\operatorname{im}\partial_i$, a free abelian group, and the resulting short exact sequence splits. Thus these ranks and Smith factors prove the table. For example the last row gives $5056-2672-2383=1$ and $2406-2383=23$. Section 8 describes the independent replay and Appendix B the required certificate files. The author of this manuscript independently regenerated all five element counts and raw face vectors and replayed the core integral Morse certificates. This does not claim a fresh direct Smith reduction of the unreduced boundary matrices.

By the universal coefficient theorem, every row has nonzero homology below top also over $\mathbb F_2$. Thus it obstructs each of the three properties in Theorem A.

### 4.4. Positive finite inputs

**Proposition 4.6 (computer-assisted; all intervals of three positive maxima).** Every strict interval in each of the following posets has the homotopy type of a wedge of spheres in its prescribed top dimension, allowing a contractible complex.

| Shape | Elements | Strict intervals | Supplied shellability certificate |
|---|---:|---:|---|
| $(14)$ | 135 | 5,173 | recursive atom ordering |
| $(7,3)$ | 257 | 8,805 | recursive atom ordering |
| $(3,3,3)$ | 686 | 27,218 | complete facet shelling |
| Total | — | 41,196 | all interval links covered |

*Proof from finite certificates.* Use the independently checkable finite orders of Proposition 6.4, verified directly from the grouping relation and the recursive axioms or facet-intersection criterion. Their verification does not use Theorem A or Proposition 4.6. An RAO implies CL-shellability and hence shellability; the third certificate supplies shellability directly. For any strict interval, choose a chain saturated outside its gap as in Proposition 2.2. Its link is the open-interval complex, so it is shellable and therefore homotopy-CM. Section 2.3 then gives its wedge model, with the separate graph and augmented cases. This proves the assertion for every strict interval without requiring separate fundamental-group certificates. The older homology-and-connectivity route is archival only and is described in `SUPPLEMENT.md`. $\square$

### 4.5. Proof of Theorem A

Delete all simple colours using Lemma 4.3. Every remaining part is at least two. With four or more parts, the core contains $(2,2,2,2)$. With three parts, a largest part at least four gives $(4,2,2)$; otherwise the core lies below $(3,3,3)$. With two parts $a\ge b$, a second part at least four gives $(4,4)$. If $b=2$ or $3$, then $a\ge8$ gives $(8,2)$ and $a\le7$ lies below $(7,3)$. With one part, the alternatives are at most fourteen or containment of $(15)$. The empty core consists of simple colours and gives a partition lattice, which is shellable by the usual merge-minimum labelling; alternatively add simple colours repeatedly starting with the one-element case.

Positive cases now follow from Lemmas 4.1 and 4.3 and Proposition 4.6. Negative cases follow from Lemma 4.1 and Proposition 4.5. Homotopy-CM implies integral CM, and integral CM implies characteristic-two CM by the universal coefficient theorem; the negative list excludes the reverse possibilities in this family. This proves all equivalences.

The five obstructions are containment-minimal. Their maximal proper predecessor cores are, respectively, $(14)$; $(7,2)$ and $(8)$; $(4,3)$; $(3,2,2)$ and $(4,2)$; and $(2,2,2)$. Every such core is positive. This also checks predecessors which retain newly created simple colours. $\square$

## 5. Multiplicity two and the classification away from characteristic two

Put $R=\mathbb Z[1/2]$. The main infinite-family input is independent of the finite computations.

**Theorem 5.1 (proved; all-twos theorem).** For all $m,k\ge0$ and all strict intervals of $V_{(2^m,1^k)}$,

```math
2^m\widetilde H_i(\Delta(u,v);\mathbb Z)=0\quad(i<r(u,v)-2). \tag{15}
```

Consequently these posets are CM over $R$, over $\mathbb Q$, and over every odd-characteristic field. For the whole proper part of $V_{(2^m)}$ the annihilator in (15) can be replaced by $2$.

We prove this through four lemmas. The first retains every additive coincidence; the next two quotient comparisons concern different spaces and must not be conflated.

### 5.1. Groupings with coordinate totals at most two

**Lemma 5.2 (proved; bipartite switches).** Let $W=(w_1,\ldots,w_s)$ be indexed nonzero vectors with every coordinate total at most two. Draw a vertex for each occurrence. A coordinate of total one is a leg; a coordinate twice in one occurrence is a loop; a coordinate once in each of two occurrences is an edge, carrying that coordinate's label. Parallel edges are allowed. Fix indexed target blocks and one assignment $f$ of vertices to them with the prescribed sums. Every other assignment with those sums is obtained by independently switching components which:

1. are bipartite and have no loop or leg;
2. have $f$ constant on each bipartition class;
3. have two distinct values on those two classes.

A switch exchanges these two target values on the entire component.

*Proof.* If $g$ is another assignment, an edge $ab$ imposes equality of multisets

```math
\{f(a),f(b)\}=\{g(a),g(b)\}. \tag{16}
```

A loop or leg forces equality at its vertex. If $f(a)\ne g(a)$, (16) forces $f(b)=g(a)$ and $g(b)=f(a)$ at each neighbour. This propagates along every path, forces alternation, and excludes odd cycles, loops and legs. It also forces the two constant values stated in the lemma. Conversely switching such a component preserves each coordinate's target multiplicities. Coordinates of different components are disjoint, so the choices are independent. A two-vertex switch component consists of two equal vectors. Any larger switch component has at least two vertices in one bipartition class. $\square$

**Lemma 5.3 (proved; reduction of the lower endpoint).** Suppose $W$ satisfies Lemma 5.2 and has $b$ vector types occurring twice and $f$ occurring once. Regard these types as independent colours and put $P_W=V_{(2^b,1^f)}$. Substitution of their actual vectors defines a rank-preserving surjection

```math
q:P_W\longrightarrow\mathcal U(W). \tag{17}
```

For every $W<v$,

```math
\widetilde H_i(\Delta(W,v);\mathbb Z)\cong
\bigoplus_{a\in q^{-1}(v)}\widetilde H_i(\Delta(\hat0,a)_{P_W};\mathbb Z). \tag{18}
```

Every interval on the right has rank $r(W,v)$. If $q^{-1}(v)$ is a singleton, restriction of $q$ on the proper intervals is a homotopy equivalence. In particular the whole proper parts of $P_W$ and $\mathcal U(W)$ are homotopy equivalent, but the posets need not be isomorphic.

*Proof.* No vector can occur three times, since a positive coordinate would then have total at least three. First work in the partition lattice $\Pi_s$ on indexed occurrences. Let $S$ exchange equal occurrences, so $P_W=\Pi_s/S$. For $z>W$, let $F_z$ be all indexed partitions with vector sums $z$, and let $M$ be their meet in $\Pi_s$. Define

```math
C_z=\{p\in P_W:p>\hat0,\ q(p)\le z\}. \tag{19}
```

If $F_z$ is one $S$-orbit, it gives the maximum of $C_z$. Otherwise fix target indices for each grouping and apply Lemma 5.2. Differences consisting only of two-vertex switches are permutations of equal occurrences. Hence there must be a larger switched component. In every grouping, each of its bipartition classes remains internally collapsed: all comparisons with the fixed assignment are whole-component switches. Two vertices in one class therefore belong to the same block in every member of $F_z$, proving $M>\hat0$.

The set $F_z$ is $S$-invariant, so $M$ is fixed by $S$. Any indexed $p$ whose image refines $z$ refines some $\pi\in F_z$, by composing its grouping with a grouping to $z$. Thus $p\vee M\le\pi$. The map $p\mapsto p\vee M$ descends to $C_z$, stays there, and satisfies $p\le p\vee M\ge M$. It contracts $C_z$.

Set $D_v=\{p>\hat0:q(p)<v\}$. Its map to $(W,v)$ has lower fibre (19), so the fibre lemma gives $\Delta D_v\simeq\Delta(W,v)$. The contractible $C_v$ is obtained from $D_v$ by adjoining the incomparable maximal vertices $a\in q^{-1}(v)$ with lower links $\Delta(\hat0,a)$. The relative chain groups of this union split as suspended augmented chains on these links. The long exact sequence therefore gives

```math
\widetilde H_i(D_v)\cong H_{i+1}(C_v,D_v)
\cong\bigoplus_a\widetilde H_i(\hat0,a), \tag{20}
```

with **no** shift between the two outside groups. If the upper lift is unique, $D_v=(\hat0,a)$, proving the homotopy assertion. The global top has a unique lift. Rank one has a unique one-merge lift as well: the signed change $e_{x+y}-e_x-e_y$ determines its merged pair type, because the sum has strictly larger mass than each summand. Thus the augmented degree $-1$ statement also holds. $\square$

If $u>\hat0$ in $V_{(2^m)}$, its number $b$ of doubled block types is strictly less than $m$. Indeed $b=m$ would require at least $2m$ nonzero blocks in content of total mass $2m$, forcing all blocks to be singleton units and $u=\hat0$. This supplies the induction decrease for arbitrary non-bottom lower endpoints.

### 5.2. Squarefree upper endpoints: a quotient of a product

**Lemma 5.4 (proved; first quotient comparison).** Let $v$ be an upper endpoint in $V_{(2^m)}$ whose blocks are all squarefree. Index these blocks as subsets $B_1,\ldots,B_t$ of the colour set. Let

```math
L=\prod_{j=1}^t\Pi(B_j), \tag{21}
```

and let $H$ exchange equal $B_j$ slots. Then $H\cong(C_2)^h$ for some $h\le m$, and

```math
|\Delta(\bar L)|/H\simeq |\Delta(\hat0,v)|. \tag{22}
```

For a strict interval its below-top integral homology is annihilated by $2^h$.

*Proof of the comparison.* Taking the multiset union of the independent partitions of the slots defines $q:L\to[\hat0,v]$. Equal slots occur only in pairs; a pair uses both occurrences of each colour in its support, so different equal pairs have disjoint supports. This proves the group assertion.

For $z\in(\hat0,v)$ let $T_z=\{p\in\bar L:q(p)\ge z\}$. Every $p\in T_z$ lies above a lift of $z$, since a grouping from $z$ to $q(p)$ can be assigned to the slots of $p$. Let $J$ be the join of all lifts of $z$ in $L$. It is $H$-fixed. If $J<\hat1$, the map $p\mapsto p\wedge J$ is $H$-equivariant and contracts $T_z$ to $J$. It stays above some lift of $z$, hence stays above bottom. Thus $|\Delta T_z|/H$ is contractible.

Suppose $J=\hat1$. Draw the edge-labelled graphs of the blocks of $z$ and $v$, each colour joining the two blocks in which it occurs. A lift assigns vertices of the first graph to vertices of the second, respecting the endpoint set of every labelled edge. Lemma 5.2 applies. An ambiguous component must be mapped onto just two target vertices, and all its edges lie in their parallel-edge bundle.

Joining lifts cannot combine edges from different connected components of the graph of $z$: every part in every lift uses the incident edges of a single vertex, and transitive closure of such identifications stays inside a component. Hence $J=\hat1$ forces all edges at a target vertex to come from a single component of the graph of $z$. Connectivity then implies this for all edges of a target component.

If a target component has at least three vertices, the assignment of its source component is unique; otherwise a switch would map it to only two targets. Its unique lift must already be the local top. A two-vertex target component consists of a pair of equal slots. Its source component has at most two assignments, exchanged by that factor swap. The resulting lifts are either a single local top, or distinct $a_i,b_i$ with $a_i\vee b_i=\hat1_i$. These choices are independent over target components. Since $z<v$, at least one ambiguous component occurs; if all local lifts were top, $z$ would equal $v$.

Here is the local product explicitly. For a connected component $C$ of the target graph, let $L_C=\prod_{j\in C}\Pi(B_j)$. The slots in different components have disjoint colour supports. Thus $L=\prod_C L_C$, lifts are products of local lifts, and lying above a lift is a coordinatewise condition. A component with a unique lift contributes the singleton $\{\hat1_C\}$. Index the ambiguous components by $1,\ldots,k$ and put

```math
U_i=[a_i,\hat1_i]\cup[b_i,\hat1_i],\qquad E_i=\{a_i,b_i,\hat1_i\},\quad a_i<\hat1_i>b_i.
```

After suppressing the singleton factors, we have the equality of posets

```math
T_z=\left(\prod_{i=1}^k U_i\right)\setminus\{(\hat1_1,\ldots,\hat1_k)\}.
```

The bottom of $L$ is already absent because every element lies above a lift of $z>\hat0$. Define $\rho_i(\hat1_i)=\hat1_i$; for $p<\hat1_i$, set $\rho_i(p)=a_i$ or $b_i$ according to which lies below $p$. Exactly one does: both would imply $a_i\vee b_i\le p<\hat1_i$. If $p\le q<\hat1_i$, they lie above the same lift, so $\rho_i$ is order-preserving. Also $\rho_i(p)\le p$ and $\rho_i$ fixes $E_i$. The slot exchange swaps $a_i,b_i$ and commutes with $\rho_i$.

The product $\rho=\prod_i\rho_i$ is therefore an $H$-equivariant order retraction, pointwise below the identity. It restricts after deleting the global top: a non-top coordinate stays non-top. The comparison homotopy is equivariant, so this is also a homotopy retraction on quotient realizations. Regard $a_i,b_i$ as the two endpoints of an interval and $\hat1_i$ as its whole edge. Then $\prod_i E_i$ is exactly the nonempty face poset of a $k$-cube; deleting its maximum leaves its nonempty proper faces. Here $k\ge1$ since $z<v$. The independent equal-slot swaps induce all coordinate reflections, and the other factors of $H$ act trivially on this retract. Its quotient is contractible: writing the cube as $[-1,1]^k$, absolute values identify its boundary quotient with

```math
\{t\in[0,1]^k:\max_i t_i=1\}, \tag{23}
```

which is homeomorphic to the closed $(k-1)$-simplex by $t\mapsto t/\sum_i t_i$ (inverse $s\mapsto s/\max_i s_i$). This includes $k=1$, when the quotient is a point. Thus $|\Delta T_z|/H$ is contractible also in the join-top case.

To use these fibres correctly, take the face poset of the quotient cell complex $|\Delta\bar L|/H$. The action preserves ranks, so a stabilizer of a simplex fixes its vertices, and distinct faces of that simplex cannot be identified: their rank sets differ. Thus these are regular cells. Send a chain orbit to $q(\min\text{ chain})$ in $(\hat0,v)^{\mathrm{op}}$. This is order-preserving, and its lower fibre over $z$ is exactly the face poset of $|\Delta T_z|/H$. The fibre lemma and barycentric subdivision prove (22). This argument concerns chain orbits, not chains of $L/H$. Rank-one intervals have empty complexes on both sides. $\square$

*Proof of the annihilator.* A product of partition lattices has a shellable proper part of dimension

```math
\sum_j(|B_j|-1)-2=2m-t-2=r(\hat0,v)-2. \tag{24}
```

For example, order the slots, use the usual block-minimum edge label within a slot and prepend the slot number. Each interval's increasing chain first completes its earliest slot, giving an EL-labelling of the product. Thus its integral homology vanishes below (24).

Here and below transfer means the following **integral chain norm**. For a finite rank-preserving action, quotient cellular chains are the coinvariants of the oriented chain groups, the orientation being increasing rank. The map

```math
N:C_{\ast}(X/G;\mathbb Z)\longrightarrow C_{\ast}(X;\mathbb Z),\qquad [c]\longmapsto\sum_{g\in G}gc \tag{25}
```

is well defined and commutes with boundaries; projection satisfies $\pi N=|G|\operatorname{id}$. Fixed cells are counted with their stabilizer multiplicities. If $e$ annihilates $H_i(X)$, then $e|G|$ annihilates $H_i(X/G)$. Apply this with the source lower homology zero and $G=H$. Together with (22) it proves the assertion. $\square$

### 5.3. A together-marked upper endpoint: the second quotient comparison

**Lemma 5.5 (proved).** Choose one doubled colour $x$ in $V_{(2^m)}$ and an upper endpoint $v$ in which both copies of $x$ lie in the same block. Split $x$ into two simple colours $x_1,x_2$, let $v'$ be the unique lift, and let $\tau$ exchange these simple colours. The canonical recolouring map

```math
\phi:|\Delta(\hat0,v')|/\langle\tau\rangle\longrightarrow |\Delta(\hat0,v)| \tag{26}
```

induces an isomorphism on integral reduced homology in every degree.

*Proof.* We induct on $m$, independently of the desired CM assertion. Rank at most two is immediate: the proper complex is empty or a discrete set, and its vertex orbits are exactly the target vertices. If the upper marked block is exactly $xx$, its only possible marked refinements are $x\mid x$ and $xx$; in the split source they are $x_1\mid x_2$ and $x_1x_2$. Other blocks are independent because they have zero $x$-content. The source and target intervals are isomorphic and the involution fixes every source element. This includes the case with no other doubled colour. We may therefore assume rank at least three and that the upper marked block contains an unmarked colour.

We give the deletion and attaching maps explicitly. Write the other colours as $a_i$, each occurring twice, and leave all unspecified units as singleton blocks. Double detachment removes all marked units from their blocks, retains each nonzero unmarked residual as a block, and adjoins two marked singleton units. In the split source it detaches $x_1$ and $x_2$ separately. As in (11), composing grouping witnesses proves monotonicity, idempotence, and $d_2(z)\le z$. The elements other than bottom mapped to bottom are precisely:

| Target element | Nontrivial blocks | Rank |
|---|---|---:|
| $\alpha$ | $xx$ | 1 |
| $a_i^{\ast}$ | $xa_i$ | 1 |
| $t_i$ | $xxa_i$ | 2 |
| $c_{ij}$ | $xa_i\mid xa_j$ | 2 |

Only elements below $v$ are included, and $i\le j$ in the last row. Completeness follows because each nonzero residual of a detached marked block must be a single original unit; there are at most two marked blocks. In the source, $\alpha$ and $t_i$ are fixed, the mixed atoms occur in exchanged pairs, and the separated elements are $x_1a_i\mid x_2a_j$. For $i\ne j$ these occur in exchanged pairs; for $i=j$ the element is fixed, although its upper link can have a nontrivial action.

Delete all the listed exceptional vertices. The resulting complex $D_0$ contracts by double detachment to $d_2(v)$; this is strictly between the endpoints. Indeed detachment removes at most two merges, while the original rank is at least three, and the marked block grows. In the source the contraction is equivariant, so its quotient is also contractible. The recolouring map takes source deletion to target deletion and commutes with detachment.

Next restore the rank-two exceptional vertices, but not the atoms. Call the resulting deletion $D_1$. Each restored vertex is minimal there and its upper link is wholly in $D_0$. Collapsing $D_0$ therefore gives one suspended upper-link summand for each $t_i$ and $c_{ij}$, with the source summands taken in their actual $\tau$-orbits.

Restore $\alpha$ and continue to omit all mixed atoms; call the complexes $B$ in the target and $\widetilde B$ in the source. To understand this restoration, let $L_\alpha=\Delta(\alpha,v)$. In that interval all $x$-coordinates are $0$ or $2$. Divide the $x$-coordinate by two throughout: $xx$ becomes a uniquely marked initial unit, with all other initial blocks unmarked. This substitution preserves and reflects groupings. The marked block grows at $v$, so Lemma 4.2 applies literally. Deleting its marked atoms $t_i$ leaves a nonempty contractible subcomplex $J$, by Lemma 4.2; the link rank is at least two. Moreover $J=L_\alpha\cap D_0$. The attaching map of the $\alpha$-cone, after collapsing $D_0$, is

```math
L_\alpha\longrightarrow L_\alpha/J
=\bigvee_i\Sigma\Delta(t_i,v). \tag{27}
```

It is a homotopy equivalence and hits no separated summand, since $\alpha$ cannot refine a partition in which the marked occurrences are separated. Its mapping cone is contractible, so the together-marked summands cancel. The same statement holds in the split source; on every element above $\alpha$ the two simple colours are already together, and recolouring is an isomorphism there. More explicitly, write $\widetilde L_\alpha,\widetilde J$ for the corresponding source link and deletion. Recolouring restricts to an isomorphism $f_\alpha:(\widetilde L_\alpha,\widetilde J)\to(L_\alpha,J)$, and $\tau$ fixes every simplex of the source link. The cancellation uses the commuting square

```math
\begin{array}{ccc}
\widetilde L_\alpha & \xrightarrow{\ q_P\ } & \widetilde L_\alpha/\widetilde J \\
\downarrow f_\alpha & & \downarrow \bar f_\alpha \\
L_\alpha & \xrightarrow{\ q_Q\ } & L_\alpha/J .
\end{array}
```

Here $q_P,q_Q$ collapse the indicated contractible subcomplexes, and $\bar f_\alpha$ is induced by $f_\alpha$. Collapsing $D_0$ and its source analogue sends the $\alpha$-attaching maps to exactly these quotient maps. Both maps are homotopy equivalences, so their mapping cones are contractible. The source cone and its contraction carry the trivial $\tau$-action. Collapsing these cones removes exactly the together-marked summands, leaves the separated summands intact, and commutes with recolouring on the quotient complexes. The earlier double-detachment contraction is itself equivariant. Thus the entire cancellation is compatible with passing to the actual quotient space, including fixed cells.

For upper links write $L_s^Q$ in the target and $L_s^P$ in the split source. We have obtained homotopy equivalences, compatible with the induced homology maps,

```math
B\simeq\bigvee_{i\le j}\Sigma L_{c_{ij}}^Q,\qquad
\widetilde B/\tau\simeq
\bigvee_{i<j}\Sigma L_{c_{ij}}^P\ \vee\ \bigvee_i\Sigma(L_{c_{ii}}^P/\tau). \tag{28}
```

Now restore the mixed atoms. These are incomparable, so relative chains split into the suspended augmented chains of their upper links. In the source a mixed-atom orbit is free and has exactly one chosen representative. Thus

```math
H_j(Z,B)\cong\bigoplus_i\widetilde H_{j-1}(L_{a_i^{\ast}}^Q),\qquad
H_j(Y,\widetilde B/\tau)\cong\bigoplus_i\widetilde H_{j-1}(L_{a_i^{\ast}}^P), \tag{29}
```

where $Z=|\Delta(\hat0,v)|$ and $Y=|\Delta(\hat0,v')|/\tau$. Put $A=\widetilde B/\tau$ and $f_B=\phi|_A$. The recolouring map is a map of pairs $(Y,A)\to(Z,B)$, and naturality gives the commuting diagram with exact rows

```math
\begin{array}{ccccccccc}
H_{j+1}(Y,A)&\longrightarrow&\widetilde H_j(A)&\longrightarrow&\widetilde H_j(Y)&\longrightarrow&H_j(Y,A)&\longrightarrow&\widetilde H_{j-1}(A)\\
\downarrow\phi_{\rm rel}& &\downarrow(f_B)_\ast & &\downarrow\phi_\ast & &\downarrow\phi_{\rm rel}& &\downarrow(f_B)_\ast \\
H_{j+1}(Z,B)&\longrightarrow&\widetilde H_j(B)&\longrightarrow&\widetilde H_j(Z)&\longrightarrow&H_j(Z,B)&\longrightarrow&\widetilde H_{j-1}(B).
\end{array}
```

All groups here have integer coefficients. To identify the relative vertical maps, orient every simplex by increasing rank. A simplex outside $B$ starts at one omitted mixed atom; deleting that atom is the only boundary face lying in $B$. Modulo $B$ its chain is therefore the suspended augmented upper-link chain. In the source quotient, the two possible mixed atoms are exchanged freely, so choosing one representative identifies that whole relative summand with its full upper-link chains, without a stabilizer multiplier. Recolouring preserves ranks and sends this representative to the indicated target mixed atom, hence the induced relative map is exactly the direct sum of the suspended link maps in (29). On $A$ and $B$, the commuting quotient square above identifies $(f_B)_\ast $ with the separated-link maps in (28). These descriptions give the actual vertical maps, not merely equality of group dimensions.

It remains to check each link comparison in (28)–(29).

* At $a_i^{\ast}$, the target's distinguished graph component has vertices $xa_i,x,a_i$ and two edges, for $x$ and $a_i$. The split source treats these as three independent types and has abstract type $V_{(2^{m-2},1^3)}$. Its types really are independent: coefficients of the block containing $x_1$ and of the remaining $x_2$ are read off from those simple coordinates, then the remaining $a_i$ coefficient is determined. A nontrivial switch in the target component sends the two $x$ occurrences to different upper blocks. This is excluded by the hypothesis on $v$, so the abstract upper lift is unique. Lemma 5.3 identifies the restricted link map itself as a homotopy equivalence.
* At $c_{ij}$ with $i\ne j$, the analogous component is the path on $a_i,xa_i,xa_j,a_j$, with edges labelled $a_i,x,a_j$. The abstract split-source type is $V_{(2^{m-3},1^4)}$. The simple coordinates again make substitution injective on the independent types. A switch would separate the $x$ occurrences at the upper endpoint. Thus the same unique-lift argument applies. This case exists only when $m\ge3$.
* At $c_{ii}$, the two blocks $x_1a_i,x_2a_i$ are independent simple units in the source. In the target they become two equal units $xa_i$. Their supports are disjoint from the other initial vectors. Regard this repeated vector as a new colour. There are now $m-1$ doubled types rather than $m$, and the two new units are together at the transformed upper endpoint. This is precisely the smaller instance of (26), so induction supplies its integral homology isomorphism.

The first bullet exists only for $m\ge2$; nonexistent configurations are omitted, not interpreted with negative numbers of colours. All source and target ranks agree because substitution preserves the number of blocks.

Consequently (26) induces isomorphisms on the deletion homology in (28) and on the relative groups in (29). The long exact sequences of the pairs, with the maps just described, imply an isomorphism on total homology. This closes the induction. The treatment of the fixed block $xx$ and of ranks at most two is necessary: without it the claimed contractible deletion can be empty. $\square$

### 5.4. Proof of Theorem 5.1

Induct on $m$, proving the pure case and then adjoining any number of simple colours by Lemma 4.3. At $m=0$ these are ordinary partition lattices; the rank-zero convention and the merge-minimum EL-labelling give integral vanishing below top.

Consider $[u,v]\subseteq V_{(2^m)}$. If $u>\hat0$, Lemma 5.3 expresses its reduced integral homology as a direct sum of homologies of intervals of equal rank in $V_{(2^b,1^f)}$ with $b<m$. The induction hypothesis gives annihilator $2^b$, hence $2^m$.

If $u=\hat0$ and all blocks of $v$ are squarefree, Lemma 5.4 applies and gives an annihilator dividing $2^m$. Otherwise some doubled colour is together in a block of $v$. Split it and use Lemma 5.5. The source interval lies in $V_{(2^{m-1},1,1)}$ and its below-top groups are annihilated by $2^{m-1}$. The norm (25) for the involution then annihilates quotient homology by $2^m$; the homology isomorphism (26) transfers that conclusion to the target.

These cases exhaust all intervals. For the subsequent simple-colour induction, a fixed marked block leaves content with at most $m$ doubled colours. The already proved cases with fewer doubled colours and containment in the pure case handle that content; (10) preserves the same annihilator. Thus adjoining simple colours is not circular.

Finite below-top integral homology annihilated by a power of two vanishes after localizing at two. Over an odd-characteristic field both its tensor and Tor contributions vanish, by the universal coefficient theorem. The same is true over $\mathbb Q$. At top degree the integral homology is free.

For the whole proper part of $V_{(2^m)}$, the split source has simple colours and is integrally a wedge of top spheres by Proposition 4.4, with the augmented cases treated separately. Its lower homology is zero, so a single application of the involution norm gives the sharper annihilator $2$. The argument does **not** prove that every interval has exponent at most two. $\square$

### 5.5. The finite inputs away from two

**Proposition 5.6 (computer-assisted; positive finite maxima).** Every strict interval in the following five posets has zero below-top homology over $\mathbb Z[1/2]$.

| Shape | Elements | Strict intervals | Below-top free integral homology | Nonunit elementary divisors occurring below top |
|---|---:|---:|---|---|
| $(14)$ | 135 | 5,173 | none | none |
| $(8,3)$ | 401 | 19,377 | none | $2$ only |
| $(3,3,3)$ | 686 | 27,218 | none | none |
| $(4,4)$ | 109 | 1,808 | none | $2$ only |
| $(4,2,2)$ | 269 | 5,946 | none | $2$ only |
| Total | — | 59,522 | none | — |

The shellability certificates supply the two integral positive bases, while the supplementary integral replay covers all 27,131 intervals in the three additional maxima. Together they cover all 59,522 strict intervals in the table. An odd-prime modular computation alone would certify only rational vanishing and that prime's vanishing, not all odd characteristics. Section 8 specifies the complete integral replay route; historical implementation comparisons are supplementary provenance.

**Proposition 5.7 (computer-assisted except for the explicit two-hexagon proof below; negative finite inputs).** These intervals have the following reduced integral homology, with no other groups and no torsion:

| Shape | Interval | Top dimension | Below-top group | Top group | Reduced Euler characteristic |
|---|---|---:|---|---|---:|
| $(15)$ | Proposition 4.5 | 4 | $H_3=\mathbb Z$ | $\mathbb Z^{23}$ | 22 |
| $(9,2)$ | (30) below | 1 | $\widetilde H_0=\mathbb Z$ | $\mathbb Z^2$ | $-1$ |
| $(5,4)$ | whole proper part | 6 | $H_5=\mathbb Z$ | $\mathbb Z^{14}$ | 13 |
| $(5,2,2)$ | whole proper part | 6 | $H_5=\mathbb Z^6$ | $\mathbb Z^{84}$ | 78 |
| $(4,3,2)$ | whole proper part | 6 | $H_5=\mathbb Z$ | $\mathbb Z^{143}$ | 142 |
| $(3,2,2,2)$ | whole proper part | 6 | $H_5=\mathbb Z^9$ | $\mathbb Z^{840}$ | 831 |

Each free group below top survives over every field. The current checker reconstructs and contracts the full integral Morse complex, then asserts the complete homology dictionary for each row, including the top free rank and the absence of every other group. This is stronger than checking a single nonvanishing witness. Historical intermediate reductions are recorded only in `SUPPLEMENT.md`; they are not intermediate outputs of the current checker.

Here is the promised direct proof for $(9,2)$. Take

```math
u=a\mid a^2\mid a^2\mid a^3\mid b\mid ab,
\qquad v=a^4\mid a^2b\mid a^3b. \tag{30}
```

The $b$-free target is obtained either as $a+a^3$ or as $a^2+a^2$; its remaining groupings are then forced. Up to exchanging equal occurrences there are exactly two **pair-type** groupings:

```math
(a+a^3,\ a^2+b,\ a^2+ab),\qquad
(a^2+a^2,\ a+ab,\ a^3+b). \tag{31}
```

Each gives the Boolean lattice on three independent merges. To check that their proper parts are disjoint and have no crossing edges, list the six partial nonempty proper subsets of merges in each row. The following cyclic lists are distinct:

| First hexagon | Second hexagon |
|---|---|
| $a^4\mid a^2\mid a^2\mid b\mid ab$ | $a\mid a^3\mid a^4\mid b\mid ab$ |
| $a^4\mid a^2b\mid a^2\mid ab$ | $a^4\mid a^3\mid b\mid a^2b$ |
| $a\mid a^2\mid a^3\mid a^2b\mid ab$ | $a^2\mid a^2\mid a^3\mid b\mid a^2b$ |
| $a\mid a^3\mid a^2b\mid a^3b$ | $a^2\mid a^2\mid a^2b\mid a^3b$ |
| $a\mid a^2\mid a^3\mid b\mid a^3b$ | $a\mid a^2\mid a^2\mid ab\mid a^3b$ |
| $a^4\mid a^3b\mid a^2\mid b$ | $a^4\mid a\mid ab\mid a^3b$ |

Any chain inside the interval composes to one of (31), so no extra vertex or crossing edge is possible. Thus $\Delta(u,v)=S^1\sqcup S^1$, with $f=(12,12)$ and augmented boundary ranks $(1,10)$. No computation is needed for this obstruction.

### 5.6. Proof of Theorem B

Delete the simple colours. A core with at least four parts either has a part at least three, and therefore contains $(3,2,2,2)$, or is all twos. With three parts, a largest part at least five contains $(5,2,2)$; a largest part four either gives exactly $(4,2,2)$ or contains $(4,3,2)$; otherwise the core is below $(3,3,3)$. With two parts, a second part at least four gives $(4,4)$ itself or contains $(5,4)$. If the second part is two or three, the first is at most eight or at least nine, giving respectively containment in $(8,3)$ or containment of $(9,2)$. With one part the dividing point is fourteen/fifteen. The empty core is already positive.

Apply Theorem 5.1 to the infinite all-twos family, Proposition 5.6 to the other positive maxima, and Lemmas 4.1 and 4.3 to propagate. Proposition 5.7 excludes every remaining shape over every field. This proves the statement uniformly in the field, not just prime by prime in a tested range. The same case distinction verifies minimality of the six forbidden shapes by checking their proper predecessors against the positive list. $\square$

## 6. Shellability and CL-shellability

The ordinary-shellability argument cannot be replaced by an RAO argument: one positive maximum has no RAO in either direction.

### 6.1. Preservation of recursive atom orderings

**Theorem 6.1 (proved).** Adjoining a simple colour preserves and reflects RAO, hence CL-shellability.

*Proof.* Reflection follows from Lemma 4.1 and Proposition 2.2. Assume $V_\mu$ is CL-shellable, and consider an arbitrary interval $P=[u,v]$ after adjoining a simple colour. Use $w,B_z,d$ from Lemma 4.2. If the marked block stays fixed, delete it and use containment heredity.

Otherwise set $q=d(v)$ and $Q=[u,q]$. These are exactly the fixed-block elements of $P$: if $t\le z$ fixes $w$, then $t=d(t)\le d(z)$, so $d(z)$ is the greatest fixed-block element below $z$. Deleting $w$ identifies $Q$ with an interval in a contained shape, so $Q$ admits an RAO. Call atoms fixing $w$ unmarked and the others marked. The unmarked atoms are exactly the atoms of $Q$.

We prove a strengthened assertion by induction on the rank of $P$: **every chosen recursive ordering system on $Q$ extends to one on $P$**, placing unmarked atoms first in the chosen order and then marked atoms in any order. Rank at most one is immediate.

First check the second RAO axiom at the parent. For two unmarked atoms below $y$, both lie below $d(y)$; the witness supplied by the chosen RAO of $Q$ is a witness in $P$. If the later atom $a_j$ is marked and another atom also lies below $y$, then $y$ has rank at least two above $u$. Choose $a_j\lessdot z\le y$. Relative to the parent's original marked block, $z$ is nonfixed and has rank two. Detachment lowers its rank by one, so $d(z)$ is an unmarked atom below $z$. It precedes $a_j$ and supplies the required witness.

Now check recursive prefixes. If $a_j$ is unmarked, all earlier atoms are unmarked. A marked cover $z$ of $a_j$ has $d(z)=a_j$; hence it cannot lie above a distinct earlier unmarked atom. The required child prefix in $[a_j,v]$ therefore consists exactly of the fixed-block covers prescribed by the recursive order in $[a_j,q]$. The strengthened induction lifts that chosen child order with its prefix intact.

If $a_j$ is marked, every cover $z$ of it lies above the earlier unmarked atom $d(z)$. Thus the required child prefix is the entire set of child atoms, which imposes no restriction on their relative order. Rank induction gives an RAO on that child interval, using its own marked initial block. The parent's use of $w$ and the child's new marked block are compatible precisely because the parent imposed no further restriction.

This proves both RAO axioms and the strengthened assertion. It also proves the result on all intervals, completing the induction. $\square$

### 6.2. Preservation of ordinary shellability

**Lemma 6.2 (proved; cone insertion).** Let $K$ be a pure shellable $d$-complex, and let $L\subseteq K$ be a pure shellable $(d-1)$-complex. For a new vertex $z$, the complex $K\cup(z\ast L)$ is shellable.

*Proof.* Shell $K$ first, then append $z\ast F$ as $F$ runs through a shelling of $L$. The new facet meets $K$ in its whole base $F$, a ridge. Its intersections with earlier cone facets are cones over the earlier intersections in $L$, and hence also generated by ridges. No facet of $K$ disappears, since new facets contain $z$. Thus the resulting intersection is pure of codimension one. This also covers $d=0$, with an empty base. $\square$

**Theorem 6.3 (proved).** Adjoining a simple colour preserves and reflects shellability.

*Proof.* Reflection is interval heredity. Assume $V_\mu$ shellable and prove every interval after adjoining a simple colour shellable by strong rank induction. The fixed-block case is deletion and containment as before. In a growing-block interval $P=[u,v]$ of rank $r\ge2$, $q=d(v)$ is a coatom. Start with

```math
K_0=\Delta((u,q]), \tag{32}
```

a cone over the proper-part complex of the fixed-block interval $[u,q]$. That interval is shellable by heredity, so $K_0$ is pure shellable of dimension $r-2$.

Insert all remaining proper vertices $z$, those with $B_z\ne w$, in decreasing rank. Vertices of the same rank are incomparable and their order is immaterial. When $z$ is inserted, its old lower vertices are exactly the fixed-block elements $(u,d(z)]$: all nonfixed lower vertices have smaller rank and have not been inserted. Its upper vertices $(z,v)$ have all been inserted, since growth of the marked block persists upward. Consequently the attaching link is exactly

```math
L_z=\Delta((u,d(z)])\ast \Delta((z,v)). \tag{33}
```

The first factor is a shellable cone on a fixed-block interval, or $\{\varnothing\}$ when $d(z)=u$. The second is shellable by rank induction. Joins of shellable complexes are shellable: order the facet pairs lexicographically in two shelling orders, and check ridge intersections in the factor that changes. If $z$ has rank $k$ above $u$, then $d(z)$ has rank $k-1$, and

```math
\dim L_z=(k-2)+(r-k-2)+1=r-3. \tag{34}
```

Lemma 6.2 therefore applies at every insertion. The final complex is $\Delta(u,v)$. Rank one and the augmented endpoints are immediate. $\square$

### 6.3. Finite shelling and recursive-order inputs

**Proposition 6.4 (computer-assisted; finite decisions).** The following assertions have finite certificates.

| Shape | Elements | Strict intervals | RAO | RCO | Ordinary shelling |
|---|---:|---:|:---:|:---:|:---:|
| $(14)$ | 135 | 5,173 | yes | no | yes |
| $(7,3)$ | 257 | 8,805 | yes | yes | yes |
| $(3,3,3)$ | 686 | 27,218 | no | no | yes |
| $(3,3,2)$ | 300 | 7,069 | yes | yes | yes |

The positive forward recursive certificates for $(14),(7,3),(3,3,2)$ have respectively $596,814,697$ records. One-colour certificates at $11,12,13$ have $102,208,379$ forward records, and positive dual certificates exist at each of those three sizes. The dual rejection at $(14)$ has $87$ failed states and $377$ failed prefix sets.

For the forward rejection at $(3,3,3)$, the certificate has $550$ failed states and $8,898$ failed prefix sets. For a dual rejection it suffices to take

```math
[\hat0,\ abc\mid a^2b^2c^2], \tag{35}
```

a $274$-element interval of rank seven. Its dual rejection has $118$ failed states and $1,221$ failed prefix sets. A smaller reported witness is archival context in `SUPPLEMENT.md`; no minimality assertion is made.

The proper-part complex for $(3,3,3)$ has dimension six and $482,598$ facets. The supplied complete facet order has restriction-size counts

```math
(1,677,21766,131602,214767,101594,12001,190), \tag{36}
```

whose sum is $482,598$. The complex has $4,994,304$ faces including the empty face. The theorem needs only this complete shelling of the whole complex; historical alternative shellings are described in `SUPPLEMENT.md`.

Here are the verification criteria, including how a negative result is a certificate rather than a failed search.

For an RAO search use states $(x,F)$, with $F$ a specified subset of the atoms of $[x,v]$ required to occur first. The top $v$ and orientation are part of the certificate header. For a chosen prefix set $S$, put

```math
E_S=\bigcup_{b\in S}\uparrow b,\qquad B(a,S)=\operatorname{Cov}(a)\cap E_S. \tag{37}
```

Appending $a$ is permitted exactly when it respects the $F$ prefix, its child state $(a,B(a,S))$ is feasible, and

```math
\uparrow a\cap E_S\ \subseteq\ \bigcup_{z\in B(a,S)}\uparrow z. \tag{38}
```

Condition (38) is the second RAO axiom: each common upper bound of $a$ and an earlier atom must lie above a cover of $a$ which itself lies above an earlier atom. The child state is exactly the first axiom. Future conditions depend on the chosen set $S$, not its internal order.

A positive certificate supplies an atom order for each state and child references. A checker recomputes the cover relation, the prefix requirements, (38), and every child condition. Ranks strictly decrease in child references.

A negative certificate supplies a family $D$ of failed prefix sets for each failed state. It must contain the empty prefix but not the complete atom set. For every $S\in D$ and every eligible next atom $a$, the checker verifies one of three reasons: (38) fails; the child state is certified failed; or $S\cup\{a\}\in D$. Induction first on remaining interval rank and then on the number of remaining atoms proves that no complete order exists. This proves nonexistence of **any** RAO. An interrupted search or failure of a heuristic order has no such implication.

For a facet order, check that every facet is a saturated chain, none repeats, and their count equals an independent maximal-chain count. For each facet $F$ after the first define

```math
R(F)=\{z\in F:F\setminus\{z\}\text{ is already in the preceding complex}\}. \tag{39}
```

The intersection with the preceding complex is generated by ridges if and only if $R(F)$ itself is a new face. Indeed an old face $G\subseteq F$ is in none of the old ridges exactly when it contains every vertex of $R(F)$; such an old $G$ exists exactly when $R(F)$ is old. This also rejects a disjoint positive-dimensional facet, for then $R(F)=\varnothing$ is already old. The complete face-by-face tests establish shellability.

The supplementary recursive checker reconstructs the order by occurrence packing independently of the search program. Section 8 distinguishes this replay from reuse of the archived integral engine.

### 6.4. Proof of Theorem C and the directional distinction

The positive shellability bases are $(14),(7,3),(3,3,3)$ by Proposition 6.4. Their contained shapes are shellable by Lemma 4.1 and heredity, and arbitrary simple colours are allowed by Theorem 6.3. Conversely pure shellability implies integral CM, so Theorem A excludes every other shape.

For CL, use the positive bases $(14),(7,3),(3,3,2)$ and Theorem 6.1. Among the CM cores only $(3,3,3)$ lies outside their downward closure. Its forward rejection in Proposition 6.4 excludes it and every containing shape. Its dual rejection excludes the dual direction as well. Thus every $(3,3,3,1^k)$ is shellable but CL-shellable in neither direction, and therefore EL-shellable in neither direction. $\square$

For clarity, the certified one-colour statements are:

| $n$ | Elements | CL | Dual CL |
|---:|---:|:---:|:---:|
| 11 | 56 | yes | yes |
| 12 | 77 | yes | yes |
| 13 | 101 | yes | yes |
| 14 | 135 | yes | no |

There is a complete dual CL classification for cores with no simple colours: the positive maxima are $(13),(7,3),(3,3,2)$. The positives follow from RCO certificates and the negatives from Theorem A and the two dual obstructions $(14)$ and $(3,3,3)$. Three further RCO certificates, at $(13,1),(7,3,1),(3,3,2,1)$, extend this statement to shapes with at most one simple colour; their element/record counts are $373/2500$, $1097/7992$, and $1311/6594$. These are additional computer-assisted results, not a proof of general RCO preservation. Sufficiency with arbitrarily many simple colours remains open here.

## 7. Consequences, examples, and small shapes

**Corollary 7.1 (computer-assisted).** For the integer-partition refinement poset $V_{(n)}$, $n\ge1$, CM over any field, integral CM, homotopy-CM, shellability and forward CL-shellability are equivalent to $n\le14$. Dual CL-shellability is equivalent to $n\le13$.

*Proof.* Apply Theorems A–C and the one-colour dual certificates. Containment propagates the failures at $15$ and the dual failure at $14$ to larger $n$. $\square$

This says nothing comparable about global cleanliness: for every $n\ge3$, $2\mid1^{n-2}$ is the minimum of the whole proper part. Any non-bottom partition has a block of size at least two, to which its $2$ can be assigned. Thus the whole proper part is a cone even when the poset is not CM.

**Proposition 7.2 (computer-assisted for $(8,2)$; proved for $(4,4,1)$).** The whole proper parts at $(8,2)$ and $(4,4,1)$ are wedges of top-dimensional spheres, although neither poset is CM over $\mathbb Z$.

For $(4,4,1)$, Proposition 4.4 gives exactly $8!/(4!4!)=70$ spheres of dimension six, and Lemma 4.1 embeds the bad interval of Proposition 4.5. For $(8,2)$ the finite whole-complex calculation gives $\widetilde H_7=\mathbb Z^9$ and no other homology, together with a simple-connectivity certificate; hence its proper part is a wedge of nine $7$-spheres. This is a separate finite global input (Appendix B), and its bad rank-six interval is the fourth row of Proposition 4.5. Neither conclusion about global wedges implies CM. The general two-colour wedge theorem is unnecessary for these examples.

The equivalence of rational and odd-characteristic CM in Theorem B is particular to this family. For example $(4,4)$ is CM over $\mathbb Q$ and every odd-characteristic field but not over $\mathbb Z$ or $\mathbb F_2$. In that poset the whole proper part has $\widetilde H_4=\mathbb Z/2$ and $\widetilde H_5=\mathbb Z^8$; the lower interval in Proposition 4.5 has its torsion one degree earlier. Conflating these two intervals changes the asserted degree.

The supplementary small-shape status table, described in Appendix A, lists **every** shape of mass at most ten. It is an exact enumeration of the proved classification formulas, not a new all-interval homology computation of all 138 shapes. The totals are:

| Mass | Shapes | CM over $\mathbb Z$ | CM over $\mathbb Q$ | Shellable | CL |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 2 | 2 |
| 3 | 3 | 3 | 3 | 3 | 3 |
| 4 | 5 | 5 | 5 | 5 | 5 |
| 5 | 7 | 7 | 7 | 7 | 7 |
| 6 | 11 | 11 | 11 | 11 | 11 |
| 7 | 15 | 15 | 15 | 15 | 15 |
| 8 | 22 | 19 | 22 | 19 | 19 |
| 9 | 30 | 23 | 26 | 23 | 22 |
| 10 | 42 | 25 | 30 | 25 | 24 |
| Total | 138 | 111 | 122 | 111 | 109 |

## 8. Computational certificates and reproducibility

### 8.1. Current proof route and trust boundary

Finite inputs are exact computer-assisted assertions about completely enumerated posets, not statistical estimates. Enumeration and reduction software can contain errors. Different implementations and replayable certificates reduce that risk but do not provide human verification.

The dependency-free `verify/verify.py` checks P1–P5: full integral obstruction homology, positive RAOs, one complete shelling, modular positive intervals, and enumeration sanity. Its labels are program stages, not proposition numbers. It does **not** check recursive-order nonexistence. The required `verify/check_recursive.py` supplement checks eleven positive and three exhaustive negative certificates, using occurrence packing to reconstruct the order. Its `archival_` filenames identify an older certificate encoding, not an omitted or optional replay.

The required `verify/check_integral_maxima.py` checks all 27,131 strict intervals of $(4,4),(4,2,2),(8,3)$ against full integral homology and Möbius records. It reuses `verify/archive_integral.py` and `verify/archive_morse.py`, with SymPy for residual Smith forms: this is a fresh replay, **not** a new independent implementation. Together with the shellability bases, it proves Proposition 5.6 in all odd characteristics. Each of these three maxima has exactly two intervals with below-top torsion, all with factors $2$ and no free part.

The independently written `verify/check_definitions.py` regenerates the five raw obstruction face vectors, the two-hexagon interval, the fourteen-element counterexample and the 138-shape formula table. It now also reconstructs the twelve-element incidence table of §1.1. Face counts alone do not prove homology. The independently written `verify/check_global82.py` recomputes the whole $(8,2)$ example using unit integer pivots and spanning-tree/triangle eliminations: $181$ elements, $H_7=\mathbb Z^9$ only, and no fundamental-group generator remaining. Appendix B gives the complete theorem-to-certificate map. Historical alternative computations and detailed file inventories are in `SUPPLEMENT.md` and `certificate_manifest.json`.

### 8.2. Soundness of the finite checks

The core homology checker first removes only vertices whose links are verified cones. On the remaining order complex it processes vertices in a fixed order, pairing each still unmatched face not containing the current vertex with its still unmatched coface obtained by adding that vertex; the empty face participates. This matching is acyclic. Indeed a directed cycle would alternate upward matched and downward unmatched edges. Choose the earliest matching vertex used on that cycle. All cycle faces survive until that stage, and a downward edge removing this vertex must occur because the cycle returns to its initial face. Its endpoints would have been paired at that stage, a contradiction. Every matched incidence coefficient is $1$ or $-1$. Recursive projection along these pairs therefore gives an integral chain equivalence, not merely equal Euler characteristics.

For the remaining integer complex, a certificate lists unit pivots. At a pivot $D_{rc}=a\in\{1,-1\}$, subtract $D_{rj}a$ times column $c$ from each other column $j$, make the corresponding adjacent basis changes, and remove the resulting contractible generator–relation pair. Replaying the coefficients and residual matrices verifies each chain contraction. In the torsion cases the residual nonzero differential is $2A$, and a separate unit-pivot transcript reduces $A$ completely with the specified rank. Thus the nonzero Smith factors of $2A$ are exactly those twos. All residual chain groups and differentials, not just the displayed witness, determine the complete homology. The independently supplied archival audit instead uses its own integral elimination and residual Smith computation.

A homology **nonvanishing witness** is not the same as an exact homology calculation. For a free class, a cycle $z$ and an integral cocycle $\phi$ with $\langle\phi,z\rangle=1$ prove an infinite cyclic direct summand. For a class of order two, require $\partial c=2z$, $\partial z=0$, and a mod-two cocycle pairing nontrivially with $z$. These establish the required obstructions; proving the exact group additionally needs the full chain reduction or Smith certificate. The small obstruction files in the standalone package reconstruct an integral Morse complex, replay its cancellations, and include such witnesses. Their compact byte sizes reflect recomputation of the complex by the checker, not storage of every simplex.

For rational positive inputs, a prime-field rank supplies a **lower bound** on rational rank. Therefore

```math
\beta_i(\mathbb Q)\le \dim C_i-\operatorname{rank}_{\mathbb F_p}\partial_i-
\operatorname{rank}_{\mathbb F_p}\partial_{i+1}. \tag{40}
```

A zero right-hand side proves rational vanishing. Two modular ranks do not, by themselves, prove a positive rational Betti number, nor does vanishing at a single odd prime prove vanishing at all odd primes. The new positive files use $p=1009$. Proposition 5.6's stronger statement is supported here by the supplied and replayed integral audit, in addition to these modular checks.

### 8.3. One-command replay

From this folder, with assertions enabled, run:

```sh
python3 -B verify/run_all.py
```

This runs the core verifier and every supplementary checker sequentially, records their complete outputs in `verification_summary.txt` and individual replay logs, and prints a consolidated PASS/FAIL table with elapsed times. Each child is watched against a 3 GiB resident-memory threshold, and its observed peak is logged; no operating-system hard ceiling is claimed. Only the archival integral supplement needs SymPy; the core stays one plain standard-library file. `verify/archive_integral.py` and `verify/archive_morse.py` are library modules exercised by that supplement, not additional omitted executables. The retained root-level definition/global scripts are historical copies; the runner also replays both before executing the maintained versions in `verify/`.

The final `verify/audit_manuscript.py` checks document structure, table arithmetic, Markdown math delimiters, required-file coverage, and manifests. It is an editorial audit, not a proof checker. A successful run establishes only the finite scopes just stated, not the general paper proofs or any historical Lean compilation. The current output summary is the replay record; old alternative logs are not additional premises.

## 9. Machine-checked order structure

There is a Lean formalization of part of the **order-theoretic** foundation. The declaration names below belong to the namespace `OMA.S_oeis_a369713` in `lean/FactorizationOrder3.lean` of the repository containing this paper (4,150 lines; it contains every declaration of the earlier `FactorizationOrder2.lean` unchanged). The author of this manuscript ran no Lean process. The coordinator recompiled that file once on 2026-12-14 with `lake env lean` (Lean v4.33.1 with the pinned Mathlib): exit code 0, and every `#print axioms` output lists only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. No human has read the Lean file.

For the correspondence, fix distinct primes $p_i$. A vector block $b=(b_i)$ corresponds to the factor $\prod_i p_i^{b_i}$, vector addition to multiplication, and grouping to factorization refinement. A shape $\lambda$ corresponds to $N=\prod_i p_i^{\lambda_i}$. Coordinatewise containment, after matching colours, corresponds to $D\mid N$. Number-theoretic declarations do not require primes to be ordered by numerical size; their role is to label the matched coordinates.

| Paper statement | Lean declaration | Exact scope |
|---|---|---|
| Proposition 2.1: covers are elementary merges | `factorization_covBy_iff_elementaryMerge` | Equivalence of a cover and replacement of two factor occurrences by their product |
| Proposition 2.1: block-count drop one | `factorization_covBy_card` | A cover has one fewer factor |
| Proposition 2.1: graded rank | `factorization_covBy_rank` | `factorizationRank` increases by one along a cover; it is $\Omega(N)-b(u)$ |
| Lemma 4.1: containment interval | `containmentOrderIso` | For $D\mid N$, $N>0$, an order isomorphism onto the principal lower interval below the containment top |
| Formula (9) | `containmentOrderIso_apply`, `containmentTop_val` | Append the reserved prime factors of $N/D$; the top is $\{D\}$ plus those primes, with $D=1$ treated separately |
| Möbius compatibility under (9) | `containmentOrderIso_moebius` | The two-variable interval Möbius values agree under the embedding |
| Official one-variable factorization convention | `followsMoebius_eq_intervalMoebius` | The official function at $x$ equals $\mu(x,\hat1)$ |
| Section 3 rank-two bound | `rank_two_interval_bounds` | A comparable rank-two pair has between one and six intermediate elements |
| Sharpness of the bound six | `six_middle_example` | A concrete factorization interval, in $2^{18}$, has six middles |
| All-simple correspondence | `squarefreeFactorizationOrderIso` | Squarefree factorization poset is a set-partition lattice |

The topological theorems are **not formalized**. In particular Lean does not certify Theorems A–C, the simple-colour homotopy argument, the quotient comparisons, transfer as used here, the all-twos CM theorem, shellability preservation, the finite boundary matrices, or the recursive-order rejection certificates. The formalized containment isomorphism supports a premise of the classification; it does not formalize the deduction that CM or shellability is hereditary. The shape-to-number dictionary above is explained mathematically here, not claimed as a newly checked Lean equivalence.

## 10. Open problems

**10.1. Global cleanliness, conjecture $K'$.** Restrict to at least two colours and all multiplicities at least two. The proposed global classification says that the integrally clean shapes are exactly $(a,2)$, $(a,3)$, and the four three-colour shapes contained in $(3,3,3)$. The negative direction remains a conjecture in the source programme. It is not implied by the present CM classification: a bad embedded interval need not force bad global homology. Shapes with a simple colour are globally wedges by Proposition 4.4, and one-colour shapes are contractible for mass at least three; those families must be treated separately. The four three-colour positive cases follow already from Theorem A. Separate reports claim the two-colour positive side, including a computer-assisted support-poset argument for $(a,3)$; those historical claims are not reverified or used here (see `SUPPLEMENT.md`). A homotopy model admitting an RAO does not give an RAO of $V_{(a,3)}$ itself.

**10.2. EL-shellability.** Determine which CL-positive shapes have EL-labellings, in particular the forward one-colour cases $11\le n\le14$. Every shape containing $(3,3,3)$ fails EL in either direction; every shape containing $(14)$ fails dual EL. Ordinary partition lattices are EL-shellable. A finite unsuccessful search through a chosen family of merge-label formulas cannot prove nonexistence of an EL-labelling, and no such conclusion is drawn here.

**10.3. Dual CL and simple colours.** Does adjoining a simple colour preserve RCO? Equivalently, is dual CL-shellability for arbitrary shapes characterized by $c(\lambda)\preceq(13),(7,3)$ or $(3,3,2)$? Necessity is proved, and sufficiency holds with at most one simple colour by the finite certificates in Section 6. The forward RAO proof does not dualize automatically.

**10.4. Integral torsion in the all-twos family.** Theorem 5.1 gives annihilator $2^m$ for arbitrary intervals and $2$ for the whole proper part. Is exponent two sufficient for every interval? Determine the actual groups, and whether sharper bounds depend on the number of doubled block types rather than the original number of doubled colours. Rational concentration does not settle this question.

**10.5. Conceptual finite bases and formalization.** Find structural proofs or transparent uniform recursive descriptions for the finite positive maxima and negative CL witnesses. Extend the machine checking to the two quotient comparisons, the topological reductions, and certificate soundness. Resolve the precise historical scope of Ziegler's original article before assigning priority to the one-colour cutoff.

## 11. Provenance and reliability

**This manuscript and its new proofs, programs and reviews were produced by AI systems. No human has verified any proof or computation.** The manuscript received **one adversarial AI referee report**, from another run of the **same model family**, with recommendation **“minor revision”**. This is not independent human peer review. Earlier reviews of source material and independent program implementations are historical evidence, not additional manuscript referee reports.

The eight required revisions are recorded below; the requested visual preview remains blocked as disclosed in the supplement.

| Required change | Revision |
|---|---|
| 1. Correct the wedge-model hypothesis | §2.2 now requires simple connectivity in dimensions at least two, with graph and augmented cases separate. |
| 2. Expand the first quotient comparison | Lemma 5.4 gives the component factors, equivariant product retraction, and proper cube-face identification. |
| 3. Expand naturality of the second comparison | Lemma 5.5 normalizes the marked $xx$ coordinate, gives a commuting cancellation square and exact-sequence diagram, and identifies the relative chain maps. |
| 4. Support the Babson–Hersh comparison | §1.1 identifies the consulted arXiv version, quotes the criterion, and gives the complete incidence calculation with the stated interpretive reservation. |
| 5. Remove unsupported minimality | The smaller reported dual obstruction is supplementary history only; no minimality claim for that witness remains. |
| 6. Repair Markdown mathematics | Table bars use TeX delimiters, stars use explicit macros, and display blocks and tags are separated from prose. Source checks pass; the visual preview was blocked by tool approval policy (see the supplement). |
| 7. Separate archival and replayable evidence | §8 and Appendix B list current proof dependencies; old intermediate dimensions and optional missing files are only in the supplement. |
| 8. Qualify access to Krstic | §1.1 and [K26] identify the local Zenodo source consultation and disclose that the referee could not retrieve it. Ziegler priority remains unresolved. |

The additional incomplete rank-two argument is expanded in §3. The finite-positive proof now explicitly uses the independent shelling checks, avoiding any apparent dependency on Theorem A. The core asserts complete obstruction homology dictionaries, and one runner covers all current checkers. Theorems A, B and C are unchanged in mathematical content.

The general topological arguments are paper proofs; the finite premises are computer-assisted. The historical Lean coverage is limited to §9. Some source reviews were non-blind. “Independent” describes separately written code or order construction only where explicitly stated; it does not claim independent discovery or human verification. Internal report identifiers, alternative audits, and reconciliation history are kept in `SUPPLEMENT.md` and `inconsistencies.md`.

The most delicate points for further review are arbitrary-interval detachment (Lemmas 4.2–4.3), the two quotient comparisons (Lemmas 5.4–5.5), integral coverage of Proposition 5.6, and the complete shelling and failed-prefix criteria in Proposition 6.4. The successful finite runs do not certify those paper arguments. No Lean was run for this revision.

## 12. References

Access labels distinguish consultation of an accessible full-text source from reliance on an abstract or secondary account. “Full text read” identifies the source used for the cited portions; it is not a claim that every line of a long book or survey was audited. Historical full-text consultation by an earlier internal run is explicitly identified where the manuscript author could not retrieve the source again.

1. **[Z86]** Günter M. Ziegler, *On the poset of partitions of an integer*, Journal of Combinatorial Theory, Series A **42** (1986), no. 2, 215–222. DOI [10.1016/0097-3165(86)90092-0](https://doi.org/10.1016/0097-3165(86)90092-0). **Abstract / secondary source only.** Full original text unavailable.
2. **[H87]** Takayuki Hibi, *Union and glueing of a family of Cohen–Macaulay partially ordered sets*, Nagoya Mathematical Journal **107** (1987), 91–119. DOI [10.1017/S0027763000002567](https://doi.org/10.1017/S0027763000002567). **Full text read in the earlier literature audit, §4.5 and pp. 116–117; secondary account used by the present author after retrieval failed.**
3. **[BH05]** Eric Babson and Patricia Hersh, *Discrete Morse functions from lexicographic orders*, Transactions of the American Mathematical Society **357** (2005), no. 2, 509–534. [arXiv:math/0311265v2](https://arxiv.org/abs/math/0311265v2), 22 August 2018. **Accessible HTML consulted**, particularly §5, Theorem 5.1 and §5.7 Proposition 5.1; the version is identified in the HTML header. The comparison and its limitation are in §1.1.
4. **[HK09]** Patricia Hersh and Robert Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, in Timothy Y. Chow and Daniel C. Isaksen (eds.), *Communicating Mathematics*, Contemporary Mathematics **479**, American Mathematical Society, 2009, 113–119 (pagination as listed in the author’s CV). [Author preprint](https://plhersh.math.ncsu.edu/muquestions.pdf), [author’s bibliography](https://pages.uoregon.edu/plhersh/cv-hersh-2024.pdf), [volume record](https://old.maa.org/press/maa-reviews/communicating-mathematics). **Full text read**, particularly §2 and Theorem 3.1; pagination in the preprint differs from the published volume.
5. **[MY26]** Madjid Mirzavaziri and Daniel Yaqubi, *The Möbius function of factorizations with a simple prime factor*, preprint, 2026. [arXiv:2611.18194](https://arxiv.org/abs/2611.18194). **Full text read**, Theorems 1 and 6 and Definition 2; not a CM or homotopy classification.
6. **[K26]** Aleksandar Krstic, *The Poset of Partitions of a Multiset Is Not Always a Wedge of Top-Dimensional Spheres*, preprint and computational data, Zenodo record [10.5281/zenodo.24662811](https://doi.org/10.5281/zenodo.24662811); the consulted TeX manuscript is dated 29 November 2026. **Manuscript and data read from a local copy of the Zenodo record (DOI 10.5281/zenodo.24662811): we read the source files of the Zenodo record; the referee run could not retrieve it.** Attributions here concern only that consulted material; this revision does not claim to have reverified its data or obtained a new public download.
7. **[BW83]** Anders Björner and Michelle Wachs, *On lexicographically shellable posets*, Transactions of the American Mathematical Society **277** (1983), no. 1, 323–341. DOI [10.1090/S0002-9947-1983-0690055-6](https://doi.org/10.1090/S0002-9947-1983-0690055-6). **Abstract / secondary source only for the original article**; the precise RAO formulation and equivalence were checked in [W07].
8. **[W07]** Michelle L. Wachs, *Poset topology: tools and applications*, in Ezra Miller, Victor Reiner and Bernd Sturmfels (eds.), *Geometric Combinatorics*, IAS/Park City Mathematics Series **13**, American Mathematical Society, 2007, 497–615. DOI [10.1090/pcms/013/09](https://doi.org/10.1090/pcms/013/09); [accessible full text](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf). **Full text read for the cited portions:** §§3.1, 3.3, 4.1, Definition 4.2.1, Theorem 4.2.2, and Theorem 5.2.1.
9. **[D12]** Ralf Donau, *A nice acyclic matching on the nerve of the partition lattice*, preprint, [arXiv:1204.2693v4](https://arxiv.org/abs/1204.2693v4). **Full text read for Proposition 4.3 and Corollary 5.4.** The relevant conclusion concerns quotient spaces. The arXiv identifier fixes the consulted version; no unverified journal metadata are asserted.
10. **[O]** OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, entry [A369713](https://oeis.org/A369713), *Sum of absolute upper-interval Möbius values of multiplicative partitions*, accessed 2026-12-14 JST. **Full entry read.** This is a sequence reference, not a classification proof.
11. **[T26]** the-omega-institute/trureturing, issue 31640, *Open problem (preregistration): refute the sign clause of Mirzavaziri–Yaqubi Conjecture 8*, opened 19 November 2026. [Issue record](https://github.com/the-omega-institute/trureturing/issues/31640). **Full issue text consulted for scope**, not a source of the present CM classifications.

The failed full-text retrievals and the nonexhaustive nature of the literature search are substantive limitations, not evidence that a result is absent from the literature.

## Appendix A. Supplementary shape table

The complete 138-row table is supplied separately as [shape_table.md](shape_table.md). Y and N mean yes and no. It enumerates Theorems A–C for every shape of mass at most ten; it is not an independent all-interval homology audit. Homotopy-CM and characteristic-two CM agree with the integral column, and every odd-characteristic column agrees with the rational one. The totals appear in §7 and are regenerated by `verify/check_definitions.py`.

## Appendix B. Proposition-to-certificate dependency map

The core package's P1–P5 labels are not the numbering of this paper. “Core” means checked by the dependency-free verifier; “supplement” means checked by a supplied supplementary program. No summary-only file is called a self-validating certificate.

| Paper result | Exact relative files | Checker / mathematical criterion | Dependency and delivery |
|---|---|---|---|
| Proposition 4.5, $(4,4)$ | `certificates/obstruction_4_4.json.gz` | `verify/verify.py` P1: reconstruct interval, integral reduction, torsion witness | Core; exact raw face vector also regenerated by `verify/check_definitions.py` |
| Proposition 4.5, $(4,2,2)$ | `certificates/obstruction_4_2_2.json.gz` | Same, with two nonunit factors | Core |
| Proposition 4.5, $(2,2,2,2)$ | `certificates/obstruction_2_2_2_2.json.gz` | Same, with six nonunit factors | Core |
| Proposition 4.5, $(8,2)$ | `certificates/obstruction_8_2.json.gz` | Same, with one nonunit factor | Core; distinguish from the whole-complex file below |
| Propositions 4.5 and 5.7, $(15)$ | `certificates/obstruction_15.json.gz` | `verify/verify.py` P1/P3: integral free cycle/cocycle and reduction | Core; used once in both classifications |
| Proposition 4.6, $(14),(7,3)$ | `certificates/rao_14.json`, `certificates/rao_7_3.json` | `verify/verify.py` P2: both recursive axioms; shellability and link heredity | Core; establishes every interval, including homotopy-CM |
| Proposition 4.6, $(3,3,3)$ | `certificates/shell_3_3_3.jsonl.gz` | `verify/verify.py` P2: complete facet count and criterion (39) | Core; establishes every interval, not merely global homology |
| Proposition 5.6, extra rational positives | `certificates/rational-positive-8-3.json`, `certificates/rational-positive-4-4.json`, `certificates/rational-positive-4-2-2.json` | `verify/verify.py` P3: all-interval modular ranks and (40) | Core; certifies $\mathbb Q$ and $\mathbb F_{1009}$, not all odd characteristics alone |
| Proposition 5.6, all odd characteristics | `certificates/integral_8_3.jsonl`, `certificates/integral_4_4.jsonl`, `certificates/integral_4_2_2.jsonl` | `verify/check_integral_maxima.py`, `verify/archive_integral.py`, `verify/archive_morse.py`: recompute integral homology of every interval and compare all records | Supplement; archived referee engine, SymPy needed for residual Smith forms; 27,131 strict intervals |
| Proposition 5.7, $(9,2)$ | `certificates/obstruction_9_2.json.gz` | `verify/verify.py` P3 | Core; redundant with the complete hand proof (30)–(31) |
| Proposition 5.7, $(5,4)$ | `certificates/obstruction_5_4.json.gz` | `verify/verify.py` P3: integral free class and Morse reduction | Core; prior obstruction attributed to Krstic |
| Proposition 5.7, $(5,2,2)$ | `certificates/obstruction_5_2_2.json.gz` | Same | Core |
| Proposition 5.7, $(4,3,2)$ | `certificates/obstruction_4_3_2.json.gz` | Same | Core |
| Proposition 5.7, $(3,2,2,2)$ | `certificates/obstruction_3_2_2_2.json.gz` | Same; induced boundary must be checked, not only Morse cell counts | Core |
| Proposition 6.4, forward positives | `certificates/rao_14.json`, `certificates/rao_7_3.json`, `certificates/rao_3_3_2.json` | `verify/verify.py` P4 | Core; required maxima for Theorem C |
| Proposition 6.4, no RAO at $(3,3,3)$ | `certificates/archival_rao_3_3_3.json` | `verify/check_recursive.py`: all failed states and all eligible next atoms | Supplement; 550 states / 8,898 prefix sets |
| Proposition 6.4, no RCO at $(14)$ | `certificates/archival_rao_14_dual.json` | Same on reversed grouping order | Supplement; 87 states / 377 prefix sets |
| Proposition 6.4, no RCO in (35) | `certificates/archival_rao_3_3_3_dual_obstruction.json` | Same, with the specified interval root checked | Supplement; 118 states / 1,221 prefix sets; size 274 |
| Section 6 one-colour cases $11,12,13$ | `certificates/archival_rao_11.json`, `certificates/archival_rao_12.json`, `certificates/archival_rao_13.json`, `certificates/archival_rao_11_dual.json`, `certificates/archival_rao_12_dual.json`, `certificates/archival_rao_13_dual.json` | `verify/check_recursive.py`: positive recursive axioms | Supplement; forward records 102/208/379; dual records 121/191/308 |
| Section 6 dual positive core maxima | `certificates/archival_rao_13_dual.json`, `certificates/archival_rao_7_3_dual.json`, `certificates/archival_rao_3_3_2_dual.json` | Same | Supplement; dual records 308/1,055/989 |
| Section 6 dual cases with one simple colour | `certificates/archival_rao_13_1_dual.json`, `certificates/archival_rao_7_3_1_dual.json`, `certificates/archival_rao_3_3_2_1_dual.json` | Same | Supplement; records 2,500/7,992/6,594 |
| Proposition 7.2, whole $(8,2)$ | `certificates/global_8_2.json` | `verify/check_global82.py` and `verify/check_definitions.py`: full recomputation, unit pivots and triangle elimination | Supplement; 181 elements, top rank nine |
| Appendix A | No homology certificate beyond Theorems A–C | `verify/check_definitions.py`: enumerate the 138 integer partitions and apply containment criteria | Supplement; formula enumeration only |
| Enumeration sanity | `certificates/sanity.json` | `verify/verify.py` P5: independent vector lists versus brute grouping and Möbius recurrence | Core; reflexive comparable pairs, not strict interval counts |

Theorem A needs Propositions 4.5 and 4.6. Theorem B needs Theorem 5.1, Propositions 5.6 and 5.7, and the two general reductions. Theorem C needs Theorem A and Proposition 6.4 together with Theorems 6.1 and 6.3. The global $(8,2)$ example, dual refinements beyond the main theorem, historical alternative computations, and sanity table are not additional premises for those three classifications.

The smaller reported dual obstruction and the rank-three catalogue are supplementary historical context, not finite premises of this dependency graph.
