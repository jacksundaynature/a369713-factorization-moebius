Rendering note: GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

# Intervals in the factorization posets: products, gluing, and the classification of isomorphic lower intervals

Produced by AI systems (Anthropic Claude as author of this manuscript and of the source reports; Anthropic Claude and OpenAI Codex as referees of the source reports; AI agents as authors of the Lean files; Anthropic Claude as coordinator); see Section 8 'Provenance and reliability'

> Claim: for the refinement poset $V_\lambda$ of the partitions of a multiset (equivalently, the poset of unordered factorizations of an integer), (i) every lower interval $[\hat0,x]$ is the direct product of the lower intervals of the connected components of $x$, and it is the product of the partition posets of its blocks exactly when any two blocks share at most one element; an upper interval $[x,\hat1]$ is isomorphic to the partition poset of the multiset of blocks of $x$ exactly when that multiset is *free*; and some intervals are isomorphic to no lower interval; (ii) **(main theorem)** two lower intervals $[\hat0,x]$ and $[\hat0,y]$, taken in any two such posets, are isomorphic if and only if the normal forms $N(x)$ and $N(y)$ (obtained by two explicit local rewritings) are related by a *gluing*: a bijection of the non-unit monomials dividing their blocks that is, on every maximal block, an isomorphism of the single-block partition posets, and that maps blocks to blocks. Every isomorphism between lower intervals of normal forms is induced by such a gluing after composing with automorphisms of small components of nine kinds (at most two blocks, degree at most six).  
> Evidence: (i) and the ingredients of (ii) that do not involve the classification (the non-unit model, Theorem I and its converse, the gluing theorem G, rule R2, the rigidity theorem, Lemma LC, and the counterexample showing that four local rules do not suffice) are proved in Lean 4 with Mathlib: `../../lean/Intervals.lean`, `../../lean/IntervalRigidity.lean`, `../../lean/IntervalGluing.lean`, standard axioms only. **The main theorem (Theorem 1.1) is also proved in Lean** (`lower_intervals_iso_iff` in `../../lean/ClassificationTheorem.lean`, which uses eleven further modules `Classification*.lean`; standard axioms only, no hypothesis left). This formalization was finished after version 1 of the paper and partly follows different arguments. The last sentence of (ii), i.e. Theorem 1.2, is proved in Lean as `theorem12'` (`../../lean/ClassificationStrong2.lean`). The proof in this text (Sections 4–6) is a hand proof that uses the automorphism theorem and the shape reconstruction of the companion paper [P4] (proved in Lean there) and a set of exhaustive finite computations (Table 6.1), all of which are replayed by the bundled verifier.  
> Replay: `python3 verify/run_all.py` from this folder: OVERALL PASS, 6 of 6 checks, about 30 s, peak about 150 MB (Python 3.9.6, one laptop, 2026-12-16 JST; `verification_summary.txt`). Lean: compile the three files named above in a Mathlib project, and the main theorem with `../../lean/build_classification.sh` (about 7 minutes, 5 GB); the coordinator's recompilations are recorded in `../../lean/README.md`.  
> Status: AI-produced; **no human has verified any proof, computation or formalization.** The source reports were refereed by AI only (Anthropic Claude, the same model family as the author, and, for the final classification report, OpenAI Codex, a different system); the text of this manuscript had one AI referee report (ANS-268, Anthropic Claude, the same model family as the author, so not an independent review), whose replacements are applied; the applied edits were not refereed again. No novelty is claimed beyond "not found in what we could access" (Section 1.4); we have not obtained the full text of Ziegler's 1986 paper on the poset of partitions of an integer.

2026-12-16 (version 2: the main theorem is now also proved in Lean; Sections 1.1, 1.3, 8 and the header updated; Theorem 2.7 and Proposition 2.8 are new in version 2; the rest of the mathematics is that of version 1, with one hypothesis added in Corollary 2.5. The changes of version 2 were not refereed.)

## Abstract

For a multiset $s$ let $V_s$ be the poset of partitions of $s$ ordered by refinement; for $s=\lbrace 1^{\lambda_1},\ldots,d^{\lambda_d}\rbrace$ this is the poset $V_\lambda$ of unordered factorizations of $n=\prod p_i^{\lambda_i}$. We study its intervals. A lower interval $[\hat0,x]$ depends only on the multiset $\bar x$ of non-unit blocks of $x$ and is a down-set of one universal poset $\mathcal U$ of multisets of monomials ordered by packing. It splits as the direct product over the connected components of $\bar x$ (two blocks being adjacent when they share at least two elements), and it is the product of the posets $V_B$ of its blocks if and only if any two blocks share at most one element. An upper interval $[x,\hat1]$ is isomorphic to the partition poset of the blocks of $x$ if and only if the blocks are free of additive coincidences, and some intervals are isomorphic to no lower interval. Our main result classifies lower intervals up to isomorphism. A bijection $\psi$ of the non-unit monomials below $\bar x$ and $\bar y$ induces an isomorphism if and only if it is an isomorphism $V_B\cong V_{\psi(B)}$ on each maximal block and maps $\bar x$ to $\bar y$ (Theorems I and G); the isomorphisms of this kind are the gluings (colour bijections on blocks of degree $\ge3$, up to the exchange $u^2\leftrightarrow uv$ on blocks $u^2v$; any bijection on blocks of degree two). Not every isomorphism is of this form: the rule R2 replaces a block $u^kv^\varepsilon$ ($k\in\lbrace3,4\rbrace$, $\varepsilon\le1$) by $\lbrace u^2,u^{k-1}v^\varepsilon\rbrace$ when no other block contains $u^2$, and an isolated block $u^2v$ may be replaced by $\lbrace u^2,uv\rbrace$. Writing $N$ for the normal form under these two rewritings, we prove that $[\hat0,x]\cong[\hat0,y]$ if and only if $N(x)$ and $N(y)$ are related by a gluing. The proof combines Lean-checked structure results (the non-unit model, Theorem I, Theorem G, rule R2, a rigidity theorem from lower covers), the automorphism classification of the single-block posets $V_\lambda$ from a companion paper, a theorem that a single-block poset $V_B$ is isomorphic to a lower interval with two or more blocks only for the shapes $(2,1),(3),(4),(3,1),(4,1)$, and an analysis of the elements whose image under an isomorphism changes from one monomial to two; such changes are exchanges of "twin" elements with equal lower covers, and they occur only inside nine kinds of components with at most two blocks. Several finite steps are exhaustive computations, all replayed by a bundled verifier. The main theorem has also been formalized and checked in Lean 4, without using these computations as input. A counterexample of degree 11 shows that the four local rules suggested by small cases do not generate all isomorphisms.

## 1. Introduction

### 1.1. Definitions and notation

**Colours, monomials, shapes.** Fix a set of *colours*. A *monomial* is a nonzero finite multiset of colours, written multiplicatively ($u^2v$ is $\lbrace u,u,v\rbrace$); $\deg D$ is its cardinality, $D_u$ the multiplicity of the colour $u$, $D\le E$ divisibility (multiset inclusion), $D+E$ the product (multiset sum), $D\wedge E$ the greatest common divisor and $\operatorname{supp}D$ the set of colours of $D$. A monomial of degree one is a *unit*; otherwise it is *non-unit*. The *shape* of $D$ is the nonincreasing sequence of its nonzero multiplicities, e.g. $\operatorname{shape}(u^3v)=(3,1)$.

**The posets.** For a monomial (multiset) $s$, $V_s$ is the set of multiset partitions of $s$ (multisets of monomials with sum $s$), with $P\le Q$ when $Q$ is obtained from $P$ by merging groups of blocks. $V_s$ depends up to isomorphism only on $\lambda=\operatorname{shape}(s)$, and we write $V_\lambda$; for $s$ the multiset of prime factors of $n$ it is the poset of unordered factorizations of $n$ (the identification is formalized in [P4], `factorizationPartitionIso`). $V_\lambda$ has least element $\hat0$ (all blocks units) and greatest element $\hat1=\lbrace s\rbrace$, and it is graded by $\operatorname{rk}P=|s|-\#P$. For $x\in V_s$, $\bar x$ denotes the multiset of non-unit blocks of $x$.

**The universal poset.** Let $\mathcal U$ be the set of finite multisets of non-unit monomials. We write elements of $\mathcal U$ with angle brackets, $\langle u^3,u^2\rangle$; $\langle\,\rangle$ is the empty multiset. For $z,w\in\mathcal U$, $z\preceq w$ (*$z$ packs into $w$*) if there is a map $f$ from the members of $z$ to the members of $w$ (with multiplicity) such that $\sum_{f(D)=E}D\le E$ for every member $E$ of $w$. This is a partial order; $\downarrow w=\lbrace z: z\preceq w\rbrace$, and $\operatorname{rk}z=\sum_{D\in z}(\deg D-1)$. For a single monomial $B$ we write $V_B=\downarrow\langle B\rangle$; by Lemma 2.1 it is isomorphic to $V_{\operatorname{shape}(B)}$.

**Elements of a down-set.** An element $z$ of $\mathcal U$ is *simple* if it has exactly one member, $z=\langle D\rangle$. For $w\in\mathcal U$, $M(w)$ is the set of non-unit monomials dividing some member of $w$; the simple elements of $\downarrow w$ are the $\langle D\rangle$, $D\in M(w)$. A member $B$ of $w$ is a *maximal block* if no other member of $w$ is a proper multiple of $B$. Two members of $w$ are *adjacent* if they have a common non-unit divisor (equivalently $\deg(B\wedge C)\ge2$); the classes of the generated equivalence relation are the *components* of $w$. $\mathrm{LC}(z)$ and $\mathrm{UC}(z)$ are the sets of lower and upper covers of $z$ in $\mathcal U$ (inside a down-set they are the same lower covers, Lemma 3.1).

**Shape sets.** $X'=\lbrace(2,1),(3),(4),(3,1),(4,1)\rbrace$, $X=X'\cup\lbrace(5)\rbrace$, and $E_4=\lbrace(2,1),(3,1),(4),(5)\rbrace$ (the exceptional shapes of [P4]).

**Results of the companion paper used here** ([P4], proved in Lean there, `../../lean/Automorphisms8.lean`):
- **[P4, Theorem 1.2]** $V_\lambda\cong V_\mu$ implies $\lambda=\mu$, except $V_{(2)}\cong V_{(1,1)}$.
- **[P4, Theorem 1.1(a)]** every automorphism of $V_\lambda$ is induced by a permutation of colours of equal multiplicity if and only if $\lambda\notin E_4$.

### 1.2. Main results

**Definition 1.0 (gluing).** Let $x,y\in\mathcal U$. A *gluing* from $x$ to $y$ is a bijection $\psi:M(x)\to M(y)$ such that
- (a) for every $T\in M(x)$ and every nonempty finite family $D_1,\ldots,D_r$ in $M(x)$: $\sum_iD_i\le T\iff\sum_i\psi(D_i)\le\psi(T)$;
- (b) $\psi$ maps the multiset $x$ onto the multiset $y$ (members and multiplicities).

By Theorem 3.6, (a) holds if and only if, for every maximal block $B$ of $x$, $D\mapsto\psi(D)$ induces an isomorphism $V_B\to V_{\psi(B)}$, and the same holds for $\psi^{-1}$ and the maximal blocks of $y$. By Proposition 3.7 these local isomorphisms are explicit: on a block of degree two any bijection; on a block of degree $\ge3$ a colour bijection, composed on a block $u^2v$ of shape $(2,1)$ possibly with the exchange $u^2\leftrightarrow uv$. So a gluing is a bijection $M(x)\to M(y)$ that restricts to one of these local isomorphisms on every maximal block and maps $x$ onto $y$; it need not come from colour bijections (blocks of degree two, and the exchange on blocks $u^2v$).

**Definition 1.0′ (normal form).** For $x\in\mathcal U$, $N(x)$ is obtained by (1) replacing every member $T=u^kv^\varepsilon$ ($k\in\lbrace3,4\rbrace$, $\varepsilon\in\lbrace0,1\rbrace$, with $v\ne u$ if $\varepsilon=1$; for $\varepsilon=0$ there is no $v$, and the rule applies to $u^3$ and $u^4$ even if $u$ is the only colour) such that every other member $C$ has $C_u\le1$, by the two members $u^2,\ u^{k-1}v^\varepsilon$ (all such members simultaneously); then (2) replacing every member $u^2v$ ($v\ne u$) that is adjacent to no other member by $u^2,\ uv$. For $x\in V_s$, $N(x):=N(\bar x)$. (Section 5: $N$ is well defined, idempotent, and $[\hat0,x]\cong\downarrow N(\bar x)$.)

**Theorem 1.1 (classification of lower intervals).** For $x\in V_s$ and $y\in V_t$ (any multisets $s,t$, any colours),
```math
[\hat0,x]\cong[\hat0,y]\iff\text{there is a gluing from }N(x)\text{ to }N(y).
```
\[Lean: `lower_intervals_iso_iff`; also hand + finite computation, Section 6.5\]

**Theorem 1.2 (structure of the isomorphisms).** Let $x,y\in\mathcal U$ be in normal form and $\Phi:\downarrow x\to\downarrow y$ an isomorphism. Then $\Phi=\Psi\circ\alpha$, where $\Psi$ is induced by a gluing ($\Psi(z)=\psi(z)$, monomial by monomial) and $\alpha$ is an automorphism of $\downarrow x$ that is the product of automorphisms of $\downarrow K$ for components $K$ of $x$ of the nine kinds
```math
\langle u^5\rangle,\ \langle u^3,u^2\rangle,\ \langle u^3,u^3\rangle,\ \langle u^4,u^2\rangle,\ \langle u^2v,u^2\rangle,\ \langle u^2v,uv\rangle,\ \langle u^2v,uv^2\rangle,\ \langle u^2v,u^2w\rangle,\ \langle u^2v,u^2v\rangle
```
and the identity on the other components (Theorem 2.2 makes this a product). \[hand + finite computation; Section 6.5; also Lean: `theorem12'`\]

**Theorem 1.3 (single blocks; Theorem 4.1).** $V_B$ is isomorphic to $\downarrow w$ for some $w$ with at least two members if and only if $\operatorname{shape}(B)\in X'$; the partners are listed in Theorem 4.1. \[Lean: `multi_iff_XS`; also hand + finite computation\]

**Theorem 1.4 (products and upper intervals; Section 2).** $[\hat0,x]\cong\prod_K\downarrow K$ over the components $K$ of $\bar x$ (Theorem 2.2); $[\hat0,x]\cong\prod_{B\in\bar x}V_B$ if and only if $\deg(B\wedge C)\le1$ for any two members (Corollary 2.3); $[x,\hat1]$ is isomorphic to the partition poset of the multiset of blocks of $x$ if and only if that multiset is free (Theorem 2.4); some intervals of $V_{(2,2,1)}$ and $V_{(5)}$ are isomorphic to no lower interval of any $V_\nu$ (Proposition 2.6). \[Lean\]

**Example.** $[\hat0,\lbrace u^3v\rbrace]\cong[\hat0,\lbrace u^2,u^2v\rbrace]$ in $V_{(4,1)}$ (rule R2; not induced by monomials), while $N(\langle u^3v,u^2\rangle)=\langle u^3v,u^2\rangle$ and $\downarrow\langle u^3v,u^2\rangle$ (12 elements) is isomorphic only to itself and to $V_{u^4v}$ (Lemma 6.4). The intervals below $\langle c^2,b^2c^2,ac,abc\rangle$ and $\langle c^2,b^2c^2,ab,abc\rangle$ (136 elements each) are isomorphic by the gluing $ab\leftrightarrow ac$, but no sequence of the four local rules of Section 7.1 connects them (Proposition 7.1, Lean).

**Corollaries.** (1) Isomorphism of lower intervals is decided by a finite search for a gluing between the normal forms. (2) For $x$ in normal form, $\operatorname{Aut}(\downarrow x)$ is generated by the gluings from $x$ to $x$ and the automorphisms of its small components of the nine kinds. (3) (Corollary 6.12) If neither $x$ nor $y$ has a maximal block with shape in $X$, every isomorphism is induced by a gluing.

### 1.3. What is machine-checked, what is by hand, and what is a finite computation

Each statement below carries one or more marks: **[Lean]** (a named declaration in the Lean files, standard axioms only), **[hand]** (a proof in this text, not formalized), **[finite computation]** (an exhaustive enumeration, replayed by `verify/`, see Table 6.1). A statement marked [hand] may use [Lean] results and those of [P4].

| Result | Status | Lean declaration or check |
|---|---|---|
| Lemma 2.1 (non-unit model) | Lean | `le_iff_pack`, `eq_of_nonunit_eq`, `iic_iso_of_nonunit_eq` |
| Theorem 2.2 (component decomposition) | hand; also Lean in full (module `ClassificationDecomp.lean`, version 2) | `prod_decomp`, `component_decomp`, `splitIso` |
| Corollary 2.3 (product criterion) | Lean | `lower_interval_tfae`, `two_block_lower_interval_tfae` |
| Theorem 2.4 (upper intervals, freeness) | Lean | `upper_interval_tfae`, `card_Ici_le`, `iccIsoOfFree` |
| Corollary 2.5 | hand (uses [P4, 1.2]); also Lean (module `ClassificationUpper.lean`, version 2) | `cor25`, `cor25_not_iso`, `upper_interval_iso_of_free_of_rename` |
| Theorem 2.7 (upper intervals isomorphic to some $V_\nu$) | Lean (module `ClassificationUpper2.lean`); also hand (from Theorem 4.1); version 2 | `free_of_ici_iso`, `ici_not_iso_of_free_of_not_free` |
| Proposition 2.8 | hand; version 2 | — |
| Proposition 2.6 (intervals that are not lower intervals) | Lean (for $V_{(5)}$: module `ClassificationUpper.lean`, version 2) | `icc221_not_iso_lower_interval`, `icc5_not_iso_lower_interval`; `check_examples` |
| Lemma 3.1 (covers) | Lean in $V_s$; the form in $\mathcal U$ by hand | `covBy_iff_split`, `covBy_iff_card` |
| Lemma 3.2 (Lemma LC) | Lean | `eq_of_lowerCovers_eq`, `lowerCovers_eq_simple_counterexample` |
| Lemma 3.3 (twins) | hand; also Lean (module `ClassificationA.lean`) | `simple_eq_of_lowerCovers`, `twins_type`, `twins_unique`, `twins_lt_iff`, `twins_map`, `twins_classify`, `twins_u3`, `twins_u2v`, `twins_u4` |
| Proposition 3.4 (rigidity) | Lean | `iic_iso_nonunit_eq`, `iic_aut_eq_refl`, `iic_iso_ext_of_simple` |
| Theorem 3.5 (Theorem I) | Lean | `theoremI`, `theoremI_converse` |
| Theorem 3.6 (Theorem G) | Lean | `theoremG` |
| Proposition 3.7 (local isomorphisms) | hand + finite computation; also Lean, with a different proof without the finite computation and without [P4, 1.1] (module `ClassificationLocalIso.lean`, version 2) | `localIso_deg2`, `localIso_deg3_iff`; `check_R2` |
| Corollary 3.8 (rules I₃, R3, R3G) | Lean | `theoremI3`, `ruleR3`, `ruleR3G`, `family3_iso` |
| Theorem 4.1 (Theorem C) | hand + finite computation (base $\deg B\le6$); also Lean in full, with structural arguments for the base (modules `ClassificationC.lean`, `ClassificationCconv.lean`, added after the refereeing) | `multi_iff_XS`, `iff_two_one`, `iff_three`, `iff_four`, `iff_31`, `iff_41`, `theoremC`, `partner_two_one`, `partner_three`, `partner_four`, `partner_31`, `partner_41`, `theoremC_step`, `coatomSplit_lower_interval`, `simple_lowerCover_form`; `check_mass8`, `check_C6` |
| Corollary 4.3 (family 1) | hand (from 4.1) + finite computation; also Lean (module `ClassificationCor.lean`, added after the refereeing) | `cor43`; `check_examples` |
| Corollary 6.12 (Theorem W) | hand; also Lean (modules `ClassificationCor.lean` and, for the last clause, `ClassificationLocalIso.lean`, added after the refereeing) | `theoremW_colour`, `theoremW`, `theoremW_iff`, `theoremW_one_side` |
| Lemma 5.1 (gluing along one atom) | hand; packing step Lean (used inside `ruleR2`) | `gluing_pack` |
| Theorem 5.2 (rule R2) | Lean (finite part by `decide`); also finite computation | `ruleR2`, `r2Finite`; `check_R2` |
| Lemma 5.3 (product rule) | Lean (from Corollary 2.3) + finite computation | `lower_interval_tfae`; `check_R2` |
| Proposition 5.5 (normal form) | Lean (module `ClassificationNormal.lean`, added after the refereeing); also finite computation (degree $\le8$) | `normal_unique`, `normalForm_eq_paperN`, `normalForm_idem`, `iic_iso_normalForm`; `check_mass8` |
| Lemmas 6.2, 6.3, 6.4, Theorem 6.5 (and Lemma 3.3(iv)) | hand (use Theorem 4.1) and finite computation; also Lean (module `ClassificationA.lean`, added after the refereeing) | `lemmaP`, `lemmaR`, `lemmaS2`, `theoremA`, `twins_classify` |
| Propositions 6.6, 6.7 | hand (use Theorem 4.1); also Lean, with a different proof of 6.7 (module `ClassificationB.lean`, added after the refereeing) | `prop66`, `prop67` |
| Lemma 6.4, Propositions 6.8, 6.9 | hand + finite computation; also Lean (modules `ClassificationA.lean`, `ClassificationLocal2.lean`, `ClassificationLocal3.lean`, added after the refereeing) | `lemmaS2`, `prop68`, `prop69`; `check_local` |
| Theorem 6.10 (Theorem B) | hand; also Lean (module `ClassificationThmB.lean`, added after the refereeing) | `theoremB` |
| Lemma 6.11 (Lemma S) | hand + finite computation; also Lean, with a different proof without the finite computation (module `ClassificationS.lean`, added after the refereeing) | `lemmaS`, `iso_of_gluing`; `check_local` |
| Lemma 6.13 (small components) | finite computation; also Lean in the form needed for Theorem 1.1 (module `ClassificationK.lean`, added after the refereeing) | `local_good`, `step_kind`; `check_local` |
| **Theorem 1.1 (main theorem)** | **Lean** (module `ClassificationTheorem.lean`, added after the refereeing); also hand (from the above) | `lower_intervals_iso_iff`; `check_mass8` replays it for degree $\le8$ |
| Theorem 1.2 | hand (from the above); also Lean (modules `ClassificationStrong.lean`, `ClassificationStrong2.lean`, version 2) | `theorem12'`, `theorem12`, `nineKind_eq_or_disjoint` |
| Proposition 7.1 (four rules do not suffice) | Lean | `cex_iso`, `cex_not_ruleEquiv` |

The first three Lean files are cumulative: `IntervalRigidity.lean` contains `Intervals.lean` verbatim as its prefix, and `IntervalGluing.lean` contains `IntervalRigidity.lean` (checked with `cmp` by the coordinator). They define $V_s$ as `MultisetPartition s` (copied from `Automorphisms8.lean`) and state everything for arbitrary multisets over an arbitrary colour type. What remains to be trusted: that the Lean definitions (`MultisetPartition`, `Pack`, `InM`, `nonunit`, `IsSimple`, `IsMaxBlock`, `LocalIso`, `RuleStep`; all stated inside one $V_s$ and transferred to $\mathcal U$ by Lemma 2.1) say what Section 1.1 says; for Theorem 1.1 in addition that `Gluing` and `normalForm` say what Definitions 1.0 and 1.0′ say (`lower_intervals_iso_iff_paperN` states the theorem with a literal version of Definition 1.0′). Theorem 1.1 does not depend on anything else. For Theorem 1.2 and the statements not marked Lean one also has to trust the hand proofs of Sections 2.1, 4–6, the correctness of the verifier (Section 6.6), and the transfer of [P4] from `Factorization n` to `MultisetPartition s` (a conjugation done on paper in [P4]).

### 1.4. Prior work and the limits of our literature check

The intervals of the partition lattice $\Pi_n$ are classically products of partition lattices. For $V_\lambda$, the companion paper [P1, Proposition 3.1] describes an upper interval $[u,\hat1]$ as the coarsening poset $\mathcal U(u)$ of the blocks of $u$ and a general interval as a union of images of products, and it records two false simplifications: lower intervals need not be products ($[\hat0,2\mid2]$ in $V_{(4)}$), and upper intervals are not determined by the multiplicities of the block types ($[a\mid b\mid ab\mid c,\hat1]$ in $V_{(2,2,1)}$ ([P1] writes $x$ for the colour $c$) has 14 elements, while $\Pi_4$ has 15). Theorem 2.4 below turns the second remark into a criterion, and Corollary 2.3 turns the first into one. A preprint on the Möbius function of factorizations ([arXiv:2611.18194](https://arxiv.org/abs/2611.18194), seen through a search-result description only) remarks that the upper intervals are not in general factorization posets, consistent with [P1]. Hashimoto's theorem on the uniqueness of direct product decompositions of connected posets (1951) was quoted in the source report ANS-257; we did not open it and do not use it.

We searched the web twice (MathOverflow and Stack Exchange excluded) for classifications of isomorphic intervals in posets of multiset partitions or factorizations. We found product decompositions of lower intervals in other families (ordered set partitions and $d$-divisible partition lattices, [arXiv:2506.23355](https://arxiv.org/abs/2506.23355); lower sets in factorization posets of noncrossing type, [arXiv:2507.00283](https://arxiv.org/abs/2507.00283); both seen through search-result descriptions), but **no statement of the results of this paper was found in what we could access.** The source reports' searches (two each, ANS-257 and ANS-259) and a grep of our own public repository came to the same conclusion. We have **not** obtained the full text of Ziegler, *On the poset of partitions of an integer* (1986) [Z86], nor read Hersh–Kleinberg [HK09] for this question. Novelty is therefore not established.

### 1.5. Plan

Section 2: the non-unit model, products, upper intervals and general intervals. Section 3: lower covers, twins, rigidity, Theorem I, Theorem G, local isomorphisms. Section 4: single-block intervals (Theorem C). Section 5: rule R2 and the normal form. Section 6: proof of Theorems 1.1 and 1.2, and the table of finite computations. Section 7: examples, counterexamples, counts, open problems. Section 8: provenance and reliability.

The proof of Section 6 is written in its final form. The reports it comes from went through two conjectures that turned out to be false or were superseded: "Conjecture A" (ANS-257: all isomorphisms come from three kinds of local replacements) and "Conjecture A′" (ANS-259: they come from the rules I₃, R3, R2 and products, true up to degree 9, false at degree 11 by Proposition 7.1); and the literal form of an intermediate claim ("the image of a simple maximal block is simple", false by Example 6.1). We mention them only here and in Section 8.

## 2. The non-unit model, products, and upper intervals

### 2.1. The model and the component decomposition

**Lemma 2.1 (non-unit model) [Lean: `le_iff_pack`, `eq_of_nonunit_eq`, `iic_iso_of_nonunit_eq`; that every $w\preceq\bar x$ arises: hand].** For $x\in V_s$, the map $z\mapsto\bar z$ is an order isomorphism $[\hat0,x]\to\downarrow\bar x\subseteq\mathcal U$. In particular $[\hat0,x]$ depends only on $\bar x$, and $V_s\cong V_{\langle s\rangle}=\downarrow\langle s\rangle$.

*Proof.* The units of $z$ are determined by $\bar z$ (colour by colour they are $s-\sum\bar z$), so the map is injective. If $z\le z'$, every non-unit block of $z$ lies inside a block of $z'$, which is non-unit, so $\bar z\preceq\bar z'$. Conversely, given a packing of $\bar z$ into $\bar z'$, fill each member $E$ of $\bar z'$ with the units $E-\sum_{f(D)=E}D$; the number of units of colour $c$ needed is at most the number $s_c-\sum_{D\in\bar z}D_c$ available in $z$, since $\sum_{E\in\bar z'}E_c\le s_c$; the remaining units are the unit blocks of $z'$. Every $w\preceq\bar x$ arises (complete it with units). $\square$

Thus all lower intervals of all $V_s$ live in one poset $\mathcal U$, and an isomorphism of lower intervals is an isomorphism $\downarrow\bar x\to\downarrow\bar y$. From now on we work in $\mathcal U$ and write $x$ for $\bar x$.

**Theorem 2.2 (component decomposition) [hand; also Lean `component_decomp`].** Let $x=x_1+\cdots+x_m$ be the decomposition of $x\in\mathcal U$ into components. Then $(z_1,\ldots,z_m)\mapsto z_1+\cdots+z_m$ is an order isomorphism $\prod_i\downarrow x_i\to\downarrow x$.

*Proof.* It suffices to treat $x=X+Y$ where no non-unit monomial divides both a member of $X$ and a member of $Y$. Let $z\preceq x$. Each member $D$ of $z$ divides a member of $x$, hence of exactly one side; write $z=z_X+z_Y$ accordingly. In a packing of $z$ into $w\preceq x$, a member $D$ of $z_X$ goes into a member $E$ of $w$ with $D\le E$, and $E$ divides a member of $x$, which must be on the side $X$ (otherwise $D$ divides members of both sides); so $E\in w_X$. Hence $z\preceq w\iff z_X\preceq w_X$ and $z_Y\preceq w_Y$, which gives bijectivity (take $w=x$) and the order isomorphism. $\square$

In $V_s$ the condition reads: two blocks are adjacent when they share at least two elements (with multiplicity). [Lean] proves one splitting step (`splitIso`, for a decomposition $x=X+Y$ with $\deg(A\wedge B)\le1$ for all $A\in X$, $B\in Y$) and the full product criterion:

**Corollary 2.3 [Lean: `lower_interval_tfae`].** For $x=\lbrace B_1,\ldots,B_k\rbrace$ the following are equivalent: (i) $[\hat0,x]\cong\prod_iV_{B_i}$ (abstractly); (ii) the map $\prod_iV_{B_i}\to[\hat0,x]$, $(P_i)\mapsto\biguplus P_i$, is injective (it is always surjective and monotone); (iii) $\deg(B_i\wedge B_j)\le1$ for all $i\ne j$.

*Proof.* (iii)⇒(ii): Theorem 2.2 with singleton components. ¬(iii)⇒¬(ii): if $\deg(B_i\wedge B_j)\ge2$, take $C\le B_i\wedge B_j$ of degree 2; splitting $C$ off $B_i$ or off $B_j$ (all else units) gives the same element. (i)⇒(ii): a surjection between finite sets of equal size is injective. $\square$

`check_mass8` confirms both statements by cardinalities for all 1,011 multisets of non-unit degree $\le8$ (up to renaming colours).

### 2.2. Upper intervals

Let $W$ be the multiset of blocks of $x\in V_s$ (units included). Regard the distinct blocks as colours with multiplicities $\mu$; then $V_W\cong V_\mu$, and $\varphi:V_W\to[x,\hat1]$, sending a partition of $W$ into groups to the multiset of group sums, is surjective and monotone ([P1, Proposition 3.1]; Lean `upMap_surjective`).

**Definition.** $W$ is *free* if there are no nonempty sub-multisets $S,T\le W$ without a common element such that $\sum S=\sum T$ and $S+T\ne W$.

**Theorem 2.4 [Lean: `upper_interval_tfae`, `card_Ici_le`].** The following are equivalent: (a) $[x,\hat1]\cong V_\mu$; (b) $\varphi$ is injective; (c) $W$ is free. Moreover $|[x,\hat1]|\le|V_\mu|$ with equality exactly in the free case, and if $W$ is free every interval $[x,y]$ is isomorphic to a lower interval of $V_\mu$ (`iccIsoOfFree`).

*Proof.* (b)⇒ order isomorphism: if $\varphi(P)\le z$, $z$ is obtained by merging groups of $\varphi(P)$; the same merging of $P$ gives $P'\ge P$ with $\varphi(P')=z$, and if $z=\varphi(Q)$ then $P'=Q$. (a)⇒(b): $\varphi$ is a surjection between sets of equal size. ¬(c)⇒¬(b): with $R=W-S-T\ne\emptyset$, the partitions $\lbrace S,T+R\rbrace$ and $\lbrace S+R,T\rbrace$ differ and have the same sums. (c)⇒(b): let $P\ne Q$ be partitions of $W$ with the same multiset of group sums. Remove the groups common to $P$ and $Q$; the remainders $P',Q'$ are nonempty, have equal sum multisets and no common group. Take $A\in P'$ and $B\in Q'$ with $\sum A=\sum B$; then $A\ne B$. Put $C=A\wedge B$, $S=A-C$, $T=B-C$. $S\ne\emptyset$: otherwise $A<B$ with equal sums, impossible since blocks are nonzero; likewise $T\ne\emptyset$; $S,T$ have no common element and $\sum S=\sum T$. Freeness gives $S+T=W$; since $A=S+C\le W=S+T$ we get $C\le T$, similarly $C\le S$, so $C=\emptyset$, $A=S$, $B=T$, $W=A+B$. The rest of $P$ partitions $B$, the rest of $Q$ partitions $A$, with equal sum multisets. If the rest of $P$ is the single group $B$, then $P=\lbrace A,B\rbrace=Q$, a contradiction. Otherwise it has a group $A'<B$ and the rest of $Q$ a group $B'\le A$ with $\sum A'=\sum B'$; $A',B'$ are nonempty without common element and $A'+B'<W$, contradicting freeness. $\square$

(The formalization supplied two steps that the source ANS-257 left implicit: the existence of $A,B$ and the nonemptiness of $S,T$; see `inconsistencies.md`, B1.)

**Corollary 2.5 [Lean: `cor25`, `cor25_not_iso`; also by hand from [P4, Theorem 1.2]].** Let $x\in V_s$ and $y\in V_t$ with $s,t$ nonempty. If $x$ and $y$ have free block multisets, $[x,\hat1]\cong[y,\hat1]$ if and only if $\mu(x)=\mu(y)$ or $\lbrace\mu(x),\mu(y)\rbrace=\lbrace(2),(1,1)\rbrace$. If $W(x)$ is free and $W(y)$ is not but $\mu(x)=\mu(y)$, the upper intervals are not isomorphic (`upper_interval_not_iso_of_rename`; the example of [P1]: $a\mid b\mid c\mid ab\in V_{(2,2,1)}$, 14 elements against 15, `upper_interval_not_determined_by_type`; the numbers 14, 15 by `check_examples`).

Isomorphisms between upper intervals of non-free $x$ are not classified; partial results are Theorem 2.7 and Proposition 2.8 at the end of Section 2.3.

### 2.3. General intervals

**Proposition 2.6 [Lean: `icc221_not_iso_lower_interval`, `icc5_not_iso_lower_interval`; (ii) also finite computation: `check_examples`].** (i) The interval $I=[a\mid b\mid c\mid ab,\ ab\mid abc]$ of $V_{(2,2,1)}$ has six elements: it has rank 2 and four middle elements ($ab\mid ab\mid c$, $ac\mid b\mid ab$, $a\mid bc\mid ab$, $a\mid b\mid abc$). It is isomorphic to no lower interval of any $V_t$. (ii) The interval $[1\mid1\mid1\mid2,\ 5]$ of $V_{(5)}$ has six elements and is isomorphic to no lower interval of any $V_t$.

*Proof of (i).* A lower interval of rank 2 is $\downarrow w$ with $w$ a single monomial of degree 3 (shapes $(3),(2,1),(1,1,1)$: 1, 2, 3 middle elements) or two monomials of degree 2 (at most 2 middle elements). $\square$ *(ii):* compared with all 44 lower intervals of rank 3 (all $w$ of rank 3, up to renaming colours, have degree $\le6$).

By [P1, Proposition 3.1], $[x,y]$ is the lower interval $[W,y]$ of the coarsening poset of $W$; by Theorem 2.4 it is a lower interval of $V_\mu$ when $W$ is free, and Proposition 2.6 shows that this reduction fails in general. Over all shapes of mass $\le7$, the source ANS-257 (not replayed here) counted the interval classes that are not lower interval classes (e.g. 0 for every shape of mass $\le4$, 1 for $(5)$, 12 for $(7)$, with the caveat that classes of rank $\ge5$ were compared only with lower intervals of degree $\le9$).

**Theorem 2.7 [Lean: `free_of_ici_iso`, `ici_not_iso_of_free_of_not_free`; added in version 2].** If $[x,\hat1]\cong V_\nu$ for some $\nu$, then the block multiset $W$ of $x$ is free. Consequently an upper interval of a free element is never isomorphic to an upper interval of a non-free element, whatever their types.

(Theorem 2.4 is the case $\nu=\mu(x)$.)

*Proof.* Let $k=|W|$. If $k\le2$, $W$ is free. Let $k\ge3$ and $\mu=\mu(W)$. Write $c_b(\lambda)$ for the number of parts $\ge b$ of $\lambda$. Comparing ranks, $|\nu|=k$.

*Atoms.* The atoms of $[x,\hat1]$ correspond to the pairs of blocks that are merged, up to equality of blocks: if merging $\lbrace a,b\rbrace$ and $\lbrace c,d\rbrace$ gives the same multiset, then $\lbrace a,b,c+d\rbrace=\lbrace c,d,a+b\rbrace$, and since $a+b\ne a,b$ this forces $\lbrace a,b\rbrace=\lbrace c,d\rbrace$. So there are $\binom{c_1}2+c_2$ atoms, for $\mu$ and for $\nu$. As $0\le c_2\le c_1$ and $k\ge3$, this number determines $c_1$ and $c_2$: the only possible coincidence, $(c_1,c_2)=(r,r)$ and $(r+1,0)$, needs $k\ge2r$ and $k=r+1$, so $k\le2$.

*Elements above one atom.* Let $y\in[x,\hat1]$ have exactly one atom below it. Every partition of $W$ with value $y$ then merges only copies of one block, or only pairs $\lbrace a,b\rbrace$ with fixed $a\ne b$. On such partitions $\varphi$ is injective, so $y$ has only one preimage $z$ and $[x,y]\cong\downarrow z$ in $V_\mu$. Hence for every poset $Q$ with exactly one atom the number $N_Q$ of elements whose lower interval is isomorphic to $Q$ satisfies $N_Q([x,\hat1])\le N_Q(V_\mu)$. If $[x,\hat1]\cong V_\nu$, then $N_Q(V_\nu)\le N_Q(V_\mu)$.

*Counting in $V_\lambda$.* By Theorem 4.1 (whose proof does not use this section) the elements of $V_\lambda$ with lower interval $V_{(b)}$ are: for $b\ge5$, $\langle u^b\rangle$; for $b=4$, $\langle u^4\rangle$ and $\langle u^3,u^2\rangle$; for $b=3$, $\langle u^3\rangle$, $\langle u^2,u^2\rangle$ and $\langle uv,uv\rangle$. Their numbers are $c_b$, $c_4+c_5$ and $c_3+c_4+\binom{c_2}2$. The elements whose lower interval is a chain with four elements are $\langle u^2,u^2,u^2\rangle$ and $\langle uv,uv,uv\rangle$; their number is $c_6+\binom{c_3}2$.

*Conclusion.* So $c_b(\nu)\le c_b(\mu)$ for $b\ge5$ and $(c_3+c_4)(\nu)\le(c_3+c_4)(\mu)$. The sum $(c_3+c_4)+\sum_{b\ge5}c_b=k-c_1-c_2$ is the same for $\mu$ and $\nu$, so all these inequalities are equalities. Then $c_6$ agrees, and the count of four-element chains gives $\binom{c_3(\nu)}2\le\binom{c_3(\mu)}2$. The case $b=4$ gives $c_4(\nu)\le c_4(\mu)$, that is, $c_4(\nu)=c_4(\mu)-a$ and $c_3(\nu)=c_3(\mu)+a$ with $a\ge0$. If $a\ge1$, then $\nu$ has at least $2a$ parts equal to 3, so $c_3(\nu)\ge2$ and $\binom{c_3(\nu)}2>\binom{c_3(\mu)}2$, a contradiction. So $\nu=\mu$, and $W$ is free by Theorem 2.4. $\square$

**Proposition 2.8 [hand; not in Lean; added in version 2].** Let $t_1,\ldots,t_r$ be the distinct blocks in $W$, $m_i$ their multiplicities and $\sigma(a)=\sum a_it_i$. Let $R(W)$ be the set of pairs $(a,b)$ of nonzero vectors with disjoint supports, $a+b\le m$, $a+b\ne m$ and $\sigma(a)=\sigma(b)$. If a bijection of the distinct blocks that preserves multiplicities carries $R(W)$ to $R(W')$, then the two upper intervals are isomorphic.

*Proof.* The order on values is induced by refinement of partitions, and any preimage of the smaller element may be used. So it suffices that $\varphi(A)=\varphi(A')$ implies $\varphi'(A)=\varphi'(A')$, and conversely. Match the groups of $A$ and $A'$ with equal sums. For matched groups $g,h$ subtract $\min(g,h)$ from both. If the result $g',h'$ has $g'+h'\ne m$, then it is trivial or in $R(W)$, and the sums are equal for $W'$. If $g'+h'=m$, then $g$ and $h$ are complementary, the other groups of $A$ partition $h$ and those of $A'$ partition $g$. If there is one other group, $A=A'$. Otherwise every other matched pair is of the first kind, and adding up gives $\sigma'(g)=\sigma'(h)$. $\square$

The converse fails for $\lbrace u,u\rbrace,\lbrace u,v\rbrace$ and for $\lbrace x,y^2,y,y\rbrace,\lbrace x,xy,y,y\rbrace$ (10 elements each). No other failure exists for $k\le6$ (finite computation in `../../scripts/upper-intervals-nonfree/`; repeated with a second program for $k\le5$ only). The general case is open (Section 7.4).

## 3. Lower covers, rigidity, Theorem I and Theorem G

**Lemma 3.1 (covers) [Lean: `covBy_iff_split`, `covBy_iff_card`; the model form: hand].** In $V_s$, $z\lessdot w$ iff $w$ arises from $z$ by merging two blocks. In $\mathcal U$, the lower covers of $w$ are obtained by replacing one member $E$ of $w$ by one of: two non-unit monomials $P,E-P$ (if $\deg E\ge4$); $E-c$ for a colour $c\in\operatorname{supp}E$ (if $\deg E\ge3$); nothing (if $\deg E=2$). Write $\mathrm{Spl}(E)$ for this set of replacements. Covers inside $\downarrow x$ are covers in $\mathcal U$. Dually, the upper covers of $z$ are obtained by adding a degree-two monomial, adding one unit to a member, or merging two members.

*Proof.* Merging two blocks of $V_s$ is, in the model, one of: two non-unit blocks merge (split, read downwards), a unit joins a non-unit block (remove a unit), two units merge (delete a degree-2 monomial). Ranks differ by one exactly in these cases. $\square$

**Lemma 3.2 (Lemma LC) [Lean: `eq_of_lowerCovers_eq`].** If $w\ne w'$ in $\mathcal U$ are both non-simple (at least two members), then $\mathrm{LC}(w)\ne\mathrm{LC}(w')$. The hypothesis is needed: $\mathrm{LC}(\langle u^3\rangle)=\mathrm{LC}(\langle u^2,u^2\rangle)=\lbrace\langle u^2\rangle\rbrace$ (Lean `lowerCovers_eq_simple_counterexample`, stated for $a^3\mid a$ and $a^2\mid a^2$ in $V_{(4)}$).

*Proof.* Suppose $\mathrm{LC}(w)=\mathrm{LC}(w')=S$. Let $E$ be a member of maximal degree $\delta$ of $w$, of multiplicity $\mu$. Since $w$ has another member, some $l\in S$ keeps a copy of $E$; $l\preceq w'$ gives a member of $w'$ divisible by $E$, so $\delta'\ge\delta$; by symmetry equality, and $E\in w'$. In $S$ the number of copies of $E$ is $\mu$ or $\mu-1$, and $\mu-1$ occurs; so $\mu=\mu'$. The elements of $S$ with $\mu-1$ copies of $E$ are exactly $\lbrace w_0+r: r\in\mathrm{Spl}(E)\rbrace$ with $w_0=w-E$, and also $\lbrace w_0'+r\rbrace$ with $w_0'=w'-E$. Taking the multiset meet over this family on both sides, $w_0+\bigwedge\mathrm{Spl}(E)=w_0'+\bigwedge\mathrm{Spl}(E)$, so $w_0=w_0'$. $\square$

**Lemma 3.3 (twins) [hand].** Call $p\ne q$ of rank $\ge2$ *twins* if $\mathrm{LC}(p)=\mathrm{LC}(q)$.
- (i) A simple element $\langle D\rangle$ with $\deg D\ge3$ is determined among simple elements by $\mathrm{LC}$: its simple lower covers are $\langle D-c\rangle$, $c\in\operatorname{supp}D$; if $|\operatorname{supp}D|\ge2$, $D$ is their least common multiple, and if $D=u^k$ the only lower cover is $\langle u^{k-1}\rangle$, which determines $D$.
- (ii) Hence a twin pair consists of one simple and one non-simple element, and each element lies in at most one twin pair.
- (iii) Twins have the same proper down-set; an isomorphism maps twin pairs to twin pairs.
- (iv) A non-simple element with a simple lower cover has exactly two members, one of degree two (Lean `simple_lowerCover_form`; the simple lower cover is unique if the other member has degree $\ge3$, `simple_lowerCover_unique`). Consequently the twin pairs are exactly $(\langle u^3\rangle,\langle u^2,u^2\rangle)$, $(\langle u^2v\rangle,\langle u^2,uv\rangle)$ and $(\langle u^4\rangle,\langle u^3,u^2\rangle)$, up to renaming colours.

*Proof of the last claim.* Let $\langle D\rangle$ (simple, $\deg D\ge3$) and $w$ (non-simple) be twins. $w$ has the simple lower covers $\langle D-c\rangle$, so by the first part $w=\langle G,m\rangle$ with $\deg m=2$; its simple lower covers are $\langle G\rangle$, and also $\langle m\rangle$ when $\deg G=2$ and $G\ne m$; equal ranks give $\deg G=\deg D-1$. If $|\operatorname{supp}D|\ge2$, $\langle D\rangle$ has at least two simple lower covers, so $\deg G=2$, $\deg D=3$, $|\operatorname{supp}D|=2$ (three colours would need three), $D=u^2v$ and $\lbrace G,m\rbrace=\lbrace u^2,uv\rbrace$. If $D=u^k$, the only simple lower cover is $\langle u^{k-1}\rangle$, so $G=u^{k-1}$. For $k=3$: $m=G=u^2$, $w=\langle u^2,u^2\rangle$. For $k\ge4$: $\langle u^{k-2},m\rangle\in\mathrm{LC}(w)$ must lie in $\mathrm{LC}(\langle u^k\rangle)=\lbrace\langle u^{k-1}\rangle\rbrace\cup\lbrace\langle u^a,u^{k-a}\rangle:2\le a\le k-2\rbrace$, so $m=u^2$; for $k\ge5$, $\mathrm{LC}(w)$ also contains the three-member element $\langle u^2,u^{k-3},u^2\rangle$ (split of $u^{k-1}$), which is not in $\mathrm{LC}(\langle u^k\rangle)$. So $k=4$ and $w=\langle u^3,u^2\rangle$; indeed $\mathrm{LC}(\langle u^4\rangle)=\mathrm{LC}(\langle u^3,u^2\rangle)=\lbrace\langle u^3\rangle,\langle u^2,u^2\rangle\rbrace$. Conversely the three pairs are twins by direct inspection. $\square$

**Proposition 3.4 (rigidity) [Lean: `iic_iso_nonunit_eq`, `iic_aut_eq_refl`, `iic_iso_ext_of_simple`].** If an isomorphism $\Theta:\downarrow x\to\downarrow y$ fixes every simple element and $\Theta^{-1}$ fixes every simple element, then $\Theta$ is the identity and $x=y$. Two isomorphisms that agree on simple elements are equal.

*Proof.* Induction on rank. $\langle\,\rangle$ is the least element and is fixed. A non-simple $z\ne\langle\,\rangle$ has non-simple image (else $\Theta^{-1}$ would move a simple element), and $\mathrm{LC}(\Theta z)=\Theta(\mathrm{LC}z)=\mathrm{LC}z$ by induction, so $\Theta z=z$ by Lemma 3.2. (The case $\langle\,\rangle$, where Lemma 3.2 does not apply, was supplied by the formalization; `inconsistencies.md`, B2.) $\square$

**Theorem 3.5 (Theorem I) [Lean: `theoremI`, `theoremI_converse`].** A bijection $\psi:M(x)\to M(y)$ induces an isomorphism $\downarrow x\to\downarrow y$, $z\mapsto\psi(z)$ (apply $\psi$ to each member), if and only if it is a gluing (Definition 1.0).

*Proof.* $z\preceq w$ is the existence of a map whose fibre sums are below the targets; for $z,w$ with members in $M(x)$, (a) makes this equivalent to $\psi z\preceq\psi w$. Every multiset over $M(y)$ is $\psi$ of a multiset over $M(x)$, and (b) maps the top to the top, so $\downarrow x$ maps onto $\downarrow y$. Conversely the top goes to the top, giving (b), and $\sum D_i\le T$ is the relation $\langle D_1,\ldots,D_r\rangle\preceq\langle T\rangle$ in $\downarrow x$. $\square$

**Theorem 3.6 (Theorem G) [Lean: `theoremG`].** For a bijection $\psi:M(x)\to M(y)$, condition (a) holds if and only if for every maximal block $B$ of $x$, $\psi$ induces an isomorphism $V_B\to V_{\psi(B)}$ (a *local isomorphism*), and $\psi^{-1}$ does so on every maximal block of $y$.

*Proof.* If $\sum D_i\le T$ then $T$ lies below a maximal block $B$, and the relation is one of $V_B$; the converse direction uses $\psi^{-1}$ and the maximal blocks of $y$. Conversely, restrict the isomorphism of (a) to $V_B$. $\square$

**Proposition 3.7 (local isomorphisms) [hand + finite computation: `check_R2`].** The monomial-induced isomorphisms $V_B\to V_{B'}$ are: if $\deg B=2$, any $B\mapsto B'$ ($V_B$ is a two-element chain; $u^2\mapsto vw$ is allowed); if $\deg B\ge3$ and $\operatorname{shape}(B)\notin E_4$, exactly those induced by a bijection of colours with $B'=\sigma(B)$; if $\operatorname{shape}(B)=(2,1)$, $B=u^2v$, a colour bijection possibly composed with the exchange $u^2\leftrightarrow uv$; if $\operatorname{shape}(B)\in\lbrace(3,1),(4),(5)\rbrace$, colour bijections only.

*Proof.* If $\deg B\ge3$ and $V_B\cong V_{B'}$ then $\operatorname{shape}(B')=\operatorname{shape}(B)$ by [P4, Theorem 1.2]; composing with a colour bijection $B'\to B$ reduces to monomial-induced automorphisms of $V_B$. For shapes outside $E_4$ all automorphisms are colour permutations [P4, Theorem 1.1(a)], which are monomial-induced. For the four shapes in $E_4$ the automorphism groups have orders $2,2,2,4$ [P4]; the computation lists their monomial-induced members: $2,1,1,1$ (`check_R2`, `check_local`). The non-trivial automorphisms of $V_{(3,1)},V_{(4)},V_{(5)}$ exchange a simple element with a non-simple one (e.g. $\langle u^3\rangle\leftrightarrow\langle u^2,u^2\rangle$). $\square$

So the gluings are exactly the bijections $M(x)\to M(y)$ that restrict to local isomorphisms on the maximal blocks of $x$ and of $y$ and map $x$ onto $y$. Bijectivity is not automatic: $\psi(uv)=\psi(uw)=ab$ is a local isomorphism on both blocks of $\langle uv,uw\rangle$ and maps it onto $\langle ab,ab\rangle$, but the two lower intervals have 4 and 3 elements.

**Corollary 3.8 (special gluings) [Lean: `theoremI3`, `ruleR3`, `ruleR3G`, `family3_iso`].** (I₃) If all members of $x$ and $y$ have degree $\le3$, every isomorphism of the divisibility posets $M(x)\cong M(y)$ that maps the multiset $x$ onto $y$ is a gluing (a degree-3 target contains at most one non-unit summand). (R3) Exchanging two colours $u,v$ inside one member $T$ of $x=\langle T\rangle+R$ gives an isomorphic interval provided the set $S$ of non-unit monomials dividing both $T$ and a member of $R$ is the same for the exchanged member and consists of $u\leftrightarrow v$ invariant monomials. (R3G) The same for a simultaneous exchange in a sub-multiset of members. (Family 3) $\langle b^2\rangle^j+\langle ab\rangle^k+\langle ab^2\rangle^l$ and $\langle ab\rangle^j+\langle b^2\rangle^k+\langle ab^2\rangle^l$ have isomorphic lower intervals ($l\ge1$). $\square$

## 4. Single blocks against several blocks

Let $\mathcal M$ be the class of posets $\downarrow w$ with $w$ having at least two members (connected or not).

**Lemma 4.2 (one step) [Lean: `coatomSplit_lower_interval`, `simple_lowerCover_form`, `simple_lowerCover_unique`].** Let $\deg B\ge3$, $q\in\operatorname{supp}B$, and $c_q=\lbrace q,B/q\rbrace$ the coatom of $V_B$ splitting off one $q$ ($B/q$ is $B$ with one $q$ removed; in the model, $c_q$ is the simple element $\langle B/q\rangle$). Then $\downarrow c_q\cong V_{B/q}$, distinct colours give distinct coatoms, and if $\Phi:V_B\to\downarrow w$ is an isomorphism with $w$ non-simple, then for each $q$ either (B) $\Phi(c_q)$ is non-simple, so $V_{B/q}\in\mathcal M$; or (A) $\Phi(c_q)=\langle G\rangle$ is simple, $w=\langle D,G\rangle$ with $\deg D=2$, and $\operatorname{shape}(G)=\operatorname{shape}(B/q)$ when $\deg B\ge4$ [P4, Theorem 1.2]. If $\deg B\ge4$, (A) occurs for at most one colour.

*Proof.* $\Phi(c_q)$ is a coatom of $\downarrow w$, i.e. a lower cover of $w$; a simple lower cover of a non-simple $w$ has the stated form, and is unique when $\deg G\ge3$; $\Phi$ is injective. $\square$

**Theorem 4.1 (Theorem C) [hand + finite computation (`check_mass8` for $\deg B\le5$, `check_C6` for $\deg B=6$); the step for two colours also Lean `theoremC_step`].** For a non-unit monomial $B$: $V_B\in\mathcal M$ if and only if $\operatorname{shape}(B)\in X'$. The partners $w$ (at least two members, $\downarrow w\cong V_B$) are, up to renaming colours:

| shape of $B$ | example | all partners $w$ |
|---|---|---|
| $(2,1)$ | $uv^2$ | $\langle u^2,v^2\rangle$, $\langle uv,v^2\rangle$, $\langle uw,vw\rangle$, $\langle uv,w^2\rangle$, $\langle uv,wa\rangle$ (all $\cong2\times2$, products) |
| $(3)$ | $u^3$ | $\langle u^2,u^2\rangle$, $\langle uv,uv\rangle$ |
| $(4)$ | $u^4$ | $\langle u^2,u^3\rangle$ |
| $(3,1)$ | $uv^3$ | $\langle v^2,uv^2\rangle$, $\langle uv,uv^2\rangle$ |
| $(4,1)$ | $uv^4$ | $\langle v^2,uv^3\rangle$ |

In particular the single-block intervals isomorphic to a connected lower interval with $\ge2$ blocks are exactly $V(u^3),V(u^4),V(u^3v),V(u^4v)$.

*Proof.* Let $r=\deg B-1$.

*Base, $\deg B\le5$ [finite computation].* A partner has rank $r\le4$ and at least two members, so its degree is at most $2r\le8$. `check_mass8` classifies all 1,011 multisets of non-unit degree $\le8$ (260 of them have $\ge2$ members and rank $\le4$) and lists every single-block class that contains a multi-block one: exactly the table.

*Degree 6 [finite computation, following Lemma 4.2].* By the base, a colour $q$ can be of type (B) only if $\operatorname{shape}(B/q)=(4,1)$. For seven of the eleven shapes of degree 6, at least two colours are of type (A), which is impossible. For $(6),(5,1),(4,2),(4,1,1)$ exactly one colour $q_0$ is of type (A); then $w=\langle D,G\rangle$ with $\deg D=2$ and $G$ of the shape of $B/q_0$, and all such candidates (4, 4, 7, 8 up to renaming; $D$ on the colours of $G$ and up to two others) are non-isomorphic to $V_B$ by exact test. Three have the right number of elements: $\langle u^2,u^5\rangle$ (11), $\langle v^2,u^3v^2\rangle$ (29), $\langle vw,uvw^3\rangle$ (38); they are separated, e.g., by the number of elements of rank two (ANS-267).

*Degree $n\ge7$, induction [hand].* Assume $V_{B'}\notin\mathcal M$ for $6\le\deg B'<n$. If $B$ has at least two colours, every $B/q$ has degree $\ge6$, so no colour is of type (B), and all (at least two) colours are of type (A), impossible. If $B=u^n$, then $w=\langle D,G\rangle$ with $G=z^{n-1}$ a power of one colour. If $D=z^2$, $|\downarrow\langle z^2,z^{n-1}\rangle|=2p(n-1)-p(n-3)$ ($p$ the partition function: the elements with and without a block $z^2$ overlap in those containing a separate $z^2$, which correspond to $V(z^{n-3})$), while $|V_B|=p(n)$; equality would mean $q(n)=q(n-1)+q(n-2)$ for $q(m)=p(m)-p(m-1)$, the number of partitions of $m$ without part 1; but removing a part 2, or else lowering the least part by one, maps the 1-free partitions of $n$ injectively onto those of $n-2$ together with the 1-free partitions of $n-1$ with a unique least part, which miss $2+2+\cdots$ ($n-1$ even) or $3+2+\cdots+2$ ($n-1\ge7$ odd); so $q(n)<q(n-1)+q(n-2)$ for $n\ge7$. If $D\ne z^2$, $D$ and $G$ share at most one unit, so $\downarrow w\cong2\times V(z^{n-1})$ (Corollary 2.3) has $2p(n-1)>p(n)$ elements (lowering the least part of a 1-free partition of $n$ is injective into the partitions of $n-1$ and misses $1^{n-1}$). The verifier checks both inequalities numerically for $7\le n\le120$ as a sanity check. $\square$

**Corollary 4.3 (family 1) [hand from Theorem 4.1; also finite computation].** For a non-unit monomial $B$ and a colour $a$: $\downarrow\langle a^2,B\rangle\cong V(B+a)$ if and only if $B\in\lbrace a^2,\ a^3,\ av,\ a^2v,\ a^3v,\ v^2\rbrace$ ($v\ne a$).

*Proof.* $\langle a^2,B\rangle$ has two members, so Theorem 4.1 forces $\operatorname{shape}(B+a)\in X'$ and $\langle a^2,B\rangle$ to be in the table for $B+a$ (note $a\in\operatorname{supp}(B+a)$). $(3)$: $B+a=a^3$, $B=a^2$, partner $\langle a^2,a^2\rangle$. $(4)$: $B=a^3$, partner $\langle a^2,a^3\rangle$. $(2,1)$: $B+a=a^2v$ gives $B=av$ and $\langle a^2,av\rangle$; $B+a=av^2$ gives $B=v^2$ and $\langle a^2,v^2\rangle$; both are in the list. $(3,1)$: $B+a=a^3v$ gives $B=a^2v$ and $\langle a^2,a^2v\rangle$ (the partner $\langle v^2,uv^2\rangle$ after renaming); $B+a=av^3$ would need $\langle a^2,v^3\rangle$, which is not a partner. $(4,1)$: $B+a=a^4v$ gives $B=a^3v$ and $\langle a^2,a^3v\rangle$; $B+a=av^4$ would need $\langle a^2,v^4\rangle$, not a partner. $\square$ `check_examples` confirms the statement for all $B$ of degree $\le6$ (72 monomials). The source ANS-259 proved this by a counting argument independent of Theorem 4.1 (two cases, $a^5$ and $a^2v^2$, by exact computation).

**Remark 4.4.** Since $X'$ consists of shapes of degree $\le5$, in any $\downarrow x$ the simple elements of degree $\ge6$ are recognized intrinsically: $z$ is simple iff $\downarrow z$ is isomorphic to a single-block poset of the same rank (for degree $\ge6$).

## 5. Rule R2 and the normal form

**Lemma 5.1 (gluing along one atom) [hand; the packing step is Lean `gluing_pack`, and the case used for R2 is proved inside Lean `ruleR2`].** Let $X,Y,R\in\mathcal U$ and $s$ a degree-two monomial such that $s$ is the only non-unit monomial dividing both a member of $X$ (resp. $Y$) and a member of $R$ (or there is none). Let $\Phi_0:\downarrow X\to\downarrow Y$ be an isomorphism that is $s$-equivariant: $\Phi_0(w+\langle s\rangle)=\Phi_0(w)+\langle s\rangle$ whenever $w,w+\langle s\rangle\in\downarrow X$, and likewise $\Phi_0^{-1}$. Then $\downarrow(X+R)\cong\downarrow(Y+R)$.

*Proof.* Write $z\preceq X+R$ as $z^X+z^R+m\langle s\rangle$ ($z^X$: members dividing only $X$-members; $z^R$: only $R$-members). Put $\Phi(z)=\Phi_0(z^X)+z^R+m\langle s\rangle$. Equivariance implies that $\Phi_0$ maps elements without $s$ to elements without $s$. $z\preceq X+R$ iff for some $m_1+m_2=m$, $z^X+m_1s\preceq X$ and $z^R+m_2s\preceq R$; by equivariance the first is $\Phi_0(z^X)+m_1s\preceq Y$. Likewise $z\preceq z'$ iff for some $m_1+m_2+m_3=m$: $z^X+m_1s\preceq z'^X$, $z^R+m_2s\preceq z'^R$, $m_3\le m'$ (a member of $z^X$ cannot go into $R$-side members, and a copy of $s$ goes anywhere), and the first relation is transported by $\Phi_0$. The inverse has the same form. $\square$

**Theorem 5.2 (rule R2) [Lean: `ruleR2`, with the finite part `r2Finite` by `decide`; finite computation `check_R2`].** Let $x=\langle T\rangle+R$, $T=u^kv^\varepsilon$ with $k\in\lbrace3,4\rbrace$, $\varepsilon\in\lbrace0,1\rbrace$, $v\ne u$, and suppose $C_u\le1$ for every member $C$ of $R$. Then $\downarrow x\cong\downarrow(\langle u^2,T-u\rangle+R)$.

*Proof.* A non-unit monomial dividing $T$ (or $u^2$, $T-u$) and some $C\in R$ has $u$-degree $\le1$, so it is $uv$ (only if $\varepsilon=1$); Lemma 5.1 applies with $s=uv$ (for $\varepsilon=0$ the two sides are separate components). The $s$-equivariant isomorphisms $V_T\to\downarrow\langle u^2,T-u\rangle$ exist: the numbers of isomorphisms / equivariant ones are $1/1$ ($u^3$), $2/2$ ($u^4$), $2/1$ ($u^3v$), $1/1$ ($u^4v$). For $u^4v$ (12 elements) the unique isomorphism is: $\langle u^3\rangle\leftrightarrow\langle u^2,u^2\rangle$, $\langle u^3,uv\rangle\mapsto\langle u^2,u^2,uv\rangle$, $\langle u^2,u^2v\rangle\mapsto\langle u^3v\rangle$, $\langle u^3v\rangle\mapsto\langle u^2,u^2v\rangle$, $\langle u^4\rangle\mapsto\langle u^2,u^3\rangle$, $\langle u^4v\rangle\mapsto\langle u^2,u^3v\rangle$, fixing the rest. The Lean proof uses a uniform switch `sig` on the part of $u$-degree $\ge2$. $\square$

R2 is not induced by monomials ($\langle u^3\rangle$ goes to a non-simple element). The source ANS-259 found, for all components of degree $\le9$, that the condition $C_u\le1$ and $k\in\lbrace3,4\rbrace$ are also necessary for the rewritten interval to be isomorphic (Remark; computation not replayed here).

**Lemma 5.3 (product rule) [Lean via Corollary 2.3; `check_R2`].** $V(u^2v)\cong2\times2\cong\downarrow\langle u^2,uv\rangle$; hence if $u^2v$ is adjacent to no other member of $x$, replacing it by $u^2,uv$ does not change $\downarrow x$ (Theorem 2.2).

**Definition 5.4.** The normal form $N$ is Definition 1.0′.

**Proposition 5.5 (normal form) [hand; the interval statement uses Theorem 5.2 and Lemma 5.3; finite computation for degree $\le8$].** $N$ is well defined, $N(N(x))=N(x)$, $\downarrow N(x)\cong\downarrow x$, and $N(x)=N(y)$ whenever $x,y$ differ by one application of R2 or of Lemma 5.3.

*Proof.* (Structural part.) A member splits in at most one colour (only one colour has degree $\ge3$). Two members cannot split in the same colour $u$ (each needs the other to have $u$-degree $\le1$). Splitting $T$ in $u$ keeps the conditions for the other splittable members: the new members $u^2$, $T-u$ have, in any colour $c\ne u$, degree $\le T_c\le1$. After all splits no further split is possible: in colour $u$ the member $u^2$ now has $u$-degree 2, and for other colours nothing changed; more generally, no operation ever removes, for any colour $u$, the existence of a member of $u$-degree $\ge2$. The second operation only creates degree-two members and leaves $u^2$, so it enables no R2 split; an R2 split never creates an isolated $u^2v$ (a produced $u^2v$ shares $u^2$ with its companion), and it keeps all adjacencies to other members (they go through $uv$, which still divides $u^{k-1}v$). Hence the result does not depend on the order and is idempotent. (Interval part.) Theorem 5.2 and Lemma 5.3. The last claim follows from idempotence and order independence. $\square$

`check_mass8` confirms idempotence and $\downarrow N(x)\cong\downarrow x$ for all 1,011 inputs of degree $\le8$ (314 change; some normal forms have degree 10).

## 6. Proof of the classification

Throughout this section $x,y\in\mathcal U$ are in normal form and $\Phi:\downarrow x\to\downarrow y$ is an isomorphism. $\Phi$ preserves rank, lower and upper covers, the number $|\mathrm{LC}|$, twin pairs, and the isomorphism type of every lower interval $\downarrow z$.

### 6.1. Good and bad elements; small ranks

An element $e$ is *bad* for $\Phi$ if exactly one of $e,\Phi(e)$ is simple; $\Phi$ is *good* if it has no bad element. For a twin pair $(p,q)$ with $p$ simple we say that $\Phi$ *crosses* at $(p,q)$ if $\Phi(p)$ is non-simple and $\Phi(q)$ simple. The bad elements of $\Phi^{-1}$ are the images of those of $\Phi$, with the same ranks. Atoms are simple and are never bad.

**Example 6.1 [finite computation: `check_examples`].** $x=\langle u^4,u^2\rangle$ is in normal form ($u^2$ has $u$-degree 2). $\downarrow x$ has 8 elements and exactly two automorphisms; the non-trivial one exchanges the twins $\langle u^4\rangle$ and $\langle u^3,u^2\rangle$ (both have the single upper cover $x$). So a simple maximal block can be sent to a non-simple element even between normal forms.

**Lemma 6.2 (Lemma P) [hand; uses Theorem 4.1].** Let $T\in M(x)$ with $\operatorname{shape}(T)\notin X$. Then $\Phi(\langle T\rangle)$ is simple, and so is $\Phi(\langle D\rangle)$ for every non-unit $D\le T$. Consequently, if $\langle D\rangle$ is bad, every $T\in M(x)$ with $D\le T$ (including $D$) has shape in $X$; and $\langle D\rangle$ with $\operatorname{shape}(D)=(5)$ is never bad.

*Proof.* If $\deg T=2$, $\langle T\rangle$ is an atom and $T$ is its only non-unit divisor. Let $\deg T\ge3$. Since $\downarrow\Phi(\langle T\rangle)\cong V_T$ and $\operatorname{shape}(T)\notin X'$, Theorem 4.1 gives $\Phi(\langle T\rangle)=\langle T'\rangle$, and $\operatorname{shape}(T')=\operatorname{shape}(T)$ by [P4, Theorem 1.2]. As $\operatorname{shape}(T)\notin E_4$, the restriction $V_T\to V_{T'}$ composed with a colour bijection $T'\to T$ is an automorphism induced by a colour permutation [P4, Theorem 1.1(a)], so it maps simple elements to simple elements. For $(5)$: $(5)\notin X'$, so Theorem 4.1 applies to $\langle D\rangle$ directly. $\square$

**Lemma 6.3 (Lemma R) [hand; uses Theorem 4.1].** Let $k$ be the least rank of a bad element and $e$ a bad element of rank $k$; replacing $\Phi$ by $\Phi^{-1}$ if necessary, $e=\langle D\rangle$ is simple and $z=\Phi(e)$ is not. Then one of: $D=u^3$ and $z=\langle m,m\rangle$ with $\deg m=2$; $D=u^2v$ and $z=\langle m_1,m_2\rangle$ with $m_1\ne m_2$ of degree 2; $D=u^4$, $z=\langle G,m\rangle$ with $\Phi(\langle u^3\rangle)=\langle G\rangle$, and $z$ of the type $\langle w^3,w^2\rangle$.

*Proof.* $k\ge2$, $\deg D\ge3$. The simple lower covers $\langle D-c\rangle$ have rank $<k$, so their images are simple lower covers of $z$. By Lemma 3.3(iv), $z=\langle G,m\rangle$ with $\deg m=2$, and $z$ has at most two simple lower covers, two exactly when $G$ is also of degree 2 and $G\ne m$. So $|\operatorname{supp}D|\le2$; if $|\operatorname{supp}D|=2$ then $z=\langle m_1,m_2\rangle$ has rank 2 and $D=u^2v$. If $D=u^{k+1}$ then $\Phi(\langle u^k\rangle)=\langle G\rangle$ and $\downarrow z\cong V(u^{k+1})$ with $z$ non-simple; by Theorem 4.1 $k+1\in\lbrace3,4\rbrace$, with $z$ of type $\langle u^2,u^2\rangle$ or $\langle uv,uv\rangle$, resp. $\langle u^2,u^3\rangle$. $\square$

**Lemma 6.4 (Lemma S2) [hand + finite computation: `check_local`].** No simple element $\langle D\rangle$ with $\operatorname{shape}(D)\in\lbrace(3,1),(4,1)\rbrace$ is bad, for $\Phi$ or $\Phi^{-1}$.

*Computation.* For $t_1=\langle u^3v,u^2\rangle$ (12 elements) and $t_2=\langle u^4v,u^2\rangle$ (20 elements) the verifier lists every $t'$ with $\downarrow t'\cong\downarrow t_i$ and every isomorphism. $t_2$: the only partner is $t_2$, with one isomorphism, mapping simple elements to simple ones. $t_1$: the partners are $t_1$ and $\langle u^4v\rangle$ (one isomorphism each); $\langle u^3v\rangle$ goes to a non-simple element only under the isomorphism to $\langle u^4v\rangle$; $\langle u^2v\rangle$ never does. Exhaustiveness of the partner lists: Section 6.6.

*Proof.* (4,1): suppose $\langle u^4v\rangle$ bad. By Lemma 6.2 the only multiple of $u^4v$ in $M(x)$ is $u^4v$ itself ($u^5v$, $u^4v^2$, $u^4vw$ have shapes outside $X$), so $u^4v$ is a member. As $x$ is in normal form, it is not R2-splittable, so another member has $u$-degree $\ge2$, and $t_2\preceq x$. Restricting $\Phi$ to $\downarrow t_2$ gives an isomorphism onto $\downarrow\Phi(t_2)$ that makes $\langle u^4v\rangle$ non-simple, contradicting the computation. (3,1): suppose $\langle u^3v\rangle$ bad. By Lemma 6.2 its multiples among the members are $u^3v$ or $u^4v$, and by normality some other member has $u$-degree $\ge2$; so $t_1\preceq x$. By the computation $\Phi(t_1)$ is a simple element of shape $(4,1)$, which is then bad for $\Phi^{-1}$; since $y$ is in normal form, this contradicts the case (4,1) applied to $\Phi^{-1}$. $\square$

### 6.2. Theorem A: bad elements are crossed twins

**Theorem 6.5 (Theorem A) [hand; uses Theorem 4.1, Lemmas 6.2–6.4].** Every bad element of $\Phi$ lies in a twin pair $(p,q)$ of one of the three types of Lemma 3.3(iv), and $\Phi$ maps it crosswise onto a twin pair $(p',q')$ of the same type: $\Phi(p)=q'$, $\Phi(q)=p'$:

| type | $p$ | $q$ |
|---|---|---|
| (3) | $\langle u^3\rangle$ | $\langle u^2,u^2\rangle$ |
| (2,1) | $\langle u^2v\rangle$ | $\langle u^2,uv\rangle$ |
| (4) | $\langle u^4\rangle$ | $\langle u^3,u^2\rangle$ |

*Proof.* Let $\langle D\rangle$ be bad and simple. By Lemma 6.2, $\operatorname{shape}(D)\in X\setminus\lbrace(5)\rbrace$, and by Lemma 6.4 it is not $(3,1),(4,1)$; so it is $(3)$, $(2,1)$ or $(4)$. A bad non-simple element $e$ is the partner of the bad simple element $\Phi(e)$ of $\Phi^{-1}$ ($y$ is in normal form), so it suffices to treat simple $p=\langle D\rangle$. In rank 2 there is no bad element of rank 1, so Lemma 6.3 applies.

*(3), $D=u^3$, $z=\Phi(p)=\langle m,m\rangle$.* Suppose $q=\langle u^2,u^2\rangle\notin\downarrow x$. The members divisible by $u^3$ are among $u^3,u^4,u^5,u^3v,u^4v$ (Lemma 6.2); $u^4,u^5,u^4v$ contain $u^2+u^2$; so there is exactly one member of $u$-degree $\ge2$, and it is $u^3$ or $u^3v$, which is then R2-splittable — contradicting normality. So $q\in\downarrow x$, and $\Phi(q)$ is a twin of $z$ other than $z$, hence simple (Lemma 3.3(ii)). $\langle wv,wv\rangle$ has no simple twin (a degree-3 monomial with the single lower cover $\langle wv\rangle$ does not exist), so $z=\langle w^2,w^2\rangle$ and $\Phi(q)=\langle w^3\rangle$.

*(2,1), $D=u^2v$, $z=\langle m_1,m_2\rangle$.* Suppose $q=\langle u^2,uv\rangle\notin\downarrow x$. The members divisible by $u^2v$ are among $u^2v,u^3v,u^4v$; $u^3v$ and $u^4v$ contain $u^2+uv$, and two copies of $u^2v$ contain $q$. So $u^2v$ is a single member and no other member is divisible by $u^2$ or $uv$; since the non-unit divisors of $u^2v$ are $u^2,uv,u^2v$, it is adjacent to no other member, and the second operation of $N$ applies — contradiction. So $\Phi(q)$ is a simple twin of $z$; a simple degree-3 twin of $\langle m_1,m_2\rangle$ exists only for $\lbrace m_1,m_2\rbrace=\lbrace a^2,ab\rbrace$ (Lemma 3.3(iv)), and then $\Phi(q)=\langle a^2b\rangle$.

*(4), $D=u^4$ (rank 3).* $\mathrm{LC}(p)=\lbrace\langle u^3\rangle,\langle u^2,u^2\rangle\rbrace$. Whether or not $\Phi$ crosses at the rank-2 pair $(\langle u^3\rangle,\langle u^2,u^2\rangle)$ (both are in $\downarrow x$), one of the two images is a simple $\langle w^3\rangle$ (an element with lower interval $\cong V_{(3)}$; [P4, 1.2]); $\langle u^2\rangle$ lies below both, and the only atom below $\langle w^3\rangle$ is $\langle w^2\rangle$, so $\Phi(\langle u^2\rangle)=\langle w^2\rangle$; the other image is non-simple with lower covers $\lbrace\langle w^2\rangle\rbrace$, hence $\langle w^2,w^2\rangle$ by Lemma 3.2. So $z=\Phi(p)$ is non-simple with the simple lower cover $\langle w^3\rangle$: $z=\langle w^3,m\rangle$, and $\downarrow z\cong V(u^4)$ forces $z$ of type $\langle a^2,a^3\rangle$ (Theorem 4.1), i.e. $m=w^2$. Suppose $q=\langle u^3,u^2\rangle\notin\downarrow x$. Members divisible by $u^4$ are among $u^4,u^5,u^4v$; $u^5$ contains $u^3+u^2$; so the only member of $u$-degree $\ge2$ is $u^4$ or $u^4v$, which is R2-splittable — contradiction. So $q\in\downarrow x$ and $\Phi(q)$ is the simple twin $\langle w^4\rangle$ of $z$. $\square$

### 6.3. Theorem B: crossings happen only in nine small components

If $\Phi$ crosses at $(p,q)$ onto $(p',q')$, then $\Phi$ maps $\mathrm{UC}(p)\cap\downarrow x$ bijectively onto $\mathrm{UC}(q')\cap\downarrow y$ and $\mathrm{UC}(q)\cap\downarrow x$ onto $\mathrm{UC}(p')\cap\downarrow y$, preserving $|\mathrm{LC}|$ and the type of lower intervals. Let $A_x$, $B_x$ be the multisets of $|\mathrm{LC}|$ over $\mathrm{UC}(p)\cap\downarrow x$ and $\mathrm{UC}(q)\cap\downarrow x$; then $A_x=B_y$ and $B_x=A_y$. In the lists below, $c\ne u$ is a colour, $m$ an arbitrary degree-two monomial (possibly involving $u$), each distinct upper cover is listed once, and the number after the colon is $|\mathrm{LC}|$ (upper covers by Lemma 3.1: add an atom, add a unit to a member, merge two members).

**Proposition 6.6 (crossing of type (3)) [hand; uses Lemma 6.4].** If $\Phi$ crosses at $(\langle u^3\rangle,\langle u^2,u^2\rangle)$, the component of $x$ containing $u^3$ is $\langle u^5\rangle$, $\langle u^3,u^2\rangle$ or $\langle u^3,u^3\rangle$.

*Proof.* $\mathrm{UC}(\langle u^3\rangle)$: $\langle u^4\rangle$:2, $\langle u^3c\rangle$:3, $\langle u^3,m\rangle$:2. $\mathrm{UC}(\langle u^2,u^2\rangle)$: $\langle u^4\rangle$:2, $\langle u^3,u^2\rangle$:2, $\langle u^2c,u^2\rangle$:3, $\langle u^2,u^2,m\rangle$:2 ($m\ne u^2$), $\langle u^2,u^2,u^2\rangle$:1. Since $A_x,A_y$ contain no 1, neither do $B_y,B_x$: $\langle u^2,u^2,u^2\rangle\notin\downarrow x$. A $\langle u^3c\rangle\in\downarrow x$ is simple of shape $(3,1)$, so by Lemma 6.4 its image is simple and lies in $\mathrm{UC}(\langle w^2,w^2\rangle)$, whose only simple member is $\langle w^4\rangle$, with $V_{(4)}\not\cong V_{(3,1)}$; so $A_x$ and (symmetrically) $A_y$ contain no 3, hence neither does $B_x$: $\langle u^2c,u^2\rangle\notin\downarrow x$. Thus the members divisible by $u^3$ are pure powers of $u$; any other member of $u$-degree $\ge2$ is a pure power of $u$ too (else $\langle u^2c,u^2\rangle\preceq x$, placing $u^2$ in the member divisible by $u^3$); members of $u$-degree $\le1$ share no non-unit monomial with pure powers of $u$. So the component consists of powers $u^{k_i}$, $k_i\ge2$, some $k_i\ge3$, and $\sum\lfloor k_i/2\rfloor$ (the number of copies of $u^2$ that pack) equals 2 ($\le2$ as $\langle u^2,u^2,u^2\rangle\notin\downarrow x$, $\ge2$ as $q\in\downarrow x$). The candidates are $\langle u^4\rangle,\langle u^5\rangle,\langle u^3,u^2\rangle,\langle u^3,u^3\rangle$, and $\langle u^4\rangle$ alone is R2-splittable. $\square$

**Proposition 6.7 (crossing of type (4)) [hand; uses Lemma 6.4, Theorem 6.5].** If $\Phi$ crosses at $(\langle u^4\rangle,\langle u^3,u^2\rangle)$, then either the component of $u^4$ is $\langle u^5\rangle$ or $\langle u^4,u^2\rangle$, or $x$ has members $u^4$ and $u^2c$ ($c\ne u$) and $\Phi$ also crosses at $(\langle u^2c\rangle,\langle u^2,uc\rangle)$.

*Proof.* $\mathrm{UC}(\langle u^4\rangle)$: $\langle u^5\rangle$:2, $\langle u^4c\rangle$:4, $\langle u^4,m\rangle$:3. $\mathrm{UC}(\langle u^3,u^2\rangle)$: $\langle u^5\rangle$:2, $\langle u^4,u^2\rangle$:3, $\langle u^3,u^3\rangle$:1, $\langle u^3c,u^2\rangle$:4, $\langle u^3,u^2c\rangle$:3, $\langle u^3,u^2,m\rangle$:3 (2 if $m=u^2$). A $\langle u^4c\rangle\in\downarrow x$ is simple of shape $(4,1)$, so its image is simple (Lemma 6.4) in $\mathrm{UC}(\langle w^3,w^2\rangle)$, whose only simple member is $\langle w^5\rangle$, and $V_{(5)}\not\cong V_{(4,1)}$; so no 4 in $A_x$, $A_y$, hence none in $B_x$: $\langle u^3c,u^2\rangle\notin\downarrow x$. No 1 in $A$: $\langle u^3,u^3\rangle\notin\downarrow x$. Let $a_x=[\langle u^5\rangle\preceq x]$ and $e_x=[\langle u^3,u^2,u^2\rangle\preceq x]$; the number of 2s is $a_x$ in $A_x$ and $a_x+e_x$ in $B_x$, so $a_x=a_y+e_y$ and $a_y=a_x+e_x$, whence $e_x=e_y=0$. By Lemma 6.2 the members divisible by $u^4$ are among $u^4,u^5,u^4c$, and $u^4c$ is excluded since $\langle u^4c\rangle\notin\downarrow x$; so the member $P$ divisible by $u^4$ is $u^4$ or $u^5$, and since $\langle u^3,u^3\rangle\notin\downarrow x$ it is the only member of $u$-degree $\ge3$. If $P=u^5$, all other members have $u$-degree $\le1$ (a $u^2$ elsewhere gives $\langle u^3,u^2,u^2\rangle$), and the component is $\langle u^5\rangle$. If $P=u^4$, normality gives another member $C_1$ with $(C_1)_u=2$, exactly one ($e_x=0$). From the proof of Theorem 6.5, $\Phi(\langle u^2\rangle)=\langle w^2\rangle$ and $\Phi(q)=\langle w^4\rangle$. If $C_1=u^2$, the component is $\langle u^4,u^2\rangle$. Otherwise $d=\deg C_1\ge3$; put $s=\langle u^3,C_1\rangle\succeq q$, of rank $d+1$; $\Phi(s)\succeq\langle w^4\rangle$ and $\Phi(s)\succeq\Phi(\langle C_1\rangle)$.
- If $\operatorname{shape}(C_1)\notin X$: by Lemma 6.2 and its proof, $\Phi$ restricted to $V_{C_1}$ comes from a colour bijection $\sigma$, with $\sigma(u)=w$ since $\Phi(\langle u^2\rangle)=\langle w^2\rangle$. If $w^4$ and $\sigma(C_1)$ packed into different members of $\Phi(s)$, its rank would be $\ge3+(d-1)>d+1$; so they lie in one member containing $\operatorname{lcm}(w^4,\sigma C_1)=w^4\sigma(C_1/u^2)$ of degree $d+2$, and rank forces $\Phi(s)=\langle w^4\sigma(C_1/u^2)\rangle$, simple. Then $s$ is bad and non-simple, so by Theorem 6.5 it is the non-simple member of a twin pair of type (3), (2,1) or (4); containing $u^3$, it would be $\langle u^3,u^2\rangle$, contradicting $\deg C_1\ge3$.
- If $\operatorname{shape}(C_1)\in X$ with $(C_1)_u=2$, then $C_1=u^2c$ ($c\ne u$). If $\Phi(\langle u^2c\rangle)$ were simple, it would be $\langle w^2e\rangle$ ($e\ne w$: it lies above $\langle w^2\rangle$ and its lower interval is $V_{(2,1)}\not\cong V_{(3)}$), and the same rank count gives $\Phi(s)=\langle w^4e\rangle$, simple of shape $(4,1)$ and bad for $\Phi^{-1}$, contradicting Lemma 6.4. So $\langle u^2c\rangle$ is bad and, by Theorem 6.5, $\Phi$ crosses there. $\square$

**Proposition 6.8 (type (2,1), first part) [hand + finite computation: Lemma 6.4's computation].** If $\Phi$ crosses at $(\langle u^2v\rangle,\langle u^2,uv\rangle)$, no member is divisible by $u^3v$. Hence (Lemma 6.2) $u^2v$ is a member, called $C_0$, and no member is a proper multiple of it.

*Proof.* Such a member is $u^3v$ or $u^4v$ (Lemma 6.2); by normality another member has $u$-degree $\ge2$, so $t_1=\langle u^3v,u^2\rangle\preceq x$; but every isomorphism from $\downarrow t_1$ keeps $\langle u^2v\rangle$ simple. $\square$

A *neighbour* of $C_0$ is a member other than (this copy of) $C_0$ divisible by $u^2$ or $uv$.

**Proposition 6.9 (type (2,1), second part) [hand + finite computation: `check_local`].** If $C_0=u^2v$ is a member and $\Phi$ crosses at $(\langle u^2v\rangle,\langle u^2,uv\rangle)$, the component of $C_0$ is $\langle u^2v,A\rangle$ with $A\in\lbrace u^2,uv,uv^2,u^2c,u^2v\rbrace$ ($c\notin\lbrace u,v\rbrace$).

*Proof.* Each step exhibits a small $t\preceq x$ such that every isomorphism from $\downarrow t$ to any lower interval keeps $\langle u^2v\rangle$ simple (the computation); restricting $\Phi$ to $\downarrow t$ would contradict the crossing. Below, $c,d\notin\lbrace u,v\rbrace$, $c\ne d$.
- (a) Degree 3: $t=\langle u^2v,u^3\rangle$ and $t=\langle u^2v,uvc\rangle$ are excluded, so no neighbour is divisible by $u^3$ or $uvc$. The degree-3 multiples of $u^2$ or $uv$ are $u^3,u^2v,u^2c,uv^2,uvc$; proper multiples of $u^2v$ are excluded by Proposition 6.8.
- (b) Degree $\ge4$: a neighbour of degree $\ge4$ has a degree-4 divisor extending $u^2$ or $uv$, i.e. one of $u^2\cdot m$, $uv\cdot m$ ($m$ of degree 2). Those divisible by $u^3$ ($u^4,u^3v,u^3c$), by $uvc$ ($uv^2c,uvc^2,uvcd$) or properly by $u^2v$ ($u^2v^2,u^2vc$) are excluded by (a) and Proposition 6.8; the remaining ones are $u^2c^2,uv^3,u^2cd$, and $t=\langle u^2v,T\rangle$ is excluded for each. So every neighbour has degree $\le3$ and is one of $u^2,uv,uv^2,u^2c,u^2v$.
- (c) At most one neighbour: $t=\langle u^2v,A,B\rangle$ is excluded for the 15 unordered pairs from $\lbrace u^2,uv,uv^2,u^2c,u^2v\rbrace$ (with repetition) and for $\lbrace u^2c,u^2d\rbrace$.
- (d) Nothing beyond: every member sharing a non-unit monomial with $C_0$ is a neighbour (the non-unit divisors of $C_0$ are $u^2,uv,u^2v$). A member $E$ adjacent to the neighbour $A$ but not a neighbour shares with $A$ a non-unit divisor not divisible by $u^2$ or $uv$: $v^2$ if $A=uv^2$, $uc$ if $A=u^2c$, none otherwise. $t=\langle u^2v,uv^2,v^2\rangle$ and $t=\langle u^2v,u^2c,uc\rangle$ are excluded.
- (e) There is a neighbour, because $q=\langle u^2,uv\rangle\in\downarrow x$ (Theorem 6.5) and $u^2+uv$ does not divide $u^2v$. $\square$

**Theorem 6.10 (Theorem B) [hand].** If $\Phi$ crosses at a twin pair, the monomials of the pair divide members of a component of $x$ of one of the nine kinds of Theorem 1.2.

*Proof.* Propositions 6.6, 6.8, 6.9 for types (3) and (2,1). For type (4), Proposition 6.7; its last alternative cannot occur: the crossing at the $(2,1)$-member $u^2c$ would have the neighbour $u^4$, divisible by $u^3$, excluded by Proposition 6.9(a) (with $c$ in the role of $v$). $\square$

### 6.4. Good isomorphisms are induced by gluings

**Lemma 6.11 (Lemma S) [hand + finite computation: `check_local`].** Let $x,y\in\mathcal U$ be arbitrary and $\Phi:\downarrow x\to\downarrow y$ a good isomorphism. Then $\Phi$ is induced by a gluing.

*Proof.* Define $\psi:M(x)\to M(y)$ by $\Phi(\langle D\rangle)=\langle\psi(D)\rangle$; it is a bijection since $\Phi$ and $\Phi^{-1}$ are good. Let $B$ be a maximal block of $x$, $B'=\psi(B)$. If $\deg B=2$, $V_B$ is a two-element chain and the restriction is induced by $\psi$. If $\deg B\ge3$, $\operatorname{shape}(B')=\operatorname{shape}(B)$ [P4, 1.2], and composing with a colour bijection $B'\to B$ yields a good automorphism of $V_B$. If $\operatorname{shape}(B)\notin E_4$ it comes from a colour permutation [P4, 1.1(a)]; for the shapes $(2,1),(3,1),(4),(5)$ the verifier lists all automorphisms: $2,2,2,4$, of which $2,1,1,1$ are good, all monomial-induced. So $\psi$ is a local isomorphism on every maximal block of $x$, and $\psi^{-1}$ on every maximal block of $y$ (same argument for $\Phi^{-1}$); by Theorem 3.6, $\psi$ satisfies (a). Let $x^*=\psi(x)$; then $M(x^*)=\psi(M(x))=M(y)$ (a local isomorphism maps $M(B)$ onto $M(\psi B)$), so by Theorem 3.5 $\Psi:z\mapsto\psi(z)$ is an isomorphism $\downarrow x\to\downarrow x^*$. $\Theta=\Phi\circ\Psi^{-1}:\downarrow x^*\to\downarrow y$ fixes all simple elements, and so does $\Theta^{-1}$; by Proposition 3.4, $\Theta$ is the identity and $x^*=y$, which is (b). $\square$

**Corollary 6.12 (Theorem W) [hand; uses Theorem 4.1].** If no maximal block of $x$ or of $y$ (arbitrary, not necessarily in normal form) has shape in $X$, every isomorphism $\downarrow x\to\downarrow y$ is induced by a gluing, which is a colour bijection on each maximal block of degree $\ge3$.

*Proof.* Every $D\in M(x)$ lies below a maximal block $B$ with $\operatorname{shape}(B)\notin X$, so $\Phi(\langle D\rangle)$ is simple by Lemma 6.2 (whose proof does not use normality); the same for $\Phi^{-1}$; so $\Phi$ is good. Lemma 6.11. $\square$ The hypothesis is needed on both sides: $\langle a^2,a^2\rangle$ has maximal blocks of shape $(2)$, its partner $\langle a^3\rangle$ has shape $(3)$.

### 6.5. Proofs of Theorems 1.1 and 1.2

**Lemma 6.13 (the small components) [finite computation: `check_local`].** Let $K$ be one of the nine multisets of Theorem 1.2, $t$ any element of $\mathcal U$ and $f:\downarrow K\to\downarrow t$ an isomorphism all of whose bad elements form twin pairs at which $f$ crosses. Then $f\circ\beta$ is good for some $\beta\in\operatorname{Aut}(\downarrow K)$.

*Computation.* Over all partners $t$ there are 44 isomorphisms; 38 satisfy the hypothesis and all 38 become good after precomposition with an automorphism. The other 6 (to the partners $\langle u^4\rangle$ of $\langle u^3,u^2\rangle$ and $\langle uv^3\rangle$ of $\langle u^2v,u^2\rangle$, $\langle u^2v,uv\rangle$) send the non-simple top to a simple element and cannot be repaired; they violate the hypothesis (the top is bad but has no twin). Automorphism group orders: $\langle u^5\rangle$ 4; $\langle u^3,u^2\rangle$ 2; $\langle u^3,u^3\rangle$ 2; $\langle u^4,u^2\rangle$ 2; $\langle u^2v,u^2\rangle$ 2; $\langle u^2v,uv\rangle$ 2; $\langle u^2v,uv^2\rangle$ 4; $\langle u^2v,u^2w\rangle$ 4; $\langle u^2v,u^2v\rangle$ 4.

*Proof of Theorem 1.2.* By Theorems 6.5 and 6.10, every bad element of $\Phi$ lies in a crossed twin pair whose monomials divide members of a small component $K$ of one of the nine kinds. A twin pair whose monomials divide members of $K$ lies in $\downarrow K$: a non-unit monomial dividing a member of $K$ can only be packed into members of the component $K$ (Theorem 2.2). The restriction $f_K=\Phi|_{\downarrow K}:\downarrow K\to\downarrow\Phi(K)$ is an isomorphism (to an arbitrary lower interval, which the computation allows), and its bad elements are the bad elements of $\Phi$ in $\downarrow K$, hence crossed twin pairs. Lemma 6.13 gives $\beta_K$ with $f_K\circ\beta_K$ good. By Theorem 2.2, $\downarrow x=\prod_K\downarrow K\times\downarrow(\text{rest})$; let $\alpha^{-1}$ act by $\beta_K$ on each small component $K$ (each actual component separately, also when several are isomorphic) and by the identity elsewhere. Then $\Phi\circ\alpha^{-1}$ is an isomorphism between normal forms whose restriction to each $\downarrow K$ is $f_K\circ\beta_K$, which is good. If $\Phi\circ\alpha^{-1}$ had a bad element, by Theorems 6.5 and 6.10 (applied to $\Phi\circ\alpha^{-1}$) it would lie in some $\downarrow K$, where the map is good. So $\Psi:=\Phi\circ\alpha^{-1}$ is good, and by Lemma 6.11 induced by a gluing; $\Phi=\Psi\circ\alpha$. $\square$

*Proof of Theorem 1.1.* By Lemma 2.1, $[\hat0,x]\cong\downarrow\bar x$, and by Proposition 5.5 $\downarrow\bar x\cong\downarrow N(x)$. If there is a gluing from $N(x)$ to $N(y)$, Theorem 3.5 gives $\downarrow N(x)\cong\downarrow N(y)$. Conversely an isomorphism $\downarrow N(x)\to\downarrow N(y)$ is $\Psi\circ\alpha$ by Theorem 1.2, and $\Psi$ is induced by a gluing from $N(x)$ to $N(y)$. $\square$

*Replay.* `check_mass8` computes the isomorphism classes of all 1,011 multisets of non-unit degree $\le8$ (365 classes, 121 with more than one member, 6,131 pairs of distinct isomorphic multisets) and finds a gluing from $N(x)$ to $N(\text{representative})$ for every $x$ (646 searches); gluings compose and invert, so this covers all pairs, and different classes cannot be glued by Theorem 3.5. The two AI referees of the source report reproduced this independently (ANS-266: 1,010 multisets without the empty one, 364 classes; ANS-267: 1,011, 365), and ANS-266 also checked the strong form, Theorem 1.2, for all 98,195 isomorphisms between normal forms with at most 600 elements and degree $\le8$ (not replayed here).

### 6.6. The finite computations and why they are exhaustive

**Table 6.1.** Every finite input of the proofs, with the check that replays it.

| Input | Used in | What is enumerated | Check |
|---|---|---|---|
| Base of Theorem C | 4.1 | all multisets of non-unit degree $\le8$ (contains every multi-block $w$ of rank $\le4$) | `check_mass8` |
| Degree 6 of Theorem C | 4.1 | the (A)/(B) analysis for 11 shapes; 23 candidates $\langle D,G\rangle$ | `check_C6` |
| Exceptional automorphisms | 3.7, 6.11 | $\operatorname{Aut}V_B$ for shapes $(2,1),(3,1),(4),(5)$ | `check_local`, `check_R2` |
| R2 base | 5.2 | isomorphisms $V_T\to\downarrow\langle u^2,T-u\rangle$, $T\in\lbrace u^3,u^4,u^3v,u^4v\rbrace$, and equivariance | `check_R2` (and Lean `r2Finite`) |
| Lemma 6.4, Proposition 6.8 | 6.4, 6.8 | all partners and isomorphisms of $\langle u^3v,u^2\rangle$, $\langle u^4v,u^2\rangle$ | `check_local` |
| Proposition 6.9 | 6.9 | all partners and isomorphisms of 23 sources (44 source–partner cases, 59 isomorphisms) | `check_local` |
| Lemma 6.13 | 1.2 | all partners and isomorphisms of the nine components (44 isomorphisms) | `check_local` |
| Example 6.1, Proposition 2.6(ii), Corollary 4.3, Proposition 7.1 | — | explicit posets | `check_examples` |
| Theorem 1.1 for degree $\le8$ | replay | 1,011 multisets | `check_mass8` |

*Partners.* For a source $t$ of rank $r$ with $a$ atoms, every $t'$ with $\downarrow t'\cong\downarrow t$ has rank $r$ and $a$ atoms. Represent the atoms of $t'$ as a graph with loops ($u^2$ a loop, $uv$ an edge); it has exactly $a$ edges and no isolated vertex (every colour of a non-unit member occurs in one of its degree-two divisors), so at most $2a$ colours. A member of $t'$ has degree $\le r+1$, its degree-two divisors are edges, and a colour with exponent $\ge2$ carries a loop. The verifier generates all such graphs up to isomorphism (counts $2,5,14,38,107$ for $a=1,\ldots,5$, cross-checked for $a\le4$ against a brute-force enumeration of edge sets), then all multisets of admissible monomials of total rank $r$ whose atom set is the whole graph, canonicalized up to renaming colours. Partners are therefore neither assumed connected nor in normal form.

*Isomorphisms.* Posets are built by lower covers (Lemma 3.1) from the top. An isomorphism is searched as a bijection, in order of rank, that maps the set of lower covers of each element exactly onto the set of lower covers of its image; a colour-refinement hash only restricts the candidates (equal invariants give equal hashes, so nothing is missed). All isomorphisms are enumerated where the proofs need all of them. A gluing is searched among the label-preserving isomorphisms of the divisibility posets $M(x)\to M(y)$ (labels: degree, multiplicity as a member, $|V_D|$), and (a) is then checked in both directions on every $V_D$.

*Independence.* The verifier is adapted from the program written by the OpenAI Codex referee (ANS-267) and restructured; it reads no external data. The Claude referee (ANS-266) reproduced the same finite inputs with an independent program. Agreement of three implementations written by AI systems is evidence, not proof, that the enumerations are correct.

## 7. Examples, counterexamples and open problems

### 7.1. Four local rules do not suffice

Up to degree 9 every isomorphism class of lower intervals of connected components is generated by renaming colours and four local rules: I₃, R3 (Corollary 3.8), R2 and the product rule (ANS-259; computation not replayed here).

**Proposition 7.1 [Lean: `cex_iso`, `cex_not_ruleEquiv`; finite computation: `check_examples`].** $x=\langle c^2,b^2c^2,ac,abc\rangle$ and $y=\langle c^2,b^2c^2,ab,abc\rangle$ (degree 11) have isomorphic lower intervals (136 elements each), induced by the gluing exchanging $ab\leftrightarrow ac$ and fixing the other monomials (on $b^2c^2$ it is the identity, on $abc$ the colour exchange $b\leftrightarrow c$; the only shared monomial $bc$ is fixed). But $x$ and $y$ are not connected by any sequence of renamings and applications of I₃, R3, R2 and the product rule, in either direction and applied to unions of components (`RuleStep` in Lean). Both are in normal form and have maximal blocks of shapes $(2,2)$, $(1,1,1)$ outside $X$, so Corollary 6.12 applies. $\square$

The gluing here is a simultaneous colour exchange in two members (R3G). The source ANS-263 found five more classes of this kind in degree 11 and one in degree 13 (not replayed).

### 7.2. Families

**Example 7.2 [Lean for family 3; `check_examples` for small cases].** (Family 3) $\langle b^2\rangle^k+\langle ab^2\rangle$ and $\langle ab\rangle^k+\langle ab^2\rangle$ have isomorphic lower intervals for every $k$ (Lean `family3_iso`, all $j,k,l$; the swap $b^2\leftrightarrow ab$ is a labelled-poset isomorphism, rule I₃). (Family W) $\langle ac\rangle^h\langle bc\rangle^i\langle c^2\rangle^k\langle bc^2\rangle^l\langle ac^2\rangle^m$ and $\langle a^2\rangle^h\langle b^2\rangle^i\langle ab\rangle^k\langle ab^2\rangle^l\langle a^2b\rangle^m$ ($l,m\ge1$), by I₃. (Family 1) Corollary 4.3. (R2 in context) $\langle ab^3,a^2b\rangle$, $\langle b^2,ab^2,a^2b\rangle$ and $\langle bc,bc^2,ac^2\rangle$ have isomorphic lower intervals (26 elements; ANS-257).

### 7.3. Counts

**Table 7.2 [finite computation: `check_mass8`].** Multisets of non-unit monomials up to renaming colours, by total degree $m$, and isomorphism classes of their lower intervals (cumulative).

| $m$ | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| multisets of degree $m$ | 1 | 2 | 3 | 12 | 23 | 84 | 204 | 682 |
| multisets of degree $\le m$ | 1 | 3 | 6 | 18 | 41 | 125 | 329 | 1,011 |
| classes, degree $\le m$ | 1 | 2 | 5 | 10 | 21 | 59 | 139 | 365 |

(Of the 1,011, 274 are nonempty and connected.) The source ANS-257 also counted, at the level of connected components and single blocks of degree $\le9$, 1,075 factor types in 951 interval classes and listed all non-trivial coincidences (31 classes at the factor level, ANS-259); these mass-9 counts were not replayed here.

### 7.4. Open problems

1. **General intervals.** Classify $[x,y]$ up to isomorphism. By [P1, Proposition 3.1] and Theorem 2.4 the free case reduces to lower intervals of $V_\mu$; Proposition 2.6 shows that general intervals are not lower intervals, and from mass 5 on there are interval classes that are not lower interval classes.
2. **Upper intervals of non-free elements.** When are $[x,\hat1]$ and $[y,\hat1]$ isomorphic if the block multisets are not free? By Theorem 2.7 both are then non-free. Conjecture: apart from the two exceptional pairs after Proposition 2.8, exactly when a multiplicity-preserving bijection of the distinct blocks carries $R(W)$ to $R(W')$.
3. **Formalization.** Theorem 1.1 and the steps of its proof are in Lean since version 2 (Section 1.3). So are Theorem 1.2, Corollary 2.5, Propositions 2.6 and 3.7 and Corollary 6.12. What is left are remarks, the counts of Section 7.3 and the numerical examples.
4. **Counting.** Is there a formula or a generating function for the number of isomorphism classes of lower intervals of degree $\le m$ (Table 7.2)?
5. **Automorphism groups.** Corollary (2) of Section 1.2 describes $\operatorname{Aut}[\hat0,x]$ as generated by gluings and small-component automorphisms; determine its structure (e.g. when it is a semidirect product, and its order) explicitly.
6. **Other families.** Do analogous classifications hold for the lower intervals of the Möbius-relevant subposets studied in [P2], or for ordered factorizations?

## 8. Provenance and reliability

**All mathematics, programs, formalizations and referee reports involved were produced by AI systems. No human has verified any proof, computation or formalization.**

### 8.1. Sources

| Result here | Source report | Checked by |
|---|---|---|
| Theorems 2.2, 2.4, Corollaries 2.3, 2.5, Proposition 2.6 | ANS-257 (Claude) | ANS-258 (Claude; recomputation for mass $\le7$); Lean `Intervals.lean` |
| Lemma 2.1, Theorem 3.5, Corollary 3.8, Lemma 5.1, Theorem 5.2, Corollary 4.3 (counting proof) | ANS-259 (Claude) | ANS-260 (Claude); Lean `IntervalRigidity.lean`, `IntervalGluing.lean`; ANS-267 (Codex) for R2 and Lemma 5.1 |
| Theorem 4.1, Lemma 3.2, Corollary 6.12 | ANS-261 (Claude) | ANS-262 (Claude; recomputation of the base and of Lemma LC for mass $\le8$); Lean for Lemma 3.2 and the rigidity; ANS-267 (Codex) |
| Proposition 7.1, Theorem 3.6, Proposition 3.7, normal form | ANS-263 (Claude) | ANS-264 (Claude); Lean `IntervalGluing.lean`; ANS-267 (Codex) |
| Section 6 (Theorems 6.5, 6.10, Lemmas 6.2–6.4, 6.11, 6.13), Theorems 1.1, 1.2 | ANS-265 (Claude) | ANS-266 (Claude, same model family as the author; independent code), ANS-267 (OpenAI Codex, a different system; independent code; "accept after listed edits", six items, all applied to ANS-265 by the coordinator) |

*This manuscript.* Written by Anthropic Claude (Opus family) from the source reports and the Lean files, on 2026-12-16. The proofs were rewritten in one notation, steps left implicit in the sources were supplied, and the points where the sources had errors or gaps are listed in `inconsistencies.md`. The verifier `verify/` was assembled from the Codex referee's program and checks every finite input of the proofs. This text was refereed once by AI (ANS-268, Anthropic Claude, the same model family as the author); **no human has refereed it.**

### 8.2. Refereeing and verification history

1. ANS-258 (Claude) on ANS-257: "publish after replacements"; Theorems 1, 2, the corollary and Proposition 3 correct; recomputation of all 4,239 elements of mass $\le7$.
2. Lean `Intervals.lean` (2026-12-16): Theorem 1 (here 2.4), the corollary of Theorem 2 (here 2.3), Proposition 3 (here 2.6(i)); the formalization supplied two implicit steps of Theorem 2.4 (B1).
3. ANS-260 (Claude) on ANS-259: "publish after replacements"; two small gaps filled.
4. ANS-262 (Claude) on ANS-261: "publish after replacements"; corrected the claim "ψ is a colour bijection on every maximal block" for degree-two blocks (B3).
5. Lean `IntervalRigidity.lean`: Lemma LC, rigidity, Theorem I and its converse, I₃, R3, family 3; the formalization noticed that the bottom element needs separate treatment (B2).
6. ANS-264 (Claude) on ANS-263: "publish after replacements"; fourteen replacements, among them a hand proof of Proposition 7.1(ii).
7. Lean `IntervalGluing.lean`: Proposition 7.1, R3G, Theorem G, R2 with the packing form of Lemma 5.1, one step of Theorem C.
8. ANS-266 (Claude) on ANS-265: "publish after replacements", four replacements (supplied steps); independent recomputation of all finite inputs and of Theorem 1.1 and Theorem 1.2 for degree $\le8$.
9. **ANS-267 (OpenAI Codex, a different system) on ANS-265: "accept after listed edits"**; found that Lemma P and Lemma S omitted the degree-two case ($V_{(2)}\cong V_{(1,1)}$), a reversed divisibility in Proposition 4.4(a), missing parameter conventions in the upper-cover lists, missing computation labels on P, R, W and $N$, and an imprecise description of $\alpha$; independent recomputation of all finite inputs. The Codex referee states that it read part of the author's proof before completing its own reconstruction, so the review is "independent-code, not fully proof-blind".

10. ANS-268 (Claude, same model family) on version 1 of this paper: "publish after replacements", nineteen replacements, no error in the proofs of Theorems 1.1 and 1.2; corrected two summary sentences that described gluings as families of colour bijections (false for degree-two blocks) and omitted bijectivity, several marks [Lean] that were too strong, and the description of the nine small components.

11. Lean `ClassificationBase`, `Normal`, `C`, `A`, `B`, `S`, `Local2`, `Local3`, `ThmB`, `Cconv`, `Cor`, `K`, `Main`, `Theorem` (2026-12-16, after version 1): Theorem 1.1 without hypotheses, Theorem 4.1, Theorems 6.5 and 6.10, Lemmas 6.2–6.4, 6.11, 6.13 and Corollaries 4.3, 6.12. The formalization found one defect, in the wording of Definition 1.0′ for a one-element set of colours (corrected in version 1 after the refereeing, see `inconsistencies.md`), and no other error. It does not use [P4, Theorem 1.1].

**Points that most need a reader's scrutiny.** For Theorem 1.1: (0) that the Lean definitions mean what Sections 1.1 and 1.2 say. For Theorem 1.2 and the proofs in this text: (1) The case analyses of Section 6.3 (upper-cover lists; Propositions 6.7 and 6.9). (2) The exhaustiveness of the partner enumeration (Section 6.6) and the correctness of the verifier. (3) The proof of Theorem 4.1 for degree 6 and in the induction. (4) Proposition 5.5. (5) That the Lean definitions mean what Section 1.1 says.

No outward write, submission or message was made in preparing this manuscript.

## 9. References and access scope

- **[P1]** *Cohen–Macaulay and shellable posets of multiset partitions: a complete classification*, AI-produced companion paper. [Companion manuscript](../cm-classification/paper.md), Section 3 (Proposition 3.1 and the two false simplifications).
- **[P2]** *Order structure and Möbius sign alternation of multiset-partition posets*, AI-produced companion paper. [Companion manuscript](../moebius-order/paper.md). Mentioned only in Section 7.4.
- **[P4]** *Automorphisms and reconstruction of the factorization posets*, AI-produced companion paper, version 3. [Companion manuscript](../automorphisms/paper.md); Theorems 1.1(a) and 1.2, proved in Lean (`../../lean/Automorphisms8.lean`: `autFromPrimes_iff`, `expMultiset_eq_of_iso`, `factorizationPartitionIso`).
- **[ANS-257]–[ANS-268]** Internal AI-produced research and referee reports (2026-12-16), in this repository under `../../reviews/`.
- **[LEAN]** `../../lean/Intervals.lean`, `../../lean/IntervalRigidity.lean`, `../../lean/IntervalGluing.lean`, the modules `../../lean/Classification*.lean`, and their description in `../../lean/README.md`.
- **[Z86]** Günter M. Ziegler, *On the poset of partitions of an integer*, Journal of Combinatorial Theory, Series A **42** (1986), 215–222. [DOI 10.1016/0097-3165(86)90092-0](https://doi.org/10.1016/0097-3165(86)90092-0). **Full text not obtained.**
- **[HK09]** Patricia Hersh and Robert Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, Contemporary Mathematics **479** (2009), 113–119. **Not reread for this manuscript.**
- Found by search-result description only, not used: B. E. Sagan and S. Sundaram, ordered set partition posets ([arXiv:2506.23355](https://arxiv.org/abs/2506.23355)); continuous noncrossing partitions and weighted circular factorizations ([arXiv:2507.00283](https://arxiv.org/abs/2507.00283)); the Möbius function of factorizations with a simple prime factor ([arXiv:2611.18194](https://arxiv.org/abs/2611.18194)). Hashimoto (1951) on unique product decompositions: cited in ANS-257, not opened, not used.
