Rendering note: GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

# Automorphisms and reconstruction of the factorization posets

Produced by AI systems (Anthropic Claude as author of this manuscript and of the source reports, Anthropic Claude and OpenAI Codex as referees, AI agents as authors of the Lean files, Anthropic Claude as coordinator); see Section 12 'Provenance and reliability'

> Claim: every automorphism of the refinement poset $V_\lambda$ of the multiset partitions of shape $\lambda$ (equivalently, of the poset of unordered factorizations of $n=\prod p_i^{\lambda_i}$) is induced by a permutation of the colours (primes) with equal multiplicity **if and only if** $\lambda\notin\lbrace(2,1),(3,1),(4),(5)\rbrace$; the action is faithful except for $\lambda=(1,1)$, where the swap of the two colours acts trivially. For the four exceptional shapes the automorphism group has order $2,2,2,4$ (for $(5)$ it is $(\mathbb Z/2)^2$). In particular the refinement order on the partitions of an integer $n$ has no automorphism other than the identity if and only if $n\notin\lbrace4,5\rbrace$. Moreover $V_\lambda$ determines $\lambda$, the only coincidence being $V_{(2)}\cong V_{(1,1)}$.  
> Evidence: proved in Lean 4 with Mathlib, `../../lean/Automorphisms8.lean` (9,379 lines; theorems `autFromPrimes_iff`, `autFromPrimePerm_iff`, `expPermMulEquiv`, `primeMapIso_faithful`, `card_aut_exceptions`, `expMultiset_eq_of_iso`, `iso_iff_small`, `iso_pq_sq`, `factorizationPartitionIso`, `multisetPartition_iso_factorization`, among others), with the standard axioms only and no computation outside Lean. The Lean file also defines the multiset-partition poset (`MultisetPartition`) and proves it isomorphic to the factorization poset, and states the main theorem with literal exponent-preserving permutations of the primes (`AutFromPrimePerm`) and as a group isomorphism (`expPermMulEquiv`). The orders of the four exceptional groups are Lean theorems about the specific posets $\mathrm{Fac}(12)$, $\mathrm{Fac}(24)$, $\mathrm{Fac}(16)$, $\mathrm{Fac}(32)$ only; they transfer to every choice of primes because posets of the same shape are isomorphic (a combination of Lean isomorphisms, not a single Lean statement). Not in Lean: the non-faithfulness at $(1,1)$ and faithfulness for mass $\le2$, the structure $(\mathbb Z/2)^2$ for $(5)$ (deduced by hand from the Lean statements; also confirmed by the bundled computation), and the final conjugation that restates the theorems on `Factorization n` for `MultisetPartition s`. Sections 2–9 are a human-readable reconstruction of the Lean proof (Section 1.3 lists what is and is not formalized). Appendix A summarizes the earlier computer-assisted proof of version 2, kept as independent support.  
> Replay: Lean: compile `../../lean/Automorphisms8.lean` in a Mathlib project (`../../lean/README.md`; the coordinator's recompilation is recorded there, about 16 s and 3.7 GB; it was not rerun for this revision). Independent computational confirmation of Theorem 1.1(b) and the checks of Appendix A: `python3 verify/run_all.py`: OVERALL PASS, 7 of 7 checks, 170 s, peak 206 MB (Python 3.9.6, one laptop, 2026-12-16 JST; `verification_summary.txt`).  
> Status: AI-produced; **no human has verified any proof, computation or formalization.** The Lean files are machine-checked; the prose proof below was reconstructed from them by an AI system. Version 3 had one AI referee report (ANS-256, Anthropic Claude, the same model family as the author, so not an independent review; on the text written against `Automorphisms7.lean`); the update to `Automorphisms8.lean` was made after that report and has not been refereed. The identification of the Lean poset with $V_\lambda$ is formalized (Section 1.3); what remains is to read that the Lean definitions say what the paper's definitions say. No novelty is claimed beyond "not found in what we could access" (Section 1.4); in particular we have **not** read Ziegler's 1986 paper on the poset of partitions of an integer, and we do not know whether the one-colour statement is in it.

2026-12-16 (version 3: the computer-assisted proof of version 2 is replaced by the proof of the Lean formalization, which also classifies the exceptional shapes; version 2 is summarized in Appendix A)

## Abstract

For a shape $\lambda=(\lambda_1,\ldots,\lambda_d)$ let $V_\lambda$ be the poset of partitions of the multiset $\lbrace 1^{\lambda_1},\ldots,d^{\lambda_d}\rbrace$ ordered by refinement; equivalently, the poset of unordered factorizations of $n=\prod_ip_i^{\lambda_i}$ into factors larger than one, ordered by merging factors. Permutations of colours of equal multiplicity act on $V_\lambda$; call this group $G_\lambda$. We prove that every automorphism of $V_\lambda$ is induced by $G_\lambda$ if and only if $\lambda\notin\lbrace(2,1),(3,1),(4),(5)\rbrace$, and that the action is faithful except for $\lambda=(1,1)$; the four exceptional shapes have automorphism groups of orders $2,2,2,4$. In particular the refinement poset of the partitions of an integer $n$ is rigid if and only if $n\ne4,5$. We also prove that the isomorphism type of $V_\lambda$ determines $\lambda$, except that $V_{(2)}\cong V_{(1,1)}$. These statements are formalized in Lean 4 (the orders of the exceptional groups for one choice of primes each); the proof given here follows the formalization and uses no finite case list beyond the posets $V_{(6)}$, $V_{(7)}$ and the four exceptional posets (at most seven elements each; $V_{(6)}$ and $V_{(7)}$ have 11 and 15). Its ingredients are local invariants preserved by automorphisms. For one colour, the "hooks" $\lbrace k,1^{n-k}\rbrace$ are fixed one by one by counting upper covers. For several colours, an automorphism that fixes every singleton coatom $\lbrace q,n/q\rbrace$ is the identity (by a strong induction on $n$ that uses numbers of upper covers); the exponent of $q$ is read off from the elements not below $\lbrace q,n/q\rbrace$; and singleton coatoms are recognized among all coatoms by four properties: being adjacent to every other coatom, having two common lower covers with another coatom, the number of lower covers, and having two lower covers with at most two upper covers each. At the four exceptional shapes, an exchange of two "twin" elements is an automorphism that no colour permutation induces. An earlier, computer-assisted proof of the main theorems (version 2) is summarized in an appendix.

## 1. Introduction

### 1.1. Definitions and notation

A *shape* is a nonincreasing tuple of positive integers $\lambda=(\lambda_1,\ldots,\lambda_d)$; $d=d(\lambda)$ is its number of colours and $N=\lvert\lambda\rvert=\sum_i\lambda_i$ its *mass*. We identify $\lambda$ with the vector $(\lambda_1,\ldots,\lambda_d)\in\mathbb N^d$; $e_i$ is the $i$-th unit vector. A *block* is a nonzero vector of $\mathbb N^d$; its mass is the sum of its coordinates. For a nonzero $v\in\mathbb N^d$, a *multiset partition* of $v$ is a finite multiset of blocks with sum $v$.

$V_\lambda$ is the set of multiset partitions of $\lambda$, ordered by refinement: $\pi\le\pi'$ if the blocks of $\pi$ can be grouped so that the group sums are exactly the blocks of $\pi'$ (with multiplicity). It has a least element $\hat0$ (all blocks of mass one) and a greatest element $\hat1=\lbrace\lambda\rbrace$. For $\lambda=(1^n)$ it is the partition lattice $\Pi_n$, and for $\lambda=(n)$ it is the refinement order on the partitions of the integer $n$ [Z86].

**The factorization model.** Fix distinct primes $p_1,\ldots,p_d$ and put $n=\prod_ip_i^{\lambda_i}$. Let $\mathrm{Fac}(n)$ be the set of finite multisets of integers $\ge2$ with product $n$ (the *factorizations* of $n$), ordered by $x\le y$ if the factors of $x$ can be grouped so that the products of the groups are exactly the factors of $y$. Sending a factor $\prod_ip_i^{v_i}$ to the block $v$ is an isomorphism $\mathrm{Fac}(n)\cong V_\lambda$. **From Section 2 on we work in $\mathrm{Fac}(n)$**, as the Lean formalization does. Dictionary: colour $i$ = prime $p_i$; $\lambda$ = the multiset of exponents of $n$ (its prime signature); mass $N$ = $\Omega(n)$, the number of prime factors with multiplicity; a block of mass one = a factor that is a prime; $\hat0$ = the multiset of prime factors of $n$ with multiplicity; the number of blocks $b(\pi)$ = the number of factors $\lvert x\rvert$.

Notation for an integer $n\ge2$: $e_q=v_q(n)$ is the exponent of the prime $q$; $\omega(n)$ the number of distinct primes; $\tau(x)$ the number of divisors of $x$. A *coatom* is a factorization $\lbrace a,b\rbrace$ with two factors ($ab=n$, $a,b\ge2$). For a prime $q\mid n$ with $n/q>1$ the *singleton coatom* is $c_q=\lbrace q,n/q\rbrace$ (the $c_i=\lbrace e_i,\lambda-e_i\rbrace$ of version 2), and more generally $c_{q,k}=\lbrace q^k,n/q^k\rbrace$ when $q^k\mid n$ and $n/q^k\ge2$. We write $x\lessdot y$ ($y$ *covers* $x$) when $x\le y$ and $\lvert x\rvert=\lvert y\rvert+1$; *lower* and *upper covers* are meant in $\mathrm{Fac}(n)$.

$G_\lambda$ is the group of permutations $g$ of $\lbrace1,\ldots,d\rbrace$ with $\lambda_{g(i)}=\lambda_i$; it is $\prod_vS_{m_v}$, $m_v=\#\lbrace i:\lambda_i=v\rbrace$. In the factorization model it is the group of permutations $f$ of the prime divisors of $n$ with $e_{f(q)}=e_q$, acting by $x\mapsto\lbrace\hat f(t):t\in x\rbrace$, where $\hat f(\prod q^{a_q})=\prod f(q)^{a_q}$ is the multiplicative extension. We say *every automorphism is induced by $G_\lambda$* if every automorphism is of this form, and *$\operatorname{Aut}(V_\lambda)=G_\lambda$* if moreover the action is faithful.

### 1.2. Main results

The label *[Lean]* marks a statement proved in the Lean files (Section 1.3); for statements about $V_\lambda$ and $G_\lambda$ this goes through the Lean isomorphism with `MultisetPartition` and Lemma 2.5, both also in Lean, and the final conjugation by that isomorphism is done on paper; *[hand]* marks a short argument given here and not formalized.

**Theorem 1.1 (automorphisms).** Let $\lambda$ be a shape of mass at least one.
(a) *[Lean]* Every automorphism of $V_\lambda$ is induced by $G_\lambda$ **if and only if** $\lambda\notin\lbrace(2,1),(3,1),(4),(5)\rbrace$. The action of $G_\lambda$ on $V_\lambda$ is faithful for every $\lambda\ne(1,1)$ (*[Lean]* for mass $\ge3$, *[hand]* for mass $\le2$); for $\lambda=(1,1)$ the group $G_\lambda\cong\mathbb Z/2$ acts trivially on the two-element chain $V_{(1,1)}$. Consequently $\operatorname{Aut}(V_\lambda)\cong G_\lambda\cong\prod_vS_{m_v}$ for every $\lambda\notin\lbrace(1,1),(2,1),(3,1),(4),(5)\rbrace$, and $\operatorname{Aut}(V_{(1,1)})$ is trivial.
(b) *[Lean for the orders, for one choice of primes; [hand] for the structure $(\mathbb Z/2)^2$]* The automorphism groups of the four exceptional shapes are:

| $\lambda$ | Lean instance | $\lvert V_\lambda\rvert$ | $\lvert G_\lambda\rvert$ | $\operatorname{Aut}(V_\lambda)$ | generating automorphisms (in $\mathrm{Fac}(n)$ and in $V_\lambda$) |
|---|---|---:|---:|---|---|
| $(2,1)$ | $n=12$ | 4 | 1 | $\mathbb Z/2$ | exchange $\lbrace4,3\rbrace\leftrightarrow\lbrace2,6\rbrace$, i.e. the atoms $\lbrace(2,0),(0,1)\rbrace\leftrightarrow\lbrace(1,0),(1,1)\rbrace$ |
| $(3,1)$ | $n=24$ | 7 | 1 | $\mathbb Z/2$ | exchange $\lbrace2,12\rbrace\leftrightarrow\lbrace4,6\rbrace$, i.e. $\lbrace(1,0),(2,1)\rbrace\leftrightarrow\lbrace(2,0),(1,1)\rbrace$ |
| $(4)$ | $n=16$ | 5 | 1 | $\mathbb Z/2$ | exchange $\lbrace2,8\rbrace\leftrightarrow\lbrace4,4\rbrace$, i.e. $1{+}3\leftrightarrow2{+}2$ |
| $(5)$ | $n=32$ | 7 | 1 | $(\mathbb Z/2)^2$ (Lean: order 4) | exchange $\lbrace2,16\rbrace\leftrightarrow\lbrace4,8\rbrace$ ($1{+}4\leftrightarrow2{+}3$); exchange $\lbrace2,2,8\rbrace\leftrightarrow\lbrace2,4,4\rbrace$ ($1{+}1{+}3\leftrightarrow1{+}2{+}2$) |

Each generating automorphism exchanges two elements of the same rank having the same elements below and above them ("twins") and fixes everything else. The Lean statements are `card_aut_exceptions` ($\lvert\operatorname{Aut}\mathrm{Fac}(n)\rvert=2,2,2,4$ for $n=12,24,16,32$) and `aut12`, `aut24`, `aut16`, `aut32a`, `aut32b` (the exchanges); they concern these four integers only. Since $\mathrm{Fac}(n)\cong V_\lambda$ for every $n$ of shape $\lambda$, whatever the primes, the orders hold for every such $n$; the failure of `AutFromPrimes` is proved in Lean for all primes directly (`not_autFromPrimes_sq_mul`, `not_autFromPrimes_cube_mul`, `not_autFromPrimes_pow_four`, `not_autFromPrimes_pow_five`). For $(5)$, a group of order 4 containing the two distinct involutions `aut32a`, `aut32b` is $(\mathbb Z/2)^2$, since $\mathbb Z/4$ has only one involution; this step is not in Lean.

*Relation to earlier texts.* Version 2 (and a draft of version 3) spoke of "five exceptional shapes" $(1,1),(2,1),(3,1),(4),(5)$, meaning the shapes with $\operatorname{Aut}(V_\lambda)\not\cong G_\lambda$; of these, $(1,1)$ fails only faithfulness (its one automorphism, the identity, is induced by $G_\lambda$), so in the sense of "every automorphism is induced by $G_\lambda$" exactly the four shapes of (b) are exceptional.

**Theorem 1.2 (reconstruction; [Lean]).** If $V_\lambda\cong V_{\lambda'}$ then $\lambda=\lambda'$, except that $V_{(2)}\cong V_{(1,1)}$ (both are two-element chains). In the factorization model: for $n,m\ge2$, $\mathrm{Fac}(n)\cong\mathrm{Fac}(m)$ implies that $n$ and $m$ have the same multiset of exponents, unless one is the square of a prime and the other a product of two distinct primes.

**Corollary 1.3 (one colour; [Lean], with [hand] for the structure at $n=5$).** The refinement poset of the partitions of the integer $n\ge1$ has only the identity automorphism if and only if $n\ne4,5$. For $n=4,5$ its automorphism group is $\mathbb Z/2$, $(\mathbb Z/2)^2$.

**Corollary 1.4.** The poset of unordered factorizations of an integer $M>1$ determines the multiset of exponents in the prime factorization of $M$ (its prime signature), except that a prime square and a product of two distinct primes give isomorphic two-element chains. Every automorphism of the poset is induced by a permutation of the prime divisors of $M$ preserving their exponents if and only if $M$ is not of the form $a^2b$, $a^3b$, $a^4$ or $a^5$ ($a\ne b$ primes).

For $\lambda=(1^n)$, Theorem 1.1 reproduces the classical fact $\operatorname{Aut}(\Pi_n)\cong S_n$ for $n\ge3$; this case is not claimed as new.

We also record a known fact from the source corpus, for completeness.

**Proposition 1.5 (self-duality; proved in [ANS-202, P5], refereed in [ANS-203, §13]; not in Lean).** $V_\lambda$ is self-dual if and only if it is rank-symmetric, if and only if $\lvert\lambda\rvert\le3$.

*Sketch.* By Proposition 2.2 below, $V_\lambda$ has $\binom d2+a$ atoms ($a=\#\lbrace i:\lambda_i\ge2\rbrace$) and $s(\lambda)$ coatoms (formula (2.1)); a direct comparison shows these differ when $N\ge4$, and posets of rank at most two are self-dual. The full argument is in [ANS-202, P5]. $\square$

### 1.3. What is machine-checked, and what remains to be trusted

The Lean files are `../../lean/Automorphisms.lean`, …, `../../lean/Automorphisms8.lean`; each begins with the previous one verbatim (`Automorphisms8.lean` adds one import, `Mathlib.Algebra.Order.Group.End`, before the 8,599 lines of `Automorphisms7.lean`), so `Automorphisms8.lean` (9,379 lines) contains everything. The coordinator's recompilations (recorded in `../../lean/README.md`; Lean `v4.33.1`, Mathlib `v4.33.1`; for `Automorphisms8.lean` about 16 s and 3.7 GB) reported exit code 0, no errors, no `sorryAx`, and every `#print axioms` within `[propext, Classical.choice, Quot.sound]`; the files contain no `native_decide`. No computation outside Lean is used; finite facts about the base posets $\mathrm{Fac}(2^6)$, $\mathrm{Fac}(2^7)$ and the four exceptional posets $\mathrm{Fac}(12)$, $\mathrm{Fac}(24)$, $\mathrm{Fac}(16)$, $\mathrm{Fac}(32)$ are checked inside Lean by `decide`. This revision did not recompile anything.

| Statement | Lean declaration | Notes |
|---|---|---|
| Theorem 1.1(a), the equivalence | `autFromPrimes_iff`, `autFromPrimePerm_iff` | for every $n\ge2$: `AutFromPrimes n` (resp. `AutFromPrimePerm n`: every automorphism is $x\mapsto\lbrace\hat\sigma(t):t\in x\rbrace$ for an exponent-preserving permutation $\sigma$ of the primes of $n$) $\iff$ $n$ is not $p^2r$, $p^3r$, $p^4$, $p^5$ ($p\ne r$ primes; `ExceptionalShape`) |
| Theorem 1.1(a), $\operatorname{Aut}(V_\lambda)\cong G_\lambda$ | `ExpPerm`, `expPermAut`, `expPermAut_one`, `expPermAut_mul`, `expPermAut_injective`, `expPermAut_surjective`, `expPermAut_bijective`, `expPermMulEquiv` | `ExpPerm n` = the group of exponent-preserving permutations of the primes of $n$ (i.e. $G_\lambda$); `expPermMulEquiv`: `ExpPerm n ≃* (Factorization n ≃o Factorization n)` for $n\ge2$ not exceptional with $\Omega(n)\ge3$; injectivity for $n$ neither a prime nor a product of two primes, surjectivity for every non-exceptional $n\ge2$ |
| ingredients of "if" | `autFromPrimes_of_six`, `autFromPrimes_multi`, `autFromPrimes_prime_pow`, `autFromPrimes_pow_small` | $\Omega(n)\ge6$; two distinct primes, $n\ne a^2b,a^3b$; $p^k$, $k\ge6$; $p^k$, $1\le k\le3$ |
| ingredients of "only if" | `not_autFromPrimes_sq_mul`, `not_autFromPrimes_cube_mul`, `not_autFromPrimes_pow_four`, `not_autFromPrimes_pow_five` | for all primes $p\ne r$ |
| faithfulness in 1.1(a) | `primeMapIso_faithful`, `expPermAut_injective` | $n$ neither a prime nor a product of two primes |
| $\mathrm{Fac}(n)\cong V_\lambda$ | `MultisetPartition`, `PRefines`, `multisetPartition_le_iff`, `factorizationPartitionIso`, `multisetPartition_iso_factorization`, `multisetPartition_map_iso` | `MultisetPartition s` = partitions of a multiset $s$ into nonempty blocks, ordered by grouping blocks; `Factorization n ≃o MultisetPartition (primeFactorsList n)` for $n>0$; every `MultisetPartition s` (colours of any type) is isomorphic to some `Factorization n`; an injective recolouring gives an isomorphism |
| Lemma 2.5 | `perm_of_autFromPrimes_data`, `autFromPrimes_iff_perm`, `exists_primeMapIso` | |
| Theorem 1.1(b), orders | `card_aut_exceptions` (`card_aut12`, `card_aut24`, `card_aut16`, `card_aut32`) | only for $n=12,24,16,32$ |
| Theorem 1.1(b), the exchanges | `aut12`, `aut24`, `aut16`, `aut32a`, `aut32b` | only for $n=12,24,16,32$ |
| Theorem 1.2 | `cardFactors_eq_of_iso`, `expMultiset_eq_of_iso`, `iso_iff_small`, `iso_pq_sq`, `not_iso_prime_two` | equal $\Omega$; equal exponent multisets when $\Omega\ge3$; for $\Omega\le2$, isomorphic iff equal $\Omega$. No single declaration states the combination; it is the two-line argument of Section 8 |
| Corollary 1.3 | `one_colour_rigid`, `rigid_pow_small`, `not_autFromPrimes_pow_four`, `not_autFromPrimes_pow_five`, `card_aut16`, `card_aut32` | |

Below, each lemma carries the name of the corresponding Lean declaration; where the Lean statement is weaker or differently arranged, this is said.

What remains to be trusted:

1. **The definitions.** The Lean poset is `Factorization n` (multisets of integers $\ge2$ with product $n$; the official definitions `factorizations` and `Refines` of the A369713 problem, unchanged in the prefix of the Lean files), ordered by `Refines` ($x$ refines $y$ if some multiset of multisets has sum $x$ and its multiset of products is $y$); this is $\mathrm{Fac}(n)$ of Section 1.1. The paper's $V_\lambda$ is Lean's `MultisetPartition s` (blocks: nonzero multisets with sum $s$; $P\le Q$ iff `PRefines`: some multiset of multisets of blocks has sum $P$ and its multiset of block sums is $Q$) for a multiset $s$ with colour multiplicities $\lambda$, and $G_\lambda$ is Lean's `ExpPerm n`. That $\mathrm{Fac}(n)\cong V_\lambda$ is now proved (`factorizationPartitionIso`, `multisetPartition_iso_factorization`); what remains is only to read these definitions and check that they say what Section 1.1 says. Two small steps are done on paper: restating a theorem about `Factorization n` for `MultisetPartition s` by conjugating with the isomorphism (no Lean declaration states Theorem 1.1 or 1.2 for `MultisetPartition s` directly); and the isomorphism of the posets of two integers of the same shape, which follows from `factorizationPartitionIso` and `multisetPartition_map_iso` (renaming the primes) but is not a single Lean declaration in general (for one or two primes it is: `powOrderIso`, `iso_rename`). This is what transfers the Lean statements about $n=12,24,16,32$ to all integers of the shapes $(2,1),(3,1),(4),(5)$.
2. **The form of the automorphism statement.** Lean's `AutFromPrimes n` says: every automorphism equals `primeMapIso f g …` for maps $f,g:\mathbb N\to\mathbb N$ whose multiplicative extensions are mutually inverse on the divisors of $n$ and with $\hat f(n)=n$. That such an $f$ restricts to an exponent-preserving permutation of the primes of $n$, i.e. to an element of $G_\lambda$, and conversely, is Lemma 2.5, now in Lean (`perm_of_autFromPrimes_data`, `autFromPrimes_iff_perm`); `AutFromPrimePerm` states the theorem with the permutation directly, so no translation remains to be trusted.
3. **Small steps by hand.** The faithfulness statement for mass $\le2$ (including the non-faithfulness at $(1,1)$; Lean's `expPermAut_injective` and `primeMapIso_faithful` exclude $n$ prime or a product of two primes), and the structure $(\mathbb Z/2)^2$ of $\operatorname{Aut}(V_{(5)})$ (Lean has the order 4 and the two exchanges), are not in Lean (Section 9). For mass $\le2$ the group statement $\operatorname{Aut}\cong G_\lambda$ is also by hand (`expPermMulEquiv` assumes $\Omega\ge3$).
4. **Lean and Mathlib**, and the reported compilation run.

The prose proofs in Sections 2–9 were written by Anthropic Claude from the Lean source (docstrings and proof structure); they were refereed once by an AI of the same model family (ANS-256, on the text before the `Automorphisms8.lean` update) and have not been checked by a human. If they contain a slip, the Lean proof is the authority for Theorems 1.1 and 1.2 and Corollary 1.3, within the limits just listed.

### 1.4. Prior work and the limits of our literature check

- **The partition lattice.** That $\operatorname{Aut}(\Pi_n)\cong S_n$ for $n\ge3$ is classical and is described as well known and easy in the literature; the source report [ANS-242] recorded this from the description of an article on restricted partition lattices in the Journal of Algebraic Combinatorics ([JAC], DOI 10.1007/s10801-019-00917-3). **We have not opened that article and have not checked the passage**; we use nothing from it.
- **The poset of partitions of an integer.** The refinement order on the partitions of $n$ goes back to Birkhoff and was studied by Ziegler [Z86], who, according to the abstract and secondary sources, showed that it is not Cohen–Macaulay in general and that the Möbius function of its intervals does not alternate in sign. **We have not obtained the full text of [Z86]**; its abstract does not mention automorphisms. We therefore do not know whether Corollary 1.3, or something equivalent, is in [Z86] or in later literature. A human reader should check [Z86] before any priority is asserted.
- **Multiset partitions and factorizations.** The poset $V_\lambda$ appears as the poset of partitions of a multiset in Hersh–Kleinberg [HK09] (Möbius-function questions) and in the companion papers [P1, P2, P3] of this series. The companion papers use $G_\lambda\subseteq\operatorname{Aut}(V_\lambda)$ but do not claim equality.
- **Other refinement posets.** Automorphism groups have been determined for several relatives of $\Pi_n$: non-crossing partition lattices (dihedral groups), variants of the partition lattice (generalized wreath products), and posets of partitions arising from block structures (generalized wreath products of symmetric groups). We found these through search-result descriptions and abstracts only; none of them concerns multiset partitions or partitions of an integer.
- **Not found.** Bounded web searches on 2026-12-16 (JST) for the automorphism group of the integer-partition refinement poset, of the multiset partition lattice/poset, and for whether the factorization poset determines the prime signature, found no statement of Theorems 1.1 or 1.2 or Corollary 1.3. MathOverflow and Stack Exchange pages were excluded and not fetched. No new search was made for version 3. **These are bounded searches; no stronger novelty claim is made.**

### 1.5. Plan

Section 2 collects elementary facts, including the translation of the Lean statement (Lemma 2.5). Section 3 proves the structural lemmas (lower intervals of singleton coatoms; elements without a prime factor are determined from below). Section 4 proves rigidity for one colour (hooks). Section 5 proves that an automorphism fixing every singleton coatom is the identity, unless $n$ is the fifth power of a prime. Section 6 shows that an automorphism mapping $c_q$ to $c_p$ has $e_q=e_p$, unless $n=a^2b$, and assembles Theorem 1.1 from condition (C) (singleton coatoms go to singleton coatoms). Section 7 proves (C) for every $n$ with two distinct primes except $n=p^3r$. Section 8 proves the "if" direction of Theorem 1.1(a) and Theorem 1.2, Section 9 proves that the four exceptional shapes are exceptions and determines their automorphism groups, Section 10 comments on the method, Section 11 lists open problems, Section 12 records provenance, Section 13 the references. Appendix A summarizes the computer-assisted proof of version 2; Appendix B describes the verifier.

## 2. Elementary facts

**Proposition 2.1 (grading).** $\mathrm{Fac}(n)$ is graded by $r(x)=\Omega(n)-\lvert x\rvert$, of rank $\Omega(n)-1$; $y$ covers $x$ if and only if $y$ is obtained from $x$ by merging two factors (multiplying them). Consequently automorphisms preserve the number of factors, and $\mathrm{Fac}(n)\cong\mathrm{Fac}(m)$ with $n,m\ge2$ implies $\Omega(n)=\Omega(m)$. *Lean: `Cov`, `merge_of_cov`, `cov_of_merge`, `coheight_eq_card_sub_one`, `orderIso_card`, `iso_card`, `cardFactors_eq_of_iso` (an isomorphism maps $\hat0$ to $\hat0$, and $\lvert\hat0\rvert=\Omega$).*

*Proof.* If $x<y$, the grouping defining the order has a group with two or more factors; multiplying two factors of such a group gives $x<z\le y$ with $\lvert z\rvert=\lvert x\rvert-1$. Hence every cover is a binary merge and every maximal chain from $x$ to $y$ has $\lvert x\rvert-\lvert y\rvert$ steps. $\square$

**Proposition 2.2 (counts at the ends).** Let $\Omega(n)\ge2$.
(a) The atoms are $\hat0$ with two prime factors merged; there are $\binom d2+a$ of them, $d=\omega(n)$, $a=\#\lbrace q:e_q\ge2\rbrace$.
(b) The coatoms are the $\lbrace u,n/u\rbrace$ with $1<u<n$, $u\mid n$. In vector form, the number of unordered splits $v=v_1+v_2$ of a nonzero $v\in\mathbb N^d$ into nonzero vectors is

```math
s(v)=\frac{P(v)-2+\varepsilon(v)}2,\qquad P(v)=\prod_i(v_i+1),\quad \varepsilon(v)=\begin{cases}1&\text{all }v_i\text{ even},\\0&\text{otherwise},\end{cases}
\tag{2.1}
```

and $\mathrm{Fac}(n)$ has $s(\lambda)$ coatoms.
(c) If $\Omega(n)\ge3$, singleton coatoms of distinct primes are distinct ($c_q=c_{q'}$ with $q\ne q'$ forces $n=qq'$). $\square$

**Proposition 2.3 (faithfulness).** $G_\lambda$ acts faithfully on $\mathrm{Fac}(n)$ if $\Omega(n)\ge3$. For $\Omega(n)\le2$ it acts faithfully except for $n=qq'$ ($\lambda=(1,1)$), where the swap of the two primes fixes both elements. *Lean (for $\Omega\ge3$): `primeMapIso_faithful` — if $n$ is neither a prime nor a product of two primes, $f$ maps primes to primes, and the induced automorphism is the identity, then $f(q)=q$ for every prime $q\mid n$.*

*Proof.* The induced automorphism maps $c_q=\lbrace q,n/q\rbrace$ to $\lbrace f(q),\hat f(n/q)\rbrace$. If this equals $c_q$ and $f(q)\ne q$, then $f(q)=n/q$, so $n=q\,f(q)$ is a product of two primes. The cases $\Omega\le2$ are immediate. $\square$

**Lemma 2.4 (atoms).** If $n=p^k$ is a prime power, $\mathrm{Fac}(n)$ has at most one atom. If $n$ has two distinct prime factors and $\Omega(n)\ge3$, it has two distinct atoms. *Lean: `not_twoAtoms_pow`, `twoAtoms_multi`.* (Immediate from Proposition 2.2(a).) $\square$

**Lemma 2.5 (prime maps are colour permutations).** *Lean: `perm_of_autFromPrimes_data` (for each prime $p\mid n$: $f(p)\mid n$ is a prime, $g(f(p))=p$, and $e_{f(p)}=e_p$), `autFromPrimes_iff_perm`, `exists_primeMapIso`.* Let $f,g:\mathbb N\to\mathbb N$, let $\hat f,\hat g$ be their multiplicative extensions ($\hat f(\prod q^{a_q})=\prod f(q)^{a_q}$, Lean `primeMap`), and suppose $\hat g(\hat f(t))=t$ and $\hat f(\hat g(t))=t$ for every $t\mid n$, and $\hat f(n)=n$. Then $f$ restricts to a permutation of the prime divisors of $n$ with $e_{f(q)}=e_q$, and the Lean automorphism `primeMapIso f g …` ($x\mapsto\lbrace\hat f(t):t\in x\rbrace$) is the action of this element of $G_\lambda$. Conversely every element of $G_\lambda$ arises this way (Lean: `primeMapIso`, `exists_primeMapIso`).

*Proof.* $\hat f$ is multiplicative on nonzero integers, so $t\mid n$ implies $\hat f(t)\mid\hat f(n)=n$; thus $\hat f$ maps the divisor set $D(n)$ into itself, injectively (it has the left inverse $\hat g$ there), hence bijectively, with inverse $\hat g|_{D(n)}$. Both $\hat f$ and $\hat g$ preserve divisibility on $D(n)$, so $\hat f$ is an automorphism of the divisor lattice of $n$ and maps its atoms, the primes $q\mid n$, to primes; since $q$ is prime, $\hat f(q)=f(q)$. For $k\ge1$, $\hat f(q^k)=f(q)^k$ and $\hat g(f(q)^k)=q^k$; hence $q^k\mid n$ if and only if $f(q)^k\mid n$, i.e. $e_{f(q)}=e_q$. Finally $\hat f(t)$ is obtained from $t$ by replacing each prime by its image, which is the colour action. $\square$

## 3. Two structural lemmas

Let $W\subseteq\mathrm{Fac}(n)$ be the set of factorizations having at least one prime factor, and $F$ its complement. For $x\in\mathrm{Fac}(n)$ put $L(x)=\lbrace w\in W:w\le x\rbrace$.

**Lemma 3.1 (U).** Let $q$ be a prime with $q\mid n$ and $n/q>1$.
(a) $x\le c_q$ if and only if $q\in x$. *Lean: `le_singletonCoatom_iff`.*
(b) $\iota_q:\mathrm{Fac}(n/q)\to\mathrm{Fac}(n)$, $\sigma\mapsto\sigma\uplus\lbrace q\rbrace$, is an isomorphism onto the lower interval $[\hat0,c_q]$. *Lean: `addPrime`, `addPrime_le_iff`, `range_addPrime`, `lowerIntervalIso`.*
(c) If $q'\ne q$ is a prime with $q'\mid n/q$ and $n/(qq')>1$, then for $\sigma\in\mathrm{Fac}(n/q)$: $\iota_q(\sigma)\le c_{q'}$ if and only if $\sigma\le c'_{q'}=\lbrace q',n/(qq')\rbrace$ (the singleton coatom of $\mathrm{Fac}(n/q)$). *Lean: `lemma31c`.*

*Proof.* (a) If $x\le c_q$, the group of factors of $x$ with product $q$ consists of one factor, equal to $q$, since all factors are $\ge2$ (`prime_mem_of_refines`). Conversely, if $q\in x$, group all other factors together. (b) By (a) $\iota_q$ is a bijection onto $[\hat0,c_q]$, with inverse "delete one factor $q$". If $\sigma\le\sigma'$, extend the grouping by the group $\lbrace q\rbrace$. If $\sigma\uplus\lbrace q\rbrace\le\sigma'\uplus\lbrace q\rbrace$, the group with product equal to the added factor $q$ is a single factor $q$; deleting both gives a grouping of $\sigma$ onto $\sigma'$ (`refines_cons_prime_iff`). (c) $\sigma\uplus\lbrace q\rbrace$ contains $q'$ if and only if $\sigma$ does; apply (a) in $\mathrm{Fac}(n)$ and in $\mathrm{Fac}(n/q)$. $\square$

**Lemma 3.2 (T).** If $\pi,\pi'\in F$ have the same number of factors and $L(\pi)=L(\pi')$, then $\pi=\pi'$. *Lean: `lemma32_key`, `lemma32`.*

*Proof.* *Claim: if $\pi\ne\pi'$ are in $F$ with $\lvert\pi\rvert=\lvert\pi'\rvert$ and $L(\pi)\subseteq L(\pi')$, then every factor $B$ of $\pi$ is strictly larger than some factor of $\pi'$.* Let $p$ be the smallest prime divisor of $B$ and $B=pm$; as $B$ is not prime, $2\le m<B$. Let $\rho$ be $\pi$ with $B$ replaced by the two factors $p,m$. Then $\rho\in W$ and $\rho\le\pi$, so $\rho\le\pi'$. Since $\lvert\rho\rvert=\lvert\pi'\rvert+1$, $\pi'$ covers $\rho$, i.e. arises from $\rho$ by merging two factors (Proposition 2.1). As $\pi'$ has no prime factor, $p$ is one of the merged factors. If it is merged with $m$, then $\pi'=\pi$, excluded. Otherwise $m$ is not merged and is a factor of $\pi'$, with $m<B$. This proves the claim.

Applying the claim in both directions, every factor of $\pi$ exceeds some factor of $\pi'$ and vice versa; by induction on the value, no integer is a factor of $\pi$ or of $\pi'$, so both are empty, a contradiction. $\square$

(Version 2 proved the same statement with the smallest block *mass* and a split into singletons; the Lean proof splits off one prime.)

**Corollary 3.3.** An automorphism $\psi$ of $\mathrm{Fac}(n)$ that fixes $W$ pointwise is the identity. *Lean: `cor33`, `cor33_aut`.*

*Proof.* $\psi$ preserves the number of factors (Proposition 2.1) and maps $F$ to $F$. For $\pi\in F$, $L(\psi\pi)=\psi(L(\pi))=L(\pi)$, so $\psi\pi=\pi$ by Lemma 3.2. $\square$

If an automorphism $\psi$ fixes $c_q$, it restricts to $[\hat0,c_q]$, and $\tau_q=\iota_q^{-1}\psi\iota_q$ is an automorphism of $\mathrm{Fac}(n/q)$ (Lean: `restrictIic`, `inducedAut`, `addPrime_inducedAut`).

**Lemma 3.4.** If $\psi$ fixes every singleton coatom and every induced $\tau_q$ is the identity, then $\psi$ is the identity. *Lean: `aut_eq_refl_of_inducedAut_eq_refl` (and `aut_eq_refl_of_fix_singletonCoatoms`).*

*Proof.* Then $\psi$ fixes every $[\hat0,c_q]$ pointwise, and $W=\bigcup_q[\hat0,c_q]$ by Lemma 3.1(a); if $n$ is prime the poset has one element. Apply Corollary 3.3. $\square$

## 4. One colour

$\mathrm{Fac}(p^n)$ does not depend on the prime $p$ (Lean: `powOrderIso`, replacing $p^e$ by $q^e$ in every factor), and it is the poset of partitions of the integer $n$ under merging of parts. In this section we write its elements as partitions of $n$. The *hooks* are $h_k=\lbrace k,1^{n-k}\rbrace$ ($1\le k\le n$; $h_1=\hat0$, $h_{n-1}=\lbrace n-1,1\rbrace=c_p$), and $g_k=\lbrace k,2,1^{n-k-2}\rbrace$ ($k+2\le n$; note $g_1=h_2$). Write $c_2=\lbrace n-2,2\rbrace=g_{n-2}$ (in this section only; it is not the singleton coatom of the prime $2$, which for $p=2$ is $c_p=h_{n-1}$). (Lean: `hookM`, `hookF`, `gM`, `gF`.)

**Lemma 4.1 (covers of a hook).** The upper covers of $h_k$ are among $h_{k+1}$ and $g_k$. *Lean: `hook_cover`, `hook_cov_succ`.*

*Proof.* Merging $k$ with a part $1$ gives $h_{k+1}$; merging two parts $1$ gives $g_k$. $\square$

**Lemma 4.2 (the hook chain).** Let $n\ge6$. Every automorphism $\psi$ of $\mathrm{Fac}(p^n)$ fixes $h_k$ for $1\le k\le n-2$. *Lean: `hook_step`, `hook_fixed`.*

*Proof.* $h_1=\hat0$ is fixed. Let $1\le k$, $k+3\le n$, and $\psi h_k=h_k$. Then $\psi h_{k+1}$ covers $h_k$, so it is $h_{k+1}$ or $g_k$ (Lemma 4.1). For $k=1$ these coincide. Let $k\ge2$ and suppose $\psi h_{k+1}=g_k$. The element $g_k$ has three distinct upper covers: $h_{k+2}$ (merge $k+2$), $g_{k+1}=\lbrace k+1,2,1^{n-k-3}\rbrace$ (merge $k+1$), and $\lbrace k,2,2,1^{n-k-4}\rbrace$ (merge $1+1$) if $k+4\le n$, or $\lbrace k,3\rbrace$ (merge $2+1$) if $k+3=n$. Their preimages are three distinct upper covers of $h_{k+1}$, whereas $h_{k+1}$ has at most two (Lemma 4.1). Hence $\psi h_{k+1}=h_{k+1}$. $\square$

**Lemma 4.3 (the coatom $c_p$, $n\ge8$).** Let $n\ge8$. Every automorphism of $\mathrm{Fac}(p^n)$ fixes $c_p=h_{n-1}$. *Lean: `zM`, `le_c2_of_card`, `fix_coatom_one`.*

*Proof.* $h_{n-2}$ is fixed (Lemma 4.2), and its upper covers are $h_{n-1}=c_p$ and $g_{n-2}=c_2$, so $\psi$ fixes or exchanges them. Suppose $\psi c_p=c_2$. Let $z=\lbrace2^{n/2}\rbrace$ for $n$ even and $z=\lbrace3,2^{(n-3)/2}\rbrace$ for $n$ odd; $z$ has $\lfloor n/2\rfloor$ parts and no part $1$. *Every partition $y$ of $n\ge8$ into $\lfloor n/2\rfloor$ parts lies below $c_2$*: if $y$ has a part $2$ or two parts $1$, these can be grouped to $2$ and the rest to $n-2$; otherwise $y$ has $c\le1$ parts equal to $1$ and $r$ parts $\ge3$ with $c+r=\lfloor n/2\rfloor$ and $c+3r\le n$, which gives $3\lfloor n/2\rfloor-2c\le n$, impossible for $n\ge8$. So $\psi z\le c_2=\psi c_p$, hence $z\le c_p$, so $z$ has a part $1$ (Lemma 3.1(a)): a contradiction. $\square$

**Lemma 4.4 (the induction step).** If $\mathrm{Fac}(p^k)$ has only the identity automorphism and an automorphism $\psi$ of $\mathrm{Fac}(p^{k+1})$ fixes $c_p=\lbrace p,p^k\rbrace$, then $\psi$ is the identity. *Lean: `one_colour_step`.*

*Proof.* $\tau_p$ is an automorphism of $\mathrm{Fac}(p^k)$, hence the identity; Lemma 3.4. $\square$

**Lemma 4.5 (the base cases).** $\mathrm{Fac}(p^6)$ and $\mathrm{Fac}(p^7)$ have only the identity automorphism. *Lean: `aut64_eq_refl`, `aut_pow_six_eq_refl`, `fix_coatom_one_seven`, `aut_two_pow_seven`, `aut_pow_seven_eq_refl`; the finite order facts are checked by `decide` for $p=2$ and transported by `powOrderIso`.*

*Proof.* $n=6$ (eleven elements): $2+2+2$ is the only three-part element below exactly one two-part element, so it is fixed; then, in turn, $2+4$ (above it), $1+1+2+2$ (below it), $1+1+1+3$ and $1+2+3$ (the remaining four-part element, and the three-part element below every two-part element), $1+1+4$, $1+5$ (above $1+1+4$, other than $2+4$) and $3+3$ are fixed. $n=7$: the hooks $h_1,\ldots,h_5$ are fixed (Lemma 4.2), hence also $g_2,g_3,g_4$ (each $g_k$, $k\ge2$, is the upper cover of the fixed $h_k$ other than the fixed $h_{k+1}$; Lean `g_fixed`). The upper covers of $g_2=\lbrace2,2,1,1,1\rbrace$ are $h_4$, $g_3$ and $w=\lbrace2,2,2,1\rbrace$, so $w$ is fixed; the upper covers of $w$ are $g_4=\lbrace4,2,1\rbrace$ and $x=\lbrace3,2,2\rbrace$, so $x$ is fixed. If $\psi$ exchanged $c_p=\lbrace6,1\rbrace$ and $c_2=\lbrace5,2\rbrace$ (the upper covers of $h_5$), then $x\le c_2$ would give $x\le c_p$, but $x$ has no part $1$. So $c_p$ is fixed, and Lemma 4.4 with $\mathrm{Fac}(p^6)$ finishes. $\square$

**Theorem 4.6 (one colour).** For every prime $p$ and every $n\ge6$, $\mathrm{Fac}(p^n)$ has only the identity automorphism. *Lean: `one_colour_rigid` (with `rigid_succ`, `rigid_of_seven`).*

*Proof.* $n=6,7$: Lemma 4.5. For $n\ge8$, by induction: $c_p$ is fixed (Lemma 4.3) and $\mathrm{Fac}(p^{n-1})$ is rigid, so Lemma 4.4 applies. $\square$

For $n\le3$ the poset is a chain (Lean: `allEq_pow_le_one`, `rigid_pow_two`, `rigid_pow_three`). The proof of version 2 (a counting inequality for $n\ge27$ and a computation for $6\le n\le26$) is in Appendix A.2.

## 5. The core: fixing every singleton coatom

**Definition.** $\mathrm{CoreRigid}(n)$: every automorphism of $\mathrm{Fac}(n)$ that fixes every singleton coatom $c_q$ is the identity. *Lean: `CoreRigid`.*

Version 2 obtained this from the full theorem at smaller mass (induction hypothesis H1) and faithfulness. The Lean proof is a strong induction on $n$ that uses only local information. Throughout, $\psi$ fixes every $c_q$.

**Lemma 5.1.** For primes $r\ne q$ with $r\mid n/q$ and $n/(qr)>1$, $\tau_q$ fixes the singleton coatom $c'_r$ of $\mathrm{Fac}(n/q)$. *Lean: `inducedAut_fix`.*

*Proof.* $\psi$ fixes $c_q$ and $c_r$, so it preserves $[\hat0,c_q]\cap[\hat0,c_r]$; by Lemma 3.1(c) $\tau_q$ preserves $[\hat0,c'_r]$, hence fixes its top. $\square$

The remaining singleton coatom of $\mathrm{Fac}(n/q)$ is $c'_q=\lbrace q,n/q^2\rbrace$ (present when $q^2\mid n$ and $n/q^2\ge2$), and $\iota_q(c'_q)=x_q:=\lbrace q,q,n/q^2\rbrace$ (Lean: `xqF`). So $\tau_q$ fixes $c'_q$ if and only if $\psi$ fixes $x_q$.

**Lemma 5.2.** Let $q^2\mid n$, $n/q^2\ge2$, $\psi c_q=c_q$. Then $\psi x_q=x_q$, or $\psi x_q=\lbrace q,a,a\rbrace$ with $a^2=n/q$, $a\ne q$. In particular $\psi x_q=x_q$ if $n/q$ is not the square of an integer $\ne q$. *Lean: `cover_xq`, `fix_xq_or`, `fix_xq`.*

*Proof.* $x_q$ is covered by $c_q$, so $\psi x_q$ is covered by $\psi c_q=c_q$; by Lemma 3.1(a) $\psi x_q=\lbrace q,a,b\rbrace$ with $ab=n/q$. If $q\in\lbrace a,b\rbrace$, $\psi x_q=x_q$. If $q\notin\lbrace a,b\rbrace$ and $a\ne b$, the three merges $\lbrace qa,b\rbrace$, $\lbrace a,qb\rbrace$, $\lbrace q,ab\rbrace$ are pairwise distinct upper covers of $\psi x_q$, whereas $x_q$ has at most two upper covers, $\lbrace q^2,n/q^2\rbrace$ and $c_q$. The remaining case is $a=b$. $\square$

**Lemma 5.3 (the square case).** Let $q^2\mid n$, $n/q^2\ge2$, $n/q=a^2$ with $a\ne q$, let $s\ne q$ be a prime dividing $n$, and suppose $\psi$ fixes $c_q$ and every factorization having $s$ as a factor. Then $\psi x_q=x_q$. *Lean: `fix_xq_bad`.*

*Proof.* From $n=qa^2$, $q^2\mid n$ and $s\mid n$ we get $q\mid a$ and $s\mid a$. Suppose $\psi x_q=\lbrace q,a,a\rbrace$. The upper covers of $x_q$ are $Y=\lbrace q^2,n/q^2\rbrace$ and $c_q$; those of $\lbrace q,a,a\rbrace$ are $\lbrace qa,a\rbrace$ and $\lbrace q,a^2\rbrace=c_q$. Since $\psi c_q=c_q$, $\psi Y=\lbrace qa,a\rbrace$. Let $z=\lbrace s,q^3,a\rbrace$ if $a=sq^2$, and $z=\lbrace qa,s,a/s\rbrace$ otherwise (here $a/s\ge2$ since $q\mid a/s$). Then $s\in z$ and $z\le\lbrace qa,a\rbrace$, so $z=\psi z\le\psi Y$ gives $z\le Y$, and $z$ would need a sub-multiset of factors with product $q^2$. But no factor of $z$ equals $q^2$ ($qa\ne q^2$ as $a\ne q$; $a/s\ne q^2$ by the choice of $z$) and $q$ occurs at most once; so no sub-multiset has product $q^2$. $\square$

**Lemma 5.4 (transfer).** If $\psi$ fixes $c_p$ and every factorization having the prime $r$ as a factor, then $\tau_p$ fixes every factorization of $n/p$ having $r$ as a factor. *Lean: `inducedAut_fix_of_mem`.*

*Proof.* $\iota_p(\sigma)$ contains $r$, so $\iota_p(\tau_p\sigma)=\psi\iota_p(\sigma)=\iota_p(\sigma)$, and $\iota_p$ is injective. $\square$

**Lemma 5.5 (one colour).** $\mathrm{CoreRigid}(q^k)$ holds for $k\ne5$. *Lean: `coreRigid_prime_pow`.* For $k=5$ it fails: the automorphism exchanging $\lbrace q,q^2,q^2\rbrace$ and $\lbrace q,q,q^3\rbrace$ fixes $c_q$ (Section 9).

*Proof.* $k\le1$: one element. $k=2,3,4$: Lemma 4.4 with $\mathrm{Fac}(q^{k-1})$ rigid (a chain for $k-1\le3$). $k\ge6$: Theorem 4.6. $\square$

**Theorem 5.6 (the core).** For every $n>0$ that is not the fifth power of a prime, $\mathrm{CoreRigid}(n)$ holds. *Lean: `coreRigid_all`.*

*Proof.* Strong induction on $n$. If $n$ is a prime power, Lemma 5.5. Let $n$ have two distinct primes, and let $\psi$ fix every $c_q$ (note $n/q>1$ for every prime $q\mid n$).

*Step 1: for every prime $p\mid n$, $\tau_p$ fixes every singleton coatom of $\mathrm{Fac}(n/p)$.* For $c'_r$, $r\ne p$: Lemma 5.1. For $c'_p$ (when $p^2\mid n$, $n/p^2\ge2$) we need $\psi x_p=x_p$. If $n/p$ is not the square of an integer $\ne p$, this is Lemma 5.2. Otherwise $n=pa^2$, $a\ne p$; take a prime $s\ne p$ dividing $n$, so $s\mid a$. The exponent of $p$ in $n/s$ is $1+2v_p(a)$, odd, so $n/s$ is not a square; and $n/s$ is divisible by the distinct primes $s,p$, so it is not a fifth power of a prime. By Lemmas 5.1 and 5.2 (for $s$), $\tau_s$ fixes every singleton coatom of $\mathrm{Fac}(n/s)$, so $\tau_s=\mathrm{id}$ by the induction hypothesis; hence $\psi$ fixes every factorization containing $s$ (Lemma 3.1(a),(b)), and Lemma 5.3 gives $\psi x_p=x_p$.

*Step 2: every $\tau_p$ is the identity.* If $n/p$ is not the fifth power of a prime, this follows from Step 1 and the induction hypothesis. If $n/p=r^5$, then $r\ne p$ (as $n$ has two primes), $n=pr^5$, and $n/r=pr^4$ is not a fifth power; by Step 1 for $r$ and the induction hypothesis $\tau_r=\mathrm{id}$, so $\psi$ fixes every factorization containing $r$. By Lemma 5.4, $\tau_p$ fixes every factorization of $r^5$ having $r$ as a factor, i.e. every element of $W$ in $\mathrm{Fac}(r^5)$; by Corollary 3.3, $\tau_p=\mathrm{id}$.

*Step 3.* Lemma 3.4. $\square$

## 6. Exponents, and Theorem 1.1 from condition (C)

**Lemma 6.1 (assembly).** Suppose $\mathrm{CoreRigid}(n)$, $n\ne0$, and that for every automorphism $\psi$ and every prime $q\mid n$ with $n/q>1$ there is a prime $q'\mid n$ with $e_{q'}=e_q$ and $\psi c_q=c_{q'}$. Then every automorphism is induced by $G_\lambda$ (Lean: `AutFromPrimes n`). *Lean: `CoatomMapProp`, `eq_primeMapIso`, `exists_primeMapIso`, `autFromPrimes_of_coatomMap`.*

*Proof.* For $\Omega(n)\ge3$ the prime $q'$ is determined by $c_{q'}$ (Proposition 2.2(c)) and $q\mapsto q'$ is injective because $\psi$ is, so it is a bijection $f$ of the prime divisors preserving exponents (for $\Omega(n)\le2$ the only automorphism is the identity) (Lean constructs it as `coatomPerm`). The automorphism $\varphi$ induced by $f$ maps $c_q$ to $c_{f(q)}=\psi c_q$, so $\varphi^{-1}\psi$ fixes every singleton coatom and is the identity by $\mathrm{CoreRigid}(n)$. $\square$

Version 2 obtained $e_{q'}=e_q$ from the reconstruction theorem at smaller mass (H2). The Lean proof reads the exponent off from the elements that are *not* below a singleton coatom. Let $\Omega=\Omega(n)$; by Lemma 3.1(a), $x\not\le c_q$ if and only if $q\notin x$.

**Proposition 6.2 (elements outside $c_q$).** Let $q\mid n$ be prime, $e=e_q$.
(a) Every $x$ with $q\notin x$ satisfies $e+2\lvert x\rvert\le2\Omega$. *Lean: `block_count`, `count_add_card_le`.*
(b) Equality holds only for $x=\lbrace q^2\ (e/2\text{ times})\rbrace\uplus\lbrace\text{the prime factors}\ne q\text{ of }n\rbrace$; in particular at most one $x$ attains it, and none if $e$ is odd. *Lean: `block_eq`, `out_eq_of_eq`, `out_unique`.*
(c) If $n/q>1$, some $x$ with $q\notin x$ has $2\Omega\le e+2\lvert x\rvert+1$, and for even $e$ the element of (b) exists. *Lean: `out_even_exists`, `out_qr`, `out_cube`, `out_exists`.*
(d) If $e$ is odd, $r\ne q$ is a prime dividing $n$, and (when $e=1$) there is a further prime $s\mid n$, $s\ne q,r$, then there are two distinct $x$ with $q\notin x$ and $e+2\lvert x\rvert+1=2\Omega$. *Lean: `two_out`.*

*Proof.* (a) Each factor of $x$ is the product of a block (a nonempty sub-multiset) of $\hat0$, and no block is $\lbrace q\rbrace$. A block $B\ne\lbrace q\rbrace$ satisfies $\mathrm{count}_q(B)+2\le2\lvert B\rvert$: if $B$ contains a prime $\ne q$ then $\mathrm{count}_q(B)\le\lvert B\rvert-1$ and $\lvert B\rvert\ge1$; if not, $\lvert B\rvert\ge2$ and $\mathrm{count}_q(B)=\lvert B\rvert$. Summing over the blocks gives $e+2\lvert x\rvert\le2\Omega$. (b) Equality forces every block to be a single prime $\ne q$ or $\lbrace q,q\rbrace$. (c) For $e=2k$ take the element of (b). For $e=1$ take $\lbrace qr\rbrace\uplus$(the other prime factors), $r\ne q$ a prime factor of $n/q$. For $e=2k+3$ take $\lbrace q^3\rbrace\uplus\lbrace q^2\ (k\text{ times})\rbrace\uplus$(the prime factors $\ne q$). (d) For $e=1$: $\lbrace qr\rbrace\uplus\cdots$ and $\lbrace qs\rbrace\uplus\cdots$. For $e\ge3$: $\lbrace q^3,q^2,\ldots\rbrace\uplus\cdots$ and $\lbrace qr,q^2,\ldots\rbrace\uplus\cdots$ (Lean `out_qr`, `out_cube`). $\square$

**Proposition 6.3 (exponents are preserved).** Let $n$ not be of the form $a^2b$ ($a\ne b$ primes). If an automorphism $\psi$ maps $c_q$ to $c_p$, then $e_q=e_p$. *Lean: `out_map`, `count_le_of_map`, `no_even_odd`, `count_eq_of_map`.* For $n=a^2b$ it fails (Section 9).

*Proof.* $\psi$ maps $\lbrace x:q\notin x\rbrace$ onto $\lbrace y:p\notin y\rbrace$ and preserves $\lvert x\rvert$. Applying Proposition 6.2(c) for $q$ and (a) for $p$ gives $e_p\le e_q+1$, and $e_p\le e_q$ if $e_q$ is even; symmetrically with $\psi^{-1}$. If $e_q\ne e_p$, these leave only the case that one of them, say $e_q$, is even and the other is $e_p=e_q-1$ (odd). Then Proposition 6.2(d) for $p$ gives two distinct $y$ with $p\notin y$ and $e_p+2\lvert y\rvert+1=2\Omega$. (When $e_p=1$, $e_q=2$, a third prime $s$ exists because $n\ne q^2p$.) Their preimages $x$ satisfy $q\notin x$ and $e_q+2\lvert x\rvert=2\Omega$, contradicting the uniqueness in 6.2(b). $\square$

Call **(C)** the condition: every automorphism of $\mathrm{Fac}(n)$ maps each singleton coatom to a singleton coatom. *Lean: `SingletonCoatomsPreserved`.*

**Theorem 6.4.** Let $n\ne0$ be neither the fifth power of a prime nor of the form $a^2b$. If (C) holds for $n$, every automorphism of $\mathrm{Fac}(n)$ is induced by $G_\lambda$. *Lean: `autFromPrimes_of_SCP`.*

*Proof.* Theorem 5.6, Proposition 6.3 and Lemma 6.1. $\square$

## 7. Condition (C) for several colours

Two coatoms are *adjacent* if they have a common lower cover; a coatom is *universal* if it is adjacent to every other coatom; two coatoms are *doubly adjacent* if they have two distinct common lower covers. $\mathcal L(c)$ is the number of lower covers of $c$. An element *has at most two upper covers* if among any three of its upper covers two coincide; a coatom is *two-thin* if it has two distinct lower covers each having at most two upper covers. *Lean: `Adj`, `UniversalCoatom`, `TwoCommon`, `lowerCount`, `AtMostTwoUp`, `TwoThin`.* All of these are defined from the order alone, so automorphisms, and isomorphisms $\mathrm{Fac}(n)\cong\mathrm{Fac}(m)$, preserve them (Lean: `universal_map`, `twoCommon_map`, `lowerCount_map`, `atMostTwoUp_map`, `twoThin_map`, `universal_iso`, `twoCommon_iso`, `lowerCount_iso`, `atMostTwoUp_iso`, `twoThin_iso`).

**Lemma 7.1.** Every singleton coatom is universal. If $c\ne c'$ are adjacent coatoms, some factor of $c'$ divides some factor of $c$. *Lean: `singletonCoatom_universal`, `adj_part`.*

*Proof.* Let $\lbrace u,v\rbrace\ne c_q$ be a coatom; $q$ divides $u$ or $v$, say $u=qu'$, and $u'\ge2$ since $u\ne q$. Then $\lbrace q,u',v\rbrace$ lies below $c_q$ (it contains $q$) and below $\lbrace u,v\rbrace$ (merge $q\cdot u'$). For the second statement, a common lower cover $\lbrace x,y,z\rbrace$ gives, say, $c=\lbrace xy,z\rbrace$ and $c'$ is obtained by merging a different pair, so $c'$ contains $x$ or $y$, which divides $xy$. $\square$

**Lemma 7.2 (non-adjacency test).** Let $c=\lbrace a,b\rbrace$ be a coatom and $uv=n$ with $u\nmid a$, $u\nmid b$, $a\nmid u$, $b\nmid u$. Then $c$ is not universal. *Lean: `not_universal_of_quad`.*

*Proof.* $u,v\ge2$ (if $v=1$ then $a\mid u$), and $c'=\lbrace u,v\rbrace\ne c$. If $c,c'$ were adjacent, by Lemma 7.1 a factor of $c'$ divides a factor of $c$. $u\mid a$, $u\mid b$ are excluded; $v\mid a$ gives $b\mid u$ and $v\mid b$ gives $a\mid u$ (from $uv=ab$). $\square$

**Lemma 7.3 (universal coatoms).** Every universal coatom is $c_{p,k}=\lbrace p^k,n/p^k\rbrace$ for a prime $p$ and $k\ge1$ with $k=1$ or $p\mid n/p^k$. (Only this direction is claimed; the converse fails: in $\mathrm{Fac}(144)$ the coatom $\lbrace8,18\rbrace$ has this form but is not adjacent to $\lbrace12,12\rbrace$.) *Lean: `not_universal_shared`, `universal_primePow`, `universal_form_aux`, `universal_form`.*

*Proof.* Let $\lbrace a,b\rbrace$ be universal. *One of $a,b$ is a prime power.* Otherwise each of $a,b$ has two distinct prime factors. (i) If there are primes $s\mid a$, $s\nmid b$ and $t\mid b$, $t\nmid a$, take $u=st$: $u\nmid a$ (as $t\nmid a$), $u\nmid b$ (as $s\nmid b$); $a$ has a prime $s_2\ne s$, and $s_2\ne t$, so $a\nmid st$; similarly $b\nmid st$. (ii) Otherwise every prime of $a$ divides $b$, or every prime of $b$ divides $a$; say the former, and let $s\ne t$ be primes of $a$. With $M=\max(v_s(a),v_s(b))$ and $u=s^{M+1}$: $u\mid n$ since $v_s(n)=v_s(a)+v_s(b)\ge M+1$; $u\nmid a$, $u\nmid b$; and $a\nmid u$, $b\nmid u$ since $t$ divides $a$ and $b$. In both cases Lemma 7.2 contradicts universality. *The form.* Say $a=p^k$, $k\ge1$, $b=n/p^k$. If $k=1$ or $p\mid b$, done. If $b$ is prime, then $\lbrace a,b\rbrace=c_b$ (take $p=b$, $k=1$). Otherwise $k\ge2$, $p\nmid b$, and $b$ has a prime factor $r\ne p$; with $u=pr$: $u\nmid p^k$, $u\nmid b$, $p^k\nmid pr$, and $b\nmid pr$ (as $b$ is coprime to $p$, $b\mid r$ would force $b=r$). Lemma 7.2 again. $\square$

**Lemma 7.4 (common lower covers across primes).** Let $q\ne r$ be primes, $q\mid n$, $n/q>1$, and $d=\lbrace r^j,n/r^j\rbrace\ne c_q$ a coatom. Every common lower cover of $c_q$ and $d$ equals $\lbrace q,r^j,n/(qr^j)\rbrace$; in particular $c_q$ and $d$ are not doubly adjacent. *Lean: `common_lower_eq`.*

*Proof.* A common lower cover $x$ has three factors and contains $q$ (Lemma 3.1(a)); $d$ arises from $x=\lbrace s_1,s_2,t\rbrace$ by merging $s_1s_2$. If $t=n/r^j$ and $s_1s_2=r^j$, then $s_1,s_2$ are powers of $r$, so $t=q$ and $d=\lbrace r^j,q\rbrace=c_q$, excluded. So $t=r^j$, and $x$ contains $q$ and $r^j\ne q$; the third factor is $n/(qr^j)$. $\square$

**Lemma 7.5 (double adjacency within a prime).** Let $p$ be prime, $A,m'\ge2$, $m'\ne A$, $n=pA\cdot pm'$. Then $c_p$ and $\lbrace pA,pm'\rbrace$ have the two distinct common lower covers $\lbrace p,A,pm'\rbrace$ and $\lbrace p,pA,m'\rbrace$. *Lean: `two_common_generic`.* In particular, if $2\le k$, $p\mid n/p^k$ and some prime $r\ne p$ divides $n$, then $c_p$ and $c_{p,k}$ are doubly adjacent (take $A=p^{k-1}$, $m'=n/p^{k+1}$, which is $\ge2$ and $\ne A$ because $r\mid m'$).

*Proof.* Both contain $p$, so lie below $c_p$; merging $p\cdot A$, resp. $p\cdot m'$, gives $\lbrace pA,pm'\rbrace$. If they were equal, cancelling $p$ would give $\lbrace A,pm'\rbrace=\lbrace pA,m'\rbrace$, i.e. $A=pA$ or $A=m'$. $\square$

**Lemma 7.6 (number of lower covers).** For $x\ge2$ let $\mathrm{coat}(x)=\#\lbrace d\mid x:2\le d,\ d^2\le x\rbrace$, the number of factorizations of $x$ into two factors. Then $\mathrm{coat}(x)=\lfloor(\tau(x)-1)/2\rfloor$, and for a coatom $\lbrace a,b\rbrace$ with $a\ne b$, $\mathcal L(\lbrace a,b\rbrace)=\mathrm{coat}(a)+\mathrm{coat}(b)$. *Lean: `coatSet`, `tau_split`, `coat_split`, `coat_formula`, `tau_sq_odd`, `lowerCount_pair`.*

*Proof.* The divisors $1<d<x$ pair off under $d\mapsto x/d$, with the fixed point $\sqrt x$ exactly when $x$ is a square, which is exactly when $\tau(x)$ is odd; so $\mathrm{coat}(x)=(\tau(x)-2+[x\text{ square}])/2=\lfloor(\tau(x)-1)/2\rfloor$. The lower covers of $\lbrace a,b\rbrace$ are $\lbrace d,a/d,b\rbrace$ and $\lbrace a,d,b/d\rbrace$. Within one family distinct $d$ (taken $\le$ the cofactor) give distinct elements after cancelling the common factor. An element of the first family whose factors are $b$ and two proper divisors of $a$ cannot contain $a$ unless $a=b$; so the families are disjoint. $\square$

**Lemma 7.7 (lower covers of $c_{p,k}$).** Let $n\ne0$, $p$ prime, $r\ne p$ a prime dividing $n$, $e=e_p$, $T=\tau(n/p^e)$ (so $T\ge2$), and $1\le k\le e$. Then

```math
\mathcal L(c_{p,k})=\Bigl\lfloor\frac k2\Bigr\rfloor+\Bigl\lfloor\frac{(e-k+1)T-1}2\Bigr\rfloor .
```

*Lean: `ordCompl_facts`, `tau_div_pow`, `lowerCount_pk`.*

*Proof.* $p^k\ne n/p^k$ because $n/p^e\ge2$ is coprime to $p$. Apply Lemma 7.6 with $\tau(p^k)=k+1$ and $\tau(n/p^k)=(e-k+1)T$. $\square$

**Lemma 7.8 (the inequality).** For integers $k\ge2$, $e\ge k+1$, $T\ge2$:

```math
\Bigl\lfloor\frac k2\Bigr\rfloor+\Bigl\lfloor\frac{(e-k+1)T-1}2\Bigr\rfloor\le\Bigl\lfloor\frac{eT-1}2\Bigr\rfloor ,
```

with equality only if $k=2$ and either $T=2$, or $T=3$ and $e$ is even. *Lean: `L_ineq`.* So $\mathcal L(c_{p,k})\le\mathcal L(c_p)$ for $2\le k\le e_p-1$.

*Proof.* With $\lfloor x/2\rfloor+\lfloor y/2\rfloor\le\lfloor(x+y)/2\rfloor$ the left side is at most $\lfloor(eT-1-\Delta)/2\rfloor$ with $\Delta=(k-1)(T-1)-1\ge0$; if $\Delta\ge2$ the inequality is strict. $\Delta\le1$ leaves $(k,T)\in\lbrace(2,2),(3,2),(2,3)\rbrace$: for $(2,2)$ both sides are $e-1$; for $(3,2)$ they are $e-2<e-1$; for $(2,3)$ the left side is $1+\lfloor(3e-4)/2\rfloor$ and the right side $\lfloor(3e-1)/2\rfloor$, equal for even $e$ and differing by one for odd $e$. $\square$

**Lemma 7.9 (two-thin coatoms).** (a) An element $\lbrace a,a,b\rbrace$ has at most two upper covers, $\lbrace a^2,b\rbrace$ and $\lbrace ab,a\rbrace$. *Lean: `atMostTwoUp_of_rep`.*
(b) If $p^4\mid n$ and a prime $r\ne p$ divides $n/p^4$, then $c_{p,2}=\lbrace p^2,n/p^2\rbrace$ is two-thin, with the lower covers $\lbrace p,p,n/p^2\rbrace$ and $\lbrace p^2,p^2,n/p^4\rbrace$. *Lean: `twoThin_p2`.*
(c) A lower cover of $c_q$ with at most two upper covers is $\lbrace q,q,n/q^2\rbrace$, unless $n/q$ is a square. Hence $c_q$ is not two-thin if $n/q$ is not a square. *Lean: `thin_lower_singleton`, `not_twoThin_singleton`.*

*Proof.* (b) Both elements are of the form in (a), both are lower covers of $c_{p,2}$ (merge $p\cdot p$, resp. $p^2\cdot n/p^4$), and they differ because $p$ is a factor of the first but not of the second ($n/p^4\ne p$ as $r\mid n/p^4$). (c) A lower cover is $\lbrace q,y,z\rbrace$ with $yz=n/q$ (Lemma 3.1(a)). If $y=z$, $n/q$ is a square; if $q\in\lbrace y,z\rbrace$, it is $\lbrace q,q,n/q^2\rbrace$. Otherwise the merges $\lbrace qy,z\rbrace$, $\lbrace qz,y\rbrace$, $\lbrace yz,q\rbrace$ are pairwise distinct. $\square$

**Theorem 7.10 (condition (C)).** Let $n\ne0$ have at least two distinct prime factors, and let $n$ not be of the form $p^3r$ ($p\ne r$ primes). Then every automorphism $\psi$ of $\mathrm{Fac}(n)$ maps every singleton coatom to a singleton coatom. *Lean: `scp_general`.* For $n=p^3r$ it fails (Section 9).

*Proof.* Let $q\mid n$ be prime and $c'=\psi c_q$. It is universal (Lemma 7.1), so $c'=\lbrace p^k,n/p^k\rbrace$ with $k=1$ or $p\mid n/p^k$ (Lemma 7.3). If $k=1$ we are done. Suppose $k\ge2$ and $p\mid n/p^k$; then $e_p\ge k+1\ge3$. Let $r\ne p$ be a prime dividing $n$. By Lemma 7.5, $c_p$ and $c'$ are doubly adjacent; hence $d=\psi^{-1}c_p$ is universal and doubly adjacent to $c_q$. Also $d\ne c_q$, since otherwise $c'=c_p$, whereas $p^k\ne p$ and $p^k\ne n/p$ (the latter would make $n/p^k=p$, but $r\mid n/p^k$). By Lemma 7.3, $d=\lbrace r'^j,n/r'^j\rbrace$ with $j=1$ or $r'\mid n/r'^j$. If $r'\ne q$, Lemma 7.4 says that $c_q$ and $d$ are not doubly adjacent; so $r'=q$, $j\ge2$ (as $d\ne c_q$), and $e_q\ge j+1$.

Let $T_p=\tau(n/p^{e_p})$ and $T_q=\tau(n/q^{e_q})$, both $\ge2$. Since $\psi$ preserves $\mathcal L$, $\mathcal L(c')=\mathcal L(c_q)$ and $\mathcal L(d)=\mathcal L(c_p)$. By Lemmas 7.7 and 7.8,

```math
\mathcal L(c_p)=\mathcal L(d)\le\mathcal L(c_q)=\mathcal L(c')\le\mathcal L(c_p),
```

so both inequalities are equalities: $k=j=2$; $T_p=2$, or $T_p=3$ with $e_p$ even; and the same for $q$. If $e_p=3$, then $T_p=2$, so $n/p^3$ has two divisors and is a prime: $n=p^3r$, excluded. So $e_p\ge4$ and $r\mid n/p^4$; by Lemma 7.9(b), $c'=c_{p,2}$ is two-thin, hence so is $c_q=\psi^{-1}c'$. By Lemma 7.9(c), $n/q$ is a square, so $\tau(n/q)$ is odd. But $n/q=q^{e_q-1}\cdot n/q^{e_q}$ has $\tau(n/q)=e_qT_q$, which is even ($T_q=2$, or $T_q=3$ with $e_q$ even). Contradiction. $\square$

The same argument applies to an isomorphism $\mathrm{Fac}(n)\to\mathrm{Fac}(m)$ when $n$ and $m$ both have two distinct prime factors and $m\ne p^3r$ (Lean: `scp_iso`).

This section follows the outline [ANS-255] (an unrefereed AI report), with three differences that the Lean proof introduced: Lemma 7.4 is proved only in the case needed (one coatom a singleton coatom); case (i) of Lemma 7.3 uses $u=st$ instead of $u=st^{e_t}$; and the equality cases of Lemma 7.8, which [ANS-255] had to exclude ($n=p^er$ with $e\ge3$, $n=p^er^2$ with $e$ even) and partly treat by hand, are closed by two-thinness, leaving only $n=p^3r$.

## 8. Proofs of the main theorems

**Proof of Theorem 1.1(a), "if".** By Lemma 2.5 it suffices to prove the Lean statement `AutFromPrimes n` for $n=\prod p_i^{\lambda_i}$, $n\ge2$, $n$ not of the form $p^2r$, $p^3r$, $p^4$, $p^5$. *Lean: `autFromPrimes_iff` (direction $\Leftarrow$), which splits as follows.*
- $n$ has two distinct primes (and, by hypothesis, $n\ne a^2b$, $n\ne a^3b$). Then $n$ is not a prime power, so not a fifth power; (C) holds by Theorem 7.10; Theorem 6.4 applies. *Lean: `autFromPrimes_multi`.*
- $n=p^k$ with $k\ge6$: Theorem 4.6. *Lean: `autFromPrimes_prime_pow`.*
- $n=p^k$ with $1\le k\le3$: $\mathrm{Fac}(p^k)$ is a chain (one element, two elements, $\lbrace p^3\rbrace>\lbrace p,p^2\rbrace>\lbrace p,p,p\rbrace$), so its only automorphism is the identity, which is induced by $f=g=\mathrm{id}$. *Lean: `rigid_pow_small`, `autFromPrimes_of_rigid`, `autFromPrimes_pow_small`.*

The Lean theorem `autFromPrimes_of_six` ($\Omega(n)\ge6$) is a special case: a prime power with $\Omega\ge6$ falls under the second case, and otherwise $n$ has two primes and is not $a^2b$ ($\Omega=3$) or $a^3b$ ($\Omega=4$).

Faithfulness: Proposition 2.3 (Lean for $\Omega\ge3$: `primeMapIso_faithful`). For mass $\le2$: $G_{(1)}$ and $G_{(2)}$ are trivial, and for $(1,1)$ the swap of the two primes fixes both elements $\lbrace p,r\rbrace$ and $\lbrace pr\rbrace$ (by hand). The consequence $\operatorname{Aut}(V_\lambda)\cong G_\lambda$ follows; for $\Omega(n)\ge3$ it is the Lean group isomorphism `expPermMulEquiv` (`ExpPerm n ≃* (Factorization n ≃o Factorization n)`, built from `expPermAut_mul`, `expPermAut_one`, `expPermAut_injective`, `expPermAut_surjective`), and with literal permutations the "if" direction is `autFromPrimePerm_iff` (via `autFromPrimes_iff_perm`). $\square$

The "only if" direction of Theorem 1.1(a) is proved in Section 9. The hypotheses $n\ne q^5$ (Theorem 5.6), $n\ne a^2b$ (Proposition 6.3) and $n\ne p^3r$ (Theorem 7.10) are exactly the places where the shapes $(5)$, $(2,1)$, $(3,1)$ intervene; see Section 9.

For Theorem 1.2 let $E_t(n)=\#\lbrace q\mid n:e_q\ge t\rbrace$ (Lean: `expCount`); the multiset of exponents is determined by the numbers $E_t(n)$, $t\ge1$ (Lean: `count_expMultiset`).

**Lemma 8.1.** For a prime $q\mid n$ and $t\ge1$: $E_t(n/q)+[e_q=t]=E_t(n)$. *Lean: `expCount_div`.* $\square$

**Lemma 8.2 (counting step).** Let $P$ be a finite set with $\lvert P\rvert\ge2$ and $a,b:P\to\mathbb Z_{\ge1}$. Put $A_t=\#\lbrace i:a_i\ge t\rbrace$, $B_t=\#\lbrace i:b_i\ge t\rbrace$. If $A_t-[a_i=t]=B_t-[b_i=t]$ for all $i\in P$ and $t\ge1$, then $A_t=B_t$ for all $t\ge1$. *Lean: `count_step_lt`, `count_step` (the Lean proof is arranged differently).*

*Proof.* Suppose $A_t>B_t$ for some $t$. Then $[a_i=t]-[b_i=t]=A_t-B_t\ge1$ for every $i$, so every $a_i=t$, every $b_i\ne t$, and $A_t-B_t=1$; thus $A_t=\lvert P\rvert$, $B_t=\lvert P\rvert-1$, $A_{t+1}=0$, and $B_{t+1}=B_t=\lvert P\rvert-1$ (no $b_i$ equals $t$). At $t+1$: $[b_i=t+1]=B_{t+1}-A_{t+1}+[a_i=t+1]=\lvert P\rvert-1\ge1$ for every $i$, so every $b_i=t+1\ge t$ and $B_t=\lvert P\rvert$, a contradiction. The case $A_t<B_t$ is symmetric. $\square$

**Theorem 8.3.** If $n,m\ge2$, $\Omega(n)\ge3$ and $\mathrm{Fac}(n)\cong\mathrm{Fac}(m)$, then $E_t(n)=E_t(m)$ for all $t\ge1$; hence $n$ and $m$ have the same multiset of exponents. *Lean: `shape_aux`, `expCount_eq_of_iso`, `expMultiset_eq_of_iso`.*

*Proof.* $\Omega(m)=\Omega(n)=:N$ (Proposition 2.1). Strong induction on $N\ge3$. By Lemma 2.4, $n$ is a prime power if and only if $m$ is; if both are, $n=p^N$, $m=r^N$ and the claim holds. Let both have two distinct primes.

*If neither is of the form $a^3b$:* by Theorem 7.10 for isomorphisms (`scp_iso`, applied to the isomorphism and to its inverse) singleton coatoms correspond, giving a bijection $\sigma$ from the primes of $n$ to those of $m$ with $\mathrm{Fac}(n)\ni c_q\mapsto c_{\sigma q}$ (Lean: `sigma_exists`). If $N=3$, both shapes are $(2,1)$ or $(1,1,1)$, determined by $\omega$, and $\omega(n)=\omega(m)$ (Lean: `expCount_three`). If $N\ge4$, the isomorphism restricts to $[\hat0,c_q]\cong[\hat0,c_{\sigma q}]$, so $\mathrm{Fac}(n/q)\cong\mathrm{Fac}(m/\sigma q)$ (Lemma 3.1(b); Lean: `iicIso`, `quotIso`), with $\Omega=N-1\ge3$; by induction and Lemma 8.1, $E_t(n)-[e_q(n)=t]=E_t(m)-[e_{\sigma q}(m)=t]$ for all $q$ and $t$. Lemma 8.2 with $P$ the primes of $n$, $a_q=e_q(n)$, $b_q=e_{\sigma q}(m)$ gives $E_t(n)=E_t(m)$.

*If $m=a^3b$ and $n$ is not of this form (the case with $n$ and $m$ exchanged is the same with the inverse isomorphism):* by `scp_iso` (for the inverse isomorphism, whose target $n$ is not of the form $p^3r$) the singleton coatom $c_b$ of $\mathrm{Fac}(m)$ corresponds to some $c_q$ of $\mathrm{Fac}(n)$, so $\mathrm{Fac}(a^3)\cong\mathrm{Fac}(n/q)$ with $\Omega(n/q)=3$. If $n/q=s^3$, then $n=s^3q$ with $s\ne q$ (excluded) or $n=q^4$ (a prime power); otherwise $n/q$ has two primes and two atoms, while $\mathrm{Fac}(a^3)$ has one (Lemma 2.4). Contradiction. *Lean: `no_iso_cube`.* If both are of the form $a^3b$, the shapes agree. $\square$

**Proof of Theorem 1.2.** Different masses give non-isomorphic posets (Proposition 2.1; Lean `cardFactors_eq_of_iso`). Mass $\ge3$: Theorem 8.3. Mass $\le2$: for $n,m\ge2$ with $\Omega(n),\Omega(m)\le2$, every element of $\mathrm{Fac}(n)$ is $\hat0$ or $\hat1$, so $\mathrm{Fac}(n)\cong\mathrm{Fac}(m)$ if and only if $\Omega(n)=\Omega(m)$ (Lean: `top_or_bot`, `two_point_iso`, `iso_iff_small`); thus $V_{(1)}$ is a point, and $V_{(2)}\cong V_{(1,1)}$ are two-element chains (Lean: `iso_pq_sq`, $\mathrm{Fac}(pq)\cong\mathrm{Fac}(r^2)$ for primes $p,q,r$; `not_iso_prime_two`). Combining the three cases is not itself a Lean declaration. $\square$

**Proof of Corollary 1.3.** $G_{(n)}$ is trivial. $n\ge6$: Theorem 4.6 (Lean `one_colour_rigid`); $n\le3$: chains (Lean `rigid_pow_small`); $n=4,5$: Theorem 1.1(b) and Section 9. $\square$

**Proof of Corollary 1.4.** $\mathrm{Fac}(M)\cong V_\lambda$ with $\lambda$ the prime signature of $M$; Theorems 1.1(a) and 1.2 with Lemma 2.5. (The Lean statement `autFromPrimes_iff` is already in this form.) $\square$

## 9. The exceptional shapes: the "only if" of Theorem 1.1(a), and Theorem 1.1(b)

**Lemma 9.1 (prime maps of these shapes are trivial).** Let $n=p^k$ ($k\ge1$), or $n=p^ar^b$ with primes $p\ne r$, $a,b\ge1$, $a\ne b$. If `AutFromPrimes n` holds, every automorphism of $\mathrm{Fac}(n)$ is the identity. Hence a single non-identity automorphism refutes `AutFromPrimes n`. *Lean: `refl_of_autFromPrimes`, `refl_of_autFromPrimes_pow`, `refl_of_autFromPrimes_pr`, `not_autFromPrimes_of_pow`, `not_autFromPrimes_of_pr`.*

*Proof.* Let $\psi=$ `primeMapIso f g …`. It fixes $\hat0$, the multiset with $a$ copies of $p$ and $b$ copies of $r$, so $f$ maps this multiset to itself. Comparing the number of copies of $p$, and using $a\ne b$, gives $f(p)=p$ and $f(r)=r$ (for $n=p^k$, $f(p)=p$ directly). Then $\hat f$ fixes every divisor of $n$, and $\psi$ is the identity. $\square$

In the language of $V_\lambda$ this is just the triviality of $G_\lambda$ for these shapes; Lean needs it because `AutFromPrimes` allows arbitrary maps $f,g$ (Section 1.3, item 2).

**Lemma 9.2 (exchanging twins).** Let $x\ne y$ be incomparable elements of $\mathrm{Fac}(N)$ such that every other element $z$ satisfies $z\le x\iff z\le y$ and $x\le z\iff y\le z$. Then exchanging $x$ and $y$ and fixing every other element is an automorphism. *Lean: `swap_aut` (with $x,y$ given as lists and the hypothesis checked over the list of all coarsenings of $\hat0$, so that `decide` can verify it), `swap_ne_refl`.*

*Proof.* The map is a bijection and an involution; it preserves $\le$ between $z,z'\notin\lbrace x,y\rbrace$ trivially, between $z$ and $x$ or $y$ by the hypothesis, and between $x$ and $y$ by incomparability. $\square$

**Proposition 9.3 (the exceptions).** For all primes $p\ne r$, `AutFromPrimes` fails for $n=p^2r$, $p^3r$, $p^4$, $p^5$. *Lean: `aut12`, `aut24`, `aut16`, `aut32a`, `aut32b`; `not_autFromPrimes_12`, `not_autFromPrimes_24`, `not_autFromPrimes_16`, `not_autFromPrimes_32`; `iso_rename`, `powOrderIso`, `conj_ne_refl`; `not_autFromPrimes_sq_mul`, `not_autFromPrimes_cube_mul`, `not_autFromPrimes_pow_four`, `not_autFromPrimes_pow_five`.*

*Proof.* The pairs of Theorem 1.1(b) are twins in $\mathrm{Fac}(12)$, $\mathrm{Fac}(24)$, $\mathrm{Fac}(16)$, $\mathrm{Fac}(32)$ (checked by `decide`; by hand below), so Lemma 9.2 gives non-identity automorphisms. A renaming of the primes is an isomorphism $\varphi:\mathrm{Fac}(p^ar^b)\to\mathrm{Fac}(2^a3^b)$ (resp. $\mathrm{Fac}(p^k)\to\mathrm{Fac}(2^k)$), and $\varphi^{-1}\psi\varphi$ is not the identity when $\psi$ is not. Lemma 9.1 concludes. $\square$

**Proof of Theorem 1.1(a), "only if".** By Proposition 9.3 and Lemma 2.5 (converse part), at the four shapes some automorphism is not induced by $G_\lambda$. *Lean: `autFromPrimes_iff` (direction $\Rightarrow$).* $\square$

**Proposition 9.4 (orders).** $\lvert\operatorname{Aut}\mathrm{Fac}(n)\rvert=2,2,2,4$ for $n=12,24,16,32$, the automorphisms being those generated by the exchanges of Theorem 1.1(b). *Lean: `card_aut12`, `card_aut24`, `card_aut16`, `card_aut32`, `card_aut_exceptions` (statements about these four integers only).*

*Proof by hand (Hasse diagrams; ranks counted from $\hat0$).*
- $\mathrm{Fac}(12)$: $\hat0=\lbrace2,2,3\rbrace$, two atoms $\lbrace4,3\rbrace$, $\lbrace2,6\rbrace$, $\hat1$. The atoms are twins; $\operatorname{Aut}\cong\mathbb Z/2$.
- $\mathrm{Fac}(16)$: $\hat0=\lbrace2,2,2,2\rbrace<\lbrace2,2,4\rbrace<\lbrace2,8\rbrace,\lbrace4,4\rbrace<\hat1$. The two coatoms are twins; $\operatorname{Aut}\cong\mathbb Z/2$.
- $\mathrm{Fac}(24)$: $\hat0=\lbrace2,2,2,3\rbrace$; rank 1: $\lbrace2,2,6\rbrace$, $\lbrace2,3,4\rbrace$; coatoms $\lbrace2,12\rbrace$, $\lbrace3,8\rbrace$, $\lbrace4,6\rbrace$. Here $\lbrace2,3,4\rbrace$ lies below all three coatoms and $\lbrace2,2,6\rbrace$ below $\lbrace2,12\rbrace$ and $\lbrace4,6\rbrace$ only. So $\lbrace2,3,4\rbrace$, $\lbrace2,2,6\rbrace$ and $\lbrace3,8\rbrace$ (the coatom with one lower cover) are fixed, and $\lbrace2,12\rbrace$, $\lbrace4,6\rbrace$ are twins; $\operatorname{Aut}\cong\mathbb Z/2$.
- $\mathrm{Fac}(32)$: $\hat0=\lbrace2^5\rbrace<\lbrace2,2,2,4\rbrace<\lbrace2,2,8\rbrace,\lbrace2,4,4\rbrace<\lbrace2,16\rbrace,\lbrace4,8\rbrace<\hat1$, with both elements of rank 2 below both coatoms. Every automorphism preserves the ranks, and the two exchanges act independently; $\operatorname{Aut}\cong(\mathbb Z/2)^2$.

*Lean proof outline.* Automorphisms preserve the number of factors; a finite certificate (`class_cert`, `class_fix`, `class_pair`, checked by `decide`) shows that every automorphism preserves the given classes of elements with the same number of factors, which for 12, 16 and 32 already forces it to fix the elements outside the twin pairs and map each pair to itself; for 24 the Lean proof adds the order argument of the hand proof above ({2,3,4}, then {2,2,6}, then {3,8} are fixed); `card_two` and `card_four` then count. Lean records only the orders: that the group of order 4 is $(\mathbb Z/2)^2$ follows, outside Lean, from the two distinct involutions `aut32a`, `aut32b` ($\mathbb Z/4$ has one involution). $\square$

By $\mathrm{Fac}(n)\cong V_\lambda$, Proposition 9.4 gives the groups of Theorem 1.1(b) for every choice of primes. The non-faithfulness at $(1,1)$ is Proposition 2.3 (by hand).

**Why the exclusions of Sections 5–7 occur.** $V_{(2,1)}=\mathrm{Fac}(p^2r)$ is $\hat0=\lbrace p,p,r\rbrace$ below two atoms $\lbrace p^2,r\rbrace=c_r$ and $\lbrace pr,p\rbrace=c_p$ below $\hat1$; exchanging the atoms maps $c_r$ to $c_p$ although $e_r\ne e_p$ — this is why Proposition 6.3 excludes $n=a^2b$. In $V_{(3,1)}=\mathrm{Fac}(p^3r)$ the coatoms $\lbrace p^2,pr\rbrace$ and $c_p=\lbrace p,p^2r\rbrace$ are twins, so (C) fails — the exclusion in Theorem 7.10. In $V_{(5)}$ the exchange of $1+2+2$ and $1+1+3$ fixes the singleton coatom $1+4$, so $\mathrm{CoreRigid}(q^5)$ fails — the exclusion in Theorem 5.6.

**Independent computational confirmation.** `verify/check_base.py` (written for version 2) builds the Hasse diagram of every shape of mass at most six, enumerates all automorphisms by an individualization–refinement search in which every leaf is checked against all edges, compares the count with an independent orbit–stabilizer upper bound, checks that every non-identity automorphism of the shapes it lists as exceptional is an involution, and lists the moved elements. Its output agrees with Theorem 1.1(b), including the structure $(\mathbb Z/2)^2$ for $(5)$, and with $\lvert\operatorname{Aut}(V_\lambda)\rvert=\lvert G_\lambda\rvert$ for the other 24 shapes of mass at most six. In version 3 this computation is no longer a premise.

## 10. Remarks on the method

- **Local invariants instead of a finite search.** Version 2 distinguished singleton coatoms from the others by an invariant $D$ (the number of corank-two elements with two upper covers below a coatom), which separates them except in a finite residue that was handled by computing rank vectors (Appendix A). The Lean proof uses four order invariants — universality, double adjacency, the number of lower covers, and two-thinness — and closes every case uniformly. The key move (from [ANS-255]) is that double adjacency confines the comparison of lower-cover counts to coatoms of the same prime, where Lemma 7.8 applies; across primes the counts can coincide (e.g. for the shape $(5,3)$, $\mathcal L(c_{r})=\mathcal L(c_{p,2})=8$, [ANS-255, §8]).
- **No induction on the main theorem.** Version 2 ran a simultaneous induction on the mass for Theorems 1.1 and 1.2 (hypotheses H1, H2). In the Lean proof the core (Theorem 5.6) is proved by its own strong induction, exponents are read off directly (Proposition 6.3), and Theorem 1.2 is deduced afterwards.
- **Why not start from the atoms.** $V_\lambda$ is not atomistic: in $V_{(4)}$ the elements $2{+}2$ and $1{+}3$ lie above the same (unique) atom, and they are exactly the exceptional twins.
- **The exclusions are sharp.** Each hypothesis that the Lean proof needs ($n\ne q^5$, $n\ne a^2b$, $n\ne p^3r$) fails exactly at an exceptional shape of Theorem 1.1(b) (Section 9), and the one-colour argument needs $n\ge6$; that these shapes are genuine exceptions is itself proved in Lean (Proposition 9.3), so the classification has no gap between the hypotheses and the exceptions.

## 11. Open problems

1. Is $V_\lambda$ always determined by its rank vector, apart from $(2),(1,1)$? This holds for mass at most 62 by computation and is not proved (added 2026-12-18; `../../scripts/rank-vectors/`; earlier versions: mass at most 14 [ANS-242]). For masses 3 to 62 even the numbers of elements with two and with three blocks determine $\lambda$. In general they do not: $(26,23,9,7,6)$ and $(31,14,13,8,5)$, both of mass 71, have the same numbers of elements with one, two and three blocks, and differ at four blocks. We do not know whether a fixed number of blocks suffices for all masses.
2. State in Lean, as single declarations, Theorems 1.1 and 1.2 for `MultisetPartition s` and the orders of Theorem 1.1(b) for all primes, and formalize the structure $(\mathbb Z/2)^2$ of $\operatorname{Aut}(V_{(5)})$ and the cases of mass $\le2$. (The identification $\mathrm{Fac}(n)\cong V_\lambda$ and Lemma 2.5 were formalized in `Automorphisms8.lean`; Theorem 1.1(b) for $n=12,24,16,32$ in `Automorphisms7.lean`.)
3. Determine the automorphism groups of other intervals of $V_\lambda$, e.g. the upper intervals $[\pi,\hat1]$.
4. (Settled in version 2.) For $n\ge6$ and $2\le a\le n/2$, the interval $[\hat0,\lbrace a,n-a\rbrace]$ of $V_{(n)}$ and $V_{(n-1)}$ have equal rank vectors exactly for $(n,a)\in\lbrace(7,2),(7,3),(8,3),(9,4),(10,3),(12,5)\rbrace$ (Appendix A.2; pointed out by [ANS-250]).

Version 2's problem "replace the residual computation by a uniform argument" is answered by Section 7 (Theorem 7.10 together with Theorem 6.4).

## 12. Provenance and reliability

**All mathematics, programs, formalizations and referee reports involved were produced by AI systems. No human has verified any proof, computation or formalization.**

### 12.1. Sources

| Result here | Source | Checked by |
|---|---|---|
| Sections 2–9 (the proofs of Theorems 1.1 and 1.2 and Corollary 1.3) | Lean files `../../lean/Automorphisms.lean`–`Automorphisms8.lean`, written by AI agents for the coordinator; Section 7 follows the outline ANS-255 (Anthropic Claude) | Lean 4 kernel (coordinator's recompilation); the prose reconstruction: ANS-256 (Claude, same model family, not independent; on the text before the `Automorphisms8.lean` update) |
| Lemmas 3.1, 3.2, Corollary 3.3 (statements) | ANS-244 (Claude) | ANS-243 (Claude), ANS-248 (Codex); Lean |
| Theorem 1.1(b) (first found), Proposition 2.2 | ANS-242 (Claude) | ANS-243 (Claude): independent recomputation of all 66 shapes of mass $\le8$; verifier `check_base`; Lean (`Automorphisms7.lean`) for the orders and the exchanges at $n=12,24,16,32$ |
| Appendix A (the proof of version 2) | ANS-244, ANS-245, ANS-246 (Claude) | ANS-243, ANS-247 (Claude), ANS-248 (Codex); ANS-249 (Claude), ANS-250 (Codex) on version 2 |
| Proposition 1.5 | ANS-202 (OpenAI Codex) | ANS-203 (Codex) |

*This manuscript.* Version 2 was written by Anthropic Claude from the source reports, with a verifier written from scratch. Version 3 (this text) was written by Anthropic Claude by reading the Lean files: each lemma of Sections 2–9 was compared with the statement of the Lean declaration named next to it, including hypotheses and excluded forms; Proposition 2.2, faithfulness for mass $\le2$, and the structure $(\mathbb Z/2)^2$ in Section 9 are not in Lean (Lemma 2.5 and the identification with $V_\lambda$ are, since `Automorphisms8.lean`). The reconstruction was refereed once by an AI of the same model family (ANS-256, Section 12.2); the `Automorphisms8.lean` update was made afterwards and has not been refereed.

### 12.2. Refereeing and verification history

1. **ANS-243** (Claude, same model family as the author) refereed ANS-242, ANS-244 and ANS-245: verdict "publish after replacements". It required the local form of the hypotheses of the reduction theorem of version 2, corrected a corank-one count and an overstatement, recomputed the automorphism groups of all 66 shapes of mass at most eight, and found $\operatorname{Aut}(V_{(n)})=1$ for $6\le n\le46$ by colour refinement.
2. **ANS-247** (Claude) refereed ANS-246: "no mathematical gap found"; reproduced 778 / 74 / 25. **It marked a false existence claim (Lemma A.4(a) below) as correct.**
3. **ANS-248** (OpenAI Codex, a different system) refereed ANS-244–246: found the false existence claim (counterexample $\alpha=(3),\beta=(2)$) and repaired it, supplied the hand certificates of Table A.1 and several corrections (see `inconsistencies.md`, part A).
4. **ANS-249** (Claude, same model family as the author, not independent) refereed version 2: "publish after replacements", no mathematical error found; it independently recomputed the 29 base shapes, the nine one-colour pairs and Table A.1, the existence part of Lemma A.4(a) and $D\le3$ at mass at most 8. Its replacements were applied.
5. **ANS-250** (OpenAI Codex) refereed version 2: "accept after listed edits", no error in the proofs of the main theorems; it recomputed Table A.1, the nine one-colour pairs and the multicolour residual results at masses 9 and 10. Its four edits (a question listed as open that the paper settled; a verifier that asserted rigidity but not initial discreteness; a stale provenance sentence; a row of the premise table) were applied by the coordinator (2026-12-16 06:21 JST).
6. **Lean** (2026-12-16 JST: the first six files between 07:40 and 10:11, the seventh later the same morning). `Automorphisms.lean` formalized Lemmas 3.1, 3.2, Corollary 3.3 and the automorphism of $\mathrm{Fac}(16)$; `Automorphisms2.lean` the second half of the reduction theorem and the base $2^6$; `Automorphisms3.lean` Corollary 1.3 by the hook argument (not version 2's Section 5); `Automorphisms4.lean` the core (Theorem 5.6) unconditionally and Theorem 1.1 for squarefree and cube-free $n\ne p^2q$; `Automorphisms5.lean` exponent preservation (Proposition 6.3), (C) for one family, and faithfulness; `Automorphisms6.lean` (C) in general (Theorem 7.10) and the main theorems for the non-exceptional shapes; `Automorphisms7.lean` (also 2026-12-16) the classification `autFromPrimes_iff` (the exceptions are necessary, for all primes), the orders of the exceptional groups at $n=12,24,16,32$ (`card_aut_exceptions`), and Theorem 1.2 for $\Omega\le2$ (`iso_iff_small`, `iso_pq_sq`). `Automorphisms8.lean` (2026-12-16, after ANS-256) the multiset-partition poset and its isomorphism with the factorization poset, Lemma 2.5 (`perm_of_autFromPrimes_data`, `autFromPrimePerm_iff`), and the group isomorphism `expPermMulEquiv`. Each recompilation by the coordinator: exit code 0, standard axioms only (details in `../../lean/README.md`).
7. **ANS-255** (Claude, 2026-12-16; not refereed) gave the paper outline of the local proof of (C), with excluded families $p^er$ ($e\ge3$) and $p^er^2$ ($e$ even), and the shapes $(5,1)$, $(4,2)$ treated by hand with a count D2. The formalizing agent reported no error in its Lemmas A1, C and L and replaced the treatment of the equality cases by two-thinness, which leaves only $p^3r$ excluded.
8. **ANS-256** (Anthropic Claude, Opus family, 2026-12-16; the same model family as the author, so not an independent review) refereed version 3 as written against `Automorphisms7.lean`: verdict "publish after replacements", no mathematical error found; it checked all 187 Lean names of the paper against `Automorphisms7.lean` and recomputed the automorphism groups of all shapes of mass $\le6$ and some of mass 7. Its eleven replacements (A1–A9, C1, C2) were applied by the coordinator; the most substantive (A7) corrected the Lean outline of Proposition 9.4, which for $24$ had wrongly said that the class certificate alone fixes the elements outside the twin pair, and A9 records that the converse of Lemma 7.3 is false (e.g. $\lbrace8,18\rbrace$ in $\mathrm{Fac}(144)$). The update to `Automorphisms8.lean` (Section 1.3, Lemma 2.5, Theorem 1.1(a)) was made after this report and **has not been refereed**.

The lesson recorded in `inconsistencies.md` for version 2 still stands: a referee of the same model family as the author, and a verification that tested a bound only where its hypothesis was met, both missed a false existence claim; a referee from a different system found it. For version 3, the main theorems no longer depend on that lemma, on the computations of Appendix A or of `check_base`, or on the AI refereeing of version 2.

**Points that most need a reader's scrutiny.** (1) That the Lean definitions `Factorization`/`Refines`, `MultisetPartition`/`PRefines` and `ExpPerm` say what Section 1.1 says (their isomorphisms and Lemma 2.5 are in Lean). (2) The prose of Sections 5 and 7, as a faithful account of the Lean proof. (3) The transfer of the Lean statements about $n=12,24,16,32$ to the shapes, and the hand steps of Section 9 (faithfulness for mass $\le2$; the structure $(\mathbb Z/2)^2$).

No outward write, submission or message was made in preparing this manuscript.

## 13. References and access scope

- **[P1]** *Cohen–Macaulay and shellable posets of multiset partitions: a complete classification*, AI-produced companion paper, 2026-12-14. [Companion manuscript](../cm-classification/paper.md). Used only for the definition of $V_\lambda$.
- **[P2]** *Order structure and Möbius sign alternation of multiset-partition posets*, AI-produced companion paper, 2026-12-15. [Companion manuscript](../moebius-order/paper.md). Not used.
- **[P3]** *Rank numbers of multiset-partition posets: log-concavity, its failures, and preservation under simple colours*, AI-produced companion paper, 2026-12-15. [Companion manuscript](../rank-numbers/paper.md). Not used.
- **[ANS-202], [ANS-203], [ANS-242]–[ANS-250], [ANS-255], [ANS-256]** Internal AI-produced research and referee reports (December 2026), published in this repository under `reviews/` ([ANS-256] is the referee report on version 3). Every result used here is restated with its proof, formalized, or replayed, except Proposition 1.5, which is cited.
- **[LEAN]** `../../lean/Automorphisms.lean` … `../../lean/Automorphisms8.lean` and their description in `../../lean/README.md` (sections on these eight files).
- **[Z86]** Günter M. Ziegler, *On the poset of partitions of an integer*, Journal of Combinatorial Theory, Series A **42** (1986), no. 2, 215–222. [DOI 10.1016/0097-3165(86)90092-0](https://doi.org/10.1016/0097-3165(86)90092-0). **Publisher abstract and search-result descriptions only; full text not obtained.** Whether it contains Corollary 1.3 or an equivalent statement is unknown to us.
- **[HK09]** Patricia Hersh and Robert Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, in T. Y. Chow and D. C. Isaksen (eds.), *Communicating Mathematics*, Contemporary Mathematics **479**, American Mathematical Society, 2009, 113–119. [Author preprint](https://pages.uoregon.edu/plhersh/muquestions.pdf). **Not reread for this manuscript; cited for the definition only, as in [P2].**
- **[JAC]** An article on restricted partition lattices, Journal of Algebraic Combinatorics, [DOI 10.1007/s10801-019-00917-3](https://link.springer.com/article/10.1007/s10801-019-00917-3). **Not opened; title, authors and the cited passage not verified.** Recorded by [ANS-242] as describing $\operatorname{Aut}(\Pi_n)\cong S_n$ ($n\ge3$) as well known. Nothing depends on it.
- Related work found by search-result description or abstract only, not used: non-crossing partition lattices of types B and D ([arXiv:1903.06426](https://arxiv.org/abs/1903.06426)); automorphism groups of variants of the partition lattice ([Bull. Taras Shevchenko Nat. Univ. Kyiv](https://bphm.knu.ua/index.php/bphm/article/view/159)); permutation groups, partition lattices and block structures ([arXiv:2409.10461](https://arxiv.org/abs/2409.10461)).

## Appendix A. An earlier computer-assisted proof (version 2)

Version 2 of this paper proved Theorems 1.1(a) (mass $\ge6$) and 1.2 by a different, computer-assisted route. It is summarized here as independent support for the main theorems; it is **not** used in Sections 2–9. Full text: version 2 of `paper.md` in the git history of this repository, and the source reports [ANS-244]–[ANS-248]; its referee reports are [ANS-249], [ANS-250]. The docstrings of the scripts in `verify/` use the numbering of version 2; Appendix B gives the correspondence. In this appendix we use the multiset-partition language of Section 1.1: $c_i=\lbrace\lambda-e_i,e_i\rbrace$, $s(v)$ as in (2.1), and $N=\lvert\lambda\rvert$.

### A.1. The reduction

Consider, for a shape of mass $N$,

- **(C′)** for every non-singleton coatom $c$ of $V_\lambda$ and every shape $\mu$ of mass $N-1$, $[\hat0,c]\not\cong V_\mu$.

By Lemma 3.1(b), $[\hat0,c_i]\cong V_{\lambda-e_i}$, so (C′) implies (C) and singles out the singleton coatoms invariantly (version 2, Lemma 4.1). With the hypotheses H1 (every automorphism at mass $N-1$ is induced by colour permutations) and H2 (reconstruction at mass $N-1$), version 2 proved: an automorphism preserving the singleton coatoms is induced by $G_\lambda$ (Theorem 4.2, using H2 for the colour permutation and H1 with Lemma 3.1(c) to fix each $[\hat0,c_i]$, then Corollary 3.3); and H2(N) follows from (C′) for all shapes of mass $N$ and H2(N−1) (Theorem 4.4, via Lemma A.1). The induction started at mass six from a computation (`check_base`, all 29 shapes of mass $\le6$).

**Lemma A.1 (version 2, Lemma 4.3).** For $d\ge2$, $\lambda$ is determined by $d$ and the multiset $\lbrace\mathrm{shape}(\lambda-e_i)\rbrace$: with $T_v$ the total number of parts equal to $v$ in these shapes, $T_v=(d-1)m_v+m_{v+1}$.

### A.2. One colour

For $\lambda=(n)$, (C′) reduces to $[\hat0,\lbrace a,n-a\rbrace]\not\cong V_{(n-1)}$ for $2\le a\le n/2$ (an interval of $V_{(n)}$ has one atom, and a $V_\mu$ of mass $\ge3$ with one atom is one-colour). Comparing $X(n,a)$, the number of four-part partitions of $n$ with a sub-multiset of sum $a$, with $Y(n)=p_3(n-1)=\lfloor((n-1)^2+6)/12\rfloor$: $X>Y$ for $n\ge27$, $a<n/2$ (an explicit lower bound $L(n,a)$ with $12(L-Y)\ge a(n-a)-12a-n+2>0$), and $X<Y$ for even $n\ge12$, $a=n/2$. In the range $6\le n\le26$ the computation gives $X\ne Y$ except for nine pairs $(6,2),(6,3),(7,2),(7,3),(8,3),(8,4),(9,4),(10,3),(12,5)$; for $(6,2),(6,3),(8,4)$ the numbers of coatoms differ, and the other six are separated by the hand-checkable certificates of Table A.1 ($\ell$ = number of lower covers $=\sum_t\lfloor t/2\rfloor$ over distinct part sizes $t$; $u$ = number of upper covers inside the interval). The pairs $(4,2),(5,2)$ are genuine isomorphisms and give the exceptions $(4),(5)$.

**Table A.1 (version 2, Table 5.1; certificates from [ANS-248]).**

| $(n,a)$ | rank | elements of the interval at this rank | invariant there | elements of $V_{(n-1)}$ at this rank | invariant there |
|---|---:|---|---|---|---|
| $(7,2)$ | 4 | $1{+}1{+}5,\ 1{+}2{+}4,\ 2{+}2{+}3$ | $\ell$: $2,3,2$ | $1{+}5,\ 2{+}4,\ 3{+}3$ | $\ell$: $2,3,1$ |
| $(7,3)$ | 3 | $1{+}1{+}1{+}4,\ 1{+}1{+}2{+}3,\ 1{+}2{+}2{+}2$ | $(\ell,u)$: $(2,1),(2,3),(1,2)$ | $1{+}1{+}4,\ 1{+}2{+}3,\ 2{+}2{+}2$ | $(\ell,u)$: $(2,2),(2,3),(1,1)$ |
| $(8,3)$ | 5 | $1{+}2{+}5,\ 1{+}3{+}4,\ 2{+}3{+}3$ | $\ell$: $3,3,2$ | $1{+}6,\ 2{+}5,\ 3{+}4$ | $\ell$: $3,3,3$ |
| $(9,4)$ | 5 | $1{+}1{+}2{+}5,\ 1{+}1{+}3{+}4,\ 1{+}2{+}2{+}4,\ 1{+}2{+}3{+}3,\ 2{+}2{+}2{+}3$ | $\ell$: $3,3,3,2,2$ | $1{+}1{+}6,\ 1{+}2{+}5,\ 1{+}3{+}4,\ 2{+}2{+}4,\ 2{+}3{+}3$ | $\ell$: $3,3,3,3,2$ |
| $(10,3)$ | 7 | $1{+}2{+}7,\ 1{+}3{+}6,\ 2{+}3{+}5,\ 3{+}3{+}4$ | $\ell$: $4,4,4,3$ | $1{+}8,\ 2{+}7,\ 3{+}6,\ 4{+}5$ | $\ell$: $4,4,4,4$ |
| $(12,5)$ | 9 | $1{+}4{+}7,\ 1{+}5{+}6,\ 2{+}3{+}7,\ 2{+}5{+}5,\ 3{+}4{+}5$ | $\ell$: $5,5,5,3,5$ | $1{+}10,\ 2{+}9,\ 3{+}8,\ 4{+}7,\ 5{+}6$ | $\ell$: $5,5,5,5,5$ |

### A.3. Several colours: the invariant $D$

For a coatom $c$ of a graded poset $P$ with top, $D_P(c)$ is the number of corank-two elements $w<c$ with exactly two upper covers in $P$.

**Lemma A.2 (version 2, Lemma 6.2).** $D_{V_\nu}(c)\le3$ for every coatom of every $V_\nu$ (corank-two elements with two upper covers are $\lbrace x,x,z\rbrace$, $z\ne x$).

**Lemma A.3 (version 2, Theorem 6.4).** Let $c=\lbrace\alpha,\beta\rbrace$ be a non-singleton coatom of $V_\lambda$. If $\alpha\ne\beta$ and $\max(s(\alpha),s(\beta))\ge7$, or $\alpha=\beta$ and $s(\alpha)\ge5$, then $[\hat0,c]\not\cong V_\nu$ for every $\nu$.

It rests on **Lemma A.4 (version 2, Lemma 6.3).** (a) For $\alpha\ne\beta$, a split $\alpha=\alpha_1+\alpha_2$ with $\alpha_1\ne\beta\ne\alpha_2$ exists unless $\alpha=3e_i$, $\beta=2e_i$ (only in $V_{(5)}$), and for it the coatom $\lbrace\alpha_1,\alpha_2,\beta\rbrace$ of $I=[\hat0,c]$ has $D_I\ge s(\beta)-3$. (b) For $\alpha=\beta$, $D_I(\lbrace\alpha_1,\alpha_2,\alpha\rbrace)\ge s(\alpha)-1$. (The exception in (a) is the error found by [ANS-248].)

**Proposition A.5 (version 2, Proposition 6.5; computer-assisted).** The coatoms not covered by Lemma A.3 are, up to colour permutation, 778 pairs (704 with $d(\lambda)\ge2$, all of mass $\le26$); exactly 74 of the 704 have $\max D_I\le3$, of masses 4–10; the 25 of these of mass $\ge7$ are separated from every $V_\nu$, $\lvert\nu\rvert=N-1$, by rank vectors. Hence (C′) holds at every mass $N\ge7$, and the induction proves Theorems 1.1(a) and 1.2 from the base at mass six.

The list of the 25 pairs, the mass distribution, and the details are in version 2, Section 6.3, and are recomputed by `check_residual`.

## Appendix B. The verifier

All programs are Python 3 with the standard library only and exact integer arithmetic (`verify/common.py` holds the shared code). They were written for version 2 and are **unchanged** in version 3; their docstrings refer to the numbering of version 2. Methods (exact enumeration of automorphisms by individualization–refinement with every leaf checked against all edges; an orbit–stabilizer upper bound along one individualization path) are described in version 2, Section 8.2.

| Script (part) | What it checks | Supports | Version-2 label in the docstring |
|---|---|---|---|
| `check_base` | all automorphisms (exact enumeration and an independent upper bound) and rank vectors of the 29 shapes of mass 1–6; the five exceptions, their orders, involutions and moved elements | Theorem 1.1(b) and Corollary 1.3 for $n=4,5$ (Section 9; independent confirmation, no longer a premise: the orders are proved in Lean); also the base of Appendix A.1 | Section 7, Theorem 1.1(b), H1(6), H2 at mass $\le6$ |
| `check_onecolour` (2)–(4) | $X(n,a)$ vs $Y(n)$ for $6\le n\le26$; coatom counts for $(6,2),(6,3),(8,4)$; Table A.1 | Appendix A.2 | Theorem 5.2, Section 5.3, Table 5.1 |
| `check_onecolour` (1), (5), (6) | $p_3$ formula; the inequalities on $27\le n\le300$ and exact counts for $n\le80$; rigidity of $V_{(n)}$, $6\le n\le30$, by colour refinement | Appendix A.2 (sanity checks); Corollary 1.3 for $6\le n\le30$ (independent confirmation) | Fact 5.1, Sections 5.1–5.2, Remark 7.3 |
| `check_residual` (1)–(3) | the 22 small shapes; the residue 778 / 704 / 74 / 25; rank-vector separation of the 25 | Appendix A.3 (Proposition A.5) | Proposition 6.5 |
| `check_residual` (4), positive controls | brute-force (C′) check at masses 7–9; 268 singleton-coatom intervals with the rank vector of $V_{\lambda-e_i}$ | Appendix A.3 (cross-checks) | Section 6.3 |
| `check_D` | combinatorial $D$ vs $D$ from the Hasse diagram (1,340 intervals, mass $\le8$); Lemma A.2 for $\lvert\nu\rvert\le12$ and hand counts; Lemma A.4 bounds (mass $\le10$) and existence (mass $\le12$; the only failure is $\alpha=(3),\beta=(2)$ in $V_{(5)}$) | Appendix A.3 (sanity checks) | Definition 6.1, Lemmas 6.2, 6.3 |
| `check_lemmas` | Lemma 3.1 (mass $\le7$), Lemma 3.2 (mass $\le8$), Lemma A.1 (mass $\le30$), faithfulness (mass $\le8$) | sanity checks of Lemmas 3.1, 3.2, A.1 and Proposition 2.3 (all proved; 3.1, 3.2 and faithfulness also in Lean) | Lemmas 3.1, 3.2, 4.3, Proposition 2.3 |
| `check_aut_direct` | $\operatorname{Aut}(V_\lambda)=G_\lambda$ directly for all 67 shapes of mass 7, 8, 9 | Theorem 1.1(a) at masses 7–9 (independent confirmation, not a premise) | Remark 7.3 |
| `check_audit` | no local paths or e-mail-like strings in the folder; docstrings present; folder below 2 MB | hygiene | — |

```sh
python3 verify/run_all.py      # from this folder; all seven checks, writes verification_summary.txt
python3 verify/check_base.py   # one check
```

Recorded run: OVERALL PASS, 7 of 7 checks, 170 s, peak resident memory 206 MB (one laptop, Python 3.9.6, 2026-12-16 JST; `verification_summary.txt`). The design target is under 30 minutes and 4 GB.
