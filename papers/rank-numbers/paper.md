Rendering note: GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

# Rank numbers of multiset-partition posets: log-concavity, its failures, and preservation under simple colours

Produced by AI systems (OpenAI Codex and Anthropic Claude as authors and referees, Anthropic Claude as coordinator); see Section 'Provenance and reliability'

> Claim: an exact kernel identity for adjoining simple colours; a preservation lemma (an LC-positivity condition on the kernel implies preservation of log-concavity with interval support) whose domain is shown to be sharp; a composition theorem for simple colours; certification of the condition for every core of mass at most 22 and every one-colour core of mass at most 120, hence log-concavity of every rank row $W_\bullet(\beta,1^j)$, $j\ge1$, for those cores; log-concavity at the first five and last three interior positions of every row, with a complete description of the exceptions (two infinite families and finitely many one-colour shapes); log-concavity at any fixed position once the number of colours is large; an exact description of the known failures of log-concavity; and computational evidence for unimodality.  
> Evidence: Sections 2–4, 6.1, 6.2, 7 and 10.1–10.2 are paper proofs. Theorems 5.1, 6.3 and 6.4 and Corollaries 5.2 and 6.5 are computer-assisted; their finite inputs are recomputed from scratch by the bundled standard-library verifier `verify/verify.py` (Section 13 lists exactly what is recomputed, in which mode, and what is not). Several large computations of the source reports are quoted as computation only and are **not** replayed (Section 13.3). **Part of the paper was later machine-checked in Lean** (Section 12, added afterwards; refereed once by an AI of the same model family, which read the Lean sources without compiling them): Propositions 2.3 and 4.2, Lemma 3.1, Theorem 4.1, the kernel identity in convolution form, the cases $(2),(3),(4),(5),(2,2)$ of Theorem 5.1 and Corollary 5.2, $W_1W_3\le W_2^2$, Theorem 6.2 (with the statements of Theorem 8.1(a) at $k=n-1$) and Theorem 7.1; Lemma 3.1 and the $\mathrm{KP}$ statements only for integer-valued sequences. The computer-assisted theorems beyond these cases (all other certified cores, Theorems 6.3 and 6.4) and Theorem 8.1 apart from its statements at $k=n-1$ are **not** in Lean.  
> Replay: `python3 verify/run_all.py` (fast, default), version 2 verifier: OVERALL PASS, 10 of 10 checks, 346 s, peak 129 MB. `--full`, run with the version 1 verifier: OVERALL PASS, 10 of 10 checks, 1,198 s, peak 129 MB (Python 3.9.6; 2026-12-15 JST; see Section 13.4).  
> Status: AI-produced; no human has verified any proof or computation. Every source result was refereed once by an AI system (Section 15). Version 1 of this consolidated manuscript was refereed once, by Anthropic Claude (the same model family as its author; report ANS-227), and the changes of version 2 were re-reviewed once by the same model family (ANS-229): recommendation MINOR REVISION, no statement found wrong; the seven required changes and the adopted optional ones are listed in Section 15.1. The general log-concavity classification (Conjecture 9.2), unimodality (Conjecture 9.1), and kernel preservation for all cores (Conjecture 5.3) remain OPEN. No novelty is claimed beyond "not found in what we could access" (Section 1.2).

2026-12-15 (version 2, revised after one referee report)

## Abstract

Let $\lambda$ be a multiset, encoded as a shape $(\lambda_1,\ldots,\lambda_d)$ of colour multiplicities, and let $W_k(\lambda)$ be the number of partitions of $\lambda$ into $k$ blocks; equivalently, the number of unordered factorizations of $N=\prod_i p_i^{\lambda_i}$ into $k$ factors larger than one, or the $k$-th rank number (counted from the top) of the refinement poset $V_\lambda$ of [P1, P2]. For $\lambda=(1^n)$ these are Stirling numbers of the second kind, which are log-concave in $k$, and for $\lambda=(n)$ they are the partition numbers $p(n,k)$, which are not. We show that log-concavity of the rows with at least one simple colour reduces to a kernel condition. Writing $W_k(\beta,1^j)=\sum_r S(j,r)K_\beta(k,r)$, we prove that an LC-positivity condition of Wang–Yeh type on $K_\beta$ alone implies that $K_\beta$ preserves log-concavity of positive sequences with interval support, and that neither the interval-support hypothesis nor the exclusion of the index $r=0$ can be dropped. Simple colours compose: $K_{(\beta,1)}=K_\beta K_{(1)}$, but no such factorization holds for repeated colours. A computer-assisted certificate, recomputed by our verifier, establishes the condition for all cores of mass at most 22 and all one-colour cores of mass at most 120; hence every $W_\bullet(\beta,1^j)$ with such a core is log-concave for all $j\ge1$. Independently of simple colours, we prove $W_2^2\ge W_1W_3$ for every shape and give an exact formula for the determinant at $k=n-1$, which fails exactly for $(a)$, $a\ge4$, and $(a,b)$, $a,b\ge4$. Computer-assisted, we show the inequality at $k=n-2$ for every shape, at $k=n-3$ for every shape except $(a)$ with $a\ge8$, and at $k=3,4,5,6$ for every shape except eight explicit one-colour shapes. A computer-free argument gives $W_k^2\ge W_{k-1}W_{k+1}$ for every shape with at least $\lceil\max\lbrace (k+1)\ln((k+1)!),\,k^2\ln 16\rbrace\rceil$ colours. All observed failures of log-concavity lie in the one-colour rows and in the two-colour shapes $(a,b)$ with $a,b\ge4$ at $k=a+b-1$, and no unimodality failure has been found. A uniform proof for all cores is not obtained; we record precisely why the available methods stop. Some of these statements were afterwards machine-checked in Lean (Section 12), among them the preservation lemma (for integer-valued sequences), the composition theorem, the end formula at $k=n-1$, the many-colour theorem and five of the certified kernels; the other certified kernels and the inequalities at $k=3,\ldots,6$ and $k=n-2,n-3$ were not.

## 1. Conventions, main results, and prior work

We use the notation of [P1] and [P2]. A nonempty shape is a nonincreasing list of positive integers $\lambda=(\lambda_1,\ldots,\lambda_d)$; $d=\ell(\lambda)$ is its number of colours (coordinates; equal values count separately, and coordinates equal to one count) and $n=\lvert\lambda\rvert=\sum_i\lambda_i$ its mass. The core $c(\lambda)$ deletes the parts equal to one; a part equal to one is a simple colour. $(\beta,1^j)$ denotes $\beta$ with $j$ simple colours adjoined, and $(2^m,1^j)$ denotes multiplicities of colours. A block is a nonzero vector of $\mathbb N^d$; a multiset partition of $\lambda$ is a finite multiset of blocks with sum $\lambda$. We write

```math
W_k(\lambda)=\text{number of multiset partitions of }\lambda\text{ with exactly }k\text{ blocks},\qquad W_0(\varnothing)=1,
```

and extend every row by zero outside $1\le k\le n$ (outside $k=0$ for the empty shape). In the poset $V_\lambda$ of [P1, Proposition 2.1], covers are binary merges and $\rho(u)=n-b(u)$, so $W_k(\lambda)$ is the number of elements of rank $n-k$. Under $N=\prod_ip_i^{\lambda_i}$ with distinct primes, $W_k(\lambda)$ counts unordered factorizations of $N$ into $k$ factors greater than one. For $\lambda=(1^n)$, $W_k=S(n,k)$ (Stirling numbers of the second kind); for $\lambda=(n)$, $W_k=p(n,k)$ (partitions of $n$ into exactly $k$ parts).

A finite sequence $x$ of nonnegative reals is log-concave (LC) at $k$ if $x_k^2\ge x_{k-1}x_{k+1}$, and LC if this holds at every $k$. It has interval support if $\lbrace k:x_k>0\rbrace$ is an interval. We write $\mathcal C$ for the class of finitely supported nonnegative sequences on $\mathbb Z_{\ge1}$ that are LC, nonzero, and have interval support. Unimodality is weak. Interior positions of a row of mass $n$ are $2\le k\le n-1$.

**Labels.** *Proved* means a complete argument is written here (possibly citing a published theorem). *Computer-assisted (replayed)* means a proof whose finite part is an exact computation recomputed from scratch by the bundled verifier; the mode (fast or full) is stated. *Computer-assisted (not replayed)* would mean a proof resting on a source computation that the verifier does not repeat; no theorem of this paper has that label. *Computation only* is an exact or error-bounded search reported as evidence, never used as a premise. *Conjecture* is unproved. Independently of these labels, Section 12 lists which statements were later machine-checked in Lean and with what scope; a label is not changed by that.

### 1.1. Main results

1. **Proved.** The kernel identity $W_k(\beta,1^j)=\sum_{r=1}^{j}S(j,r)K_\beta(k,r)$ (Theorem 2.4).
2. **Proved.** If $K_\beta$ satisfies the condition (WY) of Section 3, it maps $\mathcal C$ into $\mathcal C$ (Lemma 3.1). Interval support and the exclusion of the index $0$ are both necessary (Proposition 3.2).
3. **Proved.** $K_{(\beta,1)}=K_\beta K_{(1)}$; $K_{(1)}$ satisfies (WY); the analogous factorization fails for repeated colours (Theorem 4.1, Proposition 4.2).
4. **Computer-assisted (replayed; the cores $(a)$ with $81\le a\le120$ in full mode only).** (WY) holds for $K_\beta$ for every $\beta$ of mass at most 12, every $\beta$ with all parts at least two and mass at most 22, and every $\beta=(a)$ with $a\le120$. Consequently $W_\bullet(\lambda)$ is LC for every shape $\lambda$ having at least one simple colour whose core has mass at most 22 or is $(a)$ with $a\le120$ (Theorem 5.1, Corollary 5.2).
5. **Proved.** $W_2^2\ge W_1W_3$ for every shape of mass at least three, strictly with at least two colours; the penultimate determinant has an explicit formula (Theorems 6.1, 6.2).
6. **Computer-assisted (replayed).** LC holds at $k=n-2$ for every shape; at $k=n-3$ for every shape with at least two colours; at $k=3,4,5,6$ for every shape except $(4)$; $(5)$; $(6),(8)$; $(7),(9),(11),(13)$ respectively (Theorems 6.3, 6.4, Corollary 6.5).
7. **Proved.** For every $k\ge2$, LC at $k$ holds for every shape with $d\ge\lceil\max\lbrace (k+1)\ln((k+1)!),k^2\ln16\rbrace\rceil$ colours (Theorem 7.1).
8. **Proved / computer-assisted / computation only.** The failures of log-concavity (Theorem 8.1): all one-colour rows with $n\ge4$, all two-colour shapes $(a,b)$ with $a,b\ge4$, the exact failure positions in the upper half of every one-colour row, the complete one-colour list for $n\le2000$, and no other failure in the computed ranges.
9. **Conjecture, with computational evidence.** Every row is unimodal (Conjecture 9.1); a row is LC unless $\lambda=(a)$, $a\ge4$, or $\lambda=(a,b)$, $a,b\ge4$ (Conjecture 9.2); (WY) holds for every core (Conjecture 5.3).

### 1.2. Prior work and the limits of our literature check

- *Stirling numbers.* The rows $S(n,\cdot)$ are LC. Lieb proved log-concavity in $k$ of the Stirling numbers of both kinds [L68]; Harper proved that $\sum_kS(n,k)t^k$ has only real roots and deduced asymptotic normality [H67], and real-rootedness was reportedly known earlier. Newton's inequalities turn real-rootedness into LC. We use only the statement "each row $S(j,\cdot)$, $1\le r\le j$, is positive and LC", which also follows from the short induction $B_{j+1}=t(B_j+B_j')$ on $B_j(t)=\sum_rS(j,r)t^r$ (each step interlaces the roots). We consulted the publication records and secondary descriptions of [L68] and [H67], not their full texts.
- *Partitions into $k$ parts.* The row $p(n,\cdot)$ is not LC for $n\ge4$ (Theorem 8.1). Its unimodality (the Auluck–Chowla–Gupta conjecture) was proved by Szekeres for all sufficiently large $n$, with no explicit threshold [Sz53]; we read this attribution in secondary sources [C97, Pa26], not in the 1953 paper. The October 2026 preprint [Pa26] claims unimodality for every $n$ (analytic for $n\ge10^5$, with computation below). **It is unrefereed, and we did not audit it.** No result of this paper depends on it.
- *The partition function.* $p(n)^2>p(n-1)p(n+1)$ for $n>25$ was proved by Nicolas and reproved by DeSalvo–Pak [DP15]. We use this published theorem in Theorem 8.1(b); we read the publisher's abstract and secondary statements of [DP15], and did not obtain Nicolas' paper.
- *LC-positivity.* Condition (WY) is, after an index shift, the LC-positivity of Wang–Yeh [WY07], who proved that LC-positive triangles preserve log-concavity; Ahmia–Belbachir [AB20] extend this to generalized triangles. **We read only the abstract of [WY07]**; its conventions on internal zeros and index ranges were not checked. Lemma 3.1 is proved here independently, so nothing depends on them, and we make no claim of priority for it.
- *Counting multiset partitions and factorizations.* Formulas for the number of unordered factorizations of $n$ into $k$ parts as sums over partitions of $k$ appear in Sprittulla [S20]; Proposition 2.2 is probably equivalent to, or a special case of, those formulas, which we know only from the abstract. Asymptotic distributions of the number of factors (Hensley [He87]; Hwang for ordered factorizations) concern averages over integers $N\le x$, not the rows of a fixed $N$. Griffiths and Mező [G10] define $S_r(n,k)$ as the number of partitions of the multiset with one element of multiplicity $r$ and $n-r$ simple elements into $k$ blocks, that is, $S_r(n,k)=W_k(r,1^{n-r})$ in our notation, and note the factorization interpretation. They give a recurrence (their Theorem 4), exponential and ordinary generating functions, and an identity generalizing the surjection count. We read the full text (the journal's TeX source): it contains no statement on log-concavity, unimodality or real zeros of these rows. So the rows $(a,1^j)$ and their basic formulas are known from [G10]; their log-concavity (Corollary 5.2 for $a\le120$) was not found there. The verifier checks the recurrence of [G10] on our rows (Section 13.1). The OEIS triangle A008284 is $p(n,k)$; A358721 is reported in a source report to be the triangle for $(3^n)$; neither was consulted for this manuscript.
- *Not found.* In bounded web searches on 2026-12-14 and 2026-12-15 (JST; queries listed in Section 15), we found no theorem on log-concavity or unimodality of $W_\bullet(\lambda)$ for general multisets or for the family $(a,1^j)$ of [G10], for unordered factorizations of a fixed $N$ counted by the number of factors, or for the kernels $K_\beta$. MathOverflow and Stack Exchange pages were excluded and not fetched. **These are bounded searches; the results here were not found in what we could access, and no stronger novelty claim is made.** The one-colour statements of Theorem 8.1 are elementary consequences of known facts about $p(n)$ and are not claimed as new.

## 2. Basic formulas and the kernel identity

**Proposition 2.1 (proved; standard).** With $\mathbf x^{\mathbf v}=\prod_ix_i^{v_i}$,

```math
\sum_{\lambda}\sum_k W_k(\lambda)\,t^k\mathbf x^\lambda=\prod_{\mathbf v\ne0}\frac1{1-t\mathbf x^{\mathbf v}},
\qquad
nP_\lambda(t)=\sum_{m\ge1}t^m\sum_{\mathbf v\ne0,\ m\mathbf v\le\lambda}\lvert\mathbf v\rvert\,P_{\lambda-m\mathbf v}(t),
\tag{2.1}
```

where $P_\lambda(t)=\sum_kW_k(\lambda)t^k$, and $P$ of a vector with zero entries means $P$ of its sorted nonzero entries ($P_{0}=1$). *Proof.* A multiset of blocks is a choice of multiplicity for each vector. Apply $\sum_ix_i\partial_{x_i}$ to the logarithm. ∎

**Proposition 2.2 (proved; slot-Burnside formula).** For $\mu\vdash q$ let $m_r(\mu)$ be its number of parts equal to $r$, $z_\mu=\prod_rr^{m_r}m_r!$ and $f_\mu(a)=[x^a]\prod_r(1-x^r)^{-m_r(\mu)}$. Let $H_q(\lambda)$ be the number of multiset partitions of $\lambda$ with at most $q$ blocks. Then

```math
H_q(\lambda)=\sum_{\mu\vdash q}\frac1{z_\mu}\prod_{i=1}^{d}f_\mu(\lambda_i),\qquad W_q(\lambda)=H_q(\lambda)-H_{q-1}(\lambda).
\tag{2.2}
```

*Proof.* $H_q$ counts orbits of $S_q$ on $q$-tuples of vectors (zero allowed) with sum $\lambda$. A permutation of cycle type $\mu$ fixes exactly the tuples constant on its cycles; a cycle of length $r$ contributes $r$ times its vector, so the fixed tuples are counted coordinatewise by $f_\mu(\lambda_i)$. There are $q!/z_\mu$ permutations of type $\mu$; apply Burnside's lemma. ∎

The verifier computes all rows of mass at most 22 (fast) or 30 (full) from (2.2), and compares them with a direct enumeration of multiset partitions (mass at most 8) and with a box knapsack for the product (2.1) (mass at most 10, at most six colours).

**Proposition 2.3 (proved; one simple colour).** $W_k(\lambda,1)=\sum_{0\le\alpha\le\lambda}W_{k-1}(\alpha)$, the sum over labelled sub-vectors, with $W_{k-1}(\alpha)$ evaluated on the sorted nonzero entries of $\alpha$. *Proof.* Delete the block containing the simple colour; what remains is a partition of some $\alpha\le\lambda$, and $\lambda-\alpha$ determines the deleted block. ∎

No rule depending only on the old row can replace this: $(2)$ and $(1,1)$ both have row $(1,1)$, while $(2,1)$ and $(1,1,1)$ have rows $(1,2,1)$ and $(1,3,1)$.

**Definition (the kernel).** For a shape $\beta$ (possibly with simple colours, possibly empty), $b=\lvert\beta\rvert$, and integers $k\ge0$, $r\ge1$, put

```math
K_\beta(k,r)=\sum_{0\le\alpha\le\beta}W_{k-r}(\alpha)\prod_{i}\binom{\beta_i-\alpha_i+r-1}{\beta_i-\alpha_i}.
\tag{2.3}
```

The sum is over labelled sub-vectors $\alpha$; $W_{k-r}(\alpha)$ means $W_{k-r}$ of the sorted nonzero entries, with $W_0(\varnothing)=1$. Only in Proposition 3.2(b) do we also use an index $r=0$, with $K_\beta(k,0):=W_k(\beta)$, which is what (2.3) gives at $r=0$ if $\binom{-1}{0}=1$ and $\binom{d-1}{d}=0$ for $d\ge1$.

**Theorem 2.4 (proved; kernel identity).** For every shape $\beta$ and every $j\ge1$,

```math
W_k(\beta,1^j)=\sum_{r=1}^{j}S(j,r)\,K_\beta(k,r).
\tag{2.4}
```

*Proof.* In a partition of $(\beta,1^j)$, the blocks containing at least one of the $j$ simple colours induce a set partition of those colours into some number $r$ of parts, in $S(j,r)$ ways. These $r$ blocks are distinguishable by their simple colours. Let $\alpha\le\beta$ be the content of the remaining blocks, which contain no simple colour; they form a partition of $\alpha$ into $k-r$ blocks, in $W_{k-r}(\alpha)$ ways. The remaining $\beta_i-\alpha_i$ copies of colour $i$ are distributed among the $r$ distinguishable blocks, in $\binom{\beta_i-\alpha_i+r-1}{\beta_i-\alpha_i}$ ways, independently for each $i$. Every partition arises exactly once. ∎

The verifier checks (2.4) against the computed rows for every core $\beta$ (all parts at least two, or empty) and every $j\ge1$ with $\lvert\beta\rvert+j\le12$; it reports 1,224 comparisons, a count that includes repetitions of the same pair (fast mode).

**Lemma 2.5 (proved; shape of the kernel).** Put $Q_i(r)=K_\beta(r+i,r)$ for $r\ge1$.

1. $K_\beta(k,r)=0$ unless $r\le k\le r+b$; in particular $K_\beta(0,r)=0$ for $r\ge1$.
2. For $0\le i\le b$, $Q_i(r)>0$ for every $r\ge1$, and $Q_i$ coincides on $r\ge1$ with a polynomial of degree $b-i$.
3. For $x\in\mathcal C$ supported on $[s_1,s_2]$, $y=K_\beta x$ is positive exactly on $[s_1,s_2+b]$.

*Proof.* (1) $W_{k-r}(\alpha)=0$ unless $0\le k-r\le\lvert\alpha\rvert\le b$. (2) For $r\ge1$, $\binom{e+r-1}{e}=r(r+1)\cdots(r+e-1)/e!$ is a polynomial in $r$ of degree $e$ with positive values. The term $\alpha$ has degree $b-\lvert\alpha\rvert$; for $i=0$ the term $\alpha=0$ ($W_0(\varnothing)=1$, degree $b$) and for $i\ge1$ the term $\alpha=\beta$ ($W_i(\beta)>0$ for $1\le i\le b$) is positive, and all terms are nonnegative. The degree is attained because $W_i(\alpha)=0$ when $\lvert\alpha\rvert\lt i$, so the top degree $b-i$ comes from $\lvert\alpha\rvert=i$, where $W_i(\alpha)=1$ for the all-singletons partition. (3) $y_k=\sum_rQ_{k-r}(r)x_r$ is positive iff some $r$ with $x_r>0$ has $0\le k-r\le b$. ∎

## 3. The preservation lemma and the sharpness of its domain

For a nonnegative kernel $K(k,r)$ ($k\ge0$, $r\ge1$, finitely many nonzero entries in each row) put

```math
C_k(r,s)=\begin{cases}K(k,r)^2-K(k-1,r)K(k+1,r), & r=s,\\[2pt] 2K(k,r)K(k,s)-K(k-1,r)K(k+1,s)-K(k-1,s)K(k+1,r), & r<s,\end{cases}
```

and, for $m\ge2$ and $1\le\ell\le m/2$,

```math
\Sigma_k(m,\ell)=\sum_{\ell\le r\le m/2}C_k(r,m-r).
\tag{WY}
```

Condition (WY) at $k$ requires $\Sigma_k(m,\ell)\ge0$ for all $m$ and $\ell$: the partial sums of the coefficient of $x_rx_{m-r}$, accumulated from the centre $r=\lfloor m/2\rfloor$ outwards, are nonnegative. Equivalently, for each $\rho\ge1$ the polynomials $A_k(q)=\sum_{r\ge\rho}K(k,r)q^r$ satisfy $A_k^2-A_{k-1}A_{k+1}\in\mathbb R_{\ge0}[q]$ (the coefficient of $q^m$ is $\Sigma_k(m,\rho)$); this is the LC-positivity of [WY07] with the column index shifted to start at one.

**Lemma 3.1 (proved; preservation).** Let $K\ge0$ satisfy $K(0,r)=0$ for every $r\ge1$, and suppose (WY) holds for every $k\ge2$. Then $y=Kx$ is LC for every $x\in\mathcal C$. If moreover $K=K_\beta$, then $K_\beta$ maps $\mathcal C$ into $\mathcal C$.

*Proof.* Expanding and symmetrizing in $\lbrace r,s\rbrace$,

```math
y_k^2-y_{k-1}y_{k+1}=\sum_{m}\ \sum_{1\le r\le m/2}C_k(r,m-r)\,z_r,\qquad z_r=x_rx_{m-r}.
```

Fix $m$. We claim $z_r$ is nondecreasing on $1\le r\le\lfloor m/2\rfloor$. Let $r+1\le\lfloor m/2\rfloor$, so $r+1\le m-r-1$. If $z_r=0$ there is nothing to prove. Otherwise $x_r,x_{m-r}>0$, so by interval support every $x_i$ with $r\le i\le m-r$ is positive, and by log-concavity $x_{i+1}/x_i$ is nonincreasing there; comparing $i=r$ with $i=m-r-1\ge r$ gives $x_{r+1}/x_r\ge x_{m-r}/x_{m-r-1}$, that is, $z_{r+1}\ge z_r$. Write $z_r=\sum_{\ell\le r}\Delta_\ell$ with $\Delta_\ell=z_\ell-z_{\ell-1}\ge0$ and $z_0=0$. Summation by parts turns the inner sum into $\sum_\ell\Delta_\ell\Sigma_k(m,\ell)\ge0$. This proves LC at every $k\ge2$. At $k=1$, $y_0=\sum_rK(0,r)x_r=0$, so $y_1^2\ge y_0y_2$ trivially, and $y_k=0$ for $k\le0$. For $K_\beta$, Lemma 2.5(1) gives $K_\beta(0,\cdot)=0$ and Lemma 2.5(3) gives interval support of $y$. ∎

For a general kernel the hypothesis $K(0,\cdot)=0$ cannot simply be dropped: one must then also require (WY) at $k=1$.

**Proposition 3.2 (domain is sharp).**

(a) *Proved: interval support cannot be dropped.* For $\beta=(2)$, $(K_{(2)}x)_k=x_{k-2}+kx_{k-1}+\binom{k+1}{2}x_k$. The input $x=e_1+e_5$ satisfies every inequality $x_r^2\ge x_{r-1}x_{r+1}$, but its image is $(1,2,1,0,15,6,1)$ on $k=1,\ldots,7$, and $0^2<1\cdot15$ at $k=4$.

(b) *The index $0$ must be excluded. Proved in one direction:* if the index set is enlarged to $r\ge0$ with $K(k,0)=W_k(\beta)$, the group $m=0$ consists of the single term $C_k(0,0)=W_k(\beta)^2-W_{k-1}(\beta)W_{k+1}(\beta)$, so (WY) fails whenever the row of $\beta$ is not LC (for example $\beta=(4)$, the point mass at $0$ returns the row $(1,2,1,1)$). *Computer-assisted for the converse, for small mass:* for all 138 shapes of mass at most 10 (simple colours allowed), (WY) with the index $0$ holds at every $k\ge1$ except for the 11 shapes with non-LC rows, $(4),\ldots,(10),(4,4),(5,4),(6,4),(5,5)$. Indeed, for $k\ge b+3$ every term containing the index $0$ vanishes ($W_{k-1}(\beta)=W_k(\beta)=W_{k+1}(\beta)=0$), so (WY) with the index $0$ is (WY) without it, which Theorem 5.1 certifies (mass at most 12); the verifier checks $1\le k\le30$ directly, which covers every $k\le b+2$. Beyond mass 10 the converse is open.

(c) *Proved: column log-concavity is necessary for preservation itself.* The point mass $e_r$ lies in $\mathcal C$ and $K_\beta e_r$ is the column $K_\beta(\cdot,r)$; so every column must be LC. In (WY) this is the innermost term $\Sigma_k(2r,r)=C_k(r,r)$. In particular $\mathrm{KP}(\beta)$ below implies that $W_\bullet(\beta,1)=K_\beta(\cdot,1)$ is LC, so no criterion weaker than "all columns LC" can suffice.

(d) *Proved: real-rootedness is not preserved.* $K_{(3)}e_1=W_\bullet(3,1)=(1,3,2,1)$ (Theorem 2.4 with $j=1$), and $t^3+2t^2+3t+1$ has discriminant $-23<0$, hence two nonreal roots, although $e_1$ has a real-rooted generating polynomial. The preserved class is $\mathcal C$; nothing stronger is needed or true in general.

All four statements are recomputed by the verifier (`sharpness`, fast mode).

We write $\mathrm{KP}(\beta)$ for "$K_\beta$ maps $\mathcal C$ into $\mathcal C$". By Lemma 3.1, (WY) for $K_\beta$ at every $k\ge2$ implies $\mathrm{KP}(\beta)$.

## 4. Composition of simple colours

**Theorem 4.1 (proved).** For every shape $\beta'$ (possibly empty), $K_{(\beta',1)}=K_{\beta'}K_{(1)}$ as matrices indexed by $k\ge0$, $r\ge1$, where $K_{(1)}(s,r)=r[s=r]+[s=r+1]$ and $K_\varnothing(k,r)=[k=r]$. The kernel $K_{(1)}$ satisfies (WY) at every $k\ge2$. Consequently $\mathrm{KP}(\beta')$ implies $\mathrm{KP}(\beta',1^s)$ for every $s\ge0$, and $\mathrm{KP}(1^s)$ holds for every $s$.

*Proof.* By (2.4) applied twice and $S(j+1,s)=sS(j,s)+S(j,s-1)=\sum_rK_{(1)}(s,r)S(j,r)$,

```math
\sum_rK_{(\beta',1)}(k,r)S(j,r)=W_k(\beta',1^{j+1})=\sum_sK_{\beta'}(k,s)S(j+1,s)=\sum_r(K_{\beta'}K_{(1)})(k,r)S(j,r)
```

for every $j\ge1$. The matrix $(S(j,r))_{j,r\ge1}$ is lower unitriangular, so the two kernels agree column by column (induction on $r$). For (WY) of $K_{(1)}$: the nonzero values are $K(k,k)=k$, $K(k,k-1)=1$. A direct computation gives $C_k(k,k)=k^2$, $C_k(k-1,k-1)=1$, $C_k(k-1,k)=k+1$, $C_k(k-2,k)=-1$, $C_k(k-2,k+1)=-(k+1)$, $C_k(k-1,k+1)=-(k^2-1)$, and $C_k(r,s)=0$ for every other pair. The groups are $m=2k$: partial sums $k^2$, $1$; $m=2k-1$: $k+1$, $0$; $m=2k-2$: $1$, $0$. Terms with an index below one are absent, which only removes negative terms. Hence (WY) holds. Finally $\mathcal C$ is mapped into itself by $K_{(1)}$ and by $K_{\beta'}$, so by their product. ∎

**Proposition 4.2 (proved by explicit computation; replayed).** The analogue fails for repeated colours: $K_{(2,2)}(\cdot,1)=(1,8,11,5,1)$ but $(K_{(2)}K_{(2)})(\cdot,1)=(1,8,13,6,1)$ on $k=1,\ldots,5$. The composite treats the blocks of an intermediate partition as distinguishable, whereas equal pure blocks such as $\lbrace c\rbrace,\lbrace c\rbrace$ are not. So a colour-by-colour factorization does not reduce $\mathrm{KP}$ to one-colour cores.

The verifier checks the identity of Theorem 4.1 on 4,320 entries ($\lvert\beta'\rvert\le6$, $1\le k,r\le12$) and the two columns above.

## 5. Certification of (WY)

### 5.1. The certificate

Fix $\beta$, $b=\lvert\beta\rvert$. In $C_k(r,s)$ only $k-b-1\le r\le s\le k+1$ contribute. For $k\ge b+2$ this window lies in $r\ge1$; write $r=k-i$, $s=k-i'$ with $-1\le i'\le i\le b+1$. Each factor $K_\beta(k+e,k-o)$, $e\in\lbrace-1,0,1\rbrace$, equals $Q_{e+o}(k-o)$, which by Lemma 2.5(2) is a fixed polynomial in $k$. Hence, for each $\sigma=i+i'$ and each $I$, the centre-outward partial sum

```math
P_{\sigma,I}(k)=\sum_{i=\lceil\sigma/2\rceil}^{I}C_k(k-i,\,k-\sigma+i)
```

is a fixed polynomial in $k$ with rational coefficients, built directly from (2.3) (no interpolation is used). Here $-2\le\sigma\le2b+2$ and $\lceil\sigma/2\rceil\le I\le\min(b+1,\sigma+1)$. For $k\ge b+2$ every sum $\Sigma_k(m,\ell)$ is one of these: $\Sigma_k(2k-\sigma,\ell)=P_{\sigma,\min(k-\ell,\,b+1)}(k)$, read as $0$ when $k-\ell<\lceil\sigma/2\rceil$, and $\Sigma_k(m,\ell)=0$ for $m$ outside $[2k-2b-2,2k+2]$ (prefixes with $I>b+1$ coincide with $I=b+1$, because all further terms vanish). The certificate for $\beta$ is:

1. for every $(\sigma,I)$, the polynomial $P_{\sigma,I}(b+2+h)$, multiplied by $L^2$ with $L=\prod_i\beta_i!$, has nonnegative integer coefficients in $h$ (each $C_k$ is a sum of products of two factors $Q$, each with denominator dividing $L$; already for $\beta=(2)$, $L\,Q_0(r)^2=r^2(r+1)^2/2$ is not integral); this gives $\Sigma_k(m,\ell)\ge0$ for every integer $k\ge b+2$;
2. (WY) holds on exact integers for $2\le k\le b+4$ (this covers the values of $k$ where the boundary $r\ge1$ matters, with overlap).

With $k=b+2+h$ every factor $L\cdot Q_{e+o}(k-o)$ is itself a polynomial in $h$ with nonnegative integer coefficients (each linear factor is $h+c$ with $c\ge1$), and the verifier multiplies two such factors, so it works with $L^2P_{\sigma,I}$; the content of the certificate lies entirely in the cancellations inside $C_k$. The comparison of these polynomials with the exact kernel values at $h=0,1,2$ (Section 13.1) is a sanity check of the implementation, not part of the proof; the construction itself is direct.

### 5.2. Results

**Theorem 5.1 (computer-assisted; replayed).** (WY) holds for $K_\beta$ at every $k\ge2$, hence $\mathrm{KP}(\beta)$ holds, for

- every shape $\beta$ of mass $1\le\lvert\beta\rvert\le12$ (all 271 shapes; fast mode);
- every shape $\beta$ with all parts at least two and $13\le\lvert\beta\rvert\le22$ (925 shapes: 24, 34, 41, 55, 66, 88, 105, 137, 165, 210 for masses 13 to 22; fast mode);
- every $\beta=(a)$ with $1\le a\le120$ ($a\le80$ in fast mode; $81\le a\le120$ in full mode only).

In every case step 1 succeeded at the minimal shift $k_0=b+2$. By Theorem 4.1, $\mathrm{KP}(\beta)$ then holds for every shape $\beta$ of mass at most 22 and for every $(a,1^s)$ with $a\le120$, $s\ge0$.

The verifier recomputes every certificate from (2.3) (Section 13.1): it builds the polynomials from the rows of Proposition 2.2 (or from $p(n,k)$ for one colour), checks that they agree with the exact integers $L\cdot K_\beta(k+e,k-o)$ at $h=0,1,2$, forms all products, and checks every coefficient of every prefix. The number of nonzero prefix polynomials it finds agrees for all 1,294 certified kernels with the counts recorded by the source computations (for example 8 for $(2)$, 58 for $(4,4)$, 920 for $(40)$, 7,560 for $(120)$); this agreement is a consistency check, not a premise.

**Corollary 5.2 (computer-assisted; replayed).** Let $\lambda$ be a shape with at least one simple colour. If $\lvert c(\lambda)\rvert\le22$, or $c(\lambda)=(a)$ with $a\le120$, then $W_\bullet(\lambda)$ is LC, positive on $[1,n]$, and hence unimodal. In particular:

- $(a,1^j)$ is LC for all $a\le120$, $j\ge1$ (the hand proofs of [ANS-191, ANS-201] covered $a\le4$; these rows are the numbers $S_a(a+j,k)$ of [G10], which give formulas but no log-concavity statement);
- $(a,b,1^j)$ is LC for all $j\ge1$ whenever $a+b\le22$, including the shapes with $a,b\ge4$, for which $(a,b)$ itself is not LC (Theorem 8.1): one simple colour repairs the failure;
- $(\lambda,1^j)$ is LC for every $\lambda$ with $\lvert c(\lambda)\rvert\le22$ and every $j\ge1$.

*Proof.* Write $\lambda=(\beta,1^j)$ with $\beta=c(\lambda)$ and $j\ge1$. By Theorem 2.4, $W_\bullet(\lambda)=K_\beta x$ with $x_r=S(j,r)$, $1\le r\le j$. This $x$ is positive on $[1,j]$ and LC (Section 1.2), so $x\in\mathcal C$. Theorem 5.1 gives $\mathrm{KP}(\beta)$ ($\beta$ has all parts at least two, or is empty, in which case $W_\bullet(\lambda)=x$). ∎

The core's own row is never used: index $0$ is excluded (Proposition 3.2(b)).

**Conjecture 5.3 (kernel preservation).** For every nonempty core $\beta$, every partial sum $P_{\sigma,I}(b+2+h)$ has nonnegative coefficients. Consequently $\mathrm{KP}(\beta)$ holds and $W_\bullet(\beta,1^j)$ is LC for every $j\ge1$.

Evidence: Theorem 5.1. The weaker statement $\mathrm{KP}(\beta)$ for all $\beta$ is also open.

## 6. The two ends of every row

### 6.1. The first interior position

**Theorem 6.1 (proved).** For every shape with $n\ge3$, $W_2^2\ge W_1W_3$, strictly if $d\ge2$.

*Proof.* Put $A=\prod_i(\lambda_i+1)$, $B=\prod_i\binom{\lambda_i+2}{2}$, $C=\prod_i(\lfloor\lambda_i/2\rfloor+1)$, and let $E$ (respectively $D$) be $1$ if every $\lambda_i$ is even (respectively divisible by three) and $0$ otherwise. Proposition 2.2 with $q=2,3$ gives

```math
W_2=\frac{A+E-2}{2},\qquad W_3=\frac{B+3C+2D-3A-3E}{6}.
```

If $d\ge2$, then $\binom{a+2}{2}\le\frac34(a+1)^2$ and $\lfloor a/2\rfloor+1\le\frac23(a+1)$ for $a\ge1$ give $B\le\frac9{16}A^2$, $C\le\frac49A$, and $A\ge4$. Since $W_1=1$,

```math
6(W_2^2-W_3)=\tfrac32(A+E-2)^2-B-3C-2D+3A+3E\ \ge\ \tfrac{15}{16}A^2-\tfrac{13}{3}A+4,
```

which equals $5/3$ at $A=4$ and increases for $A\ge4$. (We used $E,D\in\lbrace0,1\rbrace$, $(A+E-2)^2\ge(A-2)^2$ and $-2D\ge-2$.) If $d=1$, $W_2=\lfloor n/2\rfloor$ and $(a\le b\le c)\mapsto(a,b)$ injects partitions of $n$ into three parts into $\lbrace1,\ldots,\lfloor n/2\rfloor\rbrace^2$. ∎

### 6.2. The last interior position

**Theorem 6.2 (proved).** Let $n\ge3$, and let $r,s,u$ be the numbers of coordinates at least $2,3,4$. Then $W_n=1$, $W_{n-1}=\binom d2+r$, and

```math
W_{n-1}^2-W_{n-2}W_n=\frac{d(d+1)(d+2)(3d-7)}{24}+(d-r)+d(r-s)+(r-u).
\tag{6.1}
```

Hence LC at $k=n-1$ fails exactly for $(a)$ with $a\ge4$ and $(a,b)$ with $a,b\ge4$, and holds strictly whenever $d\ge3$.

*Proof.* A partition with $n-1$ blocks has one block of size two: $\binom d2$ mixed pairs and $r$ pure pairs. A partition with $n-2$ blocks has one block of size three, counted by $\binom d3+r(d-1)+s$, or two blocks of size two, counted by $3\binom d4+2r\binom{d-1}2+2\binom r2+(d-1)s+u$ (classify by colour supports). So $W_{n-2}=\binom d3+3\binom d4+r(d-1)^2+r(r-1)+ds+u$, and (6.1) follows by expansion. The first term is $-1$ for $d=1,2$ and positive for $d\ge3$; the other terms are nonnegative and vanish exactly when every coordinate is at least four. ∎

The verifier checks (6.1) and the formulas for $W_2,W_3$ on every shape of mass $3\le n\le22$ (fast) or $\le30$ (full).

### 6.3. The positions $k=n-2$ and $k=n-3$

**Lemma 6.3a (proved).** $W_{n-m}(\lambda)=\sum_{\gamma\le\lambda}g_m(\gamma)$, where $g_m(\gamma)$ counts partitions of $\gamma$ into blocks of size at least two with excess $\lvert\gamma\rvert-(\text{number of blocks})=m$. *Proof.* A partition with $n-m$ blocks has total excess $m$; its non-singleton blocks partition some $\gamma\le\lambda$ with $\lvert\gamma\rvert\le2m$, and the remaining units are forced singletons. ∎

Fix $T\ge2m$. Call $v=\min(\lambda_i,T)$ the class of coordinate $i$ and let $e_v$ be the number of coordinates of class $v$ ($1\le v\le T$). Since $\gamma_i\le2m\le T$, $W_{n-m}$ depends only on $e=(e_1,\ldots,e_T)$. Choosing the set of coordinates that carry non-singleton blocks gives the binomial-basis expansion

```math
W_{n-m}(\lambda)=F_m(e)=\sum_{c}N_m(c)\prod_{v=1}^{T}\binom{e_v}{c_v},
```

where $N_m(c)\ge0$ counts the structures on a fixed labelled set of $\lvert c\rvert$ coordinates ($c_v$ of class $v$) that use every one of them; $N_m(c)=0$ for $\lvert c\rvert>2m$. With $T=2m+2$, products of such expansions are again expansions (choose the union of the two coordinate sets), so

```math
\Delta_m(e)=W_{n-m}^2-W_{n-m-1}W_{n-m+1}=\sum_{\lvert c\rvert\le4m}M_m(c)\prod_v\binom{e_v}{c_v}
\tag{6.2}
```

holds for **every** $e\in\mathbb N^T$, that is, for every shape and every number of colours, with integers $M_m(c)$ determined by the values of $\Delta_m$ on the simplex $\lvert e\rvert\le4m$ (binomial inversion). Since the binomial basis is nonnegative on $\mathbb N^T$, $M_m\ge0$ implies $\Delta_m\ge0$.

**Theorem 6.3 (computer-assisted; replayed).**

1. $W_{n-2}^2\ge W_{n-1}W_{n-3}$ for every shape.
2. $W_{n-3}^2\ge W_{n-2}W_{n-4}$ for every shape with $d\ge2$. For $d=1$ it holds exactly when $n\le7$.

*Computer part.* For $m=1,2,3$ the coefficients $M_m(c)$ were computed exactly. The nonzero coefficients number 67, 2,999 and 125,963. The only negative ones are $M_1(u_4)=-1$ and $M_3(u_8)=-1$, where $u_v$ is the unit vector of class $v$; all $M_2(c)\ge0$. The coefficients with the top class are $M_1(2u_4)=1$ and, for $m=3$, $M_3(u_v+u_8)=2,2,29,66,65,57,39$ for $v=1,\ldots,7$ and $M_3(2u_8)=31$.

*Proof of 2 from these numbers.* Every term of (6.2) is nonnegative except $-e_8$. If $e_8=0$ we are done. If some coordinate has class $v\ne8$, the pair term gives at least $2e_8e_v\ge2e_8$. If all $d\ge2$ coordinates have class 8, the pair term gives $31\binom{e_8}{2}\ge e_8$. For $d=1$, $\Delta_3=M_3(u_v)$, which is $-1$ exactly for $v=8$, that is $n\ge8$. ∎

For $m=1$ the same computation recovers (6.1): one negative coefficient, compensated by $M_1(2u_4)=1$ only when $d\ge3$.

The verifier computes $N_j$ from a direct enumeration of $g_j$, transforms to the values $F_j(e)$ on the simplex, forms $\Delta_m$ pointwise and inverts (`top`, fast mode); it checks 2,700 values $F_j(e)$ against directly computed rows, and the SHA-256 of the canonical coefficient list against the source data, which were computed by a different method (the product rule); all three hashes agree.

**Conjecture 6.3b.** For every $m\ge1$, $M_m(c)\ge0$ for every $c\ne u_{2m+2}$, and $M_m(u_{2m+2})=p(m)^2-p(m-1)p(m+1)$ (which is negative exactly for odd $m\le25$). Checked for $m\le3$. With pair compensation, this would give LC at $k=n-m$ for every shape with $d\ge2$.

### 6.4. The positions $k=3,4,5,6$

Put $m_q(a)=\binom{a+q-1}{q-1}$, $M_q=\prod_im_q(\lambda_i)$, $b_\mu=f_\mu/m_q$ for $\mu\vdash q$. From (2.2), $W_q\le H_q$ and $H_q\ge(\text{term }\mu=1^q)$ give

```math
\frac1{q!}-\sum_{\mu\vdash q-1}\frac{1}{z_\mu}\prod_i\frac{f_\mu(\lambda_i)}{m_q(\lambda_i)}\ \le\ \frac{W_q}{M_q}\ \le\ \frac1{q!}+\sum_{\mu\vdash q,\ \mu\ne1^q}\frac1{z_\mu}\prod_ib_\mu(\lambda_i),
\tag{6.3}
```

```math
\frac{W_k^2-W_{k-1}W_{k+1}}{M_k^2}=\Bigl(\frac{W_k}{M_k}\Bigr)^2-P\,\frac{W_{k-1}}{M_{k-1}}\,\frac{W_{k+1}}{M_{k+1}},\qquad P=\prod_i\rho_k(\lambda_i),\quad\rho_k(a)=\frac{(k-1)(a+k)}{k(a+k-1)}.
\tag{6.4}
```

$\rho_k$ decreases in $a$. *Tail majorant (proved):* coefficientwise $1/(1-x^r)\le1/(1-x)$, so for $\ell=\ell(\mu)\lt q$,

```math
\frac{f_\mu(a)}{m_q(a)}\le\frac{\binom{a+\ell-1}{\ell-1}}{\binom{a+q-1}{q-1}}=\prod_{j=\ell}^{q-1}\frac{j}{a+j}\le\frac{\ell}{q}\le\frac{q-1}{q}\qquad(a\ge1),
\tag{6.5}
```

and the middle expression decreases in $a$.

**Theorem 6.4 (computer-assisted; replayed).** For $k\in\lbrace3,4,5,6\rbrace$, $W_k^2\ge W_{k-1}W_{k+1}$ for every shape except

| $k$ | exceptions | defect $n-k$ |
|---:|---|---|
| 3 | $(4)$ | 1 |
| 4 | $(5)$ | 1 |
| 5 | $(6)$, $(8)$ | 1, 3 |
| 6 | $(7)$, $(9)$, $(11)$, $(13)$ | 1, 3, 5, 7 |

*Method.* A *type* is a multiset of $d$ coordinates, each either exact ($=a$) or a lower bound ($\ge M$). For a lower-bound coordinate, each ratio $f_\mu(a)/m_q(a)$ in (6.3) is replaced by the majorant (6.5) evaluated at $a=M$, namely $\prod_{j=\ell(\mu)}^{q-1}j/(M+j)$, and $\rho_k(a)$ in (6.4) by $\rho_k(M)$. Both are upper bounds for every $a\ge M$, because the majorant and $\rho_k$ decrease in $a$. Replacing the ratio by its exact value at $a=M$ would **not** be sound, since $f_\mu(a)/m_q(a)$ is not monotone in $a$: for $\mu=(2)$, $q=2$ it equals $[a\text{ even}]/(a+1)$, which takes the values $1/3,0,1/5$ at $a=2,3,4$. With these replacements every upper-bound quantity ($U_{k\pm1}$, $P$) is an upper bound and $L_k$ is a lower bound for every shape of the type, so a settled type is settled for all its shapes. The type is settled if the resulting lower bound $L_k$ for $W_k/M_k$ is positive and $L_k^2\ge P\,U_{k-1}U_{k+1}$. Otherwise the lower-bound coordinate with the smallest $M$ is split into "$=M$" and "$\ge M+1$"; the split is exhaustive, so the shapes of a type are exactly the union of those of its two children. A type with only exact coordinates that is not settled is a single shape, decided by the exact formula (2.2). The search terminated for every $d$ below the uniform threshold, so every shape is covered either by a settled type or by an exact decision. For many coordinates a uniform bound settles all shapes at once: with $s_\mu=\sup_{a\ge1}$ of the relevant ratio (exact values for $a<60$, the majorant at $60$ beyond; every $s_\mu<1$) and $P\le\rho_k(1)^d$, all quantities are monotone in $d$. The verifier's own implementation finds the uniform thresholds $d\ge6,10,14,18$ for $k=3,4,5,6$, processes 308, 2,286, 13,148 and 64,676 types for $d$ below the threshold, and decides 82, 624, 3,653 and 18,246 shapes exactly; the failing shapes are exactly those listed. The thresholds and the numbers of exactly decided shapes coincide with the source computation and its referee's re-implementation; the type counts differ because the split differs: the source (and its referee, and the referee of this paper) assign coordinates in nondecreasing order with one common lower bound for the remaining coordinates, which gives 281, 2,059, 12,021 and 59,849 types, while our engine lets different coordinates carry different lower bounds.

The verifier also checks, on $p(n,k)$ for $n\le2000$, that the one-colour exceptions at $k=3,\ldots,6$ are exactly those listed, and on all rows of mass at most 22 (fast) or 30 (full) that Theorems 6.3 and 6.4 hold with exactly the stated exceptions.

**Corollary 6.5 (computer-assisted; replayed).** For every shape of mass $n$ and every interior position $k\in\lbrace2,3,4,5,6\rbrace\cup\lbrace n-3,n-2,n-1\rbrace$, LC at $k$ holds, except: at $k=n-1$, one colour with $n\ge4$ and $(a,b)$ with $a,b\ge4$; at $k=n-3$, one colour with $n\ge8$; at $k=3,4,5,6$, the one-colour shapes of Theorem 6.4. At $k=2$ and $k=n-2$ there is no exception.

## 7. Many colours at a fixed position

**Theorem 7.1 (proved; no computer).** Let $k\ge2$ and

```math
d\ \ge\ d_0(k)=\Bigl\lceil\max\bigl\lbrace (k+1)\ln((k+1)!),\ k^2\ln16\bigr\rbrace\Bigr\rceil .
```

Then $W_k^2\ge W_{k-1}W_{k+1}$ for every shape with $d$ coordinates. Numerically $d_0(k)=12,25,45,70,100$ for $k=2,\ldots,6$.

*Proof.* By (6.5), every ratio occurring in (6.3) is at most $(q-1)/q$ for every coordinate (for the left side, $\mu\vdash q-1$ has $\ell(\mu)\le q-1\lt q$). Since $\sum_{\mu\vdash q}z_\mu^{-1}=1$,

```math
\frac1{q!}-\Bigl(\frac{q-1}{q}\Bigr)^d\le\frac{W_q}{M_q}\le\frac1{q!}+\Bigl(\frac{q-1}{q}\Bigr)^d ,
```

which for $q=1$ reads $W_1/M_1=1$. Also $P\le\rho_k(1)^d=(1-1/k^2)^d\le e^{-d/k^2}$. The hypothesis gives:

- $((k-1)/k)^d\le e^{-d/k}\le1/(2\,k!)$, because $d/k\ge\ln((k+1)!)=\ln(k+1)+\ln k!\ge\ln2+\ln k!$;
- $((k-2)/(k-1))^d\le1/(k-1)!$ (trivial for $k=2$; for $k\ge3$ it needs $d\ge(k-1)\ln((k-1)!)$, which is implied);
- $(k/(k+1))^d\le e^{-d/(k+1)}\le1/(k+1)!$;
- $P\le e^{-d/k^2}\le1/16$.

Hence $W_k/M_k\ge1/(2k!)>0$, $W_{k-1}/M_{k-1}\le2/(k-1)!$ and $W_{k+1}/M_{k+1}\le2/(k+1)!$, and by (6.4)

```math
\frac{W_k^2-W_{k-1}W_{k+1}}{M_k^2}\ \ge\ \frac1{4\,k!^2}-\frac1{16}\cdot\frac{4}{(k-1)!\,(k+1)!}=\frac14\Bigl(\frac1{k!^2}-\frac1{(k-1)!\,(k+1)!}\Bigr)\ \ge\ 0,
```

since $(k-1)!(k+1)!=k!^2(k+1)/k\ge k!^2$. ∎

The theorem is uniform in the shape but not in $k$, and the threshold is far from sharp (the engine of Section 6.4 gives 6, 10, 14, 18 for $k=3,\ldots,6$, and the only known failures at a fixed $k$ have $d\le2$). It does not give LC of whole rows. The values of $d_0$ are recomputed by the verifier; the inequality chain is a paper proof.

## 8. The failures of log-concavity

**Theorem 8.1.**

(a) *Proved.* For one colour, LC fails at $k=n-1$ for every $n\ge4$ ($p(n,n-2)=2$, $p(n,n-1)=p(n,n)=1$); the rows with $n\le3$ are LC. For two colours, $(a,b)$ with $a,b\ge4$ fails at $k=a+b-1$. Every shape with at least three colours, and every two-colour shape with a coordinate at most three, is LC at $k=n-1$ (Theorem 6.2).

(b) *Proved (upper half of one-colour rows).* Call the positions $k\ge n/2+1$ of the row of $(n)$ its upper half; equivalently $r=n-k$ satisfies $n\ge2r+2$. Let $r=n-k\ge1$ and $n\ge2r+2$. Then LC of $p(n,\cdot)$ at $k$ fails if and only if $r$ is odd and $r\le25$.

(c) *Computer-assisted; replayed (fast mode).* For $n\le2000$ the complete set of failed positions of $p(n,\cdot)$ is $k=n-r$ with

| defect $r$ | values of $n\le2000$ giving failure |
|---:|---|
| 1 | $4\le n$ |
| 3 | $8\le n$ |
| 5 | $11\le n$ |
| 7 | $n=13$, or $15\le n$ |
| 9 | $19\le n$ |
| 11 | $20\le n$ |
| 13 | $24\le n$ |
| 15 | $n=29$, or $31\le n$ |
| 17 | $32\le n$ |
| 19 | $36\le n$ |
| 21 | $n=41$, or $43\le n$ |
| 23 | $44\le n$ |
| 25 | $n=49$, or $51\le n$ |

25,679 failed positions in all; for $52\le n\le2000$ the failed defects are exactly $1,3,\ldots,25$. The failures with $n<2r+2$ (for example $r=7$, $n=13$, $k=6$: $14^2<18\cdot11$) lie outside (b).

(d) *Computer-assisted; replayed.* For $1\le b\le a\le100$ (full mode; $\le50$ in fast mode), $(a,b)$ fails LC exactly when $b\ge4$, and then only at $k=a+b-1$. Every shape of mass at most 30 (full; 22 in fast mode) other than these one- and two-colour shapes is LC.

(e) *Computation only, not replayed.* The same pattern, and no failure with three or more colours, was observed for all 215,307 shapes of mass at most 40 [ANS-191]; for $(a,b)$ with $b\le16$, $a\le400$ (exact) [ANS-191], $b\le3$, $a\le1010$ (exact) [ANS-201, ANS-212], and $a,b\le200$ (floating point with a stated error bound) [ANS-218]; and in the families listed in Section 9.

*Proof of (b).* If $k\ge n/2$ then $p(n,k)=p(n-k)$ (remove one from each part). For $n\ge2r+2$ the three indices $k-1,k,k+1$ satisfy $k-1\ge n/2$, so LC at $k$ reads $p(r)^2\ge p(r-1)p(r+1)$. By [DP15] (Nicolas' theorem) this holds strictly for $r\ge26$; for $1\le r\le25$ it fails exactly for odd $r$, a finite check (replayed by the verifier, which in fact checks $1\le r\le999$). ∎

(For $r=0$, that is $k=n$, LC holds trivially since $W_{n+1}=0$.) So every one-colour row with $n\ge52$ fails at exactly 13 positions in its upper half. Failures outside the upper half are known only by computation: for $n\le2000$ there are 30 of them, all with $n\le51$ (for example $n=13$, $k=6$). A one-colour row is never LC for $n\ge4$, but it is unimodal by [Sz53] for $n$ sufficiently large and by computation for $n\le2000$ (replayed); [Pa26] claims all $n$.

## 9. Unimodality

**Conjecture 9.1 (U).** For every shape $\lambda$, $W_\bullet(\lambda)$ is unimodal.

**Conjecture 9.2 (LC classification).** $W_\bullet(\lambda)$ is LC if and only if $\lambda\notin\lbrace (a):a\ge4\rbrace\cup\lbrace (a,b):a,b\ge4\rbrace$.

The "only if" part of 9.2 is Theorem 8.1(a). Every row proved LC in this paper is unimodal (an LC sequence with interval support is unimodal); this covers Corollary 5.2. For the excluded families, unimodality of $(n)$ is the Auluck–Chowla–Gupta problem (Section 1.2), and unimodality of $(a,b)$, $a,b\ge4$, is open.

**Ranges in which no unimodality failure was found.**

| Range | Status |
|---|---|
| Every shape of mass at most 22 (4,507 shapes) / 30 (28,628 shapes) | replayed, fast / full mode |
| $(n)$, $n\le2000$ | replayed, fast mode |
| $(a,b)$, $1\le b\le a\le50$ / $100$ | replayed, fast / full mode |
| Every shape of mass at most 40 (215,307 shapes) [ANS-191]; masses 31 and 32 independently [ANS-212] | computation only |
| $(a,b)$, $b\le16$, $a\le400$ [ANS-191]; $b\le3$, $a\le1010$ [ANS-201, ANS-212]; $a,b\le80$ exact [ANS-220]; $a,b\le200$ floating point with error bound [ANS-218] | computation only |
| At most three colours with every exponent at most 50; $(2^r,1^s)$, $r+s\le100$; $(a,1^j)$, $a\le500$, $j\le12$ [ANS-191] | computation only |
| $(2^m,1^j)$, $m+j\le42$ [ANS-201, ANS-212] | computation only |
| $(3^m)$, $m\le90$; $(4^m)$, $m\le45$; $(5^m)$, $m\le20$; $(6^m)$, $m\le15$; $(3^m,1^j)$, $(3^m,2^l)$, $(4^m,1^j)$ with parameters at most 15 (10 for $m$ in the last); all shapes with parts at most three and mass 41–70 [ANS-218] | computation only |
| $(a,2^l)$, $(a,b,2^l)$, $(a,2^l,1^j)$, $(a,3^l)$, $(a,b,1^j)$ in the ranges of [ANS-222, Section 7] (mass up to 62) | computation only |

In all these ranges the LC failures are exactly those of Theorem 8.1(a); in particular adjoining one doubled, tripled or simple colour to $(a)$ or $(a,b)$ with $a,b\ge4$ always produced an LC row.

*Other results of the source reports, not used here.* [ANS-191] also proves, for a fixed transverse shape $\beta$, a global Gumbel-type local limit for $W_k(a,\beta)$ as $a\to\infty$ (using Hardy–Ramanujan, Erdős–Lehner and Szekeres' eventual unimodality), which locates every mode; and eventual strict LC at each fixed $k$ as $a\to\infty$. Neither gives unimodality. [ANS-191, ANS-201] give hand proofs of LC for $(a,1^j)$, $a\le4$ (subsumed by Corollary 5.2), a Burnside formula for $(2^m,1^j)$, and Sperner and characteristic-polynomial computations. These are outside the theorem list of this paper; their referee verdicts are in [ANS-212].

## 10. Why a uniform proof is not obtained

**10.1. One colour (proved).** For $\beta=(a)$ and $0\le i\le a$,

```math
K_{(a)}(r+i,r)=[x^{a-i}]\,\frac{(1-x)^{-r}}{(x;x)_i},\qquad (x;x)_i=\prod_{l=1}^{i}(1-x^l),
```

because $K_{(a)}(k,r)=\sum_cp(c,k-r)\binom{a-c+r-1}{a-c}$ and $\sum_cp(c,i)x^c=x^i/(x;x)_i$. For $a\ge2e$ the top coefficients stabilize, $K_{(a)}(r+a-e,r)=[x^e](1-x)^{-(r+1)}\prod_{l\ge2}(1-x^l)^{-1}$, independent of $a$; the bottom coefficients ($i$ small) are quasi-polynomials in $a$. Every window of (WY) mixes all $i\in[0,a]$, so neither regime controls the partial sums, and the certificate of Section 5 is a separate computation for each $a$. At leading order in $k$ the kernel is a convolution with the LC sequence $c_i=[x^{b-i}]\prod_j\sum_{t\le\beta_j}x^t/t!$, but the leading terms of the central coefficients cancel (for $(4)$, at offsets $(0,0)$ and $(1,-1)$, with leading coefficients $\pm1/576$ in degree 8), so the sign is decided at lower order. We did not find a $q$-series or injective argument for the centre-outward sums.

**10.2. Repeated colours (proved).** Proposition 4.2 shows that the composition of Theorem 4.1 fails for repeated colours. For adding a doubled colour, the construction of Theorem 2.4 does not carry over directly: the blocks of a partition of the $(2^l)$-part can coincide, so an intermediate partition is not determined, up to the needed symmetry, by its number of blocks. **We do not claim that no linear representation exists**; one indexed by a richer statistic is not excluded.

**10.3. Natural monotonicity statements that are false (computation; replayed).**

| Proposed property | Counterexample |
|---|---|
| $W_k(\alpha)/W_{k-1}(\alpha)$ increases under containment | $(3)\le(4)$, $k=3$: $1>1/2$ |
| the same after adjoining a simple colour | $(3)\to(3,1)$, $k=3$: $1>2/3$ |
| the same with at least three colours | $(8,2,1)\le(8,2,2)$, $k=9$: $15/33>59/130$ |
| simple-colour addition with three old colours | $(6,1,1)\to(6,1,1,1)$, $k=7$: $4/9>21/48$ |
| summand rows of Proposition 2.3 are pairwise synchronized | $\alpha=(1)$, $\beta=(1,1,1)$, $k=2$: $W_2(\alpha)W_2(\beta)=0<1=W_1(\alpha)W_3(\beta)$ |
| fixing the number of distinct block vectors gives LC rows | $(3,1,1)$, exactly two distinct vectors, $k=2,3,4$: $(7,1,1)$ |
| the mean number of distinct block vectors increases with $k$ | $(2,2,1)$: $16/5$ at $k=4$, $3$ at $k=5$ |

These come from [ANS-201] and were checked in [ANS-212]. Each compares different rank rows; (WY) involves the kernel only, with the input entering only through the monotonicity of $x_rx_{m-r}$. An injection on labelled set partitions does not descend to colour orbits in general: $(4)$ has an LC labelled row (Stirling) and a non-LC orbit row.

**10.4. Many simple colours.** For an uncertified core we have no proof that $W_\bullet(\beta,1^j)$ is LC even for $j$ large. Stirling rows satisfy Newton's inequalities with slack of order $1/r$, and the kernel varies slowly, but the top of the row ($k$ near $j+b$), where shifted terms dominate, needs separate treatment that we did not supply.

## 11. Open problems

1. Prove Conjecture 5.3, or at least $\mathrm{KP}(\beta)$, for all cores; or find a core for which it fails. An all-$a$ proof for one colour would already be new.
2. Prove LC of $W_\bullet(\beta,1^j)$ for $j\ge j_0(\beta)$ with an explicit $j_0$ for every core.
3. Prove Conjecture 6.3b (top positions for all $m$), and extend Theorem 6.4 beyond $k=6$; the engine of the verifier finishes $k\le6$ in under twenty seconds, and nothing we know prevents running it further, but we have not done so. (For one colour and $n\le6000$, the referee [ANS-224] reports the exceptions $\lbrace8,10,12\rbrace$ at $k=7$ and $\lbrace9,11,13,15\rbrace$ at $k=8$; these are not claimed here.)
4. Close the middle positions: no general argument controls LC at $7\le k\le n-4$ for shapes without simple colours.
5. Conjectures 9.1 and 9.2. In particular: is every shape with at least three colours LC? Is $(a,b)$, $a,b\ge4$, unimodal?
6. Find a linear representation for adding a doubled colour (Section 10.2), or prove that none exists in a precise sense.

## 12. Machine-checked statements (Lean)

**Added after the paper was written (2026-12-15); this section was refereed once by an AI of the same model family, which read the Lean sources without compiling them (ANS-232); no human has read it.** Part of the paper was later formalized in Lean 4 with Mathlib, in two files of this repository: [`lean/RankNumbers4.lean`](../../lean/RankNumbers4.lean) (3,835 lines; it contains `RankNumbers.lean`, `RankNumbers2.lean` and `RankNumbers3.lean` as its first lines, unchanged) and [`lean/RankNumbersMany.lean`](../../lean/RankNumbersMany.lean) (844 lines, self-contained). Both were written by an AI system (Anthropic Claude). The coordinator recompiled each file once on 2026-12-15 (exit code 0; every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`). **No human has read them.** The statements of every declaration below are reproduced verbatim in [`lean/README.md`](../../lean/README.md), in the five sections from "`RankNumbers.lean`" on; the declaration names were checked against the files.

*Translation.* Lean works with integers: `rankNumber N k` is the number of unordered factorizations of $N$ into $k$ factors greater than one, which is $W_k(\lambda)$ for $N=\prod_ip_i^{\lambda_i}$ (Section 1). So $\Omega(N)$ (`N.primeFactorsList.length`) is the mass $n$, $\omega(N)$ (`N.primeFactors.card`) is the number of colours $d$, a squarefree factor $M$ prime to $N$ adjoins $j=\omega(M)$ simple colours, and `p ^ a` is the one-colour shape $(a)$. The kernel is `rankKernel N k r`, defined for $r\le k$ as the Dirichlet convolution $(W_{k-r}\ast\zeta^r)(N)$, which is (2.3) after $\zeta^r(p^e)=\binom{e+r-1}{e}$. `SeqLogConcave x` means $x_ix_{i+2}\le x_{i+1}^2$ for all $i\ge0$, for sequences $x:\mathbb N\to\mathbb N$; `WYCondition K k` is condition (WY) at $k$; `KernelPreserves K` is $\mathrm{KP}$ for $\mathbb N$-valued sequences supported on $[1,R]$; the clause "nonzero" of $\mathcal C$ is neither assumed nor concluded.

| Paper | Lean declaration(s) | Exact scope and differences from the paper |
|---|---|---|
| Proposition 2.3 | `rankNumber_simple_prime_divisors` | As in the paper: $W_k(qN)=\sum_{d\mid N}W_{k-1}(d)$ for a prime $q\nmid N$, $N>0$, $k\ge1$. Also `rankNumber_mul_prime`, `rankNumber_mul_prime_squarefree`. |
| Theorem 2.4 | `rankNumber_kernel_identity` | The identity with the kernel in convolution form, for $N>0$ and squarefree $M$ coprime to $N$ (including $M=1$). The binomial form (2.3) is proved only for $N=p^e$ (`rankKernel_prime_pow`) and $N=p^2q^2$ (`rankKernel_prime_sq_mul_prime_sq`), not in general. |
| Lemma 2.5 | `rankKernel_pos_iff` | Positivity only: for $N>0$ and $r\ge1$, $K(k,r)>0$ iff $r\le k\le r+\Omega(N)$ (part 1 and the positivity in part 2). **Not formalized:** that $Q_i$ is a polynomial of degree $b-i$, and the exact support $[s_1,s_2+b]$ of part 3 (interval support of the output is proved inside `kernelPreserves_of_wy`). |
| Lemma 3.1 | `kernelApply_logConcave`; `kernelApply_intervalSupport`; `kernelPreserves_of_wy` | For $\mathbb N$-valued sequences (the paper allows nonnegative reals): $K(0,r)=0$ for $r\ge1$ and (WY) for $k\ge2$ imply that LC with interval support, $x_0=0$ and finite support give an LC output. For a general kernel, interval support of the output is proved only under a band hypothesis (`kernelApply_intervalSupport`; the paper claims nothing there); for `rankKernel N`, $N>0$, the full statement $\mathrm{KP}$ is `kernelPreserves_of_wy`. |
| Theorem 4.1 | `rankKernel_prime_mul`; `kernelOne_wy`; `kernelPreserves_prime_mul`; `kernelPreserves_mul_squarefree`; `kernelPreserves_squarefree` | $K_{qN}=K_NK_{(1)}$ for a prime $q\nmid N$ (columns $r\ge1$), (WY) for $K_{(1)}$, and the $\mathrm{KP}$ consequences. **Different proof:** a direct computation with divisor sums (`rankKernel_prime_mul_eq`), not the unitriangularity argument. |
| Proposition 4.2 | `rankKernel_two_two_column_one`; `rankKernel_two_two_ne_comp` | As in the paper: columns $(1,8,11,5,1)$ and $(1,8,13,6,1)$; $11\ne13$ at $k=3$, $r=1$. |
| Stirling rows (used in Corollary 5.2; cited in Section 1.2) | `rankNumber_squarefree`; `stirlingSecond_row` | $W_k$ of a squarefree number is $S(\omega,k)$; each row $S(j,\cdot)$, $j\ge1$, is LC with interval support, proved inside the file (no citation needed). |
| Theorem 5.1 and Corollary 5.2 for the cores $(2),(3),(4),(5),(2,2)$ | `rankKernel_prime_sq_wy`, `rankKernel_prime_pow_3_wy`, `rankKernel_prime_pow_4_wy`, `rankKernel_prime_pow_5_wy`, `rankKernel_prime_sq_mul_prime_sq_wy`; `kernelPreserves_prime_pow_two_three_four`, `kernelPreserves_prime_pow_five`, `kernelPreserves_prime_sq_mul_prime_sq`; `rankNumber_prime_sq_mul_logConcave_intervalSupport`, `rankNumber_prime_cube_mul_logConcave_intervalSupport`, `rankNumber_prime_pow_four_mul_logConcave_intervalSupport`, `rankNumber_prime_pow_five_mul_logConcave_intervalSupport`, `rankNumber_prime_sq_mul_prime_sq_mul_logConcave_intervalSupport` | (WY) at every $k\ge2$ and $\mathrm{KP}$ for these five kernels; hence the rows of $(2,1^j)$, $(3,1^j)$, $(2,2,1^j)$ for $j\ge0$ and of $(4,1^j)$, $(5,1^j)$ for $j\ge1$ are LC with interval support. Only these five of the 1,294 certified kernels are in Lean. |
| Theorem 6.1, the inequality only | `rankNumber_logConcave_two` | $W_1W_3\le W_2^2$ for every $N$. **Not formalized:** strictness for $d\ge2$ and the formulas for $W_2$, $W_3$. |
| Lemma 6.3a, Theorem 6.2 and the exceptions at $k=n-1$ | `rankNumber_top_sub` (Lemma 6.3a in integer form, via `topStructures`), `rankNumber_top`, `rankNumber_top_sub_one`, `rankNumber_top_sub_two`, `rankNumber_top_lc_defect`, `rankNumber_top_logConcave_iff`, `rankNumber_top_strict` | $W_n=1$, $W_{n-1}=\binom d2+r$, the formula for $W_{n-2}$, the identity (6.1) over $\mathbb Q$, and: LC at $k=n-1$ fails iff $\omega(N)\le2$ and every exponent is at least 4; strict for $d\ge3$. **Different proof** of the $W_{n-2}$ formula (recurrences in the exponents). Hypotheses: $N\ne0$ for $W_n=1$; $N\ge2$ for $W_{n-1}$; $N\ne0$ and $\Omega(N)\ge2$ for the $W_{n-2}$ formula, (6.1) and the criterion; $N\ne0$ and $\omega(N)\ge3$ for strictness. The paper assumes $n\ge3$, so Lean also covers $n=2$. |
| Theorem 7.1 | `manyColours : ManyColoursStatement` (in `RankNumbersMany.lean`) | For every $k\ge2$ and $N\ne0$ with $\omega(N)\ge\lceil\max\lbrace(k+1)\ln((k+1)!),k^2\ln16\rbrace\rceil$: $W_{k-1}W_{k+1}\le W_k^2$. **Different proof:** Proposition 2.2 is not used; the bounds (6.3) are replaced by direct counting, $M_{q+1}\le(q+1)!\,W_{q+1}+(q+1)M_q$ and $(q+1)!\,W_{q+1}\le M_{q+1}+(q+1)!\,M_q$, where $M_q$ counts ordered $q$-tuples with product $N$. (In `RankNumbers4.lean`, `ManyColoursStatement` is only a definition; the proof is in `RankNumbersMany.lean`, which imports only Mathlib and repeats verbatim the definitions it needs, among them `factorizations`, `rankNumber` and `ManyColoursStatement`; the two copies are textually identical but separate declarations. The doc comment of `ManyColoursStatement` still says that it is not proved, in both files.) |
| Theorem 8.1(a), the statements at $k=n-1$ | `rankNumber_top_logConcave_iff`; `rankNumber_prime_pow_four`; `rankNumber_prime_pow_four_not_logConcave` | The failures at $k=n-1$ for $(a)$, $a\ge4$, and $(a,b)$, $a,b\ge4$, and LC at $k=n-1$ for every other shape of mass at least two, are instances of `rankNumber_top_logConcave_iff` (not stated as separate declarations). The instance $W(p^4)=(1,2,1,1)$, $W_3^2\lt W_2W_4$ is also stated explicitly. LC of the whole one-colour rows with $n\le3$ is not stated separately (for $n=2,3$ it is the case $M=1$ of the $(2)$ and $(3)$ row theorems). |

**Not formalized.** Proposition 2.1 and Proposition 2.2 (the slot-Burnside formula); Proposition 3.2; the degree statement of Lemma 2.5 (and its part 3 as stated); Theorem 5.1 and Corollary 5.2 for every core other than $(2),(3),(4),(5),(2,2)$ (in particular all other cores of mass at most 22 and $(a)$ for $6\le a\le120$), and the certificate method of Section 5.1; Theorems 6.3 and 6.4 and Corollary 6.5 (including $W_3^2\ge W_2W_4$); strictness in Theorem 6.1; the bounds (6.3)–(6.5) (the Lean proof of Theorem 7.1 avoids them); positivity on $[1,n]$ and unimodality in Corollary 5.2 (Lean states LC and interval support); the equivalence of (WY) with LC-positivity stated in Section 3; Theorem 8.1 except its statements at $k=n-1$; Section 10; and all conjectures (5.3, 6.3b, 9.1, 9.2). The Python verifier of Section 13 is not formally verified.

While formalizing, no statement of the paper was found to be false or ambiguous, within the formalized scope. Nothing more is claimed for the unformalized parts. Like the rest of this paper, the Lean statements were produced and checked by AI systems only.

## 13. Certificates, verifier, and reproducibility

The package has one dependency-free core file, `verify/verify.py`, written from scratch for this paper (it imports no program of the source reports), and a sequential runner, `verify/run_all.py`:

```sh
python3 verify/run_all.py          # fast mode (default), target under ten minutes
python3 verify/run_all.py --full   # every check, larger ranges
```

All arithmetic is exact (Python integers; `fractions.Fraction` for the rational bounds of Section 6.4). No floating point is used in any decision; the only floating-point operation is the evaluation of the thresholds $d_0(k)$ of Theorem 7.1, whose integer ceilings are compared with the stated values.

### 13.1. What each check recomputes

| Check | Recomputes from scratch | Fast mode | Full mode |
|---|---|---|---|
| `rows` | all rows of mass $\le22$ (fast) or $\le30$ (full) by (2.2); agreement with direct enumeration (mass $\le8$) and the box knapsack for (2.1) (mass $\le10$, at most six colours); (6.1); $W_2,W_3$ formulas and Theorem 6.1; Proposition 2.3 (mass $\le20$, at most six colours); Theorem 2.4 (1,224 comparisons, with repetitions); the LC failure list (Theorem 8.1(d)); unimodality; Theorems 6.3 and 6.4 on these rows; six sample rows | yes | yes, larger range |
| `onecolour` | $p(n,k)$ for $n\le2000$; the complete failure table of Theorem 8.1(c); the 30 failures outside the upper half; unimodality; $p(r)^2\lt p(r-1)p(r+1)$ exactly for odd $r\le25$ among $r\le999$ | yes | yes |
| `twocolour` | exact rows of $(a,b)$, $a,b\le50$ (fast) or $\le100$ (full), by a packed knapsack bounded by the exact totals; Theorem 8.1(d); unimodality | yes | yes, larger range |
| `top` | $g_j$ by enumeration; $N_j$; $F_j$ on the simplex; $M_m$ for $m=1,2,3$ by binomial inversion; Theorem 6.3's coefficient facts; hashes against the source data; 2,700 values of $F_j$ against rows | yes | yes |
| `bottom` | the engine of Theorem 6.4 for $k=3,\ldots,6$, uniform thresholds, exact decisions, exceptions; one-colour exceptions for $n\le2000$; the numbers $d_0(k)$ of Theorem 7.1 | yes | yes |
| `sharpness` | Proposition 3.2 (a)–(d) including the computation of (b) on all 138 shapes of mass $\le10$; the recurrence of [G10, Theorem 4] on our rows ($n\le12$, 649 entries) and its example $S_3(5,3)=8$; Theorem 4.1 on 4,320 entries; Proposition 4.2; the table of Section 10.3; LC of $S(j,\cdot)$, $j\le200$; (WY) for $K_{(1)}$, $k\le60$ | yes | yes |
| `wy_small` | Theorem 5.1 for all 271 shapes of mass $\le12$, all cores with parts $\ge2$ of mass 13–16 (154), and $(a)$, $a\le40$; plain-list recomputation of every prefix (an internal test of the packed arithmetic) for mass $\le7$ | yes | yes |
| `wy_mass` | Theorem 5.1 for the 771 cores with parts $\ge2$ of mass 17–22 | yes | yes |
| `wy_onecolour` | Theorem 5.1 for $(a)$, $41\le a\le80$ (fast) or $41\le a\le120$ (full) | yes, to 80 | yes, to 120 |
| `audit` | manifest sizes and SHA-256; total size below 15 MB; absence of local paths; source-level Markdown conventions of this file | yes | yes |

Fast mode runs every check, but in smaller ranges for `rows`, `twocolour` and `wy_onecolour`. In particular fast mode does **not** verify Theorem 5.1 for $(a)$ with $81\le a\le120$; that part of Theorem 5.1, and of Corollary 5.2 for the cores $(a)$, $81\le a\le120$, is verified only in full mode. The ranges of Theorem 8.1(d) and of the first rows of the table in Section 9 likewise depend on the mode, as stated there.

**Implementation notes.** In `wy_*` the polynomials $L\cdot Q_{e+o}$ are built in $h$ from rising factorials $(h+c)(h+c+1)\cdots$, never by interpolation, and are compared with exact integer values of the kernel at three points. Products are formed by Kronecker substitution: a polynomial with nonnegative integer coefficients is packed into one integer with slots of $W$ bytes, where $W$ is chosen from the explicit bound $2(b+4)(b+1)K_{\max}^2$ on every coefficient of every accumulated prefix, so no slot can overflow. Positive and negative parts of each prefix are accumulated separately and compared slot by slot. A deliberately corrupted kernel is rejected by both the polynomial stage and the integer stage (tested during development). In `twocolour` the slot width is chosen from the exact total number of partitions, which bounds every coefficient at every stage of the knapsack, and the unpacked coefficients are checked to sum to that total. In `bottom`, every bound is an exact rational.

### 13.2. Certificates

The directory `certificates/` contains only expected values; nothing in it is trusted as a premise.

- `expected.json`: the one-colour defect table, the exception lists and uniform thresholds of Theorem 6.4, the numbers $d_0(k)$, the 11 cores of Proposition 3.2(b), the coefficient facts of Theorem 6.3, and six sample rows (from [ANS-191]).
- `wy_records.json`: for each of the 1,294 kernels certified by the source computations, the number of nonzero prefix polynomials recorded there (author and referee records agree wherever both exist), and which records contain it.
- `top_hashes.json`: SHA-256 of the canonical coefficient lists $M_1,M_2,M_3$ computed from the source data.

`certificate_manifest.json` records sizes and SHA-256 values.

### 13.3. What is not recomputed

The following are quoted as computation only, never as premises, and are **not** replayed: the mass-40 scan [ANS-191] and the mass-31/32 scan [ANS-212]; the two-colour scans beyond $a,b\le100$ (including the floating-point scan to 200); all family scans of Section 9 beyond the replayed ranges; the Sperner and characteristic-polynomial computations and the asymptotic results of [ANS-191]; the converse in Proposition 3.2(b) beyond mass 10 (open); the referee's one-colour lists for $k=7,8$ (Section 11). The literature statements of Section 1.2 are not verified by any program.

### 13.4. Recorded runs

The table records the runs of version 1. In version 2 the verifier gained two mode-independent cross-checks (the recurrence of [G10] in `sharpness`, the 30 failures outside the upper half in `onecolour`), lost one redundant comparison in the packed check, and had docstrings corrected; the fast mode was rerun with version 2 (OVERALL PASS, 10 of 10, 346 s; `verification_summary.txt`), and the full mode was not rerun, so `verification_summary_full.txt` comes from version 1. Both runs of version 1 were on 2026-12-15 (JST), Python 3.9.6, one laptop; times are wall-clock and other jobs were running on the machine, so they are indicative only. Peak memory is the per-process maximum resident set size reported by `resource.getrusage`.

| Check | fast: result | fast: s | full: result | full: s |
|---|---|---:|---|---:|
| `rows` | PASS, 4,507 shapes (mass $\le22$), 83 failing shapes, 126 failed positions | 4.0 | PASS, 28,628 shapes (mass $\le30$), 171 failing shapes (27 one-colour, 144 two-colour), 262 failed positions | 91.8 |
| `onecolour` | PASS, 25,679 failed positions for $n\le2000$ | 0.6 | PASS, same | 0.6 |
| `twocolour` | PASS, 1,275 shapes, 1,128 failing | 0.4 | PASS, 5,050 shapes, 4,753 failing | 14.9 |
| `top` | PASS, 67 / 2,999 / 125,963 nonzero, hashes agree | 3.5 | PASS, same | 3.7 |
| `bottom` | PASS, thresholds 6, 10, 14, 18; exact shapes 82, 624, 3,653, 18,246 | 19.0 | PASS, same | 19.5 |
| `sharpness` | PASS | 0.8 | PASS | 0.8 |
| `wy_small` | PASS, 271 + 154 + 40 kernels | 9.7 | PASS, same | 10.0 |
| `wy_mass` | PASS, 771 kernels | 249.1 | PASS, 771 kernels | 258.0 |
| `wy_onecolour` | PASS, $(a)$ for $41\le a\le80$ | 65.8 | PASS, $(a)$ for $41\le a\le120$ (slowest 38.9 s) | 798.9 |
| `audit` | PASS | 0.0 | PASS | 0.0 |
| total | OVERALL PASS, 10 of 10 | 353 | OVERALL PASS, 10 of 10 | 1,198 |

The full-mode counts for `rows` (171 failing shapes, 262 positions in 28,628 shapes) coincide with the independent recomputation reported in [ANS-201]. Outputs: `verification_summary.txt`, `verification_summary_full.txt`.

## 14. Dependency table

| Result | Kind | Finite input | Check |
|---|---|---|---|
| Propositions 2.1–2.3, Theorem 2.4, Lemma 2.5 | proved | none (sanity checks only) | `rows` |
| Lemma 3.1 | proved | none | — |
| Proposition 3.2 (a), (c), (d) | proved | explicit numbers | `sharpness` |
| Proposition 3.2 (b), converse | computer-assisted for the 138 shapes of mass $\le10$; open beyond | $k\le30$, plus Theorem 5.1 | `sharpness`, `wy_small` |
| Theorem 4.1, Proposition 4.2 | proved | explicit numbers | `sharpness` |
| Theorem 5.1, Corollary 5.2 | computer-assisted | certificates for 1,294 kernels | `wy_small`, `wy_mass`, `wy_onecolour` ($a\le80$ fast, $a\le120$ full) |
| Theorems 6.1, 6.2 | proved | none | `rows` (sanity) |
| Theorem 6.3 | computer-assisted | $M_1,M_2,M_3$ | `top` |
| Theorem 6.4, Corollary 6.5 | computer-assisted | engine for $k=3,\ldots,6$ | `bottom` |
| Theorem 7.1 | proved | none | `bottom` (numbers $d_0$) |
| Theorem 8.1 (a), (b) | proved (b uses [DP15] and a finite check) | $p(r)$, $r\le25$ | `onecolour` |
| Theorem 8.1 (c), (d) | computer-assisted | $p(n,k)$, $n\le2000$; $(a,b)\le100$; mass $\le30$ | `onecolour`, `twocolour`, `rows` |
| Theorem 8.1 (e), Section 9 table (non-replayed rows) | computation only | source data | not replayed |
| Section 10.1 | proved | none | — |
| Section 10.3 | computation (explicit counterexamples) | explicit numbers | `sharpness` |

*Lean.* Section 12 lists the statements of this table that were later machine-checked in Lean; the column "Kind" refers to the evidence in this paper and is unchanged.

*Note on counts.* The certified kernels are the 271 shapes of mass at most 12, the 925 cores with parts at least two of mass 13–22 (these include $(13),\ldots,(22)$), and the 98 one-colour cores $(23),\ldots,(120)$: $271+925+98=1{,}294$ distinct kernels, which is also the number of entries of `wy_records.json`.

## 15. Provenance and reliability

**All mathematics, proofs, programs and referee reports involved were produced by AI systems. No human has verified any proof or computation.** The Lean files of Section 12 were also written by an AI system (Anthropic Claude) after the paper, and were recompiled once by the coordinator; no human has read them, and Section 12 itself was refereed once by an AI of the same model family (ANS-232), which read the Lean sources without compiling them.

| Result here | Source report (author) | Referee report (verdict) |
|---|---|---|
| Propositions 2.1–2.3; Theorem 6.2; Theorem 8.1(a), (c); computations of Section 9 (first rows); the hand proof for $(2,1^j)$ (not used) | ANS-191 (OpenAI Codex) | audited by ANS-201 (Codex) and ANS-212 (Codex): established |
| Theorem 6.1; kernel identity Theorem 2.4; the domain repair of Section 3 (interval support); Section 10.3; Burnside formula of $(2^m,1^j)$ and two-colour formulas (not used) | ANS-201 (OpenAI Codex) | ANS-212 (a separate Codex run): correct; it found the kernel-preservation conjecture of ANS-201 false without interval support and supplied the counterexample of Proposition 3.2(a) |
| Lemma 3.1; Proposition 3.2 (b)–(d); Theorem 5.1 for mass $\le12$ and $a\le40$; Section 9 rows from ANS-218 | ANS-218 (Anthropic Claude) | ANS-220 (Claude, same model family): no wrong item, no gap; six presentation corrections, all adopted |
| Theorems 4.1, 6.3, 6.4, 7.1; Proposition 4.2; Theorem 5.1 for mass 13–22 and $41\le a\le120$; Sections 10.1, 10.2 | ANS-222 (Anthropic Claude) | ANS-224 (Claude, same model family): no wrong item; one gap and four presentation issues, all adopted (below) |
| Theorem 8.1(b) | this manuscript (an elementary consequence of [DP15]) | ANS-227 (Claude, same model family): correct, no gap; wording fixes adopted |

Corrections made by referees and carried into this paper:

- [ANS-212] The kernel-preservation statement of ANS-201 is false for inputs with internal zeros (Proposition 3.2(a)); interval support is now part of $\mathcal C$.
- [ANS-220] Lemma 3.1 must assume $K(0,\cdot)=0$ (or require (WY) at $k=1$); the "fails exactly when the core row fails" statement is proved in one direction only and computed in the other; the real-rootedness witness must be the kernel output $W_\bullet(3,1)$, not a core row; the Stirling LC needs a citation; the co-author of [AB20] was missing.
- [ANS-224] The claim of ANS-222 that there is "no linear kernel for adding a doubled colour" was an unproved negative statement; it is replaced by Section 10.2. The number of nonzero $M_1$ coefficients is 67, not 68. The exception list of Corollary 6.5 must include the positions $n-1$ and $n-3$. A dictionary-key collision in the source implementation of the uniform bound of Theorem 6.4 made one bound unsound in general; the corrected bound gives the same thresholds, and our independent engine (Section 6.4) agrees. Column log-concavity is necessary for preservation itself (Proposition 3.2(c)).

Reconciliation details are in `inconsistencies.md`.

*This manuscript.* It was written by Anthropic Claude, which also wrote the verifier from scratch (no source program was imported or executed; source programs were read only to match the counting convention of the prefix records), and compared its outputs with the source data. Theorem 8.1(b) and the simplified justification of the first bullet in the proof of Theorem 7.1 are new in this manuscript; both were checked by the referee of this manuscript (Section 15.1), and by no one else. The referee of every Claude-authored source belongs to the same model family as its author; this is not independent review, and separately written code provides computational redundancy, not human peer review.

*Literature searches.* Source reports searched on 2026-12-14 and 2026-12-15 JST (queries are recorded in ANS-191, ANS-201 and ANS-218). For this manuscript, bounded web searches on 2026-12-15 JST used the queries: Lieb 1968 Stirling concavity; DeSalvo–Pak log-concavity of the partition function; number of factorizations into $k$ factors unimodal or log-concave; multiplicative partitions or unordered factorizations log-concave; Stirling numbers of the second kind for multisets; Griffiths–Mező (title and log-concavity); Wang–Yeh LC-positivity; the title of [He87]; Sprittulla's arXiv paper; Szekeres 1953; Harper 1967. Apart from [G10], whose full text was read in revision, only search-result descriptions and abstracts were read. MathOverflow and Stack Exchange pages were excluded and not fetched.

No outward write, submission or message was made in preparing this manuscript.

### 15.1. Referee report on this manuscript and the response

Version 1 of this manuscript was refereed once, by Anthropic Claude acting as an adversarial referee (report ANS-227, 2026-12-15 JST). **The referee belongs to the same model family as the author; this is not independent or human review.** The referee re-derived the proofs and recomputed, with separately written code and partly by different methods, the finite claims in sub-ranges (rows of mass $\le16$, one colour $n\le2000$, (WY) certificates for 178 kernels by interpolation, $M_1,M_2,M_3$ with matching hashes, the engine of Section 6.4 with the source bookkeeping, two colours $a,b\le30$). Recommendation: **MINOR REVISION**; no statement found wrong; no mathematical gap; one soundness-relevant ambiguity in the description of the engine.

| Required change | Response (version 2) |
|---|---|
| M1: the certificate polynomials are integral after multiplying by $L^2$, not $L$; state the range of $I$; the phrase about prefixes below $r=1$ | Section 5.1 rewritten: $L^2$, the range $\lceil\sigma/2\rceil\le I\le\min(b+1,\sigma+1)$, and the exact correspondence $\Sigma_k(2k-\sigma,\ell)=P_{\sigma,\min(k-\ell,b+1)}(k)$ |
| M2: the engine replaces ratios by the majorant (6.5) at $M$, not by their value at $M$ (which would be unsound: $f_\mu/m_q$ is not monotone) | Section 6.4 and the verifier's docstring rewritten, with the counterexample to monotonicity, the exhaustiveness of the split and termination stated |
| M3: $k=n-1$ is proved, and the exceptions at $k=n-1$ and $k=n-3$ are infinite families | Abstract and status block corrected |
| M4: "138 cores" are 138 shapes (41 cores) | corrected in Proposition 3.2(b), Sections 13.1 and 14 and the verifier; the converse for these shapes upgraded to computer-assisted, as the referee suggested |
| M5: [G10] is Griffiths–Mező, on exactly the rows $(a,1^j)$; check whether it proves log-concavity; [S20] article number | full text of [G10] read: formulas only, no log-concavity, unimodality or real-zero statement; Section 1.2, Corollary 5.2 and references updated; its recurrence is now checked by the verifier; [S20] Article 20.5.6 added |
| M6: Theorem 8.1(b): $r\ge1$; define "upper half" | done; the count of 30 failures outside the upper half ($n\le51$) added and replayed |
| M7: companion links | kept relative to the published layout `papers/rank-numbers/`, where `../cm-classification/paper.md` and `../moebius-order/paper.md` resolve |

Optional changes adopted: the convention for $P$ of vectors with zeros (Proposition 2.1); the explanation of the type counts (Section 6.4, `inconsistencies.md`); the docstring of `check_wy_small`; the redundant whole-number comparison dropped from the packed check; `\lt` in three inline formulas; the README wording on earlier referee findings; the comparison at $h=0,1,2$ described as a sanity check. Not adopted: extending Theorem 8.1(b) below $n=2r+2$ (left as a remark).

**Points that most need a reader's scrutiny.** (1) The summation-by-parts step of Lemma 3.1 and its use of interval support. (2) The reduction in Section 5.1 from (WY) at all $k\ge b+2$ to finitely many polynomials, and the overflow bound of the packed arithmetic (Section 13.1). (3) The completeness of the binomial-basis expansion (6.2) for all numbers of colours. (4) The soundness of replacing each ratio by the majorant (6.5) at $M$, and $\rho_k$ by $\rho_k(M)$, in the engine of Section 6.4, and the monotonicity in $d$ of the uniform bound. (5) The inequality chain of Theorem 7.1.

## 16. References and access scope

- **[P1]** *Cohen–Macaulay and shellable posets of multiset partitions: a complete classification*, AI-produced companion paper, 2026-12-14. [Companion manuscript](../cm-classification/paper.md) (relative link valid in the published layout `papers/rank-numbers/`). Used only for the definition of $V_\lambda$ and its covers (Proposition 2.1 there).
- **[P2]** *Order structure and Möbius sign alternation of multiset-partition posets*, AI-produced companion paper, 2026-12-15. [Companion manuscript](../moebius-order/paper.md) (relative link valid in the published layout). Used only for notation.
- **[ANS-191], [ANS-201], [ANS-212], [ANS-218], [ANS-220], [ANS-222], [ANS-224]** Internal AI-produced research and referee reports (December 2026), summarized in Section 15. They are not published; every result used here is restated with its proof or replayed computation.
- **[L68]** E. H. Lieb, *Concavity properties and a generating function for Stirling numbers*, J. Combinatorial Theory **5** (1968), 203–206. **Publication record and secondary descriptions read; full text not read.**
- **[H67]** L. H. Harper, *Stirling behavior is asymptotically normal*, Ann. Math. Statist. **38** (1967), 410–414. **Publication record and secondary descriptions read; full text not read.**
- **[Sz53]** G. Szekeres, *Some asymptotic formulae in the theory of partitions (II)*, Quart. J. Math. Oxford Ser. (2) **4** (1953), 96–111. **Not read; attribution through [C97] and [Pa26].**
- **[C97]** E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of partitions*, Electron. J. Combin. **4**(2) (1997), R6. **Consulted by the source reports; not reread here.**
- **[Pa26]** J. S. Padhi, *A proof of the Auluck–Chowla–Gupta Conjecture*, arXiv:2610.14084 (October 2026). [arXiv](https://arxiv.org/abs/2610.14084). **Unrefereed preprint; abstract-level only; not audited; not used.**
- **[DP15]** S. DeSalvo and I. Pak, *Log-concavity of the partition function*, Ramanujan J. **38** (2015), 61–73. [DOI 10.1007/s11139-014-9599-y](https://doi.org/10.1007/s11139-014-9599-y). **Abstract and secondary statements read.** The result was first proved by J.-L. Nicolas (1978), which we did not obtain.
- **[WY07]** Y. Wang and Y.-N. Yeh, *Log-concavity and LC-positivity*, J. Combin. Theory Ser. A **114** (2007), 195–210; arXiv:math/0504164. [arXiv](https://arxiv.org/abs/math/0504164). **Abstract only.**
- **[AB20]** M. Ahmia and H. Belbachir, *Log-concavity and LC-positivity for generalized triangles*, J. Integer Seq. **23** (2020), Article 20.5.3. **Bibliographic record only.**
- **[S20]** J. Sprittulla, *Unordered factorizations with $k$ parts*, J. Integer Seq. **23** (2020), Article 20.5.6; arXiv:1907.07364. [arXiv](https://arxiv.org/abs/1907.07364). **Abstract only.**
- **[He87]** D. Hensley, *The distribution of the number of factors in a factorization*, J. Number Theory **26** (1987), 179–191. **Bibliographic record and abstract-level description only.**
- **[G10]** M. Griffiths and I. Mező, *A generalization of Stirling numbers of the second kind via a special multiset*, J. Integer Seq. **13** (2010), Article 10.2.5. [Journal page](https://cs.uwaterloo.ca/journals/JIS/VOL13/Griffiths/griffiths11.html). **Full text read (TeX source from the journal site) on 2026-12-15 JST.**
- **[O]** OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, A008284, A358721. **Not consulted for this manuscript; cited as in [ANS-191].**
