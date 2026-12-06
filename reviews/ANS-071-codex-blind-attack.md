PROVED: \(S(k)\le \mathfrak p(k)\,2^{k-2}(k-1)!\) for every \(k\ge2\), where \(\mathfrak p(k)\) is the partition number. Also, \(a(n)\le n^2\) whenever \(n\) has a prime divisor of exponent one. The unrestricted polynomial bound remains unproved.

- **PROVED:** A partition with exactly one part not divisible by a fixed \(d\ge2\) has an explicit Möbius value: a signed multinomial coefficient. In particular,
  \[
  \mu((2^a,4^b,3),(2a+4b+3))
  =(-1)^{a+b}\binom{a+b}{a}.
  \]
- **PROVED:** For \(d\nmid k\), the total absolute Möbius mass over partitions of \(k\) having exactly one part not divisible by \(d\) is exactly \(2^{\lfloor k/d\rfloor}\).
- **PROVED:** The same sign-reversing argument gives an explicit formula for every factorization when \(n\) has a prime divisor of exponent one, and yields \(a(n)\le n^2\). No novelty is claimed for this case.
- **PROVED:** For arbitrary \(n>1\),
  \[
  a(n)\le S(\tau(n)-1).
  \]
  This is an interval embedding, but its size increase prevents an exponential bound for \(S\) from immediately giving a polynomial bound for all \(n\).
- **PROVED:** An elementary unrestricted bound is \(a(n)=n^{O(\log\log n)}\). For prime powers, the sharper elementary bound above gives \(\log S(k)\le k\log k+O(k)\).
- **PROVED:** Some integer-partition intervals have at least \(\exp(\tfrac12 k\log k-O(k))\) saturated chains. Thus simply taking absolute values in the chain formula cannot establish the requested sub-\(k\log k\) bound.
- **NUMERICAL:** All Möbius values were computed for every partition of \(1\le k\le45\): 540,634 partitions in total. An independent packing implementation verified all 7,337 partitions with \(k\le24\).
- **NUMERICAL:** \(S(45)=90{,}212{,}026{,}298{,}274\), \(\max_{x\vdash45}|\mu(x,(45))|=2{,}398{,}184{,}963{,}375\), and \(S(45)^{1/45}\approx2.042288\).
- **NUMERICAL:** The proposed bound \(|\mu(x)|\le \ell!/\prod_jm_j!\) fails: \(x=(1^{18},2^3)\) has \(\mu=1581>1330\). Adjoining a simple prime does not monotonically increase \(a\): \(a(2^{34})>a(3\cdot2^{34})\).
- **CONJECTURE:** Exponential growth of \(S(k)\) remains compatible with the data, but the oscillations do not justify estimating a limiting base.
- **CONJECTURE — exact remaining gap:** No uniform bound \(|\mu(x,(k))|\le C^k\), or even \(S(k)=e^{o(k\log k)}\), is established here. The case \(x=(2^a,3^b)\) with both multiplicities unbounded remains unresolved. For general \(n\), a uniform pointwise polynomial bound is also missing.

**1. Definitions and scope.**

Write \(P_k\) for the integer partitions of \(k\), ordered by merging parts, and put
\[
\mu_k(x)=\mu_{P_k}(x,(k)),\qquad
S(k)=\sum_{x\in P_k}|\mu_k(x)|.
\]
The notation \(v^m\) inside a partition means \(m\) copies of the part \(v\).

For a finite poset with top \(1\), its upper Möbius function is uniquely characterized by
\[
\mu(1)=1,\qquad
\sum_{y\ge x}\mu(y)=0\quad(x<1).                     \tag{1}
\]

All arguments below are independent derivations. The prohibited project material was not read. No web or prior-art searches were performed, and none of the literature named in the request was reread or used as a black-box theorem. Accordingly, no originality claim is made.

**2. PROVED: an explicit formula when one part remains distinguishable.**

Let \(d\ge2\), and let
\[
x=(v,u_1,\ldots,u_r)
\]
be an integer partition such that
\[
d\nmid v,\qquad d\mid u_i\quad(1\le i\le r).
\]
For each positive integer \(s\), let \(m_s\) be its multiplicity among the \(u_i\).

Then
\[
\boxed{\displaystyle
\mu_k(x)=(-1)^r\frac{r!}{\prod_s m_s!},
\qquad k=v+\sum_{i=1}^r u_i.}                       \tag{2}
\]

This includes \(r=0\), with value \(1\).

*Proof.*

Every coarsening \(y\ge x\) has exactly one part not divisible by \(d\). Call it the marked part \(b(y)\). It contains the original part \(v\); all its other constituents are divisible by \(d\). Every other part of \(y\) is divisible by \(d\).

For any such \(y\), define
\[
g(y)=(-1)^{r(y)}
 \frac{r(y)!}{\prod_s m_s(y)!},
\]
where \(r(y)\) is the number of unmarked parts.

The absolute value of \(g(y)\) counts the distinct linear orderings of its unmarked multiset. Therefore \(\sum_{y\ge x}g(y)\) is the signed count of pairs consisting of a coarsening \(y\) and a word
\[
w=(w_1,\ldots,w_{r(y)})
\]
listing its unmarked parts.

For \(x<(k)\), define an involution on these pairs.

- If \(b(y)>v\), replace the marked part by \(v\) and append \(b(y)-v\) to the word.
- If \(b(y)=v\), remove the last word entry and add it to the marked part.

The first operation is valid because, in a grouping witnessing \(y\ge x\), the marked group consists of \(v\) and some original unmarked parts. Their sum is \(b(y)-v>0\), so separating that sum leaves a coarsening of \(x\).

The second operation is also a coarsening. Its word is nonempty: otherwise the total would be \(v\), contradicting \(x<(k)\).

The operations are inverse, and change the number of unmarked parts by one. Hence
\[
\sum_{y\ge x}g(y)=0.
\]
At the top, \(g((k))=1\). Equation (1) now proves \(g=\mu_k\), giving (2). ∎

Two consequences are worth making explicit.

First, for all integers \(a,b\ge0\),
\[
\boxed{\displaystyle
\mu((2^a,4^b,3),(2a+4b+3))
=(-1)^{a+b}\binom{a+b}{a}.}                         \tag{3}
\]
This gives an exponential bound for a family with arbitrarily many parts of two repeated sizes and no parts equal to \(1\).

Second,
\[
\mu((2^a,3),(2a+3))=(-1)^a,\qquad
\mu((2,3^b),(2+3b))=(-1)^b.                        \tag{4}
\]
These formulas do not address the case where both multiplicities in \((2^a,3^b)\) grow.

**3. PROVED: the exact total mass of the distinguishable-part family.**

Fix \(d\ge2\) and \(k\ge1\) with \(d\nmid k\). Let \(T_d(k)\) be the sum of \(|\mu_k(x)|\) over partitions having exactly one part not divisible by \(d\). Then
\[
\boxed{\displaystyle T_d(k)=2^{\lfloor k/d\rfloor}.} \tag{5}
\]

*Proof.*

Let \(v\) be the exceptional part. The other parts sum to \(dj\), where
\[
v=k-dj,\qquad 0\le j\le\lfloor k/d\rfloor.
\]
By (2), summing their absolute Möbius values counts their distinct orderings. After division by \(d\), these are precisely the ordered compositions of \(j\).

There is one empty composition for \(j=0\), and \(2^{j-1}\) compositions for \(j\ge1\), by choosing cuts between \(j\) consecutive units. Thus
\[
T_d(k)=1+\sum_{j=1}^{\lfloor k/d\rfloor}2^{j-1}
      =2^{\lfloor k/d\rfloor}.
\]
∎

In particular, for odd \(k\), the entire contribution of partitions having exactly one odd part is \(2^{(k-1)/2}\).

**4. PROVED: the simple-prime-factor case.**

Suppose \(n=qM\), where \(q\) is prime and \(q\nmid M\). Every factorization \(x\) of \(n\) has a unique factor divisible by \(q\). Call it marked. If the remaining factors have multiplicities \(m_t\), with \(r=\sum_t m_t\), then
\[
\boxed{\displaystyle
\mu_n(x)=(-1)^r\frac{r!}{\prod_t m_t!}.}             \tag{6}
\]

*Proof.*

Use the same signed-word argument as in Section 2. For a fixed lower factorization \(x\), let its marked factor be \(b_0\). In a coarsening \(y\), let the marked factor be \(b\).

If \(b>b_0\), replace it by \(b_0\) and append the factor \(b/b_0>1\) to the ordered unmarked factors. This is valid because \(b/b_0\) is the product of the original unmarked factors grouped with \(b_0\).

If \(b=b_0\), absorb the last unmarked factor into \(b\). These operations are inverse and reverse sign. Equation (1) proves (6). ∎

Let \(F(m)\) be the number of ordered factorizations of \(m\) into factors exceeding \(1\), with \(F(1)=1\). Summing (6) in absolute value gives
\[
\boxed{\displaystyle
a(qM)=\sum_{m\mid M}F(m)
=\begin{cases}
1,&M=1,\\
2F(M),&M>1.
\end{cases}}                                      \tag{7}
\]

Indeed, the ordered unmarked factors have product some divisor \(m\mid M\), and their complementary marked factor is uniquely \(qM/m\). Also,
\[
F(M)=\sum_{\substack{m\mid M\\m<M}}F(m)
\quad(M>1),                                      \tag{8}
\]
by choosing the first factor.

For completeness, the elementary bound
\[
F(M)\le M^2                                             \tag{9}
\]
follows by induction:
\[
F(M)=\sum_{\substack{d\mid M\\d>1}}F(M/d)
\le M^2\sum_{d=2}^\infty\frac1{d^2}
\le M^2\sum_{d=2}^\infty\frac1{d(d-1)}
=M^2.
\]
Consequently, for \(M>1\),
\[
a(qM)\le2M^2\le(qM)^2,
\]
and the case \(M=1\) is immediate.

For distinct primes \(p,q\), this also gives
\[
\boxed{a(p^a q)=2^a\quad(a\ge0).}                  \tag{10}
\]

For squarefree \(n\), no factor repeats in any factorization, so (6) recovers
\[
\mu_n(x)=(-1)^{\ell(x)-1}(\ell(x)-1)!.
\]

**5. PROVED: an exact reduction to an integer-partition upper interval.**

Let
\[
n=\prod_{i=1}^r p_i^{\alpha_i},
\qquad \alpha_i\ge1,
\]
and define
\[
w_1=1,\qquad
w_i=\prod_{j<i}(\alpha_j+1),\qquad
K=\prod_{i=1}^r(\alpha_i+1)-1=\tau(n)-1.
\]
Consider the partition
\[
x_0=(w_1^{\alpha_1},\ldots,w_r^{\alpha_r})\vdash K.
\]

Then the factorization poset of \(n\) is isomorphic to
\[
[x_0,(K)]\subseteq P_K.                            \tag{11}
\]
In particular,
\[
\boxed{a(n)\le S(\tau(n)-1).}                      \tag{12}
\]

*Proof.*

Represent a divisor of \(n\) by its exponent vector
\[
\beta=(\beta_1,\ldots,\beta_r),\qquad
0\le\beta_i\le\alpha_i.
\]
The mixed-radix encoding
\[
E(\beta)=\sum_i\beta_iw_i
\]
is injective on this box. Moreover,
\[
\sum_i\alpha_iw_i
=\sum_i(w_{i+1}-w_i)=K,
\]
where \(w_{r+1}=\prod_i(\alpha_i+1)\).

A factorization of \(n\) is a multiset of nonzero exponent vectors whose sum is \(\alpha\). Encoding its vectors gives a partition of \(K\) obtained by grouping the entries of \(x_0\).

Conversely, every grouping of \(x_0\) gives such a vector partition. Injectivity of \(E\) ensures that its parts determine their exponent vectors uniquely.

Grouping factors corresponds to adding vectors, hence to merging encoded parts. The correspondence therefore preserves and reflects order, proving (11).

The image is an upper interval. Thus the upper Möbius value of each image element is its upper Möbius value in all of \(P_K\). Summing over this subset proves (12). ∎

The quantitative limitation is substantial. An exponential estimate \(S(K)\le C^K\) would give
\[
a(n)\le C^{\tau(n)-1},
\]
which is polynomial when \(\tau(n)=O(\log n)\), but not uniformly.

For example, for fixed distinct primes \(p,q\) and \(n=p^a q^a\),
\[
K=(a+1)^2-1,\qquad \log n=a\log(pq).
\]
This reduction yields an exponent of order \(a^2\), rather than order \(a\).

The degree \(K=\tau(n)-1\) is optimal among injective additive integer encodings of the entire divisor box: the box has \(\tau(n)\) elements, whose distinct encoded values must fit in \(\{0,\ldots,K\}\). This does not rule out other reductions.

**6. PROVED: elementary bounds, including what “trivial” gives.**

For any finite interval,
\[
\mu(x,1)=\sum_{x=x_0<\cdots<x_t=1}(-1)^t.          \tag{13}
\]
This follows by expanding the inverse of the zeta matrix, or directly by substituting the right-hand side into (1).

Suppose a factorization \(x\) has \(\ell\ge2\) factors. Every strict chain from \(x\) to the top extends to a saturated chain, and every saturated chain merges exactly two factors at each step.

At a state with \(j\) factors, there are at most \(\binom j2\) choices. Hence the number of saturated chains is at most
\[
\prod_{j=2}^{\ell}\binom j2
=\frac{\ell!(\ell-1)!}{2^{\ell-1}}.
\]
Each saturated chain has \(2^{\ell-2}\) subchains containing both endpoints. Therefore
\[
\boxed{\displaystyle
|\mu_n(x)|\le\frac{\ell!(\ell-1)!}{2}.}             \tag{14}
\]

Let \(\Omega=\Omega(n)\). The number of unordered factorizations is at most \(F(n)\le n^2\). For \(\Omega\ge2\), (14) gives
\[
\boxed{\displaystyle
a(n)\le \frac{n^2}{2}\,\Omega!(\Omega-1)!.}          \tag{15}
\]
Since \(\Omega\le\log_2 n\), this proves
\[
a(n)=n^{O(\log\log n)}.
\]

For integer partitions, the branching bound improves.

Let a partition of \(k\) have \(\ell\) parts, \(d\) distinct part sizes, and \(t\) sizes occurring at least twice. Its number of covers is at most
\[
D=\binom d2+t.
\]
Writing its distinct sizes increasingly as \(a_1<\cdots<a_d\), its excess satisfies
\[
k-\ell
=\sum_i m_i(a_i-1)
\ge\binom d2+\binom t2.
\]
Here \(a_i\ge i\), and the additional copies of the \(t\) repeated sizes contribute at least \(0+1+\cdots+(t-1)\).

Since \(t-\binom t2\le1\), it follows that
\[
D\le k-\ell+1.                                    \tag{16}
\]

Along a saturated chain starting at \(x\), the excess increases from \(k-\ell\) to \(k-1\). Thus
\[
\#\{\text{saturated chains above }x\}
\le\frac{(k-1)!}{(k-\ell)!}.
\]
Combining this with the subchain count proves
\[
\boxed{\displaystyle
|\mu_k(x)|
\le 2^{\ell-2}\frac{(k-1)!}{(k-\ell)!}
\quad(\ell\ge2).}                                 \tag{17}
\]
The top has value \(1\). Consequently,
\[
\boxed{\displaystyle
S(k)\le\mathfrak p(k)\,2^{k-2}(k-1)!
\quad(k\ge2).}                                    \tag{18}
\]

For a self-contained estimate of the partition factor, for \(t>0\),
\[
\begin{aligned}
\mathfrak p(k)e^{-tk}
&\le\prod_{j\ge1}(1-e^{-tj})^{-1},\\
\log\prod_{j\ge1}(1-e^{-tj})^{-1}
&=\sum_{m\ge1}\frac1{m(e^{tm}-1)}
\le\frac1t\sum_{m\ge1}\frac1{m^2}
\le\frac2t.
\end{aligned}
\]
Choosing \(t=\sqrt{2/k}\) gives
\[
\mathfrak p(k)\le e^{2\sqrt{2k}}.
\]
Thus (18) implies
\[
\log S(k)\le k\log k+O(k).                         \tag{19}
\]

The hierarchy of elementary estimates is therefore:

- Using only the number \(N=\mathfrak p(k)\) of elements gives an absolute-chain bound of order \(2^N\).
- Incorporating height at most \(k-1\) gives \(\log S(k)=O(k^{3/2})\).
- Incorporating binary merging and (16) gives \(\log S(k)\le k\log k+O(k)\).

None gives \(o(k\log k)\).

**7. PROVED: absolute chain counting has a super-exponential obstruction.**

For \(d\ge1\), set
\[
k_d=d^2+2d,\qquad
x_d=(1^{d^2},2^d)\vdash k_d.
\]
There are at least
\[
L_d=d!\prod_{j=1}^{d-1}(j!)^2                     \tag{20}
\]
distinct saturated chains from \(x_d\) to the top. In particular,
\[
\log L_d=\tfrac12 k_d\log k_d-O(k_d).              \tag{21}
\]

*Proof.*

During the first \(d^2\) merges, merge one \(1\) into one of the \(d\) parts initially equal to \(2\). Let
\[
\lambda_1\ge\cdots\ge\lambda_d
\]
be the sorted increments of these parts. Restrict to histories in which the increments form an increasing sequence of Young diagrams inside a \(d\times d\) square, ending at \((d,\ldots,d)\).

Each history gives a distinct chain of integer partitions: the parts other than \(1\) are exactly \(2+\lambda_i\), so the diagram can be recovered from the partition.

Fill the square diagonal by diagonal, ordered by row index plus column index. Before each diagonal is filled, every predecessor immediately above or to the left is already filled. Its cells may therefore be added in any order.

The diagonal sizes are
\[
1,2,\ldots,d-1,d,d-1,\ldots,2,1,
\]
giving the product (20). At their common endpoint, all nonunit parts equal \(d+2\); append any fixed saturated chain to the top.

Finally,
\[
\log L_d
=\log(d!)+2\sum_{j=1}^{d-1}\log(j!)
=d^2\log d-O(d^2),
\]
by the elementary integral bounds for sums of logarithms. Since \(k_d=d^2+2d\), this is (21). ∎

This is a lower bound on chain counts, not on Möbius values. It identifies the obstruction to an unsigned-chain proof: substantial cancellation must be controlled.

**8. NUMERICAL: computation and independent verification.**

The main computation generated every partition, sorted by increasing number of parts. For each partition \(x\):

1. Generate its distinct binary merges.
2. Form the union of their already-computed upper sets.
3. Evaluate
   \[
   \mu_k(x)=-\sum_{y>x}\mu_k(y),
   \]
   with top value \(1\).

Upper sets were stored as bitsets. Möbius values and totals used checked integer arithmetic.

The independent implementation tested refinement directly by packing the parts of \(x\) into bins with capacities given by \(y\). It did not use reachability in the merge graph.

The completed verification comprised:

- Every partition of \(1\le k\le24\): 7,337 independently verified Möbius values.
- The distinguishable-part formula: 1,507 applicable \((x,d)\) cases through \(k=24\).
- Identity (5) for every \(2\le d\le k\le24\) with \(d\nmid k\).
- The chain bounds (14), (17), and cover bound (16) on every partition through \(k=24\).
- Mixed-radix embeddings: 2,928 Möbius-value comparisons.
- The marked-factor formula for vector partitions: 8,006 comparisons.
- Every stored scalar result through \(k=45\): partition counts, absolute sums, maxima, nonzero counts, and the full upper-sum identity.

Thus the requested verification through \(k=20\) was exceeded.

The complete scalar results are below. Here \(M(k)=\max_{x\vdash k}|\mu_k(x)|\).

| \(k\) | \(S(k)\) | \(M(k)\) |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 1 |
| 3 | 2 | 1 |
| 4 | 4 | 1 |
| 5 | 6 | 1 |
| 6 | 10 | 2 |
| 7 | 18 | 3 |
| 8 | 32 | 4 |
| 9 | 60 | 7 |
| 10 | 110 | 12 |
| 11 | 214 | 21 |
| 12 | 408 | 34 |
| 13 | 798 | 56 |
| 14 | 1514 | 101 |
| 15 | 2986 | 185 |
| 16 | 5732 | 311 |
| 17 | 10858 | 501 |
| 18 | 20540 | 845 |
| 19 | 36726 | 1313 |
| 20 | 64124 | 1908 |
| 21 | 99182 | 2420 |
| 22 | 151150 | 3450 |
| 23 | 325498 | 17212 |
| 24 | 935094 | 55472 |
| 25 | 2924318 | 180410 |
| 26 | 8705544 | 514410 |
| 27 | 25596666 | 1384500 |
| 28 | 71378284 | 3455047 |
| 29 | 193871574 | 8700996 |
| 30 | 513056368 | 22529406 |
| 31 | 1320929250 | 55224528 |
| 32 | 3346353562 | 130547021 |
| 33 | 8294626798 | 296525995 |
| 34 | 20241657494 | 711450466 |
| 35 | 47999469254 | 1645338106 |
| 36 | 112400526546 | 3690211567 |
| 37 | 254831877330 | 7875591759 |
| 38 | 568624261796 | 16397678205 |
| 39 | 1215503258984 | 34680570604 |
| 40 | 2521446893730 | 70105947435 |
| 41 | 5024372532696 | 133944608390 |
| 42 | 9607399932972 | 241204769694 |
| 43 | 18404841260132 | 443381139301 |
| 44 | 36789848089978 | 850199612136 |
| 45 | 90212026298274 | 2398184963375 |

At \(k=45\), there are 89,134 partitions. One maximizer is
\[
x=(1^{18},2^9,3^3).
\]

The finite-range growth indicators are:

| \(k\) | \(S(k)^{1/k}\) |
|---:|---:|
| 20 | 1.739206 |
| 25 | 1.814015 |
| 30 | 1.951366 |
| 35 | 2.019195 |
| 40 | 2.041932 |
| 41 | 2.040716 |
| 42 | 2.037557 |
| 43 | 2.034636 |
| 44 | 2.033818 |
| 45 | 2.042288 |

The adjacent ratios also oscillate:
\[
\frac{S(22)}{S(21)}\approx1.523966,\qquad
\frac{S(25)}{S(24)}\approx3.127298,\qquad
\frac{S(45)}{S(44)}\approx2.452090.
\]
These are not estimates of an established asymptotic rate.

If a universal inequality \(a(n)\le n^c\) holds without a prefactor, the value at \(n=2^{45}\) requires
\[
c\ge\frac{\log S(45)}{45\log2}
\approx1.0301863335.
\]

**9. NUMERICAL: several repeated primes and the \(2^a3^b\) family.**

Factorization posets depend only on the prime-exponent vector. For distinct primes \(p,q\), every case
\[
1\le b\le a\le6
\]
was computed and independently checked by vector packing.

The table gives \(a(p^a q^b)\).

| \(a\backslash b\) | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | — | — | — | — | — |
| 2 | 4 | 10 | — | — | — | — |
| 3 | 8 | 24 | 66 | — | — | — |
| 4 | 16 | 56 | 176 | 516 | — | — |
| 5 | 32 | 132 | 452 | 1444 | 4286 | — |
| 6 | 64 | 296 | 1136 | 3892 | 12312 | 37250 |

Additional repeated-prime cases were:

| Exponent vector | Number of factorizations | \(a(n)\) | Maximum \(|\mu_n|\) |
|---|---:|---:|---:|
| \((2,2,2)\) | 66 | 202 | 16 |
| \((3,2,2)\) | 137 | 684 | 31 |
| \((3,3,2)\) | 300 | 2576 | 92 |
| \((3,3,3)\) | 686 | 10810 | 213 |
| \((4,2,2)\) | 269 | 2100 | 90 |

The cases \((2,2,1),(3,3,1),(4,2,1)\) and squarefree exponent vectors of lengths \(1\) through \(7\) were also independently checked.

For the integer-partition family specifically suggested in the request, some values are
\[
\begin{array}{c|r}
x & \mu(x,(\sum x))\\ \hline
(2^6,3^6)&-4\\
(2^7,3^6)&-57\\
(2^7,3^7)&343\\
(2^8,3^8)&3193
\end{array}
\]
These show that sign alternation fails even in a two-size family containing no \(1\)'s. They do not establish super-exponential growth.

**10. Failed comparisons and their exact failure points.**

**NUMERICAL — the multinomial bound is false.**

A natural candidate is
\[
|\mu_k(x)|\stackrel{?}{\le}
\frac{\ell!}{\prod_s m_s!}.                        \tag{22}
\]
It is true in the distinguishable-part setting after excluding the marked part, but is false in general.

The first violation in the exhaustive scalar search is
\[
x=(1^{18},2^3)\vdash24,
\]
for which
\[
\mu_{24}(x)=1581,\qquad
\frac{21!}{18!\,3!}=1330.
\]
This case lies within the independently verified range.

**NUMERICAL — sign alternation is false.**

The first total with a sign failure in the exhaustive search is \(k=22\). For example,
\[
x=(1^5,2^4,3^3),\qquad \ell(x)=12,\qquad
\mu_{22}(x)=1220>0.
\]
The alternating sign would be negative.

**NUMERICAL — adjoining a simple prime is not monotone for \(a\).**

The failed comparison is
\[
a(n)\stackrel{?}{\le}a(nq)\qquad(q\nmid n).
\]
Indeed,
\[
a(2^{34})=20{,}241{,}657{,}494
>
17{,}179{,}869{,}184
=a(3\cdot2^{34}),
\]
where the last equality follows from (10).

Thus the simple-prime-factor theorem cannot be extended merely by adjoining a new prime and invoking monotonicity.

**PROVED — quotienting chains loses information.**

The assertion that “a chain of integer-partition types determines a unique orbit of chains of labeled set partitions” is false.

Start with four blocks of sizes \(1,1,2,2\), and coarsen to block sizes \(2,4\). There are two inequivalent possibilities:

- The size-\(2\) output block consists of the two singleton blocks.
- The size-\(2\) output block is one original size-\(2\) block.

Both give the same type chain
\[
(1,1,2,2)<(2,4)<(6).
\]
No relabeling preserving the initial block partition can identify them: one size-\(2\) output block contains two initial blocks, while the other contains one.

Therefore an orbit-poset chain is not the same datum as an orbit of chains. An Euler-characteristic argument passing between these objects needs an additional theorem controlling these identifications. No such theorem is established here.

**11. Reproducibility and the remaining problem.**

The working folder contains:

- `compute.cpp`: exhaustive scalar merge-graph computation.
- `verify.py`: independent scalar packing verification and identity checks.
- `multicolor.py`: vector-partition computation and independent packing checks.
- `additional_checks.py`: mixed-radix, marked-factor, and rectangle-chain checks.
- `partitions_1.tsv` through `partitions_45.tsv`: every computed scalar Möbius value.
- Summary tables and verification logs.

The computations can be reproduced with:
```sh
clang++ -O3 -std=c++17 compute.cpp -o compute
./compute 1 40
./compute 41 45
python3 verify.py 24
python3 multicolor.py
python3 additional_checks.py
```

The sandbox rejected the requested `nice` priority adjustment with `setpriority: Operation not permitted`; the launched computations nevertheless executed and completed. No permission workaround or Lean run was used. The answer file itself was not written.

For prime powers, the precise missing lemma is:

> There exists an absolute \(C<\infty\) such that, for every \(k\ge1\) and every \(x\vdash k\),  
> \[
> |\mu_k(x)|\le C^k.
> \]

This is equivalent to an exponential bound for \(S(k)\), up to changing the base, because \(\mathfrak p(k)=e^{O(\sqrt k)}\).

For the unrestricted question, a sufficient—and equivalent up to changing the exponent—missing statement is:

> There exists an absolute \(A<\infty\) such that, for every \(n>1\) and every factorization \(x\) of \(n\),  
> \[
> |\mu_n(x)|\le n^A.
> \]

It would imply \(a(n)\le n^{A+2}\) by (9). The distinguishable-part involution proves this in an explicit class, but supplies no cancellation mechanism once the marked part can no longer be identified from a coarsening. Neither that missing cancellation argument nor a general reduction avoiding the divisor-count size increase is supplied here.
---

Copy prepared for publication: internal file paths were replaced by neutral descriptions (line numbers are unchanged); the mathematical text is unchanged. Not refereed by any human.
