PROVED: For coprime \(p,q\ge2\), a residue transform of the upper Möbius values is exactly \(x+y+w-x^q-y^p\). Bounded part multiplicity also gives a subexponential bound. The uniform exponential conjecture remains unproved.

## Executive summary

- **PROVED:** An explicit descending closure operator gives the generating-function identity
  \[
  \sum_{\lambda:\,\lambda_i\in\langle p,q\rangle}
  \mu(\lambda)x^{R(\lambda)}y^{S(\lambda)}w^{T(\lambda)}
  =x+y+w-x^q-y^p.
  \]
  The statistics \(R,S,T\) are defined below.
- **PROVED:** Membership in \([(p^a,q^b),(pa+qb)]\) is characterized by two residue inequalities.
- **PROVED:** For \(p\nmid q\), \(\mu(p^a,q)=(-1)^a\).
- **PROVED:** If \(z\) has \(\ell\ge2\) parts, then
  \[
  |\mu(z)|\le\frac{\ell!(\ell-1)!}{2}.
  \]
  Consequently, bounded multiplicities imply \(\log\max(1,|\mu(z)|)=O(\sqrt n\log n)\), without any genericity assumption.
- **NUMERICAL:** Computed every partition for \(1\le n\le30\): 28,628 partitions. At \(n=30\), the maximum is \(22,529,406\); excluding parts \(1\), it is \(899\).
- **NUMERICAL:** Independent bin-packing checks verified every ordered pair for \(n\le14\), and independently recomputed three relevant counterexamples.
- **NUMERICAL:** A naive fixed-point average fails even without arithmetic collisions: for \(z=(3^5,4^2)\), the actual value is \(4\), whereas the average over \(S_5\times S_2\) is \(3\).
- **CONJECTURE / REMAINING GAP:** The closure identities control signed sums over fibers, not individual coefficients. I do not obtain a uniform exponential bound even for \((2^a,3^b)\) with both multiplicities unrestricted. Section 8 states a concrete sufficient cancellation lemma.

## 1. Definitions and the basic recurrence

Write \(\lambda\preceq\nu\) when \(\nu\) is obtained by merging parts of \(\lambda\). Throughout,
\[
\mu(\lambda)=\mu_{P_{|\lambda|}}(\lambda,(|\lambda|)).
\]

The defining upper recurrence is
\[
\mu((n))=1,\qquad
\mu(\lambda)=-\sum_{\nu\succ\lambda}\mu(\nu)
\quad(\lambda\ne(n)).
\tag{1}
\]

Each coarsening is counted once, regardless of how many packings produce it. This distinction matters both computationally and in proposed generating-function formulas.

All formal series below omit the empty partition.

## 2. A closure-operator identity

**PROVED — Lemma 1.** Let \(P\) be a finite poset with maximum \(1\), and let \(f:P\to P\) satisfy
\[
f(x)\le x,\qquad f(f(x))=f(x),
\]
with \(f\) order preserving. Put \(Q=f(P)\). For \(u\in Q\), define
\[
A(u)=\sum_{\substack{x\in P\\f(x)=u}}\mu_P(x,1).
\]
Then
\[
A(u)=
\begin{cases}
0,&1\notin Q,\\
\mu_Q(u,1),&1\in Q.
\end{cases}
\tag{2}
\]

**Proof.** If \(u\in Q\), then
\[
u\le f(x)\iff u\le x.
\]
The forward implication follows from \(f(x)\le x\). For the reverse implication, apply \(f\) to \(u\le x\) and use \(f(u)=u\). Therefore
\[
\sum_{\substack{v\in Q\\u\le v}}A(v)
=\sum_{\substack{x\in P\\u\le x}}\mu_P(x,1)
=\mathbf1_{\{u=1\}}.
\]
If \(1\notin Q\), these are homogeneous triangular equations and give \(A=0\). Otherwise they are precisely the equations defining \(\mu_Q(u,1)\). \(\square\)

This lemma will produce exact cancellations without assuming shellability or a product decomposition of intervals.

## 3. Two-generator residue normalization

Fix coprime integers \(p,q\ge2\), and let
\[
S=\{pi+qj:i,j\ge0\}.
\]

For an integer \(k\), define the unique residues
\[
0\le r(k)<q,\qquad pr(k)\equiv k\pmod q,
\]
\[
0\le s(k)<p,\qquad qs(k)\equiv k\pmod p,
\]
and set
\[
t(k)=\frac{k-pr(k)-qs(k)}{pq}.
\tag{3}
\]

The numerator is divisible by both \(p\) and \(q\), so \(t(k)\) is an integer.

### 3.1 Representations of one bin

**PROVED — Lemma 2.** We have \(k\in S\) if and only if \(t(k)\ge0\). When this holds, all nonnegative solutions of \(pi+qj=k\) are
\[
i=r(k)+qu,\qquad j=s(k)+pv,\qquad
u,v\ge0,\quad u+v=t(k).
\tag{4}
\]

**Proof.** Any solution has \(i\equiv r(k)\pmod q\) and \(j\equiv s(k)\pmod p\). Since the residues lie in their specified ranges, nonnegative \(i,j\) force \(u,v\ge0\). Substitution gives \(u+v=t(k)\). Conversely, every pair in (4) gives a nonnegative solution. \(\square\)

For a partition \(\lambda\) whose parts lie in \(S\), define
\[
R(\lambda)=\sum_i r(\lambda_i),\quad
S(\lambda)=\sum_i s(\lambda_i),\quad
T(\lambda)=\sum_i t(\lambda_i).
\tag{5}
\]
Here \(S(\lambda)\) is a statistic; the unadorned \(S\) denotes the semigroup.

### 3.2 Exact packing criterion

**PROVED — Theorem 3.** Suppose \(|\lambda|=pa+qb\). Then
\[
(p^a,q^b)\preceq\lambda
\]
if and only if every part of \(\lambda\) belongs to \(S\) and
\[
R(\lambda)\le a,\qquad S(\lambda)\le b.
\tag{6}
\]

**Proof.** Necessity follows by applying (4) to every bin.

Conversely, write \(R=R(\lambda)\), \(S'=S(\lambda)\), and \(T=T(\lambda)\). The weight identity gives
\[
p(a-R)+q(b-S')=pqT.
\]
Consequently,
\[
a-R=qU,\qquad b-S'=pV
\]
for nonnegative integers \(U,V\), and \(U+V=T\).

Choose integers \(0\le u_i\le t(\lambda_i)\) with \(\sum_i u_i=U\). Such a choice exists because the possible sums of these integer intervals fill every integer from \(0\) to \(T\). Set \(v_i=t(\lambda_i)-u_i\) and apply (4) separately to each bin. This uses exactly \(a\) copies of \(p\) and \(b\) copies of \(q\). \(\square\)

A common divisor of the original two part sizes can first be divided out: scaling every part preserves the refinement interval.

### 3.3 The normalization preserves order

Define
\[
f(\lambda)=
\bigl(p^{R(\lambda)},q^{S(\lambda)},(pq)^{T(\lambda)}\bigr).
\tag{7}
\]

**PROVED — Lemma 4.** On partitions with parts in \(S\), the map \(f\) is a descending closure operator.

**Proof.**

1. Equation (3) expresses each part as a sum of \(p\)'s, \(q\)'s, and \(pq\)'s. Hence \(f(\lambda)\preceq\lambda\).
2. The three parts \(p,q,pq\) are fixed by this expansion, so \(f^2=f\).
3. It remains to check one merge \(k,l\mapsto k+l\). There are carries \(\epsilon,\delta\in\{0,1\}\) such that
   \[
   r(k)+r(l)=r(k+l)+q\epsilon,
   \]
   \[
   s(k)+s(l)=s(k+l)+p\delta.
   \]
   Comparing weights gives
   \[
   t(k+l)=t(k)+t(l)+\epsilon+\delta.
   \]
   Thus the normalized merge is performed by replacing \(q\) copies of \(p\) by one \(pq\) when \(\epsilon=1\), and \(p\) copies of \(q\) by one \(pq\) when \(\delta=1\). It is a valid coarsening.

Every coarsening is a sequence of binary merges, proving monotonicity. \(\square\)

### 3.4 The polynomial transform

**PROVED — Theorem 5.** With degrees \(\deg x=p\), \(\deg y=q\), and \(\deg w=pq\),
\[
\boxed{
\sum_{\lambda:\,\lambda_i\in S\setminus\{0\}}
\mu(\lambda)x^{R(\lambda)}y^{S(\lambda)}w^{T(\lambda)}
=x+y+w-x^q-y^p.
}
\tag{8}
\]

**Proof.** Fix a weight \(n\), and let \(P\) consist of partitions of \(n\) with parts in \(S\). This is closed under coarsening. Therefore its upper intervals, and their Möbius values, agree with those in \(P_n\).

The fixed points of \(f\) are exactly the partitions into parts \(p,q,pq\). The maximum \((n)\) is fixed only for
\[
n=p,\ q,\ pq.
\]

For every other weight, Lemma 1 says that the sum of \(\mu\) over each normalization fiber is zero.

At weight \(p\), the fixed-point poset consists only of \((p)\), giving \(x\); similarly weight \(q\) gives \(y\).

At weight \(pq\), the fixed-point poset consists exactly of
\[
(p^q),\qquad(q^p),\qquad(pq),
\]
with the first two below the third. Indeed, \(pa+qb=pq\) forces either \((a,b)=(q,0)\) or \((0,p)\). Its upper Möbius values are \(-1,-1,1\), giving
\[
-x^q-y^p+w.
\]
Combining the weights proves (8). \(\square\)

### 3.5 What this gives for \((2^a,3^b)\)

For \(p=2,q=3\),
\[
r(k)=2k\bmod3,\qquad s(k)=k\bmod2,\qquad
t(k)=\frac{k-2r(k)-3s(k)}6.
\]
The parts with \(t(k)=0\) are exactly
\[
2,3,4,5,7.
\]

Taking the coefficient of \(w^0\) in (8) gives the explicit identity
\[
\boxed{
\sum_{\substack{a,b,c,d,e\ge0\\a+b+c+d+e>0}}
\mu(2^a,3^b,4^c,5^d,7^e)
x^{a+2c+d+2e}y^{b+d+e}
=x+y-x^3-y^2.
}
\tag{9}
\]

In particular, for \(a,b\ge1\),
\[
\mu(2^a,3^b)=-
\sum_{\substack{c,d,e\ge0,\ c+d+e>0\\
2c+d+2e\le a,\ d+e\le b}}
\mu\!\left(
2^{a-2c-d-2e},
3^{b-d-e},
4^c,5^d,7^e
\right).
\tag{10}
\]

Every partition on the right has fewer parts than the original one. However, (10) introduces additional part sizes and does not close as a recurrence for the two-type family alone.

## 4. A transform applying to all partitions

**PROVED — Theorem 6.** For every integer \(b\ge2\),
\[
\boxed{
\sum_\lambda \mu(\lambda)
u^{\sum_i(\lambda_i\bmod b)}
v^{\sum_i\lfloor\lambda_i/b\rfloor}
=u+v-u^b.
}
\tag{11}
\]

**Proof.** Replace every part \(k\) by \(k\bmod b\) copies of \(1\) and \(\lfloor k/b\rfloor\) copies of \(b\). This is descending and idempotent. Under a merge, the only change in the normalized partition is a possible carry merging \(b\) ones into one \(b\), so the map preserves order.

Its fixed points are partitions into \(1\)'s and \(b\)'s. The maximum is fixed only at weights \(1\) and \(b\). At weight \(1\) it contributes \(u\); at weight \(b\), the fixed-point poset is the two-element chain
\[
(1^b)\prec(b),
\]
contributing \(v-u^b\). Apply Lemma 1. \(\square\)

Thus the requested infinite-variable series does admit explicit polynomial specializations. These are signed aggregation identities, not an identification of the original series with an ordinary or plethystic logarithm.

## 5. Bounds and an exact special family

### 5.1 A general chain bound

**PROVED — Theorem 7.** If \(z\) has \(\ell\ge2\) parts, then
\[
|\mu(z)|\le \frac{\ell!(\ell-1)!}{2}.
\tag{12}
\]

**Proof.** The Möbius value is the alternating sum over strict chains from \(z\) to the maximum. Its absolute value is therefore at most their number.

Temporarily label the \(\ell\) original parts. Every saturated chain in the integer-partition interval lifts to a saturated chain of the labelled partition lattice: at each step, choose two current labelled blocks whose sums realize the prescribed merge.

The labelled lattice has
\[
\prod_{k=2}^{\ell}\binom{k}{2}
=\frac{\ell!(\ell-1)!}{2^{\ell-1}}
\]
saturated chains.

Every strict chain extends to a saturated chain, and a saturated chain has \(\ell-2\) internal elements. Consequently the number of strict chains is at most
\[
2^{\ell-2}\frac{\ell!(\ell-1)!}{2^{\ell-1}},
\]
which is (12). \(\square\)

This is an elementary benchmark, not a resolution of the difficult multiplicity regime.

**PROVED — Corollary 8.** If no part occurs more than \(M\) times, then
\[
\ell(\ell+1)\le2Mn,
\]
and hence
\[
\log\max(1,|\mu(z)|)
=O\!\left(\sqrt{Mn}\log(Mn+2)\right).
\tag{13}
\]
For fixed \(M\), this is \(o(n)\).

**Proof.** In increasing order, the \(i\)-th part is at least \(\lceil i/M\rceil\), so
\[
n\ge\sum_{i=1}^{\ell}\frac{i}{M}
=\frac{\ell(\ell+1)}{2M}.
\]
Combine this with (12) and \(\ell!\le\ell^\ell\). \(\square\)

In particular, the distinct-parts case has a subexponential bound even when subset sums collide.

### 5.2 One nondivisible exceptional part

**PROVED — Theorem 9.** If \(p\nmid q\), then for every \(a\ge0\),
\[
\mu(p^a,q)=(-1)^a.
\tag{14}
\]

**Proof.** The cases \(a=0,1\) are immediate. For \(a\ge2\), the two atoms above
\[
z=(p^a,q)
\]
are
\[
A=(p^{a-2},2p,q),\qquad
B=(p^{a-1},p+q).
\]

Every strict coarsening of \(z\) is above \(A\) or \(B\). In every coarsening, exactly one part is not divisible by \(p\); it is the bin containing \(q\). Thus this bin is identifiable from the resulting integer partition.

It follows that \(B\not\succeq A\), but every strict coarsening of \(B\) is above \(A\): a further merge either combines two remaining \(p\)'s or puts a second original \(p\) into the exceptional bin. Therefore
\[
\uparrow A\cap\uparrow B=\uparrow B\setminus\{B\}.
\]

Both \(A\) and \(B\) lie strictly below the maximum. Inclusion–exclusion and (1) give
\[
\mu(z)
=\sum_{y\in\uparrow A\cap\uparrow B}\mu(y)
=-\mu(B).
\]
Now \(p\nmid(p+q)\), so induction gives (14). \(\square\)

## 6. Obstacles to the proposed shortcuts

### 6.1 Arithmetic identification is more than permutation of equal parts

For \(z=(1,2,3,4,5)\), the equal-part symmetry group is trivial. Nevertheless, the two different set partitions
\[
\{3\}\mid\{1,4\}\mid\{2,5\},
\qquad
\{1,2\}\mid\{5\}\mid\{3,4\}
\]
both produce the integer partition \((3,5,7)\).

Thus the map from the labelled partition lattice to the upper interval is not injective.

**NUMERICAL — exact arithmetic.** Direct enumeration gives:

| Number of parts of \(y\) | Number of \(y\succeq z\) | \(\sum\mu(y)\) |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 7 | \(-7\) |
| 3 | 17 | 28 |
| 4 | 10 | \(-48\) |
| 5 | 1 | 26 |

Hence
\[
\mu(1,2,3,4,5)=26,
\]
whereas \(\mu_{\Pi_5}(\hat0,\hat1)=24\).

The 36-element interval was also recomputed using direct bin assignments, independently of the merge-generated order.

### 6.2 Fixed-point averaging can fail even without arithmetic identification

Consider
\[
z=(3^5,4^2),\qquad G=S_5\times S_2.
\]

Here sums determine submultisets uniquely. Indeed,
\[
3i+4j=3i'+4j',\qquad 0\le j,j'\le2
\]
forces \(j=j'\), then \(i=i'\). Consequently this interval really is the multiset-partition quotient \(\Pi_7/G\).

**NUMERICAL — exact arithmetic.** Its rank aggregates are:

| Number of blocks | Number of elements | Sum of upper Möbius values |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 8 | \(-8\) |
| 3 | 15 | 25 |
| 4 | 12 | \(-40\) |
| 5 | 7 | 36 |
| 6 | 3 | \(-18\) |
| 7 | 1 | 4 |

Thus
\[
\mu_{\Pi_7/G}(\hat0,\hat1)=4.
\]

Enumerating the \(7\cdot2=14\) conjugacy-class pairs in \(S_5\times S_2\) gives fixed-poset Möbius value \(720\) for the identity and \(0\) for every other class. Therefore
\[
\frac1{|G|}\sum_{g\in G}\mu_{\Pi_7^g}(\hat0,\hat1)
=\frac{720}{240}=3\ne4.
\tag{15}
\]

The structural reason is that Burnside counts **orbits of chains**. Different chain orbits can have the same sequence of vertex orbits. Thus the quotient of an order complex need not be the order complex of the quotient poset.

### 6.3 Blockwise multiplicativity already fails at weight four

**PROVED.** The interval
\[
[(1,1,1,1),(2,2)]
\]
is the three-element chain
\[
(1,1,1,1)\prec(2,1,1)\prec(2,2),
\]
so its endpoint Möbius value is zero. But
\[
\mu_{P_2}((1,1),(2))^2=1.
\]

Therefore a standard exponential-formula argument based on independent factors for the final blocks does not apply to the ordinary incidence function.

### 6.4 Rank-sign positivity fails in the computed range

**NUMERICAL — exact arithmetic.**
\[
\mu(1^6,2^2,3^4)=148.
\]
This partition has twelve parts, so
\[
(-1)^{12-1}\mu(1^6,2^2,3^4)=-148<0.
\]
Its 691-element upper interval was independently recomputed by direct bin assignments.

Thus replacing \(\mu(z)\) by \((-1)^{\ell(z)-1}\mu(z)\) does not produce universally nonnegative coefficients.

## 7. Computation from the definition

The main program:

1. Generates all partitions of \(n\).
2. Orders them by increasing number of parts.
3. Generates every distinct binary merge.
4. Forms each full upper set as a union of already computed upper sets.
5. Applies (1), using arbitrary-precision integers.

Deduplication occurs before summation.

Let
\[
M_n=\max_{\lambda\vdash n}|\mu(\lambda)|,\qquad
M_n^{\ge2}=\max_{\substack{\lambda\vdash n\\\lambda_i\ge2}}|\mu(\lambda)|.
\]

**NUMERICAL — exhaustive for the stated range.**

| \(n\) | \(p(n)\) | \(M_n\) | \(M_n^{\ge2}\) |
|---:|---:|---:|---:|
| 1 | 1 | 1 | — |
| 2 | 2 | 1 | 1 |
| 3 | 3 | 1 | 1 |
| 4 | 5 | 1 | 1 |
| 5 | 7 | 1 | 1 |
| 6 | 11 | 2 | 1 |
| 7 | 15 | 3 | 1 |
| 8 | 22 | 4 | 1 |
| 9 | 30 | 7 | 2 |
| 10 | 42 | 12 | 2 |
| 11 | 56 | 21 | 3 |
| 12 | 77 | 34 | 3 |
| 13 | 101 | 56 | 4 |
| 14 | 135 | 101 | 6 |
| 15 | 176 | 185 | 6 |
| 16 | 231 | 311 | 13 |
| 17 | 297 | 501 | 12 |
| 18 | 385 | 845 | 22 |
| 19 | 490 | 1,313 | 31 |
| 20 | 627 | 1,908 | 35 |
| 21 | 792 | 2,420 | 63 |
| 22 | 1,002 | 3,450 | 64 |
| 23 | 1,255 | 17,212 | 111 |
| 24 | 1,575 | 55,472 | 133 |
| 25 | 1,958 | 180,410 | 195 |
| 26 | 2,436 | 514,410 | 251 |
| 27 | 3,010 | 1,384,500 | 376 |
| 28 | 3,718 | 3,455,047 | 429 |
| 29 | 4,565 | 8,700,996 | 650 |
| 30 | 5,604 | 22,529,406 | 899 |

At \(n=30\), maximizing examples are
\[
\mu(1^{12},2^6,3^2)=22,529,406,
\]
\[
\mu(2^3,3^3,4,5,6)=899.
\]

Within the difficult two-type family, the maximum through weight \(30\) is
\[
|\mu(2^9,3^4)|=91.
\]

Validation performed:

- Direct bin-assignment comparison for **all 41,073 ordered pairs** of partitions with equal weight \(1\le n\le14\).
- **481,921** comparisons of Theorem 3 against merge reachability, with coprime \(2\le p<q\), \(p\le7\), \(q\le8\), positive multiplicities, and weight at most \(30\).
- **730** checks of Theorem 9 through weight \(30\).
- All coefficient identities through weight \(30\) for the **14** tested two-generator transforms.
- All coefficient identities through weight \(30\) for **29** base transforms, \(2\le b\le30\).
- Independent bin-assignment recomputation of the three intervals in Sections 6.1, 6.2, and 6.4.

The working folder contains:

- `compute.py`, `results.json`, `computation.log`;
- `checks.py`, `checks.log`;
- `transforms.py`, `transforms.log`.

Reproduction commands, from that folder:

```sh
python3 compute.py > computation.log
python3 checks.py > checks.log
python3 transforms.py > transforms.log
```

All three scripts completed successfully. The attempted `nice -n 15` priority change was refused; the computation proceeded at ordinary priority, as permitted by the request.

## 8. Exact remaining gap and a sufficient target

### 8.1 Where the residue-transform argument stops

The unsupported step would be:

> “The transformed series is a small polynomial, so its original coefficients are exponentially bounded.”

This inference is false without additional information: the substitution is not injective and permits cancellation.

For example, under the two-generator transform for \(2,3\),
\[
X_4\longmapsto x^2,\qquad X_2^2\longmapsto x^2.
\]
Thus \(X_4-X_2^2\) is invisible to the transform. Multiplying this kernel element by an arbitrary scalar leaves the transformed series unchanged while changing individual coefficients arbitrarily.

Equation (10) is consequently an exact identity, but taking absolute values does not yield a closed majorant for \(\mu(2^a,3^b)\). The missing ingredient is control of individual values within the normalization fibers.

### 8.2 A concrete sufficient cancellation lemma

For a partition \(z\) of length \(\ell\), with multiplicities \(m_j\), define
\[
B(z)=C_{\ell-1}\frac{\ell!}{\prod_jm_j!},
\tag{16}
\]
where \(C_k\) is the \(k\)-th Catalan number. This counts plane full binary trees whose leaf labels, read from left to right, form a permutation of the multiset \(z\).

**CONJECTURE — sufficient stronger bound.**
\[
|\mu(z)|\le B(z).
\tag{17}
\]

A concrete combinatorial statement sufficient for (17) is:

> The strict chains from \(z\) to the maximum admit a sign-reversing matching, pairing chains that differ by one intermediate partition, whose unmatched chains inject into the trees counted by \(B(z)\).

Every chain has a compatible binary merge tree, but that fact alone does **not** supply the matching: many chains can have the same compatible tree. I did not establish the required cancellation.

**PROVED — conditional implication.** Statement (17) would prove the requested conjecture with \(D=5\).

Indeed, the number of distinct orderings of the parts of \(z\) is at most the number of compositions of \(n\) into \(\ell\) parts. Therefore
\[
B(z)
\le C_{\ell-1}\binom{n-1}{\ell-1}
\le4^{\ell-1}\binom{n-1}{\ell-1}
\le\sum_{j=0}^{n-1}4^j\binom{n-1}{j}
=5^{n-1}.
\tag{18}
\]

**NUMERICAL:** Inequality (17) holds for all 28,628 partitions computed through weight \(30\). This is finite evidence only.

## 9. Literature and scope

The searches were conducted on **2026-12-06 JST**. They included:

| Source | Search |
|---|---|
| General literature | `integer partition poset Möbius`; `integer partitions refinement order Möbius function exponential bound` |
| OEIS | `"Möbius" "integer partitions" "bound" site:oeis.org`, and a search using the initial maximum values |
| arXiv | `site:arxiv.org "partitions of an integer" "Möbius"` |
| TrureTuring | `site:github.com/the-omega-institute/trureturing "partition" "Möbius"` |
| Left to Solve PRs | `site:github.com/lefttosolve2/open-math-agents/pull "Möbius" "partition"` |

The relevant literature located includes Ziegler’s *On the poset of partitions of an integer*, JCTA 42 (1986), 215–222. [Author’s bibliography](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Publikationen_old/on_the_poset_of_partitions_of_an_integer/index.html)

Hersh and Kleinberg explicitly distinguish the ordinary Möbius function from a multiplicative deformation \(\mu'\). Their formulas for the deformation therefore cannot simply be substituted into this problem. [*A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*](https://pages.uoregon.edu/plhersh/muquestions.pdf)

These were limited web-index searches, not exhaustive repository or PR audits. I make **no novelty claim** for the proved identities or special cases.

The prohibited local research materials were not read. No MathOverflow page was opened and no Stack Exchange API was used; an initial general search returned unsolicited MathOverflow snippets, after which searches excluded those domains.

**Final status:** the polynomial transform identities, packing criterion, special-family formula, and bounded-multiplicity bounds are proved above. The requested uniform bound for unrestricted multiplicities remains unresolved.