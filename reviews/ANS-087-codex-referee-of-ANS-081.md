VERDICT: no error found

All seven claims marked **PROVED** in ANS-081 are correct under their stated hypotheses. No mathematical repair is required. Fresh computations from the integer-partition coarsening definition confirm the requested identities and bounds, including arithmetic collisions and repeated exceptional values.

## 1. Verdict table

Line references below refer to `ANS-081.md`.

| Location | Quoted claim or formula | Verdict | Reason |
|---|---|---|---|
| Lines 38–45, (1.2) | “both upper-set sums being subtracted are zero” | **CORRECT** | Both starting elements are strictly below the top. |
| Lines 51–130, Theorem 2.1 | \(\sum_{t=0}^{\min(a,b)}\mu(r^{a-t},s^{b-t},(r+s)^t)=0\) | **CORRECT** | The upper-set intersection and survivor classification hold despite arithmetic collisions. Boundary multiplicities are handled correctly. |
| Lines 65–103, (2.2) | \(U(A)\cap U(B)=U(C)\) | **CORRECT** | The representation-rigidity argument forces both monochromatic pairs to occur in a single representation. |
| Lines 150–164, Proposition 3.1 | “\(a<S\quad\text{or}\quad b<R\)” | **CORRECT** | This makes the block-sum map injective on the relevant rectangle and makes it reflect coarsening. |
| Lines 178–215, Theorem 4.1 | “set of distinct resulting integer partitions” and (4.3) | **CORRECT** | Deduplication and exclusion of every endpoint above \(A\) give exactly the surviving upper set. |
| Lines 219–245, (4.5) | \([u_1\cdots u_jwv^{m-2}]K_z>0\) | **CORRECT** | Coefficient positivity is exactly the required assignment test, including coincident exceptional occurrences. |
| Lines 249–258 | “a terminating recursion within the class” | **CORRECT** | Strict candidates have fewer parts; normalization cannot increase the exceptional count. |
| Lines 264–277, (5.1) | \(\lvert\mu(z)\rvert\le N!(N-1)!\) | **CORRECT** | Integer-coarsening chains lift to labeled set-partition chains. The stated chain count is a valid overestimate. |
| Lines 281–335, Theorem 5.1 | \(\lvert\mu(z)\rvert\le[J(J+1)]^{\ell(z)-1}\) | **CORRECT** | The weighted candidate count is strictly below one after removing the original endpoint. |
| Lines 344–400, Theorem 5.2 | “For every \(c>\rho_j\)” | **CORRECT** | The explicit constants close induction on exceptional count and repeated multiplicity. This proves an upper growth rate, not equality. |
| Lines 406–423, pointed residue lemma | \(\mu(z)=(-1)^M M!/\prod_i c_i!\) | **CORRECT** | The residue identifies the marked block uniquely; the proposed weights cancel separately in each fiber. |
| Lines 427–464, (6.2)–(6.3) | “\((1+x+y)^{-j}\)” | **CORRECT** | The coefficient formula follows from the pointed lemma, with the stated residue and nonoverlap conditions. |
| Lines 474–514, (7.1)–(7.3) | “\(C_d\ge d-1\)” | **CORRECT** | The balanced multinomial family has length-root limit \(d-1\), even with a fixed-size-set prefactor. |
| Lines 520–528, (7.4) | “\(D\ge4^{1/5}\)” | **CORRECT** | The same family with \(d=5\) has mass-root limit \(4^{1/5}\). |
| Lines 535–554 | “a constant insertion factor fails” | **CORRECT** | Both the zero-value example and the powers-of-two family establish the stated obstructions. |
| Lines 680–739 | Failure of (9.2); conditional implications of (9.3) | **CORRECT** | The positive majorant diverges for fixed \(C\). The ordering estimate would imply the claimed bounds, but remains explicitly conjectural. |

## 2. Proof details and interpretation of the hypotheses

### 2.1. Two-size cancellation, including \(s=2r\)

**PROVED.** Assume \(r<s\), and write
\[
r=gR,\qquad s=gS,\qquad \gcd(R,S)=1.
\]
Then \(S\ge2\).

A representation of an endpoint \(z=(z_1,\ldots,z_k)\) has
\[
z_i=ru_i+sv_i,\qquad \sum_i u_i=a,\qquad \sum_i v_i=b.
\]
If one representation satisfies \(u_i\in\{0,1\}\) throughout, any alternative satisfies
\[
u_i'-u_i=S q_i.
\]
Nonnegativity of \(u_i'\), together with \(S\ge2\), forces \(q_i\ge0\). The fixed total of the \(u_i\)'s forces every \(q_i=0\), and then every \(v_i'=v_i\). Thus this representation is unique.

For \(a,b\ge2\), let \(A,B,C\) be the partitions defined at lines 68–71. If \(z\) lies above both \(A\) and \(B\), choose a representation witnessing the \(ss\)-merge. That representation must also contain an \(rr\)-pair: otherwise the uniqueness argument would rule out every representation witnessing \(A\). The two pairs use disjoint original occurrences, even when they lie in the same final block. Hence
\[
U(A)\cap U(B)=U(C).
\]

The endpoints outside both upper sets have only singleton \(r\)-blocks, singleton \(s\)-blocks, and mixed \((r+s)\)-blocks. Conversely, each such endpoint has the unique representation just described. Therefore the survivor set is precisely
\[
\left\{(r^{a-t},s^{b-t},(r+s)^t):0\le t\le\min(a,b)\right\}.
\]
These endpoints are distinct, since their lengths are \(a+b-t\).

All four upper-set sums vanish. Inclusion–exclusion proves the cancellation identity. When exactly one multiplicity is one, subtract the single available monochromatic-merge upper set. When both are one, the identity is \(-1+1=0\).

Nothing here requires \(r,s,r+s\) to avoid multiplicative relations. In particular, \(s=2r\) is covered: then \(S=2\), which is sufficient for the rigidity argument.

**NUMERICAL examples:**
\[
\mu(1^2,2^2)+\mu(1,2,3)+\mu(3^2)
=-1+2-1=0.
\]
Arithmetic collisions nevertheless affect individual values:
\[
\mu(2^3,3^3)=-3,\qquad \mu(2^3,4^3)=-4.
\]

The condition \(r\ne s\) cannot simply be dropped. Outside the hypotheses, \(r=s=2,\ a=2,\ b=1\) gives
\[
\mu(2^3)+\mu(2,4)=0-1=-1.
\]

### 2.2. Survivor recursion and coincident exceptional parts

**PROVED.** For
\[
x=(p_1,\ldots,p_j,s^m),\qquad m\ge2,
\]
merge two original \(s\)-occurrences to obtain \(A\). A surviving endpoint cannot have any representation that puts two original \(s\)'s in one block.

Consequently, every block containing exceptional occurrences consists of a nonempty group of them and at most one original \(s\). Every other block is a singleton \(s\). These are exactly the candidates in (4.2).

Two qualifications are essential and are correctly included in ANS-081:

1. Different labeled groupings can produce the same integer partition, which must be counted once.
2. A candidate produced without a forbidden pair can still admit another representation containing that pair. Such a candidate must be excluded.

The coefficient test (4.5) detects precisely the second situation. The \(u_i\)'s distinguish exceptional occurrences even when their numerical values coincide. The exponent of \(w\) selects the single \(2s\)-part, and the exponent of \(v\) allocates the remaining \(m-2\) copies of \(s\).

A candidate with \(l\) exceptional blocks and \(t\) attached \(s\)'s has
\[
\ell(z)=l+m-t.
\]
Except for the original representation \(l=j,t=0\), this is smaller than \(j+m\). If \(h\) exceptional blocks sum to \(s\), normalization gives
\[
j'=l-h,\qquad m'=m-t+h.
\]
Thus the class is closed and recursion terminates.

**Interpretation of “exceptional.”**

- Exceptional parts may coincide with one another.
- For the bound, an initially designated exceptional part may also equal \(s\): absorb it into the repeated multiplicity. The number of remaining exceptions decreases.
- The recursion is written in normalized form \(p_i\ne s\).
- Closure does not mean finitely many states: exceptional values can grow.

### 2.3. Uniform bound without a prefactor

**PROVED.** First, every chain of integer coarsenings lifts to a chain of set partitions of the \(N\) labeled original occurrences. The latter lattice has
\[
\prod_{k=2}^N\binom{k}{2}
=\frac{N!(N-1)!}{2^{N-1}}
\]
maximal chains. Counting subchains gives
\[
|\mu(z)|\le N!(N-1)!.
\]

Set \(C=J(J+1)\). Pure repeated partitions have values \(1,-1,0,\ldots\). For repeated multiplicity zero or one, \(N\le J+1\), so
\[
N!(N-1)!=\prod_{k=2}^N k(k-1)\le C^{N-1}.
\]

For \(m\ge2\), a candidate with \(l\) blocks and \(t\) bumps loses \(j-l+t\) parts. Induction on length gives
\[
|\mu(x)|
\le C^{N-1}
\left[
\sum_{l=1}^j S(j,l)C^{-(j-l)}(1+C^{-1})^l-1
\right].
\]
The subtraction is valid because the original endpoint has exactly one candidate representation of unchanged length.

Encoding every block as a star rooted at its least label proves
\[
S(j,l)\le \binom{\binom j2}{j-l}.
\]
Hence
\[
\sum_lS(j,l)C^{-(j-l)}(1+C^{-1})^l
\le(1+C^{-1})^{j+\binom j2}
\le e^{1/2}<2.
\]
The bracket is therefore less than one, closing the induction.

This proves the bound for arbitrary positive sizes, including all coincidences discussed above. Choosing the less frequent size as the exceptional occurrences gives (5.4).

### 2.4. Growth-rate bound

**PROVED.** For normalized exceptions, candidates with \(l=j\) have no exceptional merges. Every strict candidate then has at least one bump, and the repeated multiplicity decreases. Their geometric majorant is
\[
q_j(c)=\sum_{t=1}^j\binom jt c^{-t}
=(1+c^{-1})^j-1.
\]
Thus \(q_j(c)<1\) precisely when
\[
c>\rho_j=\frac1{2^{1/j}-1}.
\]

Candidates with \(l<j\) have fewer exceptional parts after normalization, even if the repeated multiplicity increases. Their total is bounded by \(c^mR_j\), with exactly the \(R_j\) in (5.7). The choice
\[
A_j\ge (j+1)!j!,
\qquad
A_j(1-q_j)\ge R_j
\]
handles the initial multiplicities and closes induction.

In particular,
\[
\limsup_{m\to\infty}
\left(
\sup_{\substack{s,p_i>0\\p_i\ne s}}
|\mu(p_1,\ldots,p_j,s^m)|
\right)^{1/m}
\le\rho_j.
\]
This is an upper bound, not a claim that \(\rho_j\) is attained. The first three values are approximately
\[
1,\qquad 2.4142135624,\qquad 3.8473221019.
\]
The stated convergence disk follows by choosing \(\rho_j<c<1/|t|\). Also,
\[
2^{1/j}-1\sim\frac{\log2}{j},
\]
which proves the claimed asymptotic for \(\rho_j\).

If one allows unnormalized exceptional lists containing copies of \(s\), absorbing at most \(j\) such copies only changes the uniform prefactor. For example, one may use
\[
\max_{0\le h\le j} c^h A_{j-h}(c).
\]
The growth-rate conclusion is unchanged.

### 2.5. Pointed residue formula and rational generating functions

**PROVED.** Let \(p\) be the unique part not divisible by an integer \(q\ge2\). Every coarsening has exactly one nondivisible block. Subtracting \(p\) from it, and deleting a zero remainder, produces a coarsening of the divisible subpartition.

For such an unmarked coarsening with multiplicities \(d_i\) and \(k=\sum_i d_i\), the fiber consists of leaving \(p\) separate or attaching it to one occurrence of each distinct size. The proposed weights sum to
\[
(-1)^k\frac{k!}{\prod_i d_i!}
+
(-1)^{k-1}\sum_i
\frac{(k-1)!}{(d_i-1)!\prod_{\nu\ne i}d_\nu!}
=0,
\]
because \(\sum_i d_i=k\). Together with the singleton value, this proves the pointed formula by Möbius recursion. The modulus need not be prime.

For (6.3), the coefficient is therefore
\[
\mu(p_1,\ldots,p_j,r^a,s^b)
=
(-1)^{a+b+j-1}
\frac{(a+b+j-1)!}{a!\,b!\prod_i e_i!}.
\]
Since
\[
[x^ay^b](1+x+y)^{-j}
=
(-1)^{a+b}
\frac{(a+b+j-1)!}{(j-1)!\,a!\,b!},
\]
the claimed rational generating function follows.

The hypotheses matter:

- \(r\ne s\).
- Both \(r,s\) are divisible by \(q\).
- Exactly one fixed exceptional occurrence is not divisible by \(q\).
- The other fixed exceptional sizes avoid \(r,s\).
- Those other fixed exceptional parts may coincide with one another; the factors \(e_i!\) account for this.

For example,
\[
\sum_{a,b\ge0}\mu(3,6,6,2^a,4^b)x^ay^b
=(1+x+y)^{-3}.
\]
The computed coefficient at \(a=b=1\) is
\[
\mu(2,3,4,6,6)=12.
\]

The freedom to absorb exceptions equal to \(s\) in the **bound** must not be confused with the nonoverlap hypothesis of this **generating-function formula**. Dropping that hypothesis changes the coefficients. With fixed parts \((3,2)\) and repeated sizes \(2,4\), the incorrectly applied formula would predict coefficient \(2\) at \(x\), whereas
\[
\mu(3,2^2)=1.
\]
Likewise, allowing two nondivisible exceptions can invalidate the formula:
\[
\mu(1,1,2,4)=-3,
\]
rather than the \(-6\) predicted by incorrectly using the \(j=2\) formula.

### 2.6. Lower bounds on \(C_d\) and \(D\)

**PROVED.** For \(d\ge2,\ m\ge1\), set
\[
z_{d,m}=(3,2^m,4^m,\ldots,(2d-2)^m).
\]
Its parts are all at least two, and it has exactly \(d\) distinct sizes. The pointed formula gives
\[
|\mu(z_{d,m})|
=\frac{((d-1)m)!}{(m!)^{d-1}}.
\]

Writing \(q=d-1\), the balanced coefficient is the largest multinomial coefficient of total degree \(qm\). Their sum is \(q^{qm}\), and there are at most \((qm+1)^q\) count vectors. Hence
\[
\frac{q^{qm}}{(qm+1)^q}
\le \frac{(qm)!}{(m!)^q}
\le q^{qm}.
\]
Using
\[
\ell(z_{d,m})=1+(d-1)m,\qquad
|z_{d,m}|=3+d(d-1)m
\]
gives
\[
\lim_{m\to\infty}|\mu(z_{d,m})|^{1/\ell(z_{d,m})}=d-1,
\]
and
\[
\lim_{m\to\infty}|\mu(z_{d,m})|^{1/|z_{d,m}|}
=(d-1)^{1/d}.
\]

A multiplicative prefactor independent of \(m\) disappears under either root limit. Therefore \(C_d\ge d-1\), even when that prefactor depends on the fixed size set. Taking \(d=5\) gives
\[
D\ge4^{1/5}\approx1.3195079108.
\]

### 2.7. Additional obstructions and conditional claims

**PROVED.** The insertion counterexample is valid:
\[
\mu(2^3)=0,\qquad \mu(3,2^3)=-1.
\]
For \(z_d=(2,4,\ldots,2^d)\), uniqueness of subset sums identifies its upper interval with the labeled partition lattice. Thus
\[
|\mu(z_d)|=(d-1)!,
\]
and the ratio in lines 551–552 is unbounded.

The contribution in (9.1) comes exactly from \(l=j-1\), using
\[
S(j,j-1)=\binom j2.
\]
It diverges for every fixed \(C>0\), so the proposed uniform majorant (9.2) fails.

Finally, the conditional ordering argument is sound. Summing the numbers of distinct orderings over terminal partitions of \(n\) counts compositions into parts at least two, namely \(F_{n-1}\). Consequently, the proposed estimate (9.3) would imply
\[
\sum_{\substack{z\vdash n\\\text{all parts}\ge2}}|\mu(z)|
\le K^{n/2}F_{n-1}
\le(\varphi\sqrt K)^n.
\]
This establishes the claimed implication even for the sum of absolute values. It does not prove the premise (9.3).

## 3. Fresh numerical verification

### Method

**NUMERICAL.** I generated all integer partitions of every \(1\le n\le37\), totaling **120,769 partitions**. For each partition \(x\), the program:

1. generates all binary merges;
2. forms the union of their upper sets, deduplicating endpoints;
3. computes
   \[
   \mu(x)=-\sum_{y>x}\mu(y),
   \]
   with singleton value one.

The calculation uses checked signed 128-bit arithmetic. No overflow occurred; the largest absolute Möbius value computed was \(7,875,591,759\).

A second Python implementation constructs groupings by inserting each original occurrence into a new or existing block. It independently reproduced all **1,596 values through \(n=18\)**. Neither implementation imports the author's code or numerical data.

### Required checks

All checks below passed.

| Check | Exhaustive range | Cases |
|---|---|---:|
| Bound (5.2), \(J=1\) | Every qualifying partition with \(n\le30\) | 1,201 |
| Bound (5.2), \(J=2\) | Same | 5,028 |
| Bound (5.2), \(J=3\) | Same | 11,725 |
| Bound with exactly \(j=1,2,3\) raw designated exceptions | \(n\le30\), repeated multiplicity \(m\ge1\); exceptions may equal the repeated size | 1,381 / 6,172 / 15,003 |
| Two-size cancellation | All \(r<s,\ a,b\ge1,\ ar+bs\le36\) | 2,960 |
| Subset with \(s=2r\) | Same range | 450 |
| Common-upper-set identity and simultaneous survivor classification | Same range, \(a,b\ge2\) | 1,265 each |
| Boundary survivor classification | Same range, exactly one multiplicity one and the other at least two | 1,389 |
| General survivor classification and recursion | \(n\le30,\ 1\le j\le3,\ m\ge2\) | 10,587 each |
| Additional survivor coverage | Union of the preceding range with \(n\le18,\ 1\le j\le4,\ m\ge2\) | 10,915 each |
| Polynomial membership test (4.5) | Every distinct candidate in that union | 151,911 |
| Explicit growth bound (5.5) | \(n\le30\), normalized \(j=1,2,3\), repeated size present | 1,300 / 5,226 / 10,966 |

The 2,960 cancellation cases cover every ordered pair \(r\ne s\) by symmetry. The raw-exception checks include **5,064 representations with an exceptional part equal to the repeated size**.

The survivor checks include **3,390 cases with coincident exceptional values** and **733 cases whose candidate set contains an endpoint with increased normalized repeated multiplicity**.

For the growth-bound tests, I evaluated the explicit constants exactly:
\[
(c,A_j(c))=
(2,2),\quad(3,18),\quad\left(4,\frac{5120}{3}\right)
\]
for \(j=1,2,3\), respectively. These finite tests supplement the proof; they do not establish an asymptotic rate by themselves.

### Other formulas and published numerical claims

All of the following also passed:

| Check | Range or result |
|---|---|
| General factorial bound | All 120,769 partitions through \(37\) |
| Pure-repeat values | All 142 pure-repeat partitions through \(37\) |
| Pointed residue formula | All 4,103 qualifying partition/modulus pairs with \(n\le30,\ 2\le q\le30\) |
| Rational-family coefficients | \(n\le30,\ 2\le q\le30,\ r<s\le30,\ q\mid r,s\), all qualifying fixed lists with \(j=1,2,3\): 13,442 / 31,930 / 42,058 cases |
| Proposition 3.1 endpoint bijection | All 1,667 applicable two-size instances through mass \(36\) |
| Proposition 3.1 order reflection | 9,870 upper-interval comparisons in applicable instances through mass \(24\) |
| Balanced-family value, length, mass and multinomial sandwich | All 26 instances with \(d\ge2,\ m\ge1,\ 3+d(d-1)m\le37\) |
| Powers-of-two values | \(d=1,2,3,4\) |
| Stirling-number inequality and Bell majorant | \(1\le j\le8\), every \(1\le l\le j\) |
| Composition-count identity | Every \(2\le n\le37\) |

I reproduced every count in the original verification table at lines 575–583, including 1,477 survivor cases, 22,845 membership tests, 440 two-size identities, 136 intersection tests, 2,982 bound tests, and 187 pointed odd-part cases.

I also reproduced:

- all eight \(Q_{3,b}\) endpoint counts and Möbius values, \(1\le b\le8\);
- all 42 entries of the \(\mu(2^a,3^b)\) table, \(2\le a\le8,\ 2\le b\le7\);
- all fourteen rounded terminal-root maxima at lines 666–672;
- the normalized maximum at lines 744–756:
  \[
  \mu(1^{21},2^8)=-1,038,964,517,\qquad
  \operatorname{ord}(1^{21},2^8)=4,292,145,
  \]
  giving \(1.2083823027385139\ldots\).

The rational-expression rank calculations modulo \(1,000,000,007\) were reproduced from the newly computed coefficients:

| \(D\) | Unknowns | Equations | Coefficient rank | Augmented rank |
|---:|---:|---:|---:|---:|
| 1 | 3 | 129 | 3 | 4 |
| 2 | 8 | 124 | 8 | 9 |
| 3 | 15 | 117 | 15 | 16 |
| 4 | 24 | 108 | 24 | 25 |
| 5 | 35 | 97 | 35 | 36 |
| 6 | 48 | 84 | 48 | 49 |
| 7 | 63 | 69 | 48 | 48 |

The inference over \(\mathbb Q\) for \(D\le6\) is valid: full coefficient-column rank modulo the prime forces full column rank over \(\mathbb Q\), while the augmented matrix has a nonzero larger minor. The \(D=7\) result remains inconclusive.

For \((-1)^{m+2}\mu(2^3,1^m)\), the modular recurrence fitted to \(m=0,\ldots,20\) had order 11 and failed at every index \(21,\ldots,31\). The full 32-term prefix had linear complexity 16, as reported.

## 4. Artifacts, independence, and limitations

The working folder contains `check_poset.cpp`, `verify_claims.py`, `extra_checks.py`, the fresh Möbius columns and upper-set files, execution logs, `verification_summary.json`, `extra_summary.json`, and `edge_cases.json`. Final executions completed successfully with no failed mathematical checks.

The priority adjustment was refused with:
```text
nice: setpriority: Operation not permitted
```
The completed computations were subsequently run without `nice`, as the request explicitly permitted. Boost headers were unavailable, so the enumerator uses checked compiler-supported 128-bit integers.

I did not read `the private project state file`, the repeated-size task working folder, or the author's programs. **Independence qualification:** the initial broad extraction command also returned some neighboring proof text. I recorded independent derivations before reading the full proof sections, and all computational verification was independently implemented, but the reading procedure was not perfectly blind.

The limited external source check occurred between observed clock readings **2026-12-06 20:39:29 JST** and **2026-12-06 20:42:34 JST**. The cited pointed-coarsening attribution agrees with [Mirzavaziri–Yaqubi, Theorem 6](https://arxiv.org/html/2611.18194v1). I also inspected the [Left to Solve A369713 statement](https://lefttosolve.com/p/oeis-a369713). I make no novelty claim and did not audit the full literature-search history.

I did not verify Lean formalizations, the separate ANS-075 results, numerical values beyond mass \(37\), or the historical execution of the author's programs.

**CONJECTURE / UNRESOLVED:** This review does not establish the unrestricted two-size exponential bound, rationality/algebraicity/D-finiteness of the general two-size series, estimate (9.3), or the full mass-based exponential bound. ANS-081 correctly leaves those questions open.