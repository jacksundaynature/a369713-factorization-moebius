VERDICT: no error found

Every item labelled **PROVED** in `ANS-116.md` is correct under the stated hypotheses. I independently recomputed the entire declared numerical domain of 325 pairs, including
\[
\boxed{m(17,17)=800\,881\,939\,230}.
\]
All displayed values and numerical statistics checked agree. The independence limitation described below concerns the initial extraction of Lemma 1’s statement, not its mathematical validity.

Line references below refer to `ANS-116.md`.

| Item | Lines | Verdict | Finding |
|---|---:|---|---|
| Cancellation by adjoining \(2\)’s and \(3\)’s | 28–48 | **CORRECT — proved** | The lower bound \(2\) on source parts makes both added sizes indecomposable. Surjectivity and order reflection hold. |
| Two Boolean intervals sharing their endpoints | 50–80 | **CORRECT — proved and numerically verified** | Exactly 14 elements; the open interval consists of two disjoint six-cycles. |
| Homology and local Möbius value | 82–97 | **CORRECT — proved** | \(\widetilde H_0=\mathbb Z\), \(\widetilde H_1=\mathbb Z^2\), and \(\mu(L,U)=-1\). |
| Embedding for every \(a,b\ge5\) | 99–115 | **CORRECT — proved** | The displayed decomposition uses exactly five \(2\)’s and five \(3\)’s. |
| Failure of Cohen–Macaulayness, shellability, EL and CL labellings | 118–125 | **CORRECT — proved** | The obstructing complex occurs as a link, which is the necessary justification. |
| Saturated-chain lower bound, including general \(r<s\) | 133–194 | **CORRECT — proved** | The constructed chains remain distinct after passing to integer partitions. |
| Superexponential growth consequence | 196–206 | **CORRECT — proved** | The \(1/(2N)\)-th roots are unbounded along the stated subsequence. |
| Failure of exponentially bounded fibres before cancellation | 210–227 | **CORRECT — proved** | Follows from the tree budget and the pigeonhole principle. |
| Membership criterion | 229–278 | **CORRECT — proved and numerically verified** | The two inequalities suffice; the required parity follows automatically from total weight. |
| Merge-reachability Möbius recurrence | 284–297 | **CORRECT — proved** | Coarsenings must be deduplicated, as specified. |
| Numerical values and statistics | 303–385 | **CORRECT — numerical** | Recomputed on all 325 declared pairs; details below. |
| Hall’s formula and conditional cancellation/tree bounds | 432–460 | **CORRECT — proved conditional implications** | The proposed involution remains explicitly unproved. |

**The cancellation lemma has the right hypotheses.** Suppose all parts involved are at least \(2\). A target part of size \(2\) or \(3\) can only be produced by an identical singleton source part. Thus a grouping witnessing
\[
\alpha\sqcup(2^c,3^d)\le\beta\sqcup(2^c,3^d)
\]
allows removal of \(c\) singleton groups of size \(2\) and \(d\) singleton groups of size \(3\). This proves order reflection; adjoining singleton groups proves order preservation.

If
\[
\lambda\sqcup\rho\le\eta\le\nu\sqcup\rho,
\qquad \rho=(2^c,3^d),
\]
then every part of \(\eta\) is at least \(2\), and the second comparison forces \(\eta\) to contain at least \(c\) twos and \(d\) threes. Removing them and applying cancellation to both comparisons gives an element of \([\lambda,\nu]\). This proves surjectivity. Injectivity follows by cancellation of multisets.

The restrictions cannot simply be dropped:

- Allowing parts equal to \(1\): \([(1,1,1),(3)]\) has three elements, whereas adjoining a \(2\) gives an interval with four elements. The extra element is \((1,1,3)\).
- Allowing an added part equal to \(4\): \([(2,2,2),(6)]\) has three elements, whereas adjoining a \(4\) produces the extra element \((2,2,6)\).

Both counterexamples were also checked by direct merge enumeration.

**The rank-three obstruction is exactly as claimed.** Take
\[
L=(2,3,4,5,5,6),\qquad U=(7,8,10).
\]
Every target part exceeds every source part. Consequently each of the three target groups contains at least two source parts, and hence exactly two. Up to interchanging equal fives, the only groupings are
\[
A:\ (2+5,\ 3+5,\ 4+6),\qquad
B:\ (3+4,\ 2+6,\ 5+5).
\]

Number the target groups by their sums \(7,8,10\). The twelve proper elements are:

| Subset of groups merged | Component \(A\) | Component \(B\) |
|---|---|---|
| \(1\) | \((3,4,5,6,7)\) | \((2,5,5,6,7)\) |
| \(2\) | \((2,4,5,6,8)\) | \((3,4,5,5,8)\) |
| \(3\) | \((2,3,5,5,10)\) | \((2,3,4,6,10)\) |
| \(12\) | \((4,6,7,8)\) | \((5,5,7,8)\) |
| \(13\) | \((3,5,7,10)\) | \((2,6,7,10)\) |
| \(23\) | \((2,5,8,10)\) | \((3,4,8,10)\) |

Within each column, the open comparability graph is the cycle
\[
1-12-2-23-3-13-1.
\]
There are no cross-comparisons: any such comparison could be extended to a chain from \(L\) to \(U\), yielding one of the two complete groupings above, but the proper elements of those groupings are disjoint.

Direct enumeration confirmed all 14 interval elements and all comparisons. The open complex has 12 vertices, 12 edges and two connected components, each a six-cycle. Therefore
\[
\widetilde H_0(\Delta((L,U));\mathbb Z)\cong\mathbb Z,
\qquad
\widetilde H_1(\Delta((L,U));\mathbb Z)\cong\mathbb Z^2.
\]
Its reduced Euler characteristic, and hence its Möbius value, is
\[
12-12-1=-1.
\]

**The embedding and topological conclusion are valid for every \(a,b\ge5\).** The decomposition
\[
2,\quad3,\quad2+2,\quad2+3,\quad2+3,\quad3+3
\]
uses exactly five twos and five threes and produces \(L\). Thus, with
\[
\rho=(2^{a-5},3^{b-5}),
\]
both padded endpoints lie in \(I_{a,b}\), and the cancellation lemma identifies their interval with \([L,U]\).

The conditions \(a,b\ge5\) are exactly what makes this particular padding construction valid. They are sufficient conditions, not an assertion of a sharp boundary for non-shellability. For example, replacing the final \(3+3\) by \(2+2+2\) also realizes \(L\) above \((2^8,3^3)\).

The passage from a bad subinterval to failure of Cohen–Macaulayness needs a link argument; lines 118–123 supply it correctly. Choose saturated chains from the bottom to \(L\sqcup\rho\) and from \(U\sqcup\rho\) to the top, retain the two padded endpoints, and omit the ambient bottom and top. The resulting face has link exactly
\[
\Delta((L\sqcup\rho,U\sqcup\rho)).
\]
Every other gap is a cover.

This link is one-dimensional with nonzero reduced \(H_0\) over every field, so it violates the Cohen–Macaulay condition. The ambient complex is pure because every cover merges exactly two parts. Shellable complexes have shellable links, and a pure shellable graph is connected; hence shellability is impossible. EL and CL labellings would imply shellability. These standard implications are also documented in Wachs, *Poset Topology: Tools and Applications*, Theorem 3.1.5, Theorem 3.2.2, §3.3 and §4.1. [Source](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf)

**The saturated-chain lower bound admits a direct independent proof.** Let \(r<s\) be positive integers, \(N=q(q+1)\), and let
\(\rho=(\rho_1\ge\cdots\ge\rho_\ell>0)\) be a Young diagram contained in a \(q\times q\) square. Define the multiset
\[
\Psi(\rho)=
\bigl(r^{\,N-|\rho|},\ s^{\,N-\ell},\
s+r\rho_1,\ldots,s+r\rho_\ell\bigr).
\]
Its total weight is \((r+s)N\), and its exponents are nonnegative.

Adding a cell to an existing row merges one \(r\) with the corresponding part \(s+r\rho_i\). Starting a row merges one \(r\) with one \(s\). Thus each cell addition gives a cover. All parts \(s+r\rho_i\) exceed \(s\), so they recover \(\rho\) uniquely; distinct Young-diagram chains yield distinct integer-partition chains.

Order the cells by increasing \(i+j\), with arbitrary order within each antidiagonal. Every initial segment is a Young diagram. The antidiagonal lengths are
\[
1,2,\ldots,q-1,q,q-1,\ldots,2,1,
\]
so this gives
\[
A_q=q!\prod_{j=1}^{q-1}(j!)^2
\]
distinct chains to a common endpoint. Append a fixed saturated chain to the top. Therefore
\[
S_{q(q+1)}(r,s)\ge A_q.
\]

The author’s alternative construction also passes inspection. In lines 155–180, the non-singleton parts of \(\Lambda(\rho)\) recover the diagram after subtracting one. In lines 192–194, the fixed part \(sN\) exceeds the total residual weight \(rN\), so it cannot create identifications between different residual chains.

For \(q=2h\), at least \(2h+1\) antidiagonals have length at least \(h\). Hence
\[
A_{2h}\ge(h!)^{2h+1},\qquad
S_{2h(2h+1)}(r,s)^{1/[4h(2h+1)]}
\ge(h!)^{1/(4h)}\longrightarrow\infty.
\]
The stated failure of every uniform bound \(C^{2N}\) follows.

**The counting consequences have the stated scope.** For \(k=a+b\), there are
\[
\operatorname{Cat}_{k-1}\binom{k}{a}<8^k
\]
plane full binary trees with the specified leaf weights. If a deterministic assignment of every saturated chain to such a tree had fibres bounded by \(K^k\), it would imply
\[
S_N(2,3)<(8K)^{2N},
\]
contradicting the lower bound. The pigeonhole argument is therefore correct.

Likewise, the absolute sum of the terms in Hall’s chain formula is at least the number of saturated chains. Taking absolute values term by term cannot establish the desired exponential bound. This concerns raw chain counting; it does not imply superexponential growth of the Möbius values.

The proposed sign-reversing involution would give the conditional bound
\[
|m(a,b)|<(8K)^{a+b}.
\]
For arbitrary positive leaf weights summing to \(n\), the stated tree budget follows from
\[
\sum_{k=1}^{n}\operatorname{Cat}_{k-1}\binom{n-1}{k-1}
\le
\sum_{k=1}^{n}4^{k-1}\binom{n-1}{k-1}
=5^{n-1}.
\]
Neither observation constructs the required cancellation.

**The membership criterion is exact.** For a part \(w\ge2\), put
\[
\alpha(w)=2w\bmod3,\qquad \epsilon(w)=w\bmod2.
\]
In representations \(w=2u+3v\), the possible values of \(v\) are precisely
\[
\epsilon(w),\ \epsilon(w)+2,\ldots,\frac{w-2\alpha(w)}3.
\]
Summing these progressions gives every integer of the appropriate parity between
\[
B(\lambda)
\quad\text{and}\quad
\frac{2a+3b-2A(\lambda)}3.
\]
The parity condition is automatic because
\[
B(\lambda)\equiv\sum_i\lambda_i\equiv b\pmod2.
\]
Consequently \(b\) is attainable exactly when \(B(\lambda)\le b\) and \(A(\lambda)\le a\). The number of twos is then automatically \(a\).

**The numerical checks cover the full reported domain.** The independent implementation enumerated interval vertices using the verified criterion, generated every distinct one-merge successor, and computed reachability in column blocks. It then applied
\[
\mu((n))=1,\qquad
\mu(\lambda)=-\sum_{\eta>\lambda}\mu(\eta).
\]
Reachability used set semantics throughout. Coefficients were checked before conversion to signed 64-bit integers; accumulated sums used signed 128-bit integers.

The completed domain was
\[
\{(a,b)\in\mathbb Z_{\ge0}^2:0<2a+3b\le59\}
\ \cup\
\{(k,k):12\le k\le17\},
\]
containing exactly 325 pairs.

| \(k\) | Independently computed \(m(k,k)\) |
|---:|---:|
| 1 | \(-1\) |
| 2 | \(-1\) |
| 3 | \(-3\) |
| 4 | \(-8\) |
| 5 | \(-18\) |
| 6 | \(-4\) |
| 7 | \(343\) |
| 8 | \(3\,193\) |
| 9 | \(19\,671\) |
| 10 | \(103\,457\) |
| 11 | \(580\,829\) |
| 12 | \(5\,417\,043\) |
| 13 | \(74\,240\,130\) |
| 14 | \(974\,672\,629\) |
| 15 | \(10\,814\,602\,406\) |
| 16 | \(100\,931\,773\,390\) |
| 17 | \(800\,881\,939\,230\) |

The \((17,17)\) computation found **3,187,079 vertices** and **67,224,628 distinct directed cover relations**.

The following numerical assertions were also confirmed:

- All 325 values satisfy \(|m(a,b)|\le3^{a+b}\).
- The maximum observed root is approximately \(2.239262235\), attained at \((17,17)\). Its maximality was also checked by exact integer-power comparisons.
- All 271 interior pairs of weight at most 59 have nonzero value.
- The first violation of the proposed sign, ordered by weight, is \(m(7,6)=-57\) at weight 32.
- Every displayed coordinate ratio agrees. The largest absolute coordinate ratios on the domain are \(798\) and \(52\,812\), arising from the reported neighbours of \((18,4)\).
- \(m(5,8)=50\), \(m(8,5)=47\), and \(m(a,3)=m(3,a)\) for \(0\le a\le17\).
- All five displayed factorizations are correct, including primality of their listed factors.
- Every displayed diagonal ratio and root agrees to the stated rounding precision.

Additional finite checks were:

| Check | Range | Result |
|---|---|---|
| Separate set-partition/block-sum Möbius implementation | All 44 pairs with \(1\le a+b\le8\) | Exact agreement with the merge-DAG implementation |
| Membership against exhaustive merge reachability | All 60 pairs with \(0<2a+3b\le24\); 6,126 candidate comparisons | Exact agreement |
| General small cancellation tests | Every comparable endpoint pair of weight at most 12 with parts at least 2, for five paddings; 1,525 tests | All passed |
| Padding of the displayed obstruction | \(0\le c,d\le4\) | All 25 vertex sets and cover relations preserved |
| Author’s Young-diagram map | Every diagram and every one-cell extension for \(2\le q\le7\) | Injectivity and cover preservation verified |
| Explicit ambient link | \(I_{5,5}\) | Exactly the twelve proper obstruction vertices |
| Exhaustive rank-three search | \(I_{k,k}\), \(1\le k\le5\) | No disconnected example for \(k\le4\); exactly one for \(k=5\), namely \([L,U]\) |

The rank-three searches examined respectively \(0,1,37,434,3161\) intervals. Absence of this obstruction for \(k\le4\) does not establish shellability there.

**Scope, reproducibility and limitations.** Programs and logs were written only in the assigned working folder. The principal files are `mobius_check.cpp`, `independent_check.py`, `small_checks.py`, `extra_checks.py`, `padding_depth_check.py`, `rank_three_search.py`, and `arithmetic_checks.py`; the exact numerical outputs are in `domain_values.csv`, `sample_values.csv`, and `mobius_17_17.csv`. Final verification completed at **2026-12-07 10:18:51 JST**.

- I did not read `private project summary` or the prohibited `author working folder` directory, and did not use the author’s programs.
- During statement extraction, lines 42–48 of Lemma 1’s proof were inadvertently displayed. I subsequently independently checked the grouping argument and tested its hypotheses, but do **not** claim a fully blind derivation of that lemma.
- I did not audit the author’s implementation, overflow-check code, eleven storage-variant checks, or historical execution logs. The computations reported here use the new implementation.
- I did not recompute \(m(20,20)\), perform Lean verification, or audit the author’s prior-art search narrative. No novelty claim is made.
- `nice -n 15` was refused; computation continued without it as explicitly permitted. No Lean process or `pgrep` command was run.
- The general exponential Möbius bound, its balanced specialization, eventual sign behaviour, and the proposed sign-reversing involution remain **unproved**. The verified finite data do not resolve them.