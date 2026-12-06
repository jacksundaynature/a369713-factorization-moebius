VERDICT: no error found

No false statement or counterexample was found. The general rationality theorem, the uniform rate bound \(3\), and the extension to arbitrary larger fixed cores withstand scrutiny.

This is a **qualified verdict**: the computational certificate establishing the exact fourth-row rational function was not independently reproduced. Its algebra, initial coefficients, growth calculation, and sign argument were checked separately, but the identity with the Möbius generating function remains certificate-dependent in this review.

All line references below refer to `ANS-098.md`.

**Verdict table**

| Claim or step | Lines | Verdict | Assessment |
|---|---:|---|---|
| Survivor recurrence, including \(a=0,1\) | 46–97 | **CORRECT** | Independently derived by subtracting upper-set identities; definition-based checks agree. |
| Same-length capacity criterion for arbitrary \(r\) and core length | 99–116 | **CORRECT** | The argument excluding nonbijective assignments is essential and valid. |
| Inverse cancellation and adjacency-mask transfer | 129–194 | **CORRECT** | The reduced-trace argument establishes the sign and transfer formula. Independent signed inversion agrees with the word transfer. |
| Positive weight; \(N(p,q)\le 3^h\); endpoint-sum bounds | 196–251 | **CORRECT** | The local inequality telescopes without any dependence on the number of cores. |
| Uniform coefficient majorants and rate bound | 254–306 | **CORRECT** | Uniform in \(r\) and core values for each fixed core length; the amplitudes depend on that length. |
| Sharper bound \(\Gamma_j\), including the fifth-row bound | 308–339 | **CORRECT** | Exact integer Collatz calculations independently certify the stated interval for \(\Gamma_5\). |
| Rationality for every fixed core | 341–388 | **CORRECT** | The polyhedral decomposition and commuting tensor-resolvent argument are valid. |
| Mixed three-core formula (27) | 390–447 | **CORRECT** | The forcing and resolvent derivation are consistent; 4,900 definition-based coefficient checks agree. |
| Exact fourth-row identity \(F_4=P_4/Q_4\) | 449–583 | **GAP in independent verification** | Degrees, coprimality, and coefficients through \(a=24\) verified. The chamber certificate and 179-coefficient identity test were not reproduced. |
| Fourth-row growth rate | 585–599 | **CORRECT conditional on (31)** | The proposed rational function has the stated growth rate, with no numerator cancellation. |
| Fourth-row sign statement | 601–615 | **CORRECT conditional on (31)** | Independently certified for the proposed rational function; also checked directly from the definition through \(a=24\). |
| Fifth-row transfer expression | 617–654 | **CORRECT** | Follows from eliminating the four-core block; the empty-even-bin exception is properly retained. |
| Explicit fifth-row scalar recurrence | 656–704 | **CORRECT** | The dimension, ray bounds, determinant padding, and multiplicity bound justify the specified, extremely large recurrence. |
| State counts, raw norms, and ranks | 706–768 | **CORRECT** | Counting arguments checked; all tabulated state counts and ranks independently recomputed. |
| Interval criterion and diagonal algorithm | 805–841 | **CORRECT** | The allocation criterion and Boolean propagation implement the required incidence relation without multiplicity. |
| Generalization and distinction between rates and amplitudes | 843–884 | **CORRECT** | No coprimality assumption is needed. The remaining exponential-amplitude problem is correctly identified. |

“Conditional on (31)” is substantive: verification of a proposed rational function does not establish its equality with the Möbius series.

**General recurrence and capacity criterion**

For \(a\ge2\), let
\[
X=(p,r^a),\qquad A=(p,2r,r^{a-2}).
\]
Both are strictly below the top. Subtracting their upper-set Möbius sums leaves precisely the endpoints above \(X\) that are not above \(A\).

Such an endpoint has a realization in which each bin receives at most one original \(r\). Since all core parts exceed \(r\), its parts equal to \(r\) are singleton original parts. Removing these singletons leaves exactly the candidate construction in Theorem 1. Membership above \(A\) is equivalent to the alternative assignment with a residual at least \(2r\). This establishes the survivor recurrence without counting different realizations multiple times.

At \(a=0,1\), the total residual mass prevents the deletion predicate from introducing an extra boundary correction. The right side is therefore exactly the stated singleton-core indicator.

For Theorem 2, the nonzero-residue-bin counting argument forces one nonzero-residue source into each nonzero-residue target. When bumped boundaries are nonconsecutive, the corresponding residual is at most \(r\), so no zero-residue core can be added.

The remaining zero-residue subsystem, after division by \(r\), has source sizes at least two. Cutting at unbumped boundaries produces components spanning at most two adjacent sites. Processing from the largest component downward forces distinct assignments and leaves insufficient spare capacity for another core. Thus the reduction to bijective residue-wise assignments is justified. The converse recipient exchange across consecutive bumped boundaries is valid.

**Inverse coefficients and exactly what is uniform**

The trace cancellation gives
\[
H_j(p,q)=(-x)^hN(p,q),
\]
with \(N(p,q)\ge0\). The local word model correctly encodes both particle availability and reducedness. Independent inversion from directly tested packing predicates agreed with that transfer.

The positive weight
\[
t(U)=2^{-|\operatorname{adj}_R(U)|}
\]
satisfies the stated local inequality
\[
\sum_{V\text{ compatible}}t(V)
\le 2^a(3/2)^b\,t(U).
\]
For positive \(a,b\), this follows by counting compatible left masks and summing right-mask weights. The zero-letter cases also satisfy the inequality.

A complete scan starts and ends with weight one, and its total incoming and outgoing crossing counts both equal \(h\). Consequently,
\[
N(p,q)\le 3^h.
\]
There is no hidden fixed-\(j\) constant in this endpoint bound.

Counting matched nonnegative displacements gives
\[
\sum_{\operatorname{cost}(p,q)=h}N(p,q)
\le 3^h\binom{h+j-1}{j-1}.
\]
Combining this with the finite strict-merge bound yields
\[
|\mu(p,r^a)|\le D_j(R)R^a,\qquad R>3.
\]

The quantifiers are important:

- For each fixed \(j\), this estimate is uniform over \(r\) and all core values \(p_i>r\).
- The limiting exponential rate is bounded by \(3\), independently of \(j\).
- The constants \(D_j(R)\) depend on \(j\). No exponential-in-\(j\) amplitude estimate is established.

Thus neither
\[
|m(a,b)|\le C^{a+b}
\]
nor simultaneous exponential control of several multiplicities follows from the homogeneous estimate. ANS-098 explicitly preserves this distinction.

The lower bound on the constructed \(D_j(4)\) concerns those particular majorants. It is not a lower bound on the true Möbius values.

**Rationality and generalization**

For a fixed initial core length, there are finitely many strictly decreasing merge-length sequences. After fixing residues, multiplicities, and orders of marked positions, the remaining conditions are finite Boolean combinations of affine integer constraints.

On each resulting polyhedral piece, homogeneous contributions are products of entries of fixed matrix powers. A semigroup decomposition reduces their sum to expressions of the form
\[
x^{H(z_0)}
\left(\bigotimes_s A_s^{L_s(z_0)}\right)
\prod_i
\left(
I-x^{H(v_i)}
\bigotimes_s A_s^{L_s(v_i)}
\right)^{-1}.
\]
The factors commute because they use powers of the same matrix in each tensor component. Gap exponents are nonnegative along recession rays. Every nonzero recession ray has positive cost, since fixed cost bounds all intermediate masses and positions. Thus the inverses exist formally and have rational entries.

This proves rationality for fixed cores; it does not assume that the full evolving set of absolute positions is finite.

The argument works for arbitrary \(r\ge1\) and arbitrary fixed cores larger than \(r\), including mixed residues and noncoprime \(r,s\).

One harmless boundary case should be stated explicitly: removing all minimum parts can leave an empty core. Pure powers satisfy
\[
\mu(r)=1,\qquad \mu(r,r)=-1,\qquad \mu(r^a)=0\quad(a\ge3).
\]
Indeed, for \(a\ge3\), every strict coarsening lies above the unique immediate coarsening \((2r,r^{a-2})\), whose upper-set sum is zero. Hence the otherwise omitted row \(b=0\) is rational:
\[
F_0(x)=x-x^2.
\]

**Fourth row: verified results and certificate gap**

**Exact computation.** The displayed polynomials satisfy
\[
\deg P_4=103,\qquad \deg Q_4=108,\qquad \gcd(P_4,Q_4)=1.
\]
The determinants \(D_c(z)\) in (35), for \(1\le c\le4\), were independently recomputed and agree.

**Definition-based numerical verification.** All 25 coefficients for \(0\le a\le24\) agree with \(P_4/Q_4\). Around the sign transition:

| \(a\) | \(m(a,4)\) | \((-1)^a m(a,4)\) |
|---:|---:|---:|
| 16 | \(-392\) | \(-392\) |
| 17 | \(237\) | \(-237\) |
| 18 | \(-1\) | \(-1\) |
| 19 | \(-798\) | \(798\) |
| 20 | \(1,638\) | \(1,638\) |
| 21 | \(-4,341\) | \(4,341\) |
| 22 | \(8,152\) | \(8,152\) |
| 23 | \(-16,424\) | \(16,424\) |
| 24 | \(25,582\) | \(25,582\) |

**The verification gap.** Line 522 states:

> “All 256 orthants finish without an unresolved comparison.”

Line 581 states:

> “Exact survivor computation supplies the first 179 coefficients; all agree.”

The permitted material does not supply the actual chamber output, the 347 forcing terms, or the independent 179-coefficient calculation. The named certificate files were not present in the permitted reviews directory, and the task prohibited reading the original work directory.

The degree-bound argument is mathematically sound **if those finite computations are correct**. I did not independently establish their outputs. Twenty-five matching coefficients do not close that gap.

A repair is to supply the certificate in an allowed location, including sufficient data to verify the chamber classification, degree bound, and coefficient identity. This is a reproducibility limitation of this audit, not evidence that (31) is false.

**Growth and signs of the proposed rational function.** Independently isolating the roots gives
\[
\rho=0.1413121326074159689530808341\ldots,
\]
and
\[
\rho^{-1/4}
=1.6310044176717811922472948071\ldots.
\]
All seven roots of \(J\) were certified real and simple. Coprimality and separation from the other denominator factors give the claimed growth rate, conditional on (31).

I also independently reconstructed the sign certificate using rational interval arithmetic. The four residue-class dominant amplitudes are approximately
\[
0.2649235875,\quad
0.2838979869,\quad
0.2760036976,\quad
0.2928240503,
\]
and were each certified greater than \(1/25\).

A separate bound on the contour \(|y|=2/3\) gives
\[
\max_{|y|=2/3}\left|\frac{P_4(-y)}{Q_4(-y)}\right|
<5{,}716{,}000
<225{,}374{,}008.
\]
The stated dominant-term comparison holds from \(a=310\). Exact expansion of the proposed rational function verifies the signs through \(a=600\), covering the remaining finite range. Thus the infinite sign argument is independently verified **for the proposed rational function**.

**Fifth row**

Equation (42) is the appropriate block elimination:
\[
F_5=H_5(B_5-M_{54}H_4B_4),
\]
with \(H_4=(I+xS_E)^{-1}H_3\) for the relevant parity pattern. The lower functions are specified, so the expression contains no unspecified Möbius family.

The empty-even-bin exception is real. For example, starting from
\[
(3,3,3,5,7),
\]
merging two threes and bumping the three singleton bins produces
\[
(5,6,7,9).
\]
An alternative assignment leaves the \(6\)-bin empty and fills the others by \(5\), \(7\), and \(3+3+3\). The recurrence must delete this endpoint. ANS-098 explicitly includes this possibility.

For the enormous scalar recurrence, the proof supplies sufficient upper bounds: at most 24 endpoint variables, at most 28 variable empty intervals, bounded homogenized ray coordinates, and at most 24 recession-ray factors. The identity block permits padding into the specified tensor product. No expansion of \(Q_5^*\) is needed to justify existence of the explicitly specified recurrence.

Independent exact integer Collatz calculations give
\[
1.75328749<\Gamma_5<1.75328751.
\]
The upper bounds for \(c<5\) lie below the displayed lower bound for \(c=5\). This certifies the claimed fifth-row upper bound, not equality with the actual fifth-row growth rate.

**Independent numerical checks**

The definition oracle generates integer partitions, forms their distinct binary-merge successors, takes Boolean unions of reachable endpoints, and applies
\[
\mu(p)=-\sum_{q>p}\mu(q).
\]
It does not use the survivor recurrence or the proposed rational functions.

| Check | Independently checked range | Result |
|---|---|---|
| Definition oracle, no parts equal to one | Every partition of mass \(2\)–\(60\) with parts at least two: 966,466 partitions | Completed |
| Additional definition oracle including ones | Every partition of mass \(1\)–\(27\): 14,741 partitions | Completed |
| Same-length capacity criterion | \(r=1,\ldots,6\), lengths \(1\)–\(4\), entries \(r+1,\ldots,r+5\): 8,820 bump candidates | All agree |
| Five-core capacity criterion | Five cores from \(\{3,5,7,9\}\): 1,792 bump candidates | All agree |
| Survivor recurrence | 4,984 available cases with \(a=0,\ldots,6\) in the general-\(r\) range | All agree |
| Five-core survivor recurrence | 408 cases; includes \((3^5)\) through \(a=22\) | All agree |
| Signed inverse versus positive word transfer | 136 starts; 5,934 endpoint-cost pairs; cost at most six | All agree; \(3^h\) bound holds |
| Local positive-weight inequality | Incoming/outgoing counts \(0\)–\(8\), every preceding mask: 2,304 cases | All pass |
| Mixed formula (27) | Odd \(o=3,\ldots,15\), \(d=0,\ldots,6\), \(k=3,\ldots,10\), total mass at most 60: 4,900 coefficients | All agree |
| One-odd/two-even lower formula | Odd core \(3\)–\(15\), even cores \(4\)–\(20\), total mass at most 60: 4,410 coefficients | All agree |
| Fourth-row rational function versus definition | \(0\le a\le24\) | All agree |
| Signs of proposed fourth-row rational function | Exact coefficients through \(a=600\), plus rigorous tail argument | Claimed pattern holds |
| Dyck transfer matrices | \(c=1,\ldots,5\): dimensions, ranks, and exact Collatz bounds; determinants for \(c\le4\) | All agree |
| Tabulated state counts | \(b=4,5\), budgets \(20,100,200\) | All agree |
| Explicit majorants | \(D_j(4)\), \(1\le j\le5\) | All agree |

**Diagonal sample and mass-100 metadata**

The independently recomputed diagonal is:

| \(a\) | \(m(a,a)\) |
|---:|---:|
| 1 | \(-1\) |
| 2 | \(-1\) |
| 3 | \(-3\) |
| 4 | \(-8\) |
| 5 | \(-18\) |
| 6 | \(-4\) |
| 7 | \(343\) |
| 8 | \(3,193\) |
| 9 | \(19,671\) |
| 10 | \(103,457\) |
| 11 | \(580,829\) |
| 12 | \(5,417,043\) |

Every entry agrees with ANS-098.

A separate exact generating-function count, using the proved interval criterion, reproduces the mass-100 interval metadata:
\[
\#\text{vertices}=19{,}256{,}811,\qquad
\#\text{binary-merge edges}=485{,}359{,}297.
\]
This corroborates the interval construction. It does **not** verify its Möbius evaluation.

In particular,
\[
m(20,20)=302{,}011{,}977{,}998{,}222
\]
was **not independently recomputed**.

**Limitations and retained work**

- The fourth-row chamber certificate, degree-bound computation, and 179-coefficient identity check were not reproduced.
- Diagonal values for \(13\le a\le20\), the reported mass-100 nonzero-coefficient statistics, memory usage, and packing audits were not independently verified.
- The huge fifth-row polynomial \(Q_5^*\) was not expanded, and no reduced fifth-row denominator or exact fifth-row growth rate was established.
- No global exponential amplitude bound, simultaneous-multiplicity bound, or general mass bound was proved.
- The prohibited project-status document and original work directory were not read, and no author programs were used. However, strict statement-before-proof ordering was not maintained for every subsidiary item: some prose proofs were read before their independent numerical checks were completed. The programs are independent implementations, but this was not a perfectly blind claim-by-claim audit.
- `nice -n 15` reported `Operation not permitted`; the initial computation nevertheless ran. Subsequent computations used ordinary priority, as authorized in the request.

The assigned working folder contains the independent programs `definition.cpp`, `survivor_checks.py`, `check_claims.py`, `sign_verify.py`, and `interval_counts.py`, together with their result files. No answer file was written.

Verification completed on **2026-12-06 at 22:16:14 JST**, read from `TZ=Asia/Tokyo date`.