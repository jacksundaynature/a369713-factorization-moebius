VERDICT: no error found

All requested **PROVED** claims in [ANS-102.md](ANS-102-codex-reverse-transfer.md) are **CORRECT under their stated hypotheses**. The definition-based computations confirm
\[
m(5,8)=50,\qquad m(8,5)=47.
\]
The nondivisibility condition is correctly used to justify the reverse transfer. This does **not** establish that the resulting numerical inequality is false without that condition.

Line references below refer to ANS-102 unless otherwise specified. Neither `private project-status document` nor `the original author work folder` was read.

**Verdict table**

| Claim or step | Lines | Verdict |
|---|---:|---|
| Transfer for an indecomposable semigroup generator; boundary terms and amplitude recursion, (2)–(6) | 53–113 | **CORRECT** |
| Extended same-length criterion and application of the homogeneous inverse bound, (7)–(8) | 119–153 | **CORRECT** |
| Definition of \(D_j(R)\), coefficient bound, and two-direction estimate, (9)–(11) | 155–184 | **CORRECT** |
| Pure boundaries, (12) | 186–191 | **CORRECT** |
| Transfer proof of \(m(a,3)=m(3,a)\), (13) | 197–249 | **CORRECT** |
| Stated transposition counterexamples | 253–264 | **CORRECT**, independently computed |
| Mass-preserving inversion, sparse equal-core row, and cancellation, (18)–(22) | 268–355 | **CORRECT** |
| Two-size identity for arbitrary distinct positive sizes, (23) | 361–407 | **CORRECT**; nondivisibility is unnecessary here |
| Explicit majorant and optimized coefficient bounds, (25)–(28) | 413–479 | **CORRECT** |
| Exponential region and constants, (29)–(30) | 481–502 | **CORRECT** |
| Obstruction for the constructed majorant and factorial-valued admissible cores | 508–550 | **CORRECT** |
| Equivalence of the proposed uniform norm and coefficient bounds; conditional weighted-operator criterion | 558–584 | **CORRECT**; no existence claim is made |
| Three-size bound and distinct-size budget implications | 592–646 | **CORRECT** |
| Fourth-row tail inequality, (41) | 685–691 | **CORRECT**, checked with exact rational arithmetic; the finite-data enclosure (42) is outside my independent verification |

**1. Transfer and the semigroup hypothesis — PROVED**

Let \(u\) be indecomposable in an additive semigroup \(\mathcal S\) of positive integers, and let \(p\) be a nonempty core with entries in \(\mathcal S\setminus\{u\}\).

For \(a\ge2\), subtract the upper-ideal sums at
\[
(p,u^a)\quad\text{and}\quad(p,2u,u^{a-2}).
\]
Both lower endpoints are strictly below the top, so both sums vanish.

An endpoint in the difference admits no grouping that puts two original \(u\)'s in one bin. Indecomposability ensures that every endpoint part equal to \(u\) is a single original \(u\). Every other bin therefore contains a nonempty group of core occurrences and at most one original \(u\).

Consequently, after removing the remaining singleton \(u\)'s, the endpoints are exactly the deduplicated candidates in \(\mathcal R_u(p)\). An alternative assignment with residual at least \(2u\) is precisely a witness that the endpoint belongs to the removed upper ideal. This proves the positive-degree part of (2).

At \(a=0,1\), the same expression is the full upper-ideal sum. Its only nonzero boundary term is \(a=0\) with a singleton core. Hence
\[
\sum_{(q,h)\in\mathcal R_u(p)}x^hF_q^{(u)}(x)
=\mathbf1_{\{\ell(p)=1\}}.
\]

The state class is closed: grouping or bumping admissible cores cannot produce \(u\). Also, \(K_j(0)=I\), so its formal inverse exists. Coefficients involve finitely many states, and strict merges decrease core length. These facts justify (4)–(6).

The extension of the same-length criterion is also sound. Every nonzero-residue bin must contain a nonzero-residue core. Equality of their numbers forces exactly one such core per bin, of matching residue. When bumped boundaries are nonconsecutive, the resulting displacement is at most \(u\); no zero-residue core can fit in the remaining space, because such a core has size at least \(2u\).

The zero-residue subsystem, divided by \(u\), has cores at least two. Processing its one-site or two-site components from largest to smallest proves bijectivity using
\[
s+1<2s.
\]
Conversely, consecutive bumped sites permit the recipient exchange with displacements \(2,0\). Thus lines 127–133 remain valid even when some nonzero-residue cores are smaller than \(u\).

I also checked the relevant inherited argument in [ANS-098.md](ANS-098-codex-all-rows.md), lines 129–251. Its reduced-trace description of \(K_j^{-1}\) depends on this homogeneous operator, not on all cores exceeding \(u\). The binary-word weight
\[
2^{-|\operatorname{adj}_R(W)|}
\]
gives the claimed \(3^h\) bound. Counting matched nonnegative particle displacements then gives
\[
H_j(p,q)=(-x)^hN(p,q),\qquad
0\le N(p,q)\le3^h,
\]
and
\[
\sum_{h,q}N(p,q)R^{-h}\le(1-3/R)^{-j}.
\]
There is no additional obstruction to applying that theorem in the extended setting.

**2. What the \(D_j(R)\) are, and where nondivisibility enters — PROVED**

The constants are
\[
D_1(R)=1,\qquad
D_j(R)=(1-3/R)^{-j}
\sum_{\ell=1}^{j-1}
S(j,\ell)(1+R^{-1})^\ell D_\ell(R),
\quad R>3.
\]

They are uniform **coefficient-majorant constants**, not the actual absolute generating-function norms.

A strict \(j\)-to-\(\ell\) merge with \(t\) bumps has at most
\[
S(j,\ell)\binom{\ell}{t}
\]
candidate endpoints. Deduplication and removal only reduce this number. Combining induction on \(\ell\) with the homogeneous inverse estimate proves
\[
|\mu(p,u^a)|\le D_j(R)R^a
\qquad(j\ge1,\ a\ge0).
\]

For \(\mathcal S=\langle r,s\rangle\), \(r<s\):

- \(r\) is always indecomposable.
- \(s\) is indecomposable exactly when \(r\nmid s\).

Indeed, a decomposition of \(s\) cannot use a summand containing \(s\), so it must express \(s\) as a multiple of \(r\). Thus the two applications of the theorem give exactly
\[
|\mu(r^a,s^b)|
\le \min\{D_b(R)R^a,\ D_a(R)R^b\},
\qquad a,b\ge1,\quad r\nmid s.
\]

The qualification at line 184 is correct: when \(r\mid s\), the forward estimate remains proved, while this argument does not supply the reverse estimate.

Dropping indecomposability is not innocuous. For example, with repeated size \(u=4\) and core \((2,2)\), a core merge produces the forbidden core \((4)\). If one nevertheless extends the raw construction, its coefficient at \(x^2\) is
\[
\begin{aligned}
&\mu(2,2,4,4)+\mu(4,4,4)+\mu(2,4,6)
+\mu(4,8)+\mu(6,6)\\
&\qquad=-1+0+2-1-1=-1,
\end{aligned}
\]
rather than zero.

This is a counterexample to the **unrestricted transfer construction**, not to the displayed two-direction inequality. Necessity of \(r\nmid s\) for that inequality itself is not established.

**3. Third-row symmetry — PROVED**

The comparison in lines 203–249 is complete.

Identify corresponding states in the systems \((c,u)=(3,2)\) and \((2,3)\) by
\[
(c+uk_1,c+uk_2,c+uk_3),
\qquad 0\le k_1\le k_2\le k_3.
\]
Their same-length operators agree because the criterion depends only on these quotient coordinates.

Writing \(K=k_1+k_2+k_3\), a strict two-core candidate has the form
\[
\bigl(c+u(k_i+\varepsilon),\
2c+u(K-k_i+\delta)\bigr).
\]
The residues \(c\) and \(2c\) are distinct modulo \(u\) in both systems. Hence endpoint deduplication agrees.

For an alternative singleton index \(\ell\), the residuals in units of \(u\) are
\[
k_i+\varepsilon-k_\ell,\qquad
k_\ell-k_i+\delta.
\]
Their legality and the removal condition agree in the two systems.

The empty-bin possibilities have not been overlooked:

- Putting all three cores in the pair bin is forbidden by residues.
- Putting all three in the singleton bin exceeds its capacity, since the other two cores total at least \(2c>u\).

For two cores of distinct residues, the homogeneous operator is
\[
(I+xT_1)(I+xT_2),
\]
and the singleton forcing is \(1\). Formal coefficient induction therefore gives
\[
F_{\text{two distinct residues}}=-\frac1{(1+x)^2}.
\]
The singleton contribution also agrees in the two systems. Thus the full forcing vectors and homogeneous operators agree, proving
\[
m(a,3)=m(3,a)\qquad(a\ge0).
\]

**4. Majorant and exponential region — PROVED**

Set
\[
\alpha=(1-3/R)^{-1},\qquad
\beta=1+R^{-1},\qquad
t=\alpha\beta=\frac{R+1}{R-3},\qquad
E_j=\frac{j(j+1)-2}{2}.
\]

For \(d=j-\ell\ge1\), choosing block roots gives
\[
S(j,\ell)\le\binom j\ell\ell^d,
\]
and therefore
\[
S(j,\ell)\left(\frac{\ell!}{j!}\right)^2
\le\frac{\ell^d\ell!}{d!\,j!}
\le\frac1{d!}.
\]
Moreover,
\[
\alpha^j\beta^\ell\le t^j,\qquad E_j-E_\ell\ge j.
\]
After inserting the induction hypothesis into the defining recurrence for \(D_j\), the ratio to the proposed bound is at most
\[
\sum_{\ell<j}
S(j,\ell)\left(\frac{\ell!}{j!}\right)^2 2^{\ell-j}
\le e^{1/2}-1<1.
\]
The base case is equality. This proves
\[
\boxed{D_j(R)\le
2^{j-1}(j!)^2
\left(\frac{R+1}{R-3}\right)^{(j(j+1)-2)/2}}.
\]

Taking \(R=4j+3\) gives
\[
2^{j-1}(1+1/j)^{E_j}\le4^j,
\]
hence
\[
|\mu(p,u^a)|\le4^j(j!)^2(4j+3)^a.
\]
Both applications in (28) are valid for positive \(a,b\).

At \(R=4\),
\[
D_j(4)\le2^{j-1}(j!)^2 5^{E_j}
\le2^{j^2-1}5^{j^2}
\le10^{j^2}.
\]
For \(k=\min(a,b)\), \(M=\max(a,b)\), the two-direction estimate therefore yields
\[
|\mu(r^a,s^b)|\le10^{k^2}4^M
\qquad(r<s,\ r\nmid s).
\]
Consequently, the precise regional statement is
\[
\boxed{k^2\le M
\ \Longrightarrow\
|\mu(r^a,s^b)|\le40^M\le40^{a+b}.}
\]

This includes \((r,s)=(2,3)\). For \(m\), zero multiplicities are covered separately by the pure-boundary values and the convention \(m(0,0)=0\).

For a fixed \(\kappa>0\), the more general condition \(k^2\le\kappa M\) gives
\[
|\mu(r^a,s^b)|\le(4\cdot10^\kappa)^M.
\]
Without nondivisibility, the proved forward region is \(b^2\le a\), exactly as stated at line 502.

**5. Cancellation and obstruction claims — PROVED**

At zero bump cost, the transfer operator is the zeta matrix of ordinary coarsening. Admissible cores are closed under coarsening, so the restricted inverse has the ordinary interval Möbius entries. This proves (18)–(20).

For \(p=s^b\), \(b\ge2\), every strict coarsening lies above
\[
v=(2s,s^{b-2}).
\]
The row supported on \(p,v\), with values \(1,-1\), has cumulative sum one at \(p\) and zero at every strict coarsening. This proves the sparse inverse row (21). Subtracting the two transfer equations cancels the merged-core terms and leaves precisely (22). Its remaining cores still have length \(b\).

The proof of the general identity
\[
\sum_{t=0}^{\min(a,b)}
\mu(r^{a-t},s^{b-t},(r+s)^t)=0
\]
is also valid. With \(r<s\), a representation using at most one \(r\) per bin is unique: the difference between representations changes each \(r\)-count by a multiple of \(s/\gcd(r,s)\ge2\). Nonnegativity forces those changes to be nonnegative, and conservation forces them all to vanish. This validates the upper-ideal intersection and inclusion–exclusion argument, including the boundary cases \(a=1\) or \(b=1\).

For the obstruction, the core
\[
p=(6,12,24,\ldots,3\cdot2^j)
\]
has distinct subset sums. Grouping its occurrences gives an order isomorphism with the set-partition lattice: uniqueness of subset sums establishes both injectivity and order reflection. Therefore
\[
\mu(p)=(-1)^{j-1}(j-1)!.
\]
These are admissible cores, for example with repeated size \(u=2\). Thus a uniform bound exponential only in arbitrary core length is impossible.

The lower bound obtained by retaining \(\ell=j-1\) in the recurrence for \(D_j(R)\) also correctly shows that these particular majorant constants are not exponential in \(j\) at fixed \(R\). Neither obstruction disproves the desired two-size bound.

The three-size and distinct-size budget calculations are valid consequences of
\[
\ell\le n/2,\qquad d^2\le2n,\qquad \sum_i i\,m_i\le n.
\]
They are conditional implications, not established uniform estimates.

**6. Independent numerical checks**

All computations used Python arbitrary-precision integers or exact rational arithmetic.

The Möbius implementation constructs distinct grouping endpoints by inserting each original occurrence into an existing block or a new block, then applies
\[
\mu(p)=-\sum_{q>p}\mu(q).
\]
It does not use the transfer recurrence to compute Möbius values. For the four counterexample intervals below, endpoint sets were additionally reconstructed by repeated binary merges and agreed exactly.

| \((a,b)\) | Mass \(2a+3b\) | Distinct endpoints, including the source | Computed \(m(a,b)\) |
|---|---:|---:|---:|
| \((5,8)\) | 34 | 1,226 | 50 |
| \((8,5)\) | 31 | 1,064 | 47 |
| \((4,12)\) | 44 | 3,559 | −244 |
| \((12,4)\) | 36 | 2,650 | −242 |

Additional completed checks:

| Check | Range | Cases/result |
|---|---|---|
| Direct Möbius computation | All partitions without ones, masses \(2\)–\(24\) | 1,574 partitions |
| General two-size identity | \(1\le r<s\le8\), \(a,b\ge1\), \(ra+sb\le28\) | 937 identities; all zero |
| Third-row symmetry | \(0\le a\le12\) | 13 equalities |
| General transposition | \(1\le a<b\), \(a+b\le13\) | 36 pairs; only failure \((5,8)\) |
| Extended same-length criterion | Seven semigroup/repeated-generator choices; cores described below | 9,128 bump masks; all agree |
| Extended transfer identity | Same sources, \(0\le a\le3\), \(|p|+3u\le32\) | 3,312 coefficients; all agree |
| Homogeneous inverse sign and bounds | Ten source cores, lengths at most four, costs \(0\)–\(8\) | 546 entries and 90 cost slices; all pass |
| Sparse equal-core inverse row | \(1\le s\le5,\ 2\le b\le8\) | 35 rows; all agree |
| Factorial-core formula | \(1\le j\le7\) | Values \(1,-1,2,-6,24,-120,720\) |
| Majorant (25) | \(1\le j\le30\), \(R\in\{31/10,4,6,11,83\}\) | 150 exact comparisons; all pass |
| \(D_j(4)\le10^{j^2}\) | \(1\le j\le80\) | 80 exact comparisons; all pass |

The seven semigroup/repeated-generator choices were
\[
(\langle2,3\rangle;2),\quad(\langle2,3\rangle;3),\quad
(\langle3,4\rangle;3),\quad(\langle3,4\rangle;4),\quad
(\langle3,5\rangle;5),\quad(\langle4,6\rangle;6),\quad
(\langle3,4,5\rangle;5).
\]
The 1,007 source cores had length \(1\)–\(4\), entries at most \(12\), total mass at most \(22\), and excluded the repeated generator.

The inverse tests used:

- \(u=2\): \((3),(3,3),(3,5,7),(3,3,3,3)\);
- \(u=3\): \((2),(2,2),(2,5,8),(2,2,2,2),(6,9,12)\);
- \(u=5\): \((3,4,6)\).

For the fourth-row tail, exact rational arithmetic gives
\[
D_4(3099/1000)
\frac{(3099/4000)^{271}}{1-3099/4000}
=1.1337035860566168\ldots\times10^{-14}
<1.134\times10^{-14},
\]
confirming (41).

Reproducible programs are retained in the permitted working folder:

- check_poset.py (`check_poset.py`, retained working artifact)
- check_transfer.py (`check_transfer.py`, retained working artifact)
- check_bounds.py (`check_bounds.py`, retained working artifact)

**7. What was not verified**

- I did not reproduce the claimed computation of all 966,466 partitions through mass \(60\), the inherited-data comparisons, or the larger numerical tables.
- I verified the fourth-row tail bound, but did not independently recompute the coefficients through \(a=270\). Accordingly, I do **not** independently certify the finite-sum-dependent enclosure (42).
- I did not inspect the forbidden the reverse-transfer request programs, CSV files, or certificate files.
- I did not reassess the literature search or make a novelty claim.
- No Lean verification was performed.
- `nice -n 15` reported that setting priority was not permitted; the calculation nevertheless ran. Subsequent computations ran normally, as the request expressly allowed.
- The unrestricted exponential bounds for all \(m(a,b)\) and for \(T_0(n)\) remain unproved. The regional estimates reviewed here do not establish them.