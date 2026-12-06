PROVED: The row \(m(a,3)\) has an explicit rational generating function of denominator degree \(15\), and \(m(a,3)=m(3,a)\) for every \(a\ge0\).

- **PROVED:** The exact exponential growth rate in the limsup sense is \(\alpha=\rho^{-1/3}=1.4758074282\ldots\), where \(\rho\) is the smallest positive root of \(1-3z-z^2+z^3\).
- **PROVED:** More generally, all three-odd-exception generating functions over repeated twos have the same denominator. Explicit formulas appear below.
- **PROVED:** The additional structural input is an exact capacity-boundary criterion for alternative packings, followed by a solution of the resulting gap-state recurrence.
- **NUMERICAL:** Fresh full-column computations cover masses \(2\le n\le65\): 2,012,557 Möbius values, including all 384 two-size entries with \(2a+3b\le65\).
- **NUMERICAL:** The diagonal reaches \(m(13,13)=74,240,130\). The requested \((20,20)\) value was not reached.
- **NUMERICAL:** Independent survivor computations reach \(a=120,50,35\) for \(b=4,5,6\), respectively. The proved strips \(\min(a,b)\le3\) are exported through multiplicity \(1000\).
- **NUMERICAL:** No rational expression with both numerator and denominator degrees at most \(59,24,17\) fits the computed rows \(b=4,5,6\), respectively.
- **NUMERICAL:** Specified bounded rational, algebraic, and differential ansatzes for the bivariate series are excluded by exact finite-field ranks. This does not classify the unrestricted series.
- **NUMERICAL:** The three-size dataset contains all 2,375 nonempty triples with \(2a+3b+4c\le65\), including 1,575 triples with \(a,b,c>0\).
- **PROVED, previously known mechanism:** \(\mu(2^a,3,4^c)=(-1)^{a+c}\binom{a+c}{a}\).
- **CONJECTURE / EXACT REMAINING GAP:** Rationality for every fixed row, a uniform exponential bound \(C^{a+b}\), and the asymptotic diagonal growth rate remain unresolved.
- **CORRECTION:** ANS-081 does not establish general fixed-row rationality. Also, uniformly separated dominant singularities alone would not establish \(C^{a+b}\); row-dependent amplitudes require control.

**1. Definitions and the proved row**

All powers inside partitions denote multiplicities. Thus
\[
m(a,b)=\mu\bigl((2^a,3^b),(2a+3b)\bigr)
\]
is an additive integer-partition Möbius value, not the bottom value for multiplicative factorizations of \(2^a3^b\).

For a nonempty partition \(\lambda\), write
\[
\mu(\lambda)=\mu(\lambda,(|\lambda|)).
\]
The defining recurrence is
\[
\mu((n))=1,\qquad
\mu(\lambda)=-\sum_{\nu>\lambda}\mu(\nu),
\tag{1.1}
\]
where each distinct endpoint occurs once.

For generating functions only, set \(m(0,0)=0\). This convention does not affect any nonempty partition.

Define
\[
\begin{aligned}
P_3(x)={}&-x-x^2-x^4-2x^5+x^6+6x^7+4x^8\\
&-3x^{10}-2x^{11},\\
Q_3(x)={}&(1+x)^3(1-x^3)(1+3x^3-x^6-x^9).
\end{aligned}
\]

**Theorem 1.**
\[
\boxed{
\sum_{a\ge0}m(a,3)x^a
=\sum_{a\ge0}m(3,a)x^a
=\frac{P_3(x)}{Q_3(x)}.
}
\tag{1.2}
\]
The numerator and denominator are coprime.

The initial row is
\[
0,-1,2,-3,5,-8,13,-20,29,-42,60,-85,\ldots.
\]

The familiar smaller rows are
\[
\sum_{a\ge0}m(a,0)x^a=x-x^2,
\qquad
\sum_{a\ge0}m(a,1)x^a=\frac1{1+x},
\tag{1.3}
\]
and
\[
\sum_{a\ge0}m(a,2)x^a
=-\frac{1-x^2-x^3}{(1+x)(1-x^2-x^4)}.
\tag{1.4}
\]
Equation (1.4) is the previously established two-exception formula; the result proved here is (1.2) and its gap-state extension.

**2. The packing information that closes the three-exception case**

Fix either
\[
(s,p_0)=(2,3)\quad\text{or}\quad(s,p_0)=(3,2).
\]
Consider three exceptional parts
\[
p_i=p_0+s u_i,\qquad 0\le u_1\le u_2\le u_3,
\]
together with \(a\) copies of \(s\).

Set
\[
d=u_2-u_1,\qquad e=u_3-u_2.
\]
We will prove
\[
\mu(p_1,p_2,p_3,s^a)=(-1)^a g_{d,e}(a),
\tag{2.1}
\]
where the right side is independent of \(u_1\) and of which of the two pairs \((s,p_0)\) was chosen.

For \(a\ge2\), put
\[
X=(p_1,p_2,p_3,s^a),\qquad
A=(p_1,p_2,p_3,2s,s^{a-2}).
\]
Both are strictly below the top, so
\[
\sum_{Z\in U(X)\setminus U(A)}\mu(Z)=0.
\tag{2.2}
\]

Every surviving grouping contains at most one original \(s\)-part in each block. Otherwise that block accommodates the distinguished \(2s\)-part of \(A\).

Also, a target part equal to \(s\) must be a singleton original \(s\)-part:

- for \(s=2\), all exceptional parts exceed \(2\);
- for \(s=3\), an exceptional part is \(2\bmod3\), and two exceptional parts already have sum at least \(4\).

Consequently, every survivor is obtained by grouping the three exceptional parts and adding zero or one \(s\) to each resulting group. It remains essential to exclude endpoints admitting an *alternative* packing of \(A\).

**2.1. Capacity-boundary lemma**

Let \(u_1,\ldots,u_j\) be integer offsets. Construct target offsets by increasing selected occurrences by one. Let \(b_k\) be the number of occurrences increased from \(k\) to \(k+1\).

Then an alternative bijective assignment of original offsets to target offsets, with all assigned differences nonnegative, has some difference at least two if and only if
\[
\boxed{b_k>0\ \text{and}\ b_{k+1}>0\quad\text{for some }k.}
\tag{2.3}
\]

**Proof.** For any such assignment, the number of assigned intervals crossing the boundary between \(k\) and \(k+1\) is
\[
\#\{i:u_i\le k\}-\#\{i:v_i\le k\}=b_k.
\]
An assignment of difference at least two crosses two consecutive boundaries, so both corresponding boundary counts are positive.

Conversely, take one selected occurrence at \(k\) and one at \(k+1\). Their usual targets are \(k+1,k+2\). Exchange those targets. The two differences become \(2,0\), and all other assignments remain unchanged. ∎

In a survivor with three exceptional bins, each bin must contain exactly one original exceptional part. For \(s=2\), every such bin is odd; for \(s=3\), every such bin is \(2\bmod3\). Thus (2.3) applies directly.

It follows that a selection of bumps survives exactly when its occupied bump sites contain no consecutive integers.

This is a pointwise packing statement. It supplies information absent from the aggregate identities considered in ANS-091.

**2.2. The merged terms**

Let
\[
S=\{0,d,d+e\}
\]
as a set, and define
\[
k=|S|,\qquad
u=|S\cup(S+1)|,\qquad
i=\#\{v\in S:v-1,v+1\notin S\}.
\tag{2.4}
\]

Suppose two exceptional parts are merged and the remaining exceptional part stays separate.

The Möbius value of the resulting two-exception endpoint, with \(r\) repeated parts, is
\[
(-1)^{r+1}(r+1).
\tag{2.5}
\]

For \(s=2\), this follows from the unique odd part: the even merged part and the \(r\) twos have \(r+1\) distinct orderings.

For \(s=3\), the two exceptional residues are \(1\) and \(2\). They cannot exchange roles in a packing. Subtracting the upper sum after merging two repeated threes gives the three bump terms; the one-core terms cancel. Induction from the values \(-1,2\) gives
\[
f(r)=-2f(r-1)-f(r-2)=(-1)^{r+1}(r+1).
\]
This argument holds simultaneously for all exceptional sizes in these residue classes.

The distinct surviving two-core endpoints are counted as follows:

| Number of bumps | Number of endpoints | Reason |
|---:|---:|---|
| \(0\) | \(k\) | Choose the singleton exceptional value |
| \(1\) | \(u\) | Its resulting offset belongs to \(S\cup(S+1)\) |
| \(2\) | \(i\) | A neighboring singleton choice would create slack two |

For the last row, an alternative singleton offset one unit larger or smaller changes the two slacks from \((1,1)\) to \((0,2)\) or \((2,0)\). No other alternative can have nonnegative slacks summing to two.

Their total contribution is therefore
\[
(-1)^{a+1}
\left[k(a+1)-ua+i(a-1)\right].
\tag{2.6}
\]

If all three exceptional parts are merged, the zero-bump and one-bump contributions cancel. Indeed, for a single exceptional part \(p>s\),
\[
\mu(p,s^r)=(-1)^r.
\]
This follows from the same upper-sum subtraction: its only strict survivor is the single bump, with initial values \(1,-1\).

**2.3. Exact recurrence**

Let \(\mathcal T(d,e)\) consist of the distinct triples \((d',e',h)\) obtained by:

1. starting with offsets \(0,d,d+e\);
2. bumping a nonempty selection of occurrences;
3. excluding selections with consecutive occupied bump sites;
4. sorting the resulting offsets and recording their two gaps;
5. recording the total number \(h\) of bumps.

Duplicate occurrences are handled by selecting a count at each occupied site, rather than labeling identical choices.

Equation (2.2), the nonmerged survivors, and (2.6) give
\[
\boxed{
g_{d,e}(a)
=(k-u+i)a+(k-i)
+\sum_{\substack{(d',e',h)\in\mathcal T(d,e)\\h\le a}}
(-1)^{h+1}g_{d',e'}(a-h)
}
\tag{2.7}
\]
for \(a\ge2\).

The initial values are
\[
g_{d,e}(0)=k-1
\tag{2.8}
\]
and
\[
g_{d,e}(1)
=2k-u+
\sum_{\substack{(d',e',1)\in\mathcal T(d,e)}}g_{d',e'}(0).
\tag{2.9}
\]

To verify (2.8), the three-part partition has \(k\) distinct two-part coarsenings, each of value \(-1\), and one top.

For (2.9), enumerate the coarsenings of the four original parts. There are \(u+1\) distinct two-part endpoints; the three-part endpoints comprise the single bumps and \(k\) exceptional-pair merges, each of the latter having value \(2\). Substituting these counts into (1.1) gives (2.9).

All quantities in (2.7)–(2.9) depend only on the gaps. Induction on \(a\) proves (2.1), including its independence of the common offset and of the two choices of \((s,p_0)\).

**3. Explicit solution of the infinite gap system**

Write
\[
U_{d,e}(t)=\sum_{a\ge0}g_{d,e}(a)t^a.
\]
Summing (2.7), with the initial corrections (2.8)–(2.9), gives
\[
\boxed{
U_{d,e}
-\sum_{(d',e',h)\in\mathcal T(d,e)}
(-1)^{h+1}t^hU_{d',e'}
=
\frac{k-1+(2-u)t+(i-1)t^2}{(1-t)^2}.
}
\tag{3.1}
\]
Every term in the sum contains a positive power of \(t\), so this system has a unique formal-power-series solution.

Define
\[
\begin{aligned}
Q(t)&=(1-t)^3(1+t^3)(1-3t^3-t^6+t^9),\\
N(t)&=t-t^2-t^4+2t^5+t^6-6t^7+4t^8-3t^{10}+2t^{11},\\
A(t)&=t^9+t^8-t^6-t^5-t^4-2t^3-t^2-1,\\
E(t)&=t^{10}-t^8+t^7-2t^5-t^4-1,\\
J(t)&=(t^2+1)(t^2-t-1)(t^4-t^2-1),\\
K(t)&=(t+1)(t^2-t-1)(t^2-t+1)(t^3-t-1).
\end{aligned}
\tag{3.2}
\]
Let
\[
H_0=E,\qquad H_1=A,\qquad H_{r+2}=H_{r+1}+H_r,
\tag{3.3}
\]
and \(B(t)=(1-t)^{-3}\).

**Theorem 2.** The solution of (3.1) is
\[
\boxed{
\begin{aligned}
U_{0,0}&=\frac{N}{Q},\\
U_{0,1}&=B+\frac{t^4K}{Q},\\
U_{0,e}&=B-\frac{t^{2e}H_{e-2}}Q &&(e\ge2),\\
U_{d,0}&=B+\frac{t^{d+3}J}Q &&(d\ge1),\\
U_{d,e}&=2B-\frac{t^{d+2e}H_e}Q &&(d,e\ge1).
\end{aligned}}
\tag{3.4}
\]

**Proof.** Substitute (3.4) into (3.1). Here are representative boundary and interior equations:
\[
(1-t^3)U_{0,0}-tU_{0,1}+t^2U_{1,0}=0,
\tag{3.5}
\]
\[
U_{0,1}-tU_{1,0}-tU_{0,2}+t^2U_{0,0}
=\frac{1-t-t^2}{(1-t)^2},
\tag{3.6}
\]
\[
U_{1,0}-tU_{0,0}-tU_{1,1}+t^2U_{2,0}
=\frac{1-t-t^2}{(1-t)^2}.
\tag{3.7}
\]

For \(d,e\ge2\), the equation is
\[
\begin{aligned}
(1-t^3)U_{d,e}
&-t(U_{d-1,e}+U_{d+1,e-1}+U_{d,e+1})\\
&+t^2(U_{d,e-1}+U_{d-1,e+1}+U_{d+1,e})=2.
\end{aligned}
\tag{3.8}
\]
Its constant part is \(2\), and its remaining part vanishes using
\(H_{e+1}=H_e+H_{e-1}\).

For completeness, the infinite substitution check reduces to finitely many polynomial identities as follows.

- For fixed \(e\), every residual in the class \(d\ge2\) is a linear combination of \(1,t^d\). Checking \(d=2,3\) proves it vanishes throughout that class.
- For fixed \(d=0,1,2,3\), every residual in the class \(e\ge3\) is a linear combination of
  \[
  1,\quad t^{2e}F_e,\quad t^{2e}F_{e-1},
  \]
  where \(F_e\) is Fibonacci. Such a sequence satisfies the shift recurrence
  \[
  (\mathsf E-1)(\mathsf E^2-t^2\mathsf E-t^4)R_e=0.
  \]
  Therefore its values at \(e=3,4,5\) determine all later values.
- The remaining cases are \(e=0,1,2\), checked directly.

Thus it suffices to substitute at
\[
d\in\{0,1,2,3\},\qquad e\in\{0,1,2,3,4,5\}.
\]
After multiplying by \(Q(t)(1-t)^2\), these are polynomial identities obtained by expansion from (3.2)–(3.3). All residuals are zero. The supplied `certify_odd3.py` performs these exact expansions, checks the symbolic interior equation, and additionally verifies all \(0\le d,e\le7\).

Uniqueness of (3.1) proves (3.4). ∎

Taking \(d=e=0\) and replacing \(t\) by \(-x\) proves Theorem 1. The two choices \((s,p_0)=(2,3),(3,2)\) give the equality \(m(a,3)=m(3,a)\).

This proof solves an infinite state system; it does not assume that the number of gap states is finite.

**3.1. Dominant singularities and a coefficient bound**

Let \(\rho\) be the smallest positive root of
\[
1-3z-z^2+z^3.
\]
The three roots lie respectively in
\[
(-2,-1),\qquad(0,1/3),\qquad(2,3).
\]
These disjoint intervals account for all three roots. Exact polynomial arithmetic gives
\[
\gcd(N,Q)=1.
\]
Hence the radius of convergence of \(U_{0,0}\), and of the signed row series, is \(\rho^{1/3}\). Therefore
\[
\boxed{
\limsup_{a\to\infty}|m(a,3)|^{1/a}
=\rho^{-1/3}.
}
\tag{3.9}
\]
Numerically,
\[
\rho=0.311107817465982\ldots,\qquad
\rho^{-1/3}=1.475807428212618\ldots.
\]

An explicit elementary bound follows on \(|t|=1/2\):
\[
|Q(t)|\ge
\frac18\cdot\frac78\cdot\frac{311}{512}.
\]
Using the absolute coefficient sum of \(N\) on this circle and Cauchy’s estimate gives
\[
\boxed{
|m(a,3)|\le\frac{4480}{311}\,2^a<15\cdot2^a.
}
\tag{3.10}
\]

The analogous bound holds for \(m(3,a)\).

**4. Exact algorithms and their limits**

**4.1. Structure of the two-size upper interval**

For \(k\ge2\), define
\[
r(k)=2k\bmod3\in\{0,1,2\},\qquad s(k)=k\bmod2\in\{0,1\},
\]
and
\[
t(k)=\frac{k-2r(k)-3s(k)}6.
\]
Then \(t(k)\ge0\), and every representation \(k=2i+3j\) has the form
\[
i=r(k)+3u,\qquad j=s(k)+2v,\qquad u+v=t(k).
\tag{4.1}
\]

For a partition \(\lambda\) of \(2a+3b\) with parts at least two, put
\[
R(\lambda)=\sum r(\lambda_i),\qquad
S(\lambda)=\sum s(\lambda_i).
\]
Then
\[
\boxed{
(2^a,3^b)\preceq\lambda
\iff R(\lambda)\le a,\quad S(\lambda)\le b.
}
\tag{4.2}
\]

**Proof.** Necessity follows from (4.1). Conversely, the common mass implies
\[
a-R=3U,\qquad b-S=2V,\qquad U+V=\sum t(\lambda_i)
\]
for nonnegative integers \(U,V\). Distribute the available \(t(\lambda_i)\) tokens between the two colors with totals \(U,V\), and apply (4.1) in each bin. ∎

`interval.py` uses (4.2) for duplicate-free interval generation. It also counts the interval by the unbounded-knapsack product
\[
\prod_{k\ge2}\frac1{1-z^k x^{r(k)}y^{s(k)}},
\tag{4.3}
\]
retaining mass \(2a+3b\) and residue totals at most \(a,b\).

In particular,
\[
\boxed{|U(2^{20},3^{20})|=19,256,811.}
\tag{4.4}
\]

**4.2. Möbius evaluation by bitset reachability**

Order the generated partitions by increasing number of parts. For each partition \(\lambda\), form all distinct binary-merge children \(w\), and compute
\[
U^+(\lambda)=\bigcup_w\bigl(\{w\}\cup U^+(w)\bigr)
\]
as a bitset. Then apply (1.1).

Every grouping can be performed by successive binary merges, so this union is exactly the strict upper set. Bitset union removes all multiple representations of the same endpoint.

The implementation `columns.cpp` computes entire no-ones columns, allowing the same run to supply both requested tables. It uses 128-bit intermediate sums and checks every stored value before converting to signed 64-bit integers. No overflow occurred.

This algorithm reached mass \(65\). A triangular dense-bitset representation for (4.4) would require approximately \(23\) TB just for reachability bits. Consequently, this implementation did not evaluate \(m(20,20)\). Counting the interval is much cheaper than evaluating its Möbius function.

**4.3. Fixed-row survivor dynamic programming**

For a core \(p=(p_1,\ldots,p_j)\), \(p_i\ge3\), and repeated twos, `survivor.py` uses
\[
\mu(p,2^a)
=-\sum_{\substack{(q,h)\text{ strict surviving endpoint}\\h\le a}}
\mu(q,2^{a-h}).
\tag{4.5}
\]

Candidates are formed by grouping core parts and adding zero or one two to each resulting core bin. They are deduplicated before summation.

For a candidate \(q\) using \(h\) twos, an alternative packing is forbidden exactly when the original core can be assigned to its bins with even nonnegative residuals and at least one residual at least four. A subset dynamic program assigns the original core occurrences to bins and records whether such a residual occurred.

Only positivity of feasibility is used; packing multiplicities never weight a Möbius summand. Every strict candidate has fewer total parts, so the recursion terminates.

This is the general survivor recurrence, implemented with an explicit symmetry-aware packing test. The gap solution above accelerates the all-odd three-core subclass.

**5. Exact data, growth diagnostics, and signs**

The saved ranges are:

| Dataset | Exact range |
|---|---|
| Two-size mass triangle | \(a,b\ge0,\ 0<2a+3b\le65\): 384 values |
| Independent three-exception recurrence | \(b=3,\ 0\le a\le120\) |
| General survivor row | \(b=4,\ 0\le a\le120\) |
| General survivor row | \(b=5,\ 0\le a\le50\) |
| General survivor row | \(b=6,\ 0\le a\le35\) |
| Proved-formula exports | \(1\le\min(a,b)\le3\), other multiplicity through \(1000\) |
| Three-size mass region | \(0<2a+3b+4c\le65\): 2,375 values |

Some distant entries are
\[
\begin{aligned}
m(120,3)&=199226863031319791602,\\
m(120,4)&=8274411113948661856144819,\\
m(50,5)&=-3565735476237,\\
m(35,6)&=-5529084286.
\end{aligned}
\]

A central portion of the two-size table is:

| \(a\backslash b\) | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | −3 | 5 | −8 | 13 | −20 | 29 |
| 4 | 5 | −8 | 13 | −22 | 37 | −60 |
| 5 | −8 | 13 | −18 | 23 | −31 | 50 |
| 6 | 13 | −22 | 23 | −4 | −57 | 173 |
| 7 | −20 | 37 | −31 | −57 | 343 | −1014 |
| 8 | 29 | −60 | 47 | 181 | −1016 | 3193 |

In particular, the full table is not symmetric:
\[
\boxed{m(5,8)=50\ne47=m(8,5).}
\tag{5.1}
\]
The first asymmetry by total multiplicity occurs at \(a+b=13\), within the complete computed range.

**5.1. Diagonal**

The following roots are finite diagnostics, not estimates certified to converge.

| \(a\) | \(m(a,a)\) | \(|m(a,a)|^{1/a}\) | \(|m(a,a)|^{1/(2a)}\) |
|---:|---:|---:|---:|
| 3 | −3 | 1.442250 | 1.200937 |
| 4 | −8 | 1.681793 | 1.296840 |
| 5 | −18 | 1.782602 | 1.335141 |
| 6 | −4 | 1.259921 | 1.122462 |
| 7 | 343 | 2.302422 | 1.517373 |
| 8 | 3193 | 2.741731 | 1.655817 |
| 9 | 19671 | 2.999797 | 1.731992 |
| 10 | 103457 | 3.173043 | 1.781304 |
| 11 | 580829 | 3.341984 | 1.828109 |
| 12 | 5417043 | 3.640381 | 1.907978 |
| 13 | 74240130 | 4.031194 | 2.007783 |

These data are insufficient to identify an asymptotic diagonal growth rate. In particular, the final displayed value does not prove an eventual per-part growth constant exceeding \(2\).

**5.2. Maxima at fixed total multiplicity**

Combining the mass triangle with the proved strips supplies complete maxima through \(N=23\):
\[
M_N=\max_{a+b=N}|m(a,b)|^{1/N}.
\]

| \(N\) | A maximizing \((a,b)\) | \(|m(a,b)|\) | \(M_N\) |
|---:|---:|---:|---:|
| 12 | \((8,4)\) | 60 | 1.406628 |
| 13 | \((9,4)\) | 91 | 1.414801 |
| 14 | \((7,7)\) | 343 | 1.517373 |
| 15 | \((8,7)\) | 1016 | 1.586571 |
| 16 | \((8,8)\) | 3193 | 1.655817 |
| 17 | \((9,8)\) | 7623 | 1.691844 |
| 18 | \((9,9)\) | 19671 | 1.731992 |
| 19 | \((9,10)\) | 43329 | 1.754046 |
| 20 | \((10,10)\) | 103457 | 1.781304 |
| 21 | \((10,11)\) | 222301 | 1.797282 |
| 22 | \((11,11)\) | 580829 | 1.828109 |
| 23 | \((11,12)\) | 1519908 | 1.856841 |

No complete maximum is claimed for \(N\ge24\).

**5.3. Signs**

The expected sign \((-1)^{a+b-1}\) first fails by total multiplicity at
\[
\boxed{m(6,7)=-57,\qquad a+b=13.}
\tag{5.2}
\]

The fixed-row computations give these finite sign runs:

| Row | Expected sign holds | Opposite sign holds |
|---|---|---|
| \(b=3\) | \(1\le a\le120\) | None in that range |
| \(b=4\) | \(1\le a\le18\) | \(19\le a\le120\) |
| \(b=5\) | \(1\le a\le11\) | \(12\le a\le50\) |
| \(b=6\) | \(1\le a\le6\) | \(7\le a\le35\) |

These are numerical statements about the specified ranges, not eventual-sign theorems.

**6. Guessing results and precisely bounded exclusions**

All rank calculations below use the prime \(1,000,000,007\). A matrix with integer entries that has full column rank modulo this prime also has full column rank over \(\mathbb Q\). Thus the reported exclusions are exact for their bounded ansatz classes.

They do not exclude relations of larger degree or order, or an arbitrarily long transient before a constant-coefficient recurrence begins.

**6.1. Fixed rows**

For \(b=3\), the first 30 coefficients produced the degree-15 denominator in (1.2). The generic initial Padé model had at most 30 free coefficients. All 91 additional independently computed coefficients passed. The reduced formula has numerator degree 11, hence 27 free coefficients after normalizing the denominator. Section 3 supplies the proof independently of this finite agreement.

For \(b=4,5,6\), no rational formula was found:

| Row | Coefficients | Tested \(\deg P,\deg Q\le d\) | Unknowns in \(P+QF_b=0\) | Rank | Excess equations |
|---:|---:|---:|---:|---:|---:|
| 4 | 121 | 40 | 82 | 82 | 39 |
| 4 | 121 | 59 | 120 | 120 | 1 |
| 5 | 51 | 24 | 50 | 50 | 1 |
| 6 | 36 | 17 | 36 | 36 | 0 |

Additional row-\(4\) exclusions are:

| Ansatz | Unknowns | Equations | Rank |
|---|---:|---:|---:|
| \(\sum_{j=0}^2 P_j(x)F_4^j=0,\ \deg P_j\le12\) | 39 | 121 | 39 |
| \(\sum_{j=0}^3 P_j(x)F_4^j=0,\ \deg P_j\le8\) | 36 | 121 | 36 |
| \(\sum_{j=0}^4 P_j(x)\theta^jF_4=0,\ \deg P_j\le12\) | 65 | 121 | 65 |
| \(\sum_{j=0}^6 P_j(x)\theta^jF_4=0,\ \deg P_j\le8\) | 63 | 121 | 63 |

Here \(\theta=x\,d/dx\).

The new dominant denominator factors for rows \(2,3\), in the sign-normalized variable, are
\[
1-t^2-t^4,\qquad 1-3t^3-t^6+t^9.
\]
Two factors do not establish a pattern in \(b\), and the unsuccessful row-\(4\) fits do not justify inventing one.

**6.2. Bivariate series**

Let
\[
F(x,y)=\sum_{a,b\ge0}m(a,b)x^ay^b.
\]
The tests use 955 known coefficients forming a coordinatewise downward-closed domain. Therefore every coefficient convolution used in an equation is fully known.

For algebraic tests, each polynomial coefficient has the stated bidegree bound.

| Ansatz | Unknowns | Equations | Rank | Excess |
|---|---:|---:|---:|---:|
| \(P_0+P_1F=0\), bidegree \((10,10)\) | 242 | 955 | 242 | 713 |
| \(\sum_{j=0}^2P_jF^j=0\), bidegree \((5,5)\) | 108 | 955 | 108 | 847 |
| \(\sum_{j=0}^3P_jF^j=0\), bidegree \((4,4)\) | 100 | 955 | 100 | 855 |
| \(\sum_{j=0}^4P_jF^j=0\), bidegree \((4,4)\) | 125 | 955 | 125 | 830 |
| Pure \(\theta_x\) equation, order \(6\), bidegree \((4,4)\) | 175 | 955 | 175 | 780 |
| Pure \(\theta_y\) equation, order \(6\), bidegree \((4,4)\) | 175 | 955 | 175 | 780 |
| Mixed Euler derivatives, total order \(3\), bidegree \((3,3)\) | 160 | 955 | 160 | 795 |

For example, the pure-\(\theta_x\) class is
\[
\sum_{j=0}^{6}P_j(x,y)\theta_x^jF=0.
\]
The mixed class includes all \(\theta_x^i\theta_y^j\) with \(i+j\le3\).

**Conclusion of the guessing experiment:** no relation in these classes exists. Rationality, algebraicity, and D-finiteness without degree bounds remain undecided.

**7. The family \((2^a,3^b,4^c)\)**

Write
\[
h(a,b,c)=\mu(2^a,3^b,4^c).
\]

A complete slice has a simple formula:
\[
\boxed{
h(a,1,c)=(-1)^{a+c}\binom{a+c}{a},
\qquad
\sum_{a,c\ge0}h(a,1,c)x^az^c=\frac1{1+x+z}.
}
\tag{7.1}
\]

**Proof.** There is exactly one odd part. The pointed sign-reversing argument gives the sign \((-1)^{a+c}\) times the number of orders of the remaining even parts, namely \(\binom{a+c}{a}\). Summing the binomial expansion gives the generating function. ∎

This is an application of the existing pointed mechanism, not a new general product formula.

For \(c=2\), a small table is:

| \(a\backslash b\) | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|
| 1 | −3 | 6 | −10 | 15 |
| 2 | 6 | −16 | 28 | −44 |
| 3 | −10 | 32 | −65 | 105 |
| 4 | 15 | −55 | 124 | −192 |

The three-way diagonal is:

| \(a\) | \(h(a,a,a)\) | \(|h(a,a,a)|^{1/(3a)}\) |
|---:|---:|---:|
| 1 | 2 | 1.259921 |
| 2 | −16 | 1.587401 |
| 3 | 149 | 1.743673 |
| 4 | −489 | 1.675364 |
| 5 | 31900 | 1.996424 |
| 6 | −4852485 | 2.352028 |
| 7 | −147480603 | 2.448992 |

Again, these finite roots do not determine an asymptotic growth rate.

Among strictly positive triples, the first sign failure by total multiplicity occurs at total multiplicity \(12\); one witness is
\[
h(3,6,3)=141,
\]
whereas \((-1)^{3+6+3-1}=-1\).

For
\[
G(x,y,z)=\sum h(a,b,c)x^ay^bz^c,
\]
with the empty coefficient set to zero, the complete mass region supplies 2,376 equations:

| Ansatz | Unknowns | Rank | Excess equations |
|---|---:|---:|---:|
| Rational, numerator and denominator tridegree \((3,3,3)\) | 128 | 128 | 2248 |
| Algebraic degree \(2\), coefficient tridegree \((2,2,2)\) | 81 | 81 | 2295 |
| Pure \(\theta_x\) equation, order \(4\), coefficient tridegree \((2,2,2)\) | 135 | 135 | 2241 |

No general product, determinant, continued-fraction, or lattice-path evaluation is established by these data. The capacity-boundary description does provide a local path-like model for the unmerged sector, but the merged sectors remain essential.

**8. Exact remaining gaps and source corrections**

**8.1. Fixed-row rationality was not an established premise**

the two-size-table request, lines 16–17, says:

> “rows (fixed b) are known to be eventually governed by rational generating functions”

**GAP in the stated premise.** ANS-081, lines 10–14, proves a growth-rate bound and explicitly says that rationality is not needed. Lines 466–466 expressly exclude a general rationality conclusion for arbitrary exceptional parts and the unpointed two-size family.

The correction is to treat fixed-row rationality as a question. This report settles row \(3\), but not all rows.

**8.2. Uniform pole radii alone do not imply a uniform two-parameter bound**

The inference in the two-size-table request, lines 21–22, needs an additional amplitude hypothesis.

For example,
\[
F_b(x)=\frac{b!\,x^b}{1-x}
\]
has radius of convergence \(1\) for every \(b\), yet
\[
[x^b]F_b=b!
\]
is not bounded by \(C^{2b}\) for any constant \(C\).

A sufficient replacement is:

> There exist \(r>0\), \(A,B\ge1\), such that every \(F_b\) is analytic on a neighborhood of \(|x|\le r\) and
> \[
> \sup_{|x|=r}|F_b(x)|\le AB^b.
> \tag{8.1}
> \]

Then Cauchy’s estimate gives
\[
|m(a,b)|\le AB^b r^{-a},
\]
which is bounded by \(C^{a+b}\) for a suitable absolute \(C\), apart from the separately defined empty case.

Neither a common admissible \(r\) nor the exponential-in-\(b\) amplitude bound in (8.1) is proved here.

**8.3. The precise step that stops the three-core proof from extending**

The closing step in §2 is:

> Every proper exceptional merge leaves at most two exceptional parts, whose contributions can be evaluated explicitly.

That statement is true for three exceptional parts and fails for four. Merging a pair of four odd exceptional parts leaves a mixed core
\[
(3+2u,\ 3+2v,\ 6+2w),
\tag{8.2}
\]
still with three exceptional parts. The all-odd formula (3.4) does not evaluate this family.

In addition, the unmerged four-core sector has three gaps and requires its own boundary solution. Merely retaining the same no-consecutive-bump rule does not eliminate the mixed-core source terms.

Thus a concrete next missing ingredient is control of the generating functions
\[
\sum_{a\ge0}
\mu(3+2u,3+2v,6+2w,2^a)t^a
\tag{8.3}
\]
together with the four-core gap resolvent. For the full exponential-bound question, this control must extend through all core lengths with an estimate such as (8.1).

The new structural input here is the exact boundary-flow test (2.3), combined with the full survivor recurrence. It is not a deduction from the residue fiber sums or two-size cancellation identity alone, and therefore does not conflict with ANS-091’s kernel obstruction.

**9. Reproducibility, verification, and prior-work search**

The principal exact data files are:

- `table.csv` (retained author data): all requested two- and three-size entries through mass \(65\).
- `proved_strips.csv` (retained author data): proved strips through multiplicity \(1000\).
- `row_b3.json`, `row_b4.json`, `row_b5.json`, `row_b6.json`: independently computed fixed rows.
- `interval_counts.csv`: exact diagonal interval cardinalities through \((20,20)\).
- `analysis.json`, `length_maxima.json`: finite growth diagnostics.
- `row_fits.json`, `bivariate_fits.json`, `three_fits.json`: ansatz dimensions and exact ranks.
- `manifest.json` (retained author manifest): SHA-256 hashes of programs and data.

The principal programs are `columns.cpp`, `interval.py`, `survivor.py`, `odd3.py`, `certify_odd3.py`, and the three `fit_*.py` scripts.

Fresh verification completed with:

| Verification | Cases | Failures |
|---|---:|---:|
| Independent set-partition enumeration versus saved table, mass at most \(22\) | 135 | 0 |
| Survivor recurrence versus full columns, mass at most \(30\) | 296 | 0 |
| Residue interval generation and counting versus direct coarsenings | 43 | 0 |
| Arbitrary three-odd-core values versus direct enumeration | 175 | 0 |
| Arbitrary three-\(2\bmod3\)-core values versus direct enumeration | 175 | 0 |
| Coefficient checks for the explicit gap formulas | 400 | 0 |
| Symbolic gap-state identities, \(0\le d,e\le7\) | 64 | 0 |
| Pointed three-size slice (7.1) against the saved table | 272 | 0 |

The finite symbolic checks are accompanied by the infinite-family reduction in §3; the theorem is not inferred from checking 64 states.

The search began after the clock reading **2026-12-06 21:08:54 JST**. Final data verification was recorded at **2026-12-06 21:23:12 JST**. Both times were read using the prescribed `TZ=Asia/Tokyo date` command.

The search covered A369713, the pointed-coarsening paper, multiset-partition Möbius generating functions, the trureturing issue, and Left to Solve pull requests.

- The [Mirzavaziri–Yaqubi paper](https://arxiv.org/html/2611.18194v1) supplies the prior pointed mechanism and finite repeated-prime examples.
- [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640) was read through the GitHub connector. Its \(344\) witness concerns the two-coordinate multiset-partition interval. It is distinct from the scalar value \(m(7,7)=343\) computed here.
- GitHub search returned [PR 81528](https://github.com/lefttosolve2/open-math-agents/pull/81528), [PR 142845](https://github.com/lefttosolve2/open-math-agents/pull/142845), and [PR 152491](https://github.com/lefttosolve2/open-math-agents/pull/152491). Their descriptions were inspected; this was not a complete audit of their proof files.
- Direct retrieval of the OEIS entry and its internal page failed. The [Left to Solve problem page](https://lefttosolve.com/p/oeis-a369713) was accessible.

This search does not establish worldwide novelty of the row formula.

No Lean process or outward write was performed. The requested priority adjustment was refused, and subsequent computations ran without `nice`, as authorized. A memory-size diagnostic was also denied and was not pursued. All programs and scratch files were written inside the designated work folder; no answer file was written manually.