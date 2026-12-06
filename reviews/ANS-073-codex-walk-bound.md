PROVED: For every core \(\nu\) and \(k\ge|\nu|\), the assembly walk sum satisfies \(\displaystyle \sum_y |W_k(\nu,y)|\,6^{-(|y|-|\nu|)}\le14^{d(\nu)}\), where \(d(\nu)\) counts distinct part sizes. Thus (W2) is proved for weights at least \(6\), and also for weights at least \(5.22\) with constant \(14151\).

- **PROVED:** The walk estimate is uniform in the number of parts, includes terminal endpoints, and replaces the previous factor exponential in \(\ell(\nu)\) by one exponential in \(d(\nu)=O(\sqrt{k})\).
- **PROVED:** Any realization of the factorization poset of \(n\) as an upper interval in \(P_K\) requires \(K\ge\tau(n)-2\); for square \(n\), it requires \(K\ge\tau(n)-1\). The mixed-radix size loss is therefore unavoidable throughout this class of reductions.
- **PROVED:** The distinguishable-part formula extends to a separating-subset-sum criterion and to simultaneous coordinate congruences for vector partitions.
- **PROVED:** Assuming both (M) and (U2), with constants \(c,A,B\), one obtains \(S(k)\le(2e^c\max(\sqrt A,B))^k\). Neither assumption alone supplies that implication in the available material.
- **NUMERICAL:** New walk computations checked every applicable core and endpoint of total size at most \(20\), including 106,826 terminal-correction identities, with no failures.
- **NUMERICAL:** Checks against existing Möbius tables covered all 2,713 partitions of \(1\le k\le20\). The two teams’ absolute and signed sums agree throughout \(1\le k\le45\).
- **NUMERICAL:** The reported data through \(70\) have their largest observed \(S(k)^{1/k}\) at \(k=66\), approximately \(2.338036\). They establish neither exponential nor superexponential asymptotics.
- **EXACT REMAINING GAP:** Uniform exponential bounds for the signed merge corrections and terminal core values remain unproved. In particular, neither (M), (U2), nor the unrestricted bound \(a(n)\le n^c\) is proved here.
- **BLOCKED VERIFICATION:** Fresh regeneration of every interval Möbius value through \(20\) was stopped after the prescribed `nice -n 15` invocation reported a permission error. The successful checks below distinguish fresh computations from checks using existing tables.

**1. Notation and source references**

Let \(P_k\) be the integer partitions of \(k\), ordered by merging parts, and write
\[
\mu_k(x)=\mu_{P_k}(x,(k)),\qquad
S(k)=\sum_{x\vdash k}|\mu_k(x)|.
\]
A **core** has all parts at least \(2\), including the empty core. Put
\[
c_\nu(m)=\mu_{|\nu|+m}(\nu\cup1^m).
\]

For cores, \(\nu\le^*y\) means that the parts of \(\nu\) pack into bins of capacities \(y_i\). Deleting the ones identifies the relevant intervals with this packing poset.

The following abbreviations specify the local sources used for line references:

| Abbreviation | File |
|---|---|
| U | `proofs/upper_bounds.md` (this repository) |
| V | `proofs/merge_vanishing.md` (this repository) |
| X | `proofs/crosscut.md` (this repository) |
| C | `conjectures.md` (this repository) |
| N4 | internal working note (not published) |
| N5 | internal working note (not published) |

The merge correction \(M_k(y)\) below is different from the conjecture named **(M)**.

**2. PROVED: the uniform weighted walk bound**

A unit-bump step increases a nonempty selection of parts by one. Equal parts are represented canonically: within each equal-value block, the selected coordinates form a suffix. The step is **allowed** when it does not bump parts of two consecutive sizes.

For fixed \(k\), a core is terminal when its mass is \(k-1\) or \(k\). Define
\[
W_k(\nu,y)=
\sum_{\substack{\nu=y_0\to\cdots\to y_r=y\\
|y_i|\le k-2\ (i<r)}}(-1)^r.
\]
The empty walk contributes \(1\). Endpoints have mass at most \(k\).

Here is a more general form of the first-line result.

**Theorem.** For \(x>1\), set
\[
C_x=1+\frac1{x-1}+x^2.
\]
For every \(R>C_x\), every core \(\nu\), and every \(k\ge|\nu|\),
\[
\boxed{
\sum_y|W_k(\nu,y)|R^{-(|y|-|\nu|)}
\le
\left(\frac{x(R+1)}{R-C_x}\right)^{d(\nu)}.
}
\tag{2.1}
\]

This includes the empty core, whose walk sum consists only of its identity walk.

*Proof.*

First remove the terminal restriction and denote the resulting walk sum by \(W_\infty(\nu,y)\). Put \(d=d(\nu)\). We prove
\[
A_h:=
\sum_{|y|=|\nu|+h}|W_\infty(\nu,y)|
\le x^d C_x^h
\qquad(h\ge0).
\tag{2.2}
\]

Apply the following sign-reversing involution to allowed walks.

- Split a nonsingleton step \(E\) into \(\{\max E\}\), followed by \(E\setminus\{\max E\}\).
- Merge adjacent steps \(\{j\},E\), with \(j>\max E\), when their union is an allowed step.
- Perform the first available operation.

Splitting is valid: moving the greatest selected coordinate first preserves sortedness, and the remaining selected values still contain no consecutive pair. It preserves the endpoint. Merging reverses this operation.

The only possible obstruction to the first-operation rule being an involution is interference one step earlier. Suppose that earlier step is \(\{j\}\), the next step is \(E\), and \(i=\max E<j\). Interference would require \(\{j\}\cup E\) to be forbidden while \(\{j,i\}\) is allowed.

Let \(q\) be the configuration before the \(j\)-move. Since \(E\) itself is allowed, a forbidden pair in \(\{j\}\cup E\) must involve \(j\). Thus some \(i'\in E\) satisfies
\[
q_{i'}=q_j-1.
\]
Sortedness gives
\[
q_j-1=q_{i'}\le q_i\le q_j.
\]
If \(q_i=q_j\), then \(E\) contains the consecutive values \(q_j-1,q_j\), contradicting its admissibility. Otherwise \(q_i=q_j-1\), making \(\{j,i\}\) forbidden. Both possibilities contradict interference.

Consequently, the surviving walks consist entirely of singleton moves. Every survivor from mass \(|\nu|\) to mass \(|\nu|+h\) has sign \((-1)^h\). A descent from a previously moved index \(j\) to \(i<j\) survives only when the two moves cannot be merged: before the \(j\)-move, the values at \(i,j\) are consecutive. Since singleton moves occur at block tops, there is at most one possible descending target.

For a singleton-walk state, let \(m\) count the current block tops above the previously moved index. Use weight \(x^m\). The possible transitions satisfy:

- Repeating the previous index leaves \(m\) unchanged.
- Ascending to the \(r\)-th block top above it replaces \(m\) by \(m-r\).
- The unique possible descent increases \(m\) by at most \(2\).

Therefore
\[
\sum_{s\to s'}x^{m(s')}
\le
\left(1+\sum_{r\ge1}x^{-r}+x^2\right)x^{m(s)}
=C_xx^{m(s)}.
\]
Initially, \(m=d\), and endpoint weights are at least \(1\). Summing over all endpoints proves (2.2). This is the strengthening of U:147–157: the initial exponent is \(d\), rather than merely an upper bound \(\ell(\nu)\).

It remains to handle terminal truncation. Write \(H=k-|\nu|\). For endpoints of mass at most \(k-1\),
\[
W_k(\nu,y)=W_\infty(\nu,y).
\]
For endpoints of mass \(k\), the exact correction is
\[
\boxed{
W_k(\nu,z)=W_\infty(\nu,z)+
\sum_{\substack{|u|=k-1\\u\to z\text{ singleton}}}
W_\infty(\nu,u).
}
\tag{2.3}
\]
Indeed, an unrestricted walk ending at mass \(k\) violates the terminal restriction precisely when its penultimate state has mass \(k-1\). Its final step is then singleton and has weight \(-1\); removing those walks produces the plus sign in (2.3).

If \(H\le1\), the restricted walk has only its identity term, so the theorem is immediate. Suppose \(H\ge2\), and put \(q=C_x/R<1\).

After total increase \(h\), the number of distinct sizes is at most \(d+h\). Thus (2.2)–(2.3) give
\[
\begin{aligned}
\sum_y|W_k(\nu,y)|R^{-(|y|-|\nu|)}
&\le
x^d\left(\frac1{1-q}
+\frac{q^{H-1}}R(d+H-1)\right)\\
&\le
x^d\left(\frac1{1-q}
+\frac1R\left(d+\frac q{1-q}\right)\right).
\end{aligned}
\tag{2.4}
\]
Here
\[
h q^h\le\sum_{j=1}^h q^j\le\frac q{1-q}.
\]

The bracket in (2.4) is \(a+bd\), where \(a\ge1\), \(b=1/R>0\), and
\[
a+b=\frac{R+1}{R-C_x}.
\]
For integer \(d\ge1\), \(a+bd\le(a+b)^d\). Substitution proves (2.1). ∎

Two explicit choices are useful:

\[
x=\frac32,\quad C_x=\frac{21}{4},\quad R=6
\quad\Longrightarrow\quad
\sum_y|W_k(\nu,y)|6^{-(|y|-|\nu|)}\le14^{d(\nu)}.
\tag{2.5}
\]

Also,
\[
x=\frac{39}{25},\quad R=\frac{261}{50}=5.22,\quad
R-C_x=\frac3{4375},
\]
give
\[
\frac{x(R+1)}{R-C_x}=\frac{28301}{2}<14151.
\]
Since the norm decreases with \(R\), **(W2) holds for every \(R\ge5.22\), with \(c=14151\)**. The proposed range \(2.5\le R<5.22\) remains open. This does not prove (W1).

**3. What the walk theorem removes, and what remains**

For a nonterminal nonempty core \(y\), use the auxiliary core \(A=y\sqcup(2)\). Subtracting the two upper-column identities gives
\[
c_y(k-|y|)
=
-\sum_{\substack{y<^*z<^*(k)\\A\not\le^*z}}
c_z(k-|z|).
\tag{3.1}
\]

Every survivor has at most \(\ell(y)\) non-one parts: a part made entirely from added ones would accommodate the extra \(2\). A survivor with exactly \(\ell(y)\) parts must put one original part in each bin, with slack at most one.

The packing criterion needed here has a short independent proof:

> For a canonical unit-bump configuration \(q+e\), the multiset \(q\sqcup(2)\) packs into \(q+e\) if and only if two bumped values are consecutive.

If values \(p,p+1\) are bumped, put the \(p+1\)-item into the new \(p+1\)-bin, and the \(p\)-item together with the extra \(2\) into the new \(p+2\)-bin.

Conversely, suppose a packing exists, and let \(L=\max q\). An \(L\)-item occupies its bin alone, since all capacities are at most \(L+1\). If that bin has capacity \(L+1\), remove it together with a bumped \(L\)-item. If it has capacity \(L\) and an unbumped \(L\)-item exists, remove that item and bin. In both cases the remaining configuration is a smaller instance of the same problem. The only other possibility is a capacity-\(L\) bin with all \(L\)-items bumped. That bin arose by bumping an \(L-1\), so consecutive values \(L-1,L\) were bumped. The base case, with all original items equal to \(2\), cannot accommodate the extra item in bins of capacity at most \(3\). This completes the induction.

Consequently, the survivors of equal length are exactly the allowed unit bumps. Define
\[
M_k(y)=
\sum_{\substack{y<^*z<^*(k),\ y\sqcup2\not\le^*z\\
\ell(z)<\ell(y)}}c_z(k-|z|).
\]
Then
\[
c_y(k-|y|)
=-\sum_{y\to z}c_z(k-|z|)-M_k(y).
\tag{3.2}
\]
Unrolling this finite recursion proves the assembly identity
\[
c_\nu(k-|\nu|)
=
-\sum_{y\ {\rm nonterminal}}W_k(\nu,y)M_k(y)
+\sum_{z\ {\rm terminal}}W_k(\nu,z)c_z(k-|z|).
\tag{3.3}
\]

Define the residual quantity
\[
B_k=
\max\left(
\max_{y\ {\rm nonterminal}}|M_k(y)|,\;
\max_{z\ {\rm terminal}}|c_z(k-|z|)|
\right).
\]
Theorem (2.5) now yields
\[
\boxed{
|c_\nu(k-|\nu|)|
\le14^{d(\nu)}6^{k-|\nu|}B_k.
}
\tag{3.4}
\]

Since distinct core sizes are at least \(2,3,\ldots,d+1\),
\[
\frac{d(d+3)}2\le k.
\]
Also \(p(k)=e^{O(\sqrt{k})}\). For completeness, the elementary estimate
\[
p(k)e^{-tk}\le\prod_{j\ge1}(1-e^{-tj})^{-1},
\qquad
\log\prod_{j\ge1}(1-e^{-tj})^{-1}\le\frac2t
\]
gives \(p(k)\le e^{2\sqrt{2k}}\) by taking \(t=\sqrt{2/k}\).

The empty-core value is zero for \(k\ge3\): every strict coarsening of \(1^k\) lies above \(2\,1^{k-2}\), which is strictly below the top. Therefore
\[
\boxed{
S(k)\le6^k e^{O(\sqrt{k})}B_k.
}
\tag{3.5}
\]
Conversely, \(B_k\le S(k)\), because every merge correction is a sum over a subset of the same upper Möbius column.

Thus the exact unresolved step in this route is
\[
\boxed{\exists D<\infty\ \forall k\ge3:\quad B_k\le D^k.}
\tag{3.6}
\]
This is equivalent, up to changing the exponential base, to the desired bound on \(S(k)\). The walk factor is now controlled; the signed merge correction and terminal values are not.

The terminal requirement is substantial: every partition with no ones is already terminal. It includes \((2^a,3^b)\) with both multiplicities unbounded.

**4. Divisibility, strata, and the attempted iteration**

**4.1. A separating-part theorem**

Let
\[
x=(v,u_1,\ldots,u_r)
\]
be a multiset of positive integers. Suppose
\[
v\notin
\left\{\sum_{i=1}^r\epsilon_i u_i:
\epsilon_i\in\{-1,0,1\}\right\}.
\tag{4.1}
\]
Then
\[
\boxed{
\mu(x,(\sum x))
=(-1)^r\frac{r!}{\prod_s m_s!},
}
\tag{4.2}
\]
where \(m_s\) is the multiplicity of \(s\) among the \(u_i\).

*Proof.* Condition (4.1) says that no subset sum containing the distinguished occurrence \(v\) equals a subset sum not containing it. Consequently, the numerical parts of every coarsening identify its unique block containing \(v\).

For each coarsening \(y\), let
\[
g(y)=(-1)^{\ell(y)-1}
\times\{\text{number of orderings of its unmarked parts}\}.
\]
Fix any lower element \(z\ge x\), and let \(b_0\) be its marked part. In a coarsening \(y\ge z\), let the marked part be \(b\).

If \(b>b_0\), replace it by \(b_0\) and append \(b-b_0\) to the word of unmarked parts. If \(b=b_0\), absorb the last word entry into it. Both operations are valid coarsenings of \(z\), are inverse, and reverse sign. Thus
\[
\sum_{y\ge z}g(y)=0
\]
unless \(z\) is the top, where \(g(z)=1\). Uniqueness of the upper Möbius column proves (4.2). ∎

This includes:

- ANS-071’s condition \(d\nmid v\), \(d\mid u_i\);
- a dominant part \(v>\sum_i u_i\);
- nonempty generic cores satisfying injectivity and separation of subset sums.

The mechanism agrees with the pointed coarsening-poset theorem of Mirzavaziri–Yaqubi. The separating criterion supplies an explicit way to recognize when that mechanism applies to numerical parts. No literature-first claim is made. [Mirzavaziri–Yaqubi, Theorem 6](https://arxiv.org/html/2611.18194v1)

For the divisibility family, summing (4.2) gives exactly
\[
\boxed{
T_d(k)=2^{\lfloor k/d\rfloor}\qquad(d\nmid k).
}
\tag{4.3}
\]
Indeed, fixing the sum \(dj\) of the unmarked parts counts compositions of \(j\): one for \(j=0\), and \(2^{j-1}\) for \(j\ge1\).

**4.2. The stratum and homogeneous-core identities are correct**

Put
\[
\operatorname{cap}_v(z)=\sum_i\left\lfloor z_i/v\right\rfloor.
\]
For \(2\le v<k\),
\[
\{\operatorname{cap}_v\ge j\}
=
[v^j1^{k-vj},(k)]
\]
when \(vj\le k\). Its bottom is not the top. Subtracting adjacent upper-column identities proves
\[
\boxed{
\sum_{\operatorname{cap}_v(z)=j}\mu_k(z)=0.
}
\tag{4.4}
\]

Likewise, for \(p\ge2,\ a\ge2,\ pa<k\), the upper set of
\[
(2p)p^{a-2}1^{k-pa}
\]
consists precisely of partitions with capacity at least \(a\) for \(p\)-slots and at least one part of size \(2p\) or more. Subtracting its column sum from that of \(p^a1^{k-pa}\) gives
\[
\boxed{
\sum_{\substack{z\vdash k\\
\max z<2p,\ \#\{i:z_i\ge p\}\ge a}}\mu_k(z)=0.
}
\tag{4.5}
\]

For \(p=2\), differencing the versions with \(a\) and \(a+1\) yields
\[
\boxed{
\sum_{r=0}^{\min(a,k-2a)}
c_{\,3^r2^{a-r}}(k-2a-r)=0
\qquad(a\ge2,\ k>2a).
}
\tag{4.6}
\]
At the boundary \(k=2a+2\), the additional term is
\(\mu(2^{a+1},(2a+2))=0\), by scaling the all-ones interval.

Equation (4.6) implies \(M_k(2^a)=0\) in the nonterminal range. It does not make the reachable mixed-core corrections vanish. Already the table-backed calculation gives
\[
M_9(2,2,3)=-1.
\]
Moreover, the auxiliary element in (4.5) is a merge of two \(p\)-parts; for \(p\ge3\), it differs from the assembly auxiliary element \(p^a\sqcup2\). These two reductions must not be conflated.

**4.3. Several moduli do not preserve stratum vanishing**

A simultaneous-stratum version of (4.4) is false already at \(k=4\).

| \(z\) | \(\mu_4(z)\) | \((\operatorname{cap}_2,\operatorname{cap}_3)\) |
|---|---:|---|
| \((4)\) | \(1\) | \((2,1)\) |
| \((3,1)\) | \(-1\) | \((1,1)\) |
| \((2,2)\) | \(-1\) | \((2,0)\) |
| \((2,1,1)\) | \(1\) | \((1,0)\) |
| \((1,1,1,1)\) | \(0\) | \((0,0)\) |

Every marginal stratum sum vanishes, but the displayed nonzero joint strata are singletons.

The precise failing step is replacing intersections of principal upper sets by another principal upper set with a zero column sum. Such intersections need not have that property.

Similarly, induction on the number of nondivisible parts does not automatically close: two exceptional parts can merge back into the divisible class, and coarsenings with several exceptional parts have no uniquely recoverable marked block. For \((2^a,3^b)\) with \(a,b\ge2\), every part has an equal companion, so condition (4.1) fails for every choice of distinguished occurrence.

**5. Exactly what (M) and (U2) would prove**

The actual conjecture (M), C:19, is a comparison with the **core consisting of \(\ell\) twos**, not a bound by the numerical quantity \(2^\ell\):
\[
|c_\nu(k-|\nu|)|
\le e^{c|\nu|}
\max_{\substack{k-3\le k'\le k\\k'\ge2\ell}}
|c_{2^\ell}(k'-2\ell)|,
\qquad \ell=\ell(\nu).
\tag{5.1}
\]
The restriction \(k'\ge2\ell\) makes the nonnegative-slack convention explicit.

Suppose also that
\[
|c_{2^a}(m)|\le A^aB^m
\qquad(a,m\ge0\text{ in the applicable domain}),
\tag{5.2}
\]
with \(A,B\ge1\), and \(c\ge0\). Set \(D=\max(\sqrt A,B)\). Then every term in (5.1) is at most
\[
e^{c|\nu|}A^\ell B^{k'-2\ell}
\le e^{ck}D^{k'}\le(e^cD)^k.
\]
Using \(p(k)\le2^{k-1}\) and handling the empty core and \(k\le2\) directly,
\[
\boxed{
S(k)\le\bigl(2e^c\max(\sqrt A,B)\bigr)^k.
}
\tag{5.3}
\]
The \(B^3\) loss displayed in C:32 is unnecessary.

The missing assertions are separate:

- (M) gives no growth estimate for the two-core values themselves.
- (U2) gives no estimate for arbitrary cores without a transfer statement.
- The proved portion of (W2) controls the walk coefficients, not these missing Möbius values.

The existing-table check found no zero-window obstruction to (M) through \(k=45\). The largest unweighted ratio over that range was
\[
\frac{|c_{(3,3,2,2)}(21)|}
{\max_{28\le k'\le31}|c_{2^4}(k'-8)|}
=
\frac{128832}{10897}\approx11.8227035.
\]
This is finite-range evidence only.

**6. General \(n\): an obstruction and two precise transfer targets**

**6.1. The mixed-radix embedding is correct and essentially optimal**

Write
\[
n=\prod_{i=1}^r p_i^{\alpha_i},\qquad
w_i=\prod_{j<i}(\alpha_j+1).
\]
The additive encoding
\[
E(\beta)=\sum_i\beta_iw_i
\]
is injective on \(0\le\beta_i\le\alpha_i\), and
\[
K=\sum_i\alpha_iw_i=\prod_i(\alpha_i+1)-1=\tau(n)-1.
\]
Encoding each factor’s exponent vector identifies the factorization poset with
\[
[(w_1^{\alpha_1},\ldots,w_r^{\alpha_r}),(K)].
\]
Grouping is preserved and reflected because all vector sums remain in the divisor box, where \(E\) is injective. Hence
\[
a(n)\le S(\tau(n)-1).
\tag{6.1}
\]

The following obstruction extends ANS-071’s optimality observation beyond additive encodings.

**Theorem.** If the factorization poset of \(n>1\) is isomorphic to any upper interval in \(P_K\), then
\[
\boxed{
K\ge
\begin{cases}
\tau(n)-1,&n\text{ square},\\
\tau(n)-2,&n\text{ nonsquare}.
\end{cases}
}
\tag{6.2}
\]

*Proof.* The factorization poset has
\[
\left\lceil\frac{\tau(n)}2\right\rceil-1
\]
coatoms, namely unordered two-factor factorizations with both factors greater than one. An upper-interval isomorphism sends these to coatoms of \(P_K\). There are only \(\lfloor K/2\rfloor\) such coatoms, the two-part partitions of \(K\). Therefore
\[
\left\lfloor\frac K2\right\rfloor
\ge\left\lceil\frac{\tau(n)}2\right\rceil-1,
\]
which gives (6.2). ∎

In particular, for fixed distinct primes \(p,q\) and \(n=p^a q^a\), every such realization requires
\[
K\ge(a+1)^2-2.
\]
Thus **no upper-interval realization can turn this family into scalar size \(O(\log n)\)**. This does not exclude reductions using other structures.

**6.2. Simultaneous coordinate moduli give an exact partial mass**

Let \(\alpha\in\mathbb N^r\), let \(d_i\ge1\), and suppose
\[
\alpha\notin L:=d_1\mathbb Z\times\cdots\times d_r\mathbb Z.
\]
Consider vector partitions of \(\alpha\) having exactly one part outside \(L\).

For such a partition \(x=(v,u_1,\ldots,u_s)\),
\[
\mu_\alpha(x)=(-1)^s\frac{s!}{\prod_u m_u!}.
\tag{6.3}
\]
The signed-word proof of §4 applies verbatim: the block containing \(v\) remains the unique block outside \(L\).

Put
\[
\beta_i=\left\lfloor\alpha_i/d_i\right\rfloor,
\qquad N=\prod_i p_i^{\beta_i},
\]
and let \(F(N)\) count ordered factorizations, with \(F(1)=1\). Then the absolute mass of this family is
\[
\boxed{
T_d(\alpha)=\sum_{m\mid N}F(m)
=
\begin{cases}
1,&N=1,\\
2F(N),&N>1.
\end{cases}
}
\tag{6.4}
\]

Indeed, after dividing coordinate \(i\) by \(d_i\), an ordering of the unmarked vectors has any total vector \(\gamma\le\beta\). The marked remainder is determined and nonzero. This counts the ordered factorizations of all divisors of \(N\). The recurrence
\[
F(N)=\sum_{\substack{m\mid N\\m<N}}F(m)
\]
proves the last equality.

This extends the scalar congruence calculation to several coordinates, but still requires one exceptional block.

**6.3. Product and color-forgetting arguments fail**

The following counterexamples are exact:
\[
a(pq)=2>a(p)a(q)=1,
\]
and, even when every prime exponent repeats,
\[
a(p^2q^2)=10>S(2)^2=4.
\]

For \(p^2q\), the factorization poset is a four-element diamond, so its bottom Möbius value is \(1\). Forgetting colors sends its bottom to \(1^3\in P_3\), whose upper interval is a three-element chain and whose Möbius value is \(0\). Also
\[
a(p^2q)=4>S(3)=2.
\]

A dimension-independent bound \(C^{|\alpha|}\) for arbitrary vector-partition Möbius values is impossible: for squarefree \(n\) with \(r\) prime factors, the bottom value has absolute value \((r-1)!\). A successful vector extension must retain the cost of distinguishing colors.

Two sufficient, but unproved, formulations are:

\[
\boxed{
a\!\left(\prod_i p_i^{\alpha_i}\right)
\le
\binom{\Omega}{\alpha_1,\ldots,\alpha_r}S(\Omega),
\qquad \Omega=\sum_i\alpha_i.
}
\tag{CT}
\]

If \(S(k)\le B^k\), then (CT) implies
\[
a(n)\le n^{2+\log_2B}.
\]
Indeed,
\[
\frac{\binom{\Omega}{\alpha}}{n^2}
\]
is one term in the multinomial expansion of
\[
\left(\sum_i p_i^{-2}\right)^\Omega\le1,
\]
because \(\sum_i p_i^{-2}\le\sum_{m\ge2}1/[m(m-1)]=1\).

An alternative is
\[
\boxed{
|\mu_\alpha(x)|
\le C^{|\alpha|}\frac{\ell(x)!}{\prod_v m_v!}.
}
\tag{WC}
\]
Summing the ordering factor gives \(F(n)\). Induction gives
\[
F(n)\le n^2\sum_{d=2}^\infty d^{-2}\le n^2,
\]
and hence (WC) implies \(a(n)\le n^{2+\log_2C}\). Its specialization \(C=1\) is already false at ANS-071’s \((1^{18},2^3)\).

Neither (CT) nor (WC) follows merely from a group-index argument. For example, take a bounded poset with two two-element intermediate levels, all cross-level relations present. Let an involution swap each pair and fix bottom and top. The quotient is a four-element chain, with upper Möbius mass \(2\). The original mass is \(6>2\cdot2\). With more paired levels, the violation becomes arbitrarily large. A proof of (CT) therefore needs structure specific to factorization posets.

**7. Comparison with ANS-071**

| ANS-071 result | Comparison and verdict |
|---|---|
| Exactly one part not divisible by \(d\), §2 | **CORRECT.** Not explicitly found in the supplied notes. Its mechanism coincides with the pointed/dominant-part mechanism, and §4 above unifies them. |
| Exact mass \(T_d(k)=2^{\lfloor k/d\rfloor}\), §3 | **CORRECT.** An additional explicit specialization relative to the supplied notes. |
| Simple-prime formula and \(a(n)\le n^2\), §4 | **CORRECT; prior work.** Already proved by Mirzavaziri–Yaqubi and acknowledged in the public README. |
| Mixed-radix embedding, §5 | **CORRECT.** Generalizes the two-prime scaled embedding mentioned in N5:74–76. The coatom obstruction (6.2) strengthens its size analysis. |
| Elementary \(k\log k\) upper bound, §6 | **CORRECT.** Sharper than the elementary bound recorded in N4:29–31. |
| Superexponential saturated-chain obstruction, §7 | **CORRECT.** A rigorous asymptotic statement stronger than the finite critical-chain growth observations in the supplied material. |
| Scalar tables through \(45\) | **NUMERICAL AGREEMENT.** Both absolute and signed sums agree throughout the common range. |
| Scalar \((2^7,3^7)\) value \(343\), versus vector value \(344\) | **NO CONTRADICTION.** They are different posets; see below. |

For completeness, ANS-071’s chain obstruction follows from
\[
x_d=(1^{d^2},2^d),\qquad k_d=d^2+2d.
\]
Grow the \(d\) nonunit parts by adding ones according to Young diagrams inside a \(d\times d\) square. Filling diagonals in order, and permuting the cells within each diagonal, gives
\[
d!\prod_{j=1}^{d-1}(j!)^2
\]
distinct saturated chains. Each state recovers the diagram from its nonunit parts. Appending a fixed chain to the top preserves distinctness. Consequently
\[
\log\#\{\text{saturated chains}\}
=\tfrac12 k_d\log k_d-O(k_d).
\]
This is a chain-count lower bound, not a Möbius lower bound.

The upper bound in ANS-071 also survives the audit. A partition with \(\ell\) parts has at most \(k-\ell+1\) distinct binary merges: if it has \(d\) distinct sizes and \(t\) repeated sizes, the number is at most \(\binom d2+t\), whereas
\[
k-\ell\ge\binom d2+\binom t2.
\]
Thus maximal chains number at most \((k-1)!/(k-\ell)!\), and allowing subchains gives
\[
S(k)\le p(k)2^{k-2}(k-1)!\qquad(k\ge2).
\]

The scalar/vector discrepancy is substantive, not a rounding issue. The map
\[
(u,v)\longmapsto2u+3v
\]
already identifies distinct vector factorizations at exponent vector \((4,2)\):
\[
\{(0,2),(4,0)\},\quad\{(1,2),(3,0)\}
\longmapsto(6,8).
\]
Fresh vector calculations and the existing scalar tables give:

| \((a,b)\) | Vector bottom value | Scalar \(\mu((2^a,3^b),(2a+3b))\) |
|---|---:|---:|
| \((8,5)\) | \(50\) | \(47\) |
| \((7,7)\) | \(344\) | \(343\) |
| \((8,6)\) | \(173\) | \(181\) |

Therefore vector results cannot be substituted for scalar two-size-core values without proving an appropriate comparison.

**8. Referee findings on the supplied proofs**

The main structural arguments survive, but several statements need corrections.

| Location | Verdict and exact issue |
|---|---|
| U:27–35, support lemma | **CORRECT.** Subtracting the upper interval above the merged pair of ones leaves cores with no more non-one parts than the original core; induction on the interval proves vanishing. |
| U:41–108, equal-length and \(+1\) layers | **CORRECT after a local proof repair.** At U:92–93, “some bin … receives two parts” is not justified when there are fewer items than bins. The needed argument is that some target bin receives no non-one item; it can accommodate the extra \(2\). The packing criterion and walk cancellation are independently established above. |
| U:186–193, assembly | **WRONG at an omitted boundary case.** “For every \(\nu\)” includes \(\nu=\varnothing,k=2\); the displayed right side is \(0\), but \(\mu(1^2,(2))=-1\). Exclude that case, as already anticipated at U:176. Nonempty-core assembly is correct. |
| U:220–246, two-bin identity | **CORRECT** for \(s\ge3\): \(\mu_{\mathcal N}(\nu,(s,2))=-\mu_{\mathcal N}(\nu,(s))+[2\in\nu]\mu_{\mathcal N}(\nu\setminus2,(s))\). |
| U:255–308, fixed-number-of-parts bounds | **CORRECT after repairs.** U:299 says “at most \(\ell+1\) atoms at each rank.” This is false: \((2,4,8,16)\) gives a terminal interval isomorphic to \(\Pi_4\), with six atoms rather than at most five. Pair-merge counting repairs the final estimate, as explained below. |
| Exact use of base \(5.22\) | **REPAIR REQUIRED.** \(C(1.55)=5.2206818\ldots>5.22\). Take \(x=1.56\), for which \(C(x)=5.2193142\ldots<5.22\). Statements using “approximately” were not erroneous. |
| U:316–348, generic cores | **CORRECT with domain clarification.** Require a nonempty core and separation for every two **distinct subsets**, including injectivity. Under a literal “distinct numerical subset-sum values” interpretation, \(\nu=(2,2,2),m=0\) is a counterexample: the claimed value is \(2\), but the actual value is \(0\). For the empty core at \(m=2\), the formula gives \(-1/2\), versus \(-1\). |
| U:324, “dominant-part formula is a special case” | **GAP in that attribution of the implication.** A dominant part does not force all core subset sums to be distinct; repeated smaller parts are allowed. The separating-part theorem supplies the missing argument. |
| U:360, “\(\nu=\varnothing\) is A369713 itself” | **WRONG if interpreted as the column value.** That column is zero for \(k\ge3\); A369713 at a prime power sums absolute values over all cores. |
| U:367–373; V:10–39 | **CORRECT**, with nonnegative remaining-one counts and the stated strict inequalities. Proofs are in §4. |
| N4:70, odd-stratum identity “for \(k\ge2\)” | **WRONG at \(k=2\).** The two strata have sums \(1\) and \(-1\). Replace \(k\ge2\) by \(k\ge3\). |
| X:13–25, crosscut identity | **CORRECT.** It is inclusion–exclusion on the union of merge upper sets, followed by the column relation. |
| X:27, “With a single merge type \(X=0\)” | **WRONG without a strictness condition.** For \(\nu=(2,2),w=(4)\), the sole merge is \(w\), so \(X=1\). Require the merge element to be strictly below \(w\). |
| X:41–45, unrolling | **CORRECT for \(\nu<(k)\).** The top case needs to be excluded or supplied separately. |
| N4:12, “fails for every \(C\)” | **GAP.** A finite list of ratios cannot prove that \(S(a+b)/(S(a)S(b))\) is unbounded. |
| `negative_results.md`:58–73, lexicographic route “cannot” give an exponential bound | **GAP as an asymptotic conclusion.** Increasing finite-range rates justify discouraging those implementations, but do not prove unbounded exponential bases. ANS-071 proves the obstruction for unsigned saturated-chain counting, not for every lexicographic critical-chain count. |

Two repairs merit explicit details.

For the two-bin identity, put \(f(y)=\mu_{\mathcal N}(y,(s))\), extended by zero outside its lower interval, and define
\[
g(y)=-f(y)+[2\in y]f(y\setminus2).
\]
In its column sum above \(\nu\), the second term is indexed by \(y=z\sqcup2\). If \(2\notin\nu\), then \(\nu\le^*z\sqcup2\) is equivalent to \(\nu\le^*z\). If \(2\in\nu\), it is equivalent to \(\nu\setminus2\le^*z\). The column relations for \(f\) therefore give zero except at \(\nu=(s,2)\), where they give one. This proves the identity by uniqueness.

For the terminal estimate, at most \(\ell+1\) original parts are present. The number of maximal chains is at most
\[
\prod_{r=2}^{\ell+1}\binom r2
=\frac{(\ell+1)!\ell!}{2^\ell}.
\]
Every chain is contained in a maximal chain, and the number of its subchains is at most \(2^\ell\). Thus
\[
|\mu|\le(\ell+1)!\ell!,
\]
which is smaller than the coarse terminal constant used in U. The fixed-\(\ell\) induction remains valid after making its constants and polynomials monotone.

The statement that the remaining difficulty is “purely” \(D_\ell\) should also be read cautiously: the degrees of the displayed \(P_\ell(k)\) grow with \(\ell\). A uniform argument must control their combined contribution, or replace that estimate, as the weighted walk theorem now does for the walk portion.

**9. Numerical evidence and reproducibility**

There are three different evidence levels.

**Fresh walk calculations.** `root_walks.py` enumerated every nonempty core of mass at most \(20\): 626 cores. It independently computed signed allowed-step walks and singleton fixed walks.

| Check | Cases | Failures |
|---|---:|---:|
| Signed walk = signed singleton-survivor count | 39,824 | 0 |
| Shell bound (2.2), \(x=3/2\) | 2,693 | 0 |
| Terminal correction (2.3) | 106,826 | 0 |
| Weighted norm at \(R=6\) | 2,693 | 0 |

**Existing Möbius columns, with newly evaluated identities.** `root_checks.py` used all 2,713 partitions of \(1\le k\le20\) from ANS-071’s complete tables.

| Check | Applicable cases | Failures |
|---|---:|---:|
| Exactly one nondivisible part | 820 | 0 |
| Separating-part criterion | 1,401 | 0 |
| Dominant part | 568 | 0 |
| Nonempty generic core | 371 | 0 |
| Exact exceptional-family mass | 144 | 0 |
| Capacity-stratum identities | 542 | 0 |
| Two-core merge identity | 72 | 0 |
| General \(p\)-core merge identity | 173 | 0 |

`root_assembly.py` independently tested packing and evaluated the assembly expressions against those columns:

| Check | Cases | Failures |
|---|---:|---:|
| Identification of unit-bump survivors | 1,578 | 0 |
| Auxiliary-element recursion | 1,578 | 0 |
| Assembly identity | 2,693 | 0 |
| Weighted norm at \(R=5.22\) | 2,693 | 0 |
| \(M_k(2^a)=0\), nonterminal \(a\ge2\) | 64 | 0 |

These are checks of identities against existing values, **not fresh independent regeneration of those Möbius values**.

**Fresh vector calculations.** `general_vector.py` checked all 59 sorted positive exponent vectors satisfying
\[
1\le r\le3,\qquad \alpha_i\le7,\qquad |\alpha|\le10.
\]
It verified 1,378 simultaneous-modulus mass identities and 40,531 individual marked-vector formulas. The coatom count was checked on the same 59 vectors. All passed.

`root_compare.py` confirmed the three scalar/vector discrepancies in §7 and agreement of the two teams’ absolute and signed scalar sums for every \(k\le45\).

The programs and logs are in the authors' working folder (not published). The completed checks can be reproduced with:
```sh
python3 root_walks.py
python3 root_checks.py
python3 root_assembly.py
python3 general_vector.py
python3 root_compare.py
```

The fresh all-interval verifier, `verify_posets.py`, was not successfully run. Its prescribed invocation reported:
```text
nice: setpriority: Operation not permitted
```
That invocation also exposed a syntax error, which was corrected without rerunning the blocked computation. Consequently, **the requested fresh numerical verification of every general-interval identity through \(20\) is not claimed**. Those lemmas were assessed by proof; the successful exhaustive numerical checks are exactly those listed above. No Lean process was run.

**10. What the data through \(70\) say**

The following figures are derived from the existing public table and `a369713_comp/compute/ext_68_70.txt`. Values beyond \(45\) were not independently regenerated here. The public table omits \(61\), so no interpolation is used.

| \(k\) | \(S(k)^{1/k}\) | \(\log_2 S(k)/k\) | \(S(k)/S(k-1)\) |
|---:|---:|---:|---:|
| 22 | 1.719601 | 0.782074 | 1.523966 |
| 44 | 2.033818 | 1.024190 | 1.998922 |
| 45 | 2.042288 | 1.030186 | 2.452090 |
| 48 | 2.117347 | 1.082258 | 3.941254 |
| 54 | 2.243568 | 1.165795 | 3.280497 |
| 60 | 2.311704 | 1.208957 | 2.871502 |
| 66 | 2.338036 | 1.225297 | 2.403820 |
| 67 | 2.337188 | 1.224774 | 2.281864 |
| 68 | 2.333768 | 1.222661 | 2.115700 |
| 69 | 2.328487 | 1.219393 | 1.996028 |
| 70 | 2.324229 | 1.216752 | 2.048491 |

In particular, the reported value is
\[
S(70)=43\,603\,851\,266\,357\,676\,957\,435\,536.
\]

The average base-two growth per step increases between the two complete length-\(22\) windows:
\[
\frac{\log_2S(44)-\log_2S(22)}{22}\approx1.266307,
\]
\[
\frac{\log_2S(66)-\log_2S(44)}{22}\approx1.627511.
\]
However, the root \(S(k)^{1/k}\) subsequently decreases through \(70\). These observations support neither a rigorous divergence claim nor a limiting-base estimate.

If the reported \(k=66\) value is correct, any bound without a prefactor,
\[
a(n)\le n^c\quad\text{for every }n,
\]
must satisfy
\[
c\ge1.2252972061\ldots.
\]
That is a finite-data lower requirement on \(c\), not evidence that no finite \(c\) exists.

**11. Prior-work scope and final unresolved statements**

The local comparison covered ANS-071, the named notes, the public proof and conjecture files, and relevant data. External checks were made on 2026-12-06 JST; the recorded clock reading was `2026-12-06 19:45:39 JST`.

The arXiv HTML of Mirzavaziri–Yaqubi was read, including its pointed formula and simple-prime corollary. Direct access to OEIS A369713 and the cited trureturing issue was unavailable through the web tool. Searches for relevant trureturing and Left to Solve entries did not yield usable additional results. The local Left to Solve statement and reduction declarations were inspected using `git show upstream/main:...`; no Lean verification was attempted. Accordingly, “new” here means **additional to the supplied material**, not an asserted first publication.

The remaining statements are now precise:

1. **Prime powers:** prove \(B_k\le D^k\) in (3.6), or prove both (M) and (U2). The walk estimate is no longer the uncontrolled part.
2. **Two-size cores:** control \((2^a,3^b)\) with both multiplicities unbounded; the marked-part and homogeneous-core cancellations do not provide that control.
3. **General integers:** prove a factorization-specific transfer such as (CT), or a weighted vector estimate such as (WC). An upper-interval embedding cannot avoid essentially the full divisor-count size loss.
4. **Numerical completion:** the blocked fresh all-interval verification remains outstanding; the narrower completed checks are documented above.

Neither \(S(k)\le C^k\) nor \(a(n)\le n^c\) is established in this report.
---

Copy prepared for publication: internal file paths were replaced by neutral descriptions (line numbers are unchanged); the mathematical text is unchanged. Not refereed by any human.
