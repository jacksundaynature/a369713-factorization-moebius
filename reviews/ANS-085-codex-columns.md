PROVED: For every fixed directional core length \(L\), there is an explicit constant \(D_L\) such that \(\left|\mu(\nu\sqcup p^s,\mathrm{top})\right|\le D_L(5.22)^s\), uniformly in the core’s exponents and prime support.

- **PROVED:** The polynomial factor in the previous fixed-core-length estimate can be removed. A simpler explicit version is \(|\mu|\le D_L6^s\).
- **PROVED:** Consequently, for every fixed \(m>1\), the Möbius value at the prime-factorization bottom of \(p^a m\) has exponential growth rate at most \(5.219136249\ldots\), independently of \(m\).
- **PROVED:** For the entire column, \(a(p^a q)=2^a\), with generating function \(1/(1-2z)\), and hence \(a(p^a q)\le p^a q\).
- **PROVED:** If fixed \(m\) has a simple prime factor, the entire sequence \(a(p^a m)\) has an explicit rational generating function, growth rate exactly \(2\), and \(a(p^a m)\le(p^a m)^2\).
- **PROVED:** For \(p^a q^2\), the bottom value and every factorization with two \(q\)-factors and only one distinct pure-\(p\) factor size have explicit rational generating functions.
- **PROVED:** For arbitrary fixed \(m>1\), exponential growth of the entire column is equivalent to exponential growth of the maximum top Möbius value among factorizations containing no singleton factor \(p\). No merge estimate is additionally necessary for this equivalence.
- **PROVED, CONDITIONAL:** If \(S(k)\le C^k\), then \(a(p^a m)\le S((a+1)\tau(m)-1)\le(p^a m)^{\tau(m)\log_2 C}\).
- **PROVED:** A bound \(a(p^a m)\le C^a\) with one constant \(C\), no \(m\)-dependent prefactor, and all \(m,a\ge1\), is impossible.
- **PROVED, CONDITIONAL:** The scalar exponential bound together with the color-transfer inequality implies \(a(n)\le n^{2+\log_2 C}\). A weighted vector-terminal estimate gives a separate sufficient theorem.
- **NUMERICAL:** Fresh computations produced 69 vector-column instances containing 80,349 values, and every scalar column for \(2\le k\le20\). Independent checks are specified below.
- **NUMERICAL:** The first sign failure in the strip \(p^a q^2\) occurs at \(a=14\): \(\mu(\{q,q,p^{[8]},(p^2)^{[3]}\},p^{14}q^2)=-208\).
- **EXACT REMAINING GAP:** An unconditional polynomial bound for the **entire column** \(a(p^a q^2)\), or for fixed powerful \(m\) generally, is not established here. The fixed-core theorem does not control cores whose length increases with \(a\).
- **CONJECTURE:** The required fixed-\(m\) terminal estimates, and the color-transfer inequality needed for unrestricted \(n\), remain unproved. Finite computations do not establish them.

**1. Definitions and the distinction between a column and its bottom**

For an exponent vector \(e=(e_1,\ldots,e_r)\), let \(V(e)\) be the multisets of nonzero vectors in \(\mathbb N^r\) summing to \(e\). Order these multisets by grouping vectors and replacing each group by its sum. Write
\[
\mu_e(x)=\mu_{V(e)}(x,\{e\}),\qquad
A(e)=\sum_{x\in V(e)}|\mu_e(x)|.
\]
Thus
\[
a\!\left(\prod_i p_i^{e_i}\right)=A(e).
\]
Set \(a(1)=1\), and let
\[
S(k)=A((k)),\qquad K=|e|=\sum_i e_i.
\]

Repeated factors in a multiset are denoted by brackets: \(p^{[s]}\) means \(s\) separate factors equal to \(p\), whereas \(p^s\) means one factor.

For a multiset \(x\), define
\[
\operatorname{ord}(x)=\frac{\ell(x)!}{\prod_v m_v(x)!}.
\]
Let \(H(n)\) count ordered factorizations into factors greater than one, including \(H(1)=1\). Then
\[
\sum_{x\in V(e)}\operatorname{ord}(x)=H(n),
\qquad n=\prod_i p_i^{e_i}.
\tag{1.1}
\]

The bottom value
\[
\mu_e\bigl(u_1^{[e_1]}\sqcup\cdots\sqcup u_r^{[e_r]}\bigr)
\]
is only one summand of \(A(e)\). The distinction is essential throughout this answer.

All proofs below are paper proofs. No Lean verification was performed.

**2. Complete evaluation when a simple prime is present**

Suppose a factorization has precisely one factor divisible by a particular prime \(q\). Write its exponent-vector multiset as
\[
x=\{v\}\sqcup\lambda,
\]
where \(v\) is the unique \(q\)-marked vector and every vector in \(\lambda\) has \(q\)-coordinate zero. Then
\[
\boxed{\mu_e(x)=(-1)^{\ell(\lambda)}\operatorname{ord}(\lambda).}
\tag{2.1}
\]

This is the pointed-factorization formula of Mirzavaziri–Yaqubi; it applies even when the marked factor contains a higher power of \(q\). The simple-prime case and its total-mass consequence are prior work. [Mirzavaziri–Yaqubi, Theorem 6 and Corollary 7](https://arxiv.org/html/2611.18194v1)

Here is a direct verification of the formula. For any lower factorization \(z\) in the interval, let \(v_0\) be its marked vector. Consider a coarsening together with an ordering of its unmarked vectors. If its marked vector is \(v_0+w\), with \(w\ne0\), replace that vector by \(v_0\) and append \(w\) to the ordered list. If its marked vector is \(v_0\), absorb the last vector of the list into it. These operations are mutually inverse, preserve the property of being a coarsening of \(z\), and reverse the sign. Thus the upper sum of the proposed values is zero except at the top, where it is one. Uniqueness of the Möbius column proves (2.1).

For \(p\ne q\), every factorization of \(p^a q\) has the form
\[
\{p^u q\}\sqcup
\{p^{\lambda_1},\ldots,p^{\lambda_\ell}\},
\qquad
u+|\lambda|=a.
\]
Therefore
\[
\boxed{
\mu=(-1)^\ell\frac{\ell!}{\prod_j m_j(\lambda)!}.
}
\tag{2.2}
\]
Summing absolute values counts compositions of the pure-\(p\) exponent:
\[
A(a,1)
=1+\sum_{j=1}^a2^{j-1}
=2^a.
\]
Consequently,
\[
\boxed{
\sum_{a\ge0}a(p^a q)z^a=\frac1{1-2z},
\qquad
a(p^a q)\le p^a q.
}
\tag{2.3}
\]
The formula includes \(a=0\), where \(a(q)=1\). The expression \(2H(p^a)\) applies for \(a\ge1\), not at \(a=0\).

More generally, if \(n=qN\), \(q\nmid N\), and \(N>1\), then
\[
a(n)=\sum_{d\mid N}H(d)=2H(N).
\tag{2.4}
\]
Induction gives
\[
H(N)
=\sum_{\substack{d\mid N\\d<N}}H(d)
\le N^2\sum_{j\ge2}j^{-2}
\le N^2,
\]
where the last inequality also follows from
\[
j^{-2}\le\frac1{j(j-1)},\qquad
\sum_{j\ge2}\frac1{j(j-1)}=1.
\]
Hence
\[
\boxed{a(qN)\le2(N)^2\le(qN)^2.}
\tag{2.5}
\]

There is an explicit rational generating function when the remaining transverse factorization is fixed. Suppose \(m\) has a simple prime factor \(q\), and write
\[
m/q=\prod_{j=1}^t r_j^{\gamma_j},
\qquad B=|\gamma|.
\]
Put
\[
Q(y)=\prod_{j=1}^t(1-y_j)^{-1},\qquad
r_{\gamma,j}=[y^\gamma](Q(y)-1)^j.
\]
The ordered-factorization generating function is
\[
\begin{aligned}
G_\gamma(z)
&:=\sum_{a\ge0}H\!\left(p^a\prod_jr_j^{\gamma_j}\right)z^a\\
&=[y^\gamma]\frac{1-z}{2(1-z)-Q(y)}\\
&=\boxed{(1-z)\sum_{j=0}^{B}
\frac{r_{\gamma,j}}{(1-2z)^{j+1}}.}
\end{aligned}
\tag{2.6}
\]
Indeed, a nonempty ordered factor is any nonzero exponent vector, so its multivariate generating function is
\[
(1-z)^{-1}Q(y)-1.
\]
Taking arbitrary sequences gives the second line of (2.6). Expanding in \(Q(y)-1\) gives the finite sum, since that series has no constant term.

Thus
\[
\boxed{
\sum_{a\ge0}a(p^a m)z^a
=2G_\gamma(z)-[\gamma=0].
}
\tag{2.7}
\]
Its exponential growth rate is exactly \(2\). For example, for distinct \(p,q,r\),
\[
a(p^a qr)=(a+2)2^a,
\qquad
a(p^a q^2r)=2^{a-1}(a^2+7a+8).
\tag{2.8}
\]
Both formulas hold also at \(a=0\).

**3. Rational formulas inside the \(p^a q^2\) column**

Consider
\[
x(u,v;s,h)=
\{p^u q,p^v q\}\sqcup\{p^s\}^{[h]},
\qquad u,v\ge0,\ s\ge1.
\]
Its total exponent vector is \((u+v+sh,2)\). Let \(f(u,v;s,h)\) be its top Möbius value.

If \(u\not\equiv v\pmod s\), then
\[
\boxed{f(u,v;s,h)=(-1)^{h+1}(h+1).}
\tag{3.1}
\]
If \(u\equiv v\pmod s\), put \(d=|u-v|/s\). Then
\[
\boxed{f(u,v;s,h)=(-1)^{h+1}u_d(h),}
\tag{3.2}
\]
where
\[
U_d(t)=\sum_{h\ge0}u_d(h)t^h
\]
is given by
\[
\boxed{
U_0(t)=\frac{1-t^2+t^3}{(1-t)(1-t^2-t^4)}
}
\tag{3.3}
\]
and
\[
\boxed{
U_d(t)=\frac1{(1-t)^2}
+\frac{t^{d+3}}{(1-t)^2(1-t^2-t^4)}
\quad(d\ge1).
}
\tag{3.4}
\]

These are vector counterparts of ANS-075’s formulas, with a simpler survivor argument because a pure-\(p\) factor can never contain a \(q\)-marked part.

To prove them, for \(h\ge2\) merge two pure factors \(p^s\), producing an auxiliary factor \(p^{2s}\). Subtract the upper-column identity above that auxiliary factorization from the identity above \(x\).

A surviving target can:

- increase either marked exponent by \(s\);
- increase both marked exponents by \(s\);
- merge the two marked factors, with either zero or one additional \(p^s\).

The two single increases coincide exactly when \(u=v\). The double increase is excluded exactly when \(|u-v|=s\), because interchanging the two marked items then creates room for \(p^{2s}\). The two merged contributions cancel by (2.1), having values \((-1)^h\) and \((-1)^{h-1}\).

Therefore
\[
\begin{aligned}
f(u,v;s,h)
={}&-f(u+s,v;s,h-1)\\
&-[u\ne v]f(u,v+s;s,h-1)\\
&-[|u-v|\ne s]f(u+s,v+s;s,h-2).
\end{aligned}
\tag{3.5}
\]
The initial values are
\[
f(u,v;s,0)=-1,\qquad
f(u,v;s,1)=
\begin{cases}
1,&u=v,\\
2,&u\ne v.
\end{cases}
\]
In the congruent case, sign normalization gives
\[
u_d(h)=u_{d+1}(h-1)+[d\ge1]u_{d-1}(h-1)
-[d\ne1]u_d(h-2).
\tag{3.6}
\]
The corresponding generating-function equations are
\[
\begin{aligned}
(1+t^2)U_0-tU_1&=1,\\
U_1-tU_0-tU_2&=1,\\
(1+t^2)U_d-tU_{d-1}-tU_{d+1}&=1\quad(d\ge2).
\end{aligned}
\]
Substitution verifies (3.3)–(3.4); coefficientwise induction in \(h\) proves uniqueness. In the noncongruent case, equality and a gap of \(s\) never arise, and (3.5) gives (3.1).

In particular, the prime-factorization bottom of \(p^a q^2\) has value
\[
\boxed{\mu_{\mathrm{bottom}}(a,2)=(-1)^{a+1}u_0(a).}
\tag{3.7}
\]
Writing \(F_0=0,F_1=1\), its explicit values are
\[
\boxed{
\begin{aligned}
\mu_{\mathrm{bottom}}(2j,2)&=1-2F_{j+1},\\
\mu_{\mathrm{bottom}}(2j+1,2)&=F_{j+3}-1.
\end{aligned}}
\tag{3.8}
\]
Its signed generating function is
\[
\boxed{
\sum_{a\ge0}\mu_{\mathrm{bottom}}(a,2)z^a
=-\frac{1-z^2-z^3}{(1+z)(1-z^2-z^4)}.
}
\tag{3.9}
\]

These formulas follow by expanding
\[
(1-t^2-t^4)^{-1}=\sum_{j\ge0}F_{j+1}t^{2j}.
\]
They imply exponential rate \(\sqrt\varphi\) for the bottom values, where \(\varphi=(1+\sqrt5)/2\).

They do **not** evaluate a general factorization with two marked factors and several distinct pure-\(p\) factor sizes.

The other sector of the \(p^a q^2\) column, consisting of factorizations with one \(q^2\)-marked factor, is completely evaluated by (2.1). Its absolute mass is exactly
\[
\boxed{2^a.}
\tag{3.10}
\]
The same statement holds with \(q^2\) replaced by any fixed \(m>1\), restricting to factorizations with all prime factors of \(m\) in one factor. Consequently,
\[
\boxed{a(p^a m)\ge2^a\qquad(m>1,\ (p,m)=1).}
\tag{3.11}
\]

**4. A uniform fixed-core theorem without a polynomial factor**

Fix a coordinate unit \(u\). A core \(\nu\) is a nonempty multiset of nonzero vectors not containing \(u\). Define
\[
c_\nu(s)=
\mu_{\sum\nu+su}\bigl(\nu\sqcup u^{[s]}\bigr).
\]

Let \(\mathrm{Bell}(L)\) denote the \(L\)-th Bell number. Define
\[
D_1=1,
\]
and, for \(L\ge2\),
\[
\boxed{
D_L=14^L
\max\!\left\{
(L+1)!L!,\;
2^L\mathrm{Bell}(L)D_{L-1}
\right\}.
}
\tag{4.1}
\]

Then
\[
\boxed{
|c_\nu(s)|\le D_L6^s
\qquad(\ell(\nu)\le L,\ s\ge0).
}
\tag{4.2}
\]

The constants depend only on \(L\). They do not depend on the dimension, the core entries, or the transverse exponent vector.

The proof uses the directional assembly and weighted walk theorem from ANS-077, equations (7) and (9), lines 244–277. The additional argument removing the polynomial factor is as follows.

For \(s\ge2\), use the auxiliary core
\[
A(\nu)=\nu\sqcup\{2u\}.
\]
A survivor cannot have a core bin containing no original core item: such a bin would consist of at least two copies of \(u\) and would accommodate \(2u\). Likewise, a bin containing an original core group cannot receive two additional copies of \(u\).

Thus every surviving core is obtained by grouping the \(L\) original core items and adding either zero or one \(u\) to each resulting group. The number of distinct merged survivors is therefore at most
\[
N_L:=2^L\mathrm{Bell}(L).
\tag{4.3}
\]
A merged survivor has fewer than \(L\) core parts.

A terminal state contains at most \(L+1\) original factors. Every strict chain in its upper interval lifts to a chain in the set-partition lattice on those factors. On \(t\) labeled objects there are
\[
\prod_{j=2}^t\binom j2
=\frac{t!(t-1)!}{2^{t-1}}
\]
maximal chains, each with at most \(2^{t-1}\) subchains containing the top. Hence
\[
|\mu|\le t!(t-1)!\le(L+1)!L! =:T_L
\tag{4.4}
\]
at every terminal endpoint.

For \(L=1\), the only nonterminal survivor is the single bump. The initial values are \(1,-1\), so \(c_\nu(s)=(-1)^s\).

Now induct on \(L\). At a nonterminal walk endpoint \(y\), let \(s_y\) be its remaining number of units. Induction and (4.3) give
\[
|M(y)|\le N_LD_{L-1}6^{s_y}.
\]
At a terminal endpoint,
\[
|c_y(s_y)|\le T_L\le T_L6^{s_y}.
\]
Put \(E_L=\max(N_LD_{L-1},T_L)\). If a walk from \(\nu\) to \(y\) uses \(h\) units, then \(s_y=s-h\). Assembly therefore yields
\[
\begin{aligned}
|c_\nu(s)|
&\le E_L6^s\sum_y|W(\nu,y)|6^{-h}\\
&\le E_L6^s14^{d(\nu)}
\le D_L6^s,
\end{aligned}
\]
which proves (4.2). No count of walk endpoints, and hence no polynomial in total mass, is needed.

The full weighted walk estimate permits a stronger statement. For
\[
C_x=1+\frac1{x-1}+x^2,\qquad R>C_x,
\]
replace \(14\) in (4.1) by
\[
Q_{x,R}=\frac{x(R+1)}{R-C_x},
\]
and replace \(6^s\) by \(R^s\). The same proof applies.

In particular, \(x=39/25\) and \(R=261/50=5.22\) give \(Q_{x,R}<14151\). Thus the first-line theorem has the explicit constants
\[
D_1^{*}=1,\qquad
D_L^{*}=14151^L
\max\!\left\{(L+1)!L!,\,2^L\mathrm{Bell}(L)D_{L-1}^{*}\right\}.
\tag{4.5}
\]

More precisely,
\[
\boxed{
\limsup_{s\to\infty}
\sup_{\ell(\nu)\le L}|c_\nu(s)|^{1/s}
\le C_*:=\inf_{x>1}C_x.
}
\tag{4.6}
\]
The minimizing \(x\) satisfies \(2x(x-1)^2=1\). Numerical evaluation gives
\[
x=1.565197717\ldots,\qquad C_*=5.2191362487\ldots.
\]
The infimum characterization is proved; the displayed decimals are numerical.

For fixed \(m>1\), take \(\nu\) to be the prime-factorization multiset of \(m\). Then \(L=\Omega(m)\), giving
\[
\boxed{
|\mu_{\mathrm{bottom}}(p^a m)|\le D_{\Omega(m)}6^a.
}
\tag{4.7}
\]
This proves a uniform asymptotic exponential rate for bottom values, including all fixed \(b\) in \(p^a q^b\).

It does not prove the corresponding assertion for the absolute sum over the whole column.

**5. An exact generating-function system for arbitrary fixed transverse exponents**

There is an effective generating-function specification for every core, and consequently for the entire fixed-\(m\) column. It is generally an infinite system; rationality is not asserted.

For a core \(\nu\), let \(\mathcal R(\nu)\) consist of the distinct cores \(z\ne\nu\) obtained by:

1. grouping the core items;
2. adding zero or one \(u\) to each resulting group;
3. retaining the result exactly when \(\nu\sqcup\{2u\}\) does not pack into it.

Packing here fills transverse coordinates exactly and allows unused capacity only in the \(u\)-coordinate. Put
\[
h(z)=s_u(z)-s_u(\nu).
\]
Then the survivor argument proves
\[
\boxed{
c_\nu(s)=
-\sum_{\substack{z\in\mathcal R(\nu)\\h(z)\le s}}
c_z(s-h(z))
\qquad(s\ge2).
}
\tag{5.1}
\]
The initial values \(c_\nu(0)\) and \(c_\nu(1)\) are computed in upper intervals generated by at most \(\ell(\nu)+1\) original factors.

This is a terminating recurrence: if \(h(z)>0\), the remaining unit count decreases; if \(h(z)=0\), the core length decreases.

For
\[
F_\nu(t)=\sum_{s\ge0}c_\nu(s)t^s,
\]
equation (5.1) is equivalent to
\[
\boxed{
F_\nu(t)=c_\nu(0)+c_\nu(1)t
-\sum_{z\in\mathcal R(\nu)}
\left(
t^{h(z)}F_z(t)
-\!\!\sum_{\substack{r\ge0\\r+h(z)<2}}
c_z(r)t^{r+h(z)}
\right).
}
\tag{5.2}
\]
The sum indexed by \(\mathcal R(\nu)\) is finite. The theorem in §4 proves convergence of each fixed-core series for \(|t|<1/5.22\).

Now fix a nonzero transverse exponent vector \(\beta\), and let \(\mathcal C_\beta\) be all cores with transverse total \(\beta\). Let \(\operatorname{Abs}\) take coefficientwise absolute values. Then
\[
\boxed{
\sum_{a\ge0}A(a,\beta)t^a
=
\sum_{\nu\in\mathcal C_\beta}
t^{s_u(\nu)}\operatorname{Abs}(F_\nu)(t).
}
\tag{5.3}
\]
This is a well-defined formal series: each coefficient involves only finitely many cores.

For \(q^2\), (5.3) separates into
\[
\boxed{
\sum_{a\ge0}A(a,2)t^a
=
\frac1{1-2t}
+
\sum_{\substack{0\le u\le v\\
\lambda\text{ has parts }\ge2}}
t^{u+v+|\lambda|}
\operatorname{Abs}
\left(F_{\{(u,1),(v,1)\}\sqcup\{(\lambda_j,0)\}}\right)(t).
}
\tag{5.4}
\]
The first term is the completely evaluated one-marked-factor sector.

Equations (5.1)–(5.4) are exact coefficient algorithms. They are **not** a closed rational generating function or an exponential estimate for the whole column.

The obstruction to summing §4 is explicit. Cores such as
\[
\{(0,1),(0,1)\}\sqcup\{(2,0)\}^{[t]}
\sqcup\{(3,0)\}^{[t]}
\]
have fixed transverse total \(2\), but core length \(2t+2\). It is invalid to replace their \(D_{2t+2}\) by a constant depending only on the transverse total.

**6. The exact fixed-\(m\) terminal gap**

Fix \(m>1\), with transverse exponent vector \(\beta\), and write
\[
B=|\beta|,\qquad N_\beta=|V(\beta)|,\qquad
A_\beta(a)=A(a,\beta).
\]
Define
\[
T_\beta(a)=
\max_{\substack{x\in V(a,\beta)\\(1,0,\ldots,0)\notin x}}
|\mu_{(a,\beta)}(x)|.
\tag{6.1}
\]

There are three equivalent assertions:

\[
\begin{array}{ll}
\text{(A)}& A_\beta(a)\le L C^a\text{ for some }L,C;\\
\text{(T)}& T_\beta(a)\le L' D^a\text{ for some }L',D;\\
\text{(R)}& B_{(a,\beta),u}\le L'' E^a\text{ for some }L'',E,
\end{array}
\tag{6.2}
\]
where \(B_{e,u}\) is the maximum of the absolute directional merge corrections and terminal values from ANS-077.

All constants in this equivalence may depend on \(\beta\).

First, the number of vector partitions satisfies
\[
\boxed{|V(a,\beta)|\le N_\beta(a+1)^B p(a),}
\tag{6.3}
\]
where \(p(a)\) is the ordinary partition number. To see this, choose the transverse profile of the nonpure factors, an element of \(V(\beta)\). It has at most \(B\) factors. Assign their first coordinates, in at most \((a+1)^B\) ways. The remaining pure exponent has at most \(p(a)\) partitions.

The standard elementary product estimate gives
\[
p(a)\le \exp(2\sqrt{2a}).
\tag{6.4}
\]
Indeed,
\[
\log\prod_{j\ge1}(1-e^{-tj})^{-1}
=\sum_{k\ge1}\frac1{k(e^{tk}-1)}
\le\frac2t,
\]
and optimization of \(ta+2/t\) gives (6.4). Thus (6.3) is subexponential in \(a\).

Next, doubling just the first coordinate gives an upper-interval isomorphism:
\[
[x,\{(a,\beta)\}]
\cong
[D_px,\{(2a,\beta)\}],
\qquad
D_p(v_0,v')=(2v_0,v').
\tag{6.5}
\]
Every coarsening on the right comes from grouping doubled original vectors, and division of the first coordinate by two reverses the map. The image contains no singleton \(p\)-factor. Therefore
\[
\boxed{
A_\beta(a)
\le N_\beta(a+1)^B p(a)\,T_\beta(2a).
}
\tag{6.6}
\]
This proves (T) \(\Rightarrow\) (A). The reverse implication is immediate.

For the residual formulation, every distinct pure core vector consumes at least one of the distinct sizes \(2,3,\ldots\), while there are at most \(B\) nonpure core vectors. Hence
\[
d(\nu)\le B+\sqrt{2a}.
\]
Assembly gives
\[
\boxed{
A_\beta(a)
\le
N_\beta(a+1)^B p(a)\,
14^{B+\sqrt{2a}}6^a B_{(a,\beta),u}.
}
\tag{6.7}
\]
This proves (R) \(\Rightarrow\) (A). Conversely, each merge correction is a signed sum over a subset of the column, so \(B_{(a,\beta),u}\le A_\beta(a)\).

In particular, **terminal values alone suffice**. A separate merge estimate is unnecessary if (T) can be proved.

For \(q^2\), the one-marked-factor terminal sector is already controlled by (2.1). The precise missing assertion can therefore be restricted to
\[
\boxed{
\begin{gathered}
\exists D\ge2\quad\forall u,v\ge0,\quad
\forall\lambda\text{ with parts at least }2,\\
\left|
\mu\!\left(
\{(u,1),(v,1)\}\sqcup\{(\lambda_j,0)\},
\{(u+v+|\lambda|,2)\}
\right)
\right|
\le D^{u+v+|\lambda|}.
\end{gathered}}
\tag{T2}
\]
The zero-exponent boundary has absolute value one.

If (T2) holds, then
\[
A(a,2)\le2(a+1)^2p(a)D^{2a}.
\tag{6.8}
\]
For \(a\ge1\), using \(a+1\le2^a\) and \(p(a)\le2^a\),
\[
\boxed{
A(a,2)\le(16D^2)^a
\le(p^a q^2)^{\,4+2\log_2D}.
}
\tag{6.9}
\]
Thus (T2) is a concrete sufficient statement, and the terminal equivalence shows that it captures the remaining exponential-growth issue up to changing constants.

The formulas in §3 prove (T2) when \(\lambda\) has at most one distinct part size. They do not prove it for arbitrary \(\lambda\).

**7. What the scalar prime-power hypothesis already implies**

Let
\[
n=\prod_{i=1}^r p_i^{e_i},
\qquad
w_i=\prod_{j<i}(e_j+1).
\]
Mixed-radix encoding
\[
E(v)=\sum_i v_iw_i
\]
is injective on \(0\le v_i\le e_i\). Its total encoded mass is
\[
M=\sum_i e_iw_i=\prod_i(e_i+1)-1=\tau(n)-1.
\]
It identifies \(V(e)\) with the upper interval
\[
[(w_1^{[e_1]},\ldots,w_r^{[e_r]}),(M)]
\]
in the integer-partition poset. Grouping is preserved and reflected because all grouped vectors remain in the box on which \(E\) is injective. Consequently,
\[
\boxed{a(n)\le S(\tau(n)-1).}
\tag{7.1}
\]

For \(n=p^a m\), \((p,m)=1\), this becomes
\[
\boxed{a(p^a m)\le S((a+1)\tau(m)-1).}
\tag{7.2}
\]

Assume
\[
S(k)\le C^k\qquad(k\ge1),\quad C\ge1.
\tag{SP}
\]
For \(m>1\), putting \(t=\tau(m)\), we have
\[
(a+1)t-1\le t(a+\Omega(m))\le t\log_2(p^a m).
\]
The same conclusion is immediate for \(m=1\). Thus
\[
\boxed{
a(p^a m)\le(p^a m)^{\,\tau(m)\log_2C}.
}
\tag{7.3}
\]
In particular,
\[
\boxed{
a(p^a q^b)\le(p^a q^b)^{(b+1)\log_2C}
\quad\text{for fixed }b.
}
\tag{7.4}
\]
For \(b=2\), the explicit conditional exponent is \(3\log_2C\).

If instead the scalar hypothesis is
\[
T_0(k)\le D^k
\]
for partitions without ones, doubling every scalar part gives
\[
S(k)\le p(k)T_0(2k)\le(2D^2)^k.
\]
Hence (7.3) holds with
\[
c_m=\tau(m)(1+2\log_2D).
\tag{7.5}
\]

These are conditional theorems. The scalar exponential hypothesis itself is not proved here.

The literal request for \(C_m\) bounded independently of \(m\) has a negative answer if no prefactor is allowed. Set \(a=1\), and let \(m\) be a product of \(r\) distinct primes different from \(p\). The bottom value of \(pm\) has magnitude \(r!\), so
\[
C_m\ge a(pm)\ge r!.
\tag{7.6}
\]
Thus \(\sup_m C_m=\infty\).

This does **not** rule out a universal exponential rate with an \(m\)-dependent prefactor, or an \(m\)-dependent starting threshold. For \(m\) having a simple prime factor, §2 proves exactly such uniform asymptotic rate \(2\). For arbitrary powerful \(m\), that stronger uniform-rate conclusion remains open here.

**8. Both exponents unbounded**

Write \(A_{a,b}=A(a,b)\) and \(K=a+b\). A uniform bound
\[
A_{a,b}\le E^K
\tag{8.1}
\]
implies the requested form
\[
\boxed{
a(p^a q^b)\le(pq)^{c(a+b)},
\qquad c=\log_6E.
}
\tag{8.2}
\]
It also implies \(a(p^a q^b)\le(p^a q^b)^{\log_2E}\).

There are three precise sufficient routes.

**Scalar bound plus two-color transfer.** Assume (SP) and
\[
\boxed{
A_{a,b}\le\binom{a+b}{a}S(a+b).
}
\tag{CT2}
\]
Then
\[
A_{a,b}\le(2C)^{a+b}.
\tag{8.3}
\]
Thus \(E=2C\) is sufficient. Scalar \(T_0(k)\le D^k\), together with (CT2), gives \(E=4D^2\).

**A two-color terminal estimate.** Suppose, uniformly over positive \(a,b\),
\[
\max_{\substack{x\in V(a,b)\\(1,0)\notin x}}|\mu_{a,b}(x)|
\le D^{a+b}.
\tag{VT2}
\]
Doubling the first coordinate bounds every value in \(V(a,b)\) by \(D^{2a+b}\le D^{2K}\). Moreover,
\[
|V(a,b)|\le H(p^a q^b)
\le2^{K-1}\binom Ka\le4^K.
\]
Therefore
\[
\boxed{A_{a,b}\le(4D^2)^K.}
\tag{8.4}
\]
Conversely, (8.1) immediately bounds the terminal maximum. Thus (VT2), allowing a change of exponential base, is equivalent to the two-color exponential problem.

**Directional terminal and merge bounds.** If
\[
B_{(a,b),u}\le D^{a+b}
\tag{RM2}
\]
for one chosen coordinate, assembly gives
\[
|\mu_{a,b}(x)|
\le14^{d(\nu)}6^{s}B_{(a,b),u}
\le14^K D^K,
\]
since \(d(\nu)+s\le K\). Summing at most \(4^K\) values yields
\[
\boxed{A_{a,b}\le(56D)^K.}
\tag{8.5}
\]

The missing assertions are (CT2), (VT2), or an equivalent residual estimate. The scalar walk theorem supplies none of them automatically.

The mixed-radix route alone gives
\[
A_{a,b}\le C^{(a+1)(b+1)-1},
\tag{8.6}
\]
which is inadequate on the diagonal.

This loss cannot be repaired merely by choosing a more economical upper-interval embedding. The factorization poset has
\[
\left\lceil\frac{\tau(n)}2\right\rceil-1
\]
coatoms, whereas \(P_M\) has only \(\lfloor M/2\rfloor\) coatoms. Therefore every realization as an upper interval in \(P_M\) requires
\[
M\ge\tau(n)-2,
\]
and \(M\ge\tau(n)-1\) when \(n\) is square. For \(n=(pq)^a\), this forces \(M\ge(a+1)^2-2\).

This excludes a linear-size reduction by upper-interval realization. It does not exclude other transfer arguments.

**9. Conditional theorems for all integers**

The following additional lemma is sufficient:
\[
\boxed{
A(e)\le
\operatorname{Sh}(e)S(K),
\qquad
\operatorname{Sh}(e)=\frac{K!}{\prod_i e_i!}.
}
\tag{CT}
\]
This is the color-transfer proposal in ANS-073 and ANS-077, not a proved result.

Assuming (CT) and \(S(K)\le C^K\),
\[
A(e)\le C^K\operatorname{Sh}(e).
\]
The shuffle count satisfies
\[
\operatorname{Sh}(e)\prod_i p_i^{-2e_i}
\le\left(\sum_i p_i^{-2}\right)^K\le1,
\]
because it is one term of the multinomial expansion and
\[
\sum_i p_i^{-2}\le\sum_{j\ge2}\frac1{j(j-1)}=1.
\]
Therefore
\[
\boxed{
S(k)\le C^k\ \text{and (CT)}
\quad\Longrightarrow\quad
a(n)\le n^{\,2+\log_2C}.
}
\tag{9.1}
\]

This also supplies a uniform asymptotic rate in the fixed-\(m\) problem:
\[
A(a,\beta)
\le
C^{a+B}\frac{(a+B)!}{a!\prod_j\beta_j!}.
\]
For fixed \(\beta\), the factor following \(C^{a+B}\) is polynomial in \(a\), so
\[
\boxed{
\limsup_{a\to\infty}A(a,\beta)^{1/a}\le C,
}
\tag{9.2}
\]
independently of \(\beta\). Here the prefactor may depend on \(m\), as it must.

A second sufficient theorem uses a vector-terminal statement directly:
\[
\boxed{
|\mu_e(x)|\le D^{|e|}\operatorname{ord}(x)
\quad
\text{whenever \(x\) contains no coordinate-unit vector.}
}
\tag{WVT}
\]
Double every coordinate of every vector in \(x\). This preserves its upper interval and its ordering count, removes all coordinate-unit vectors, and doubles total degree. Consequently,
\[
|\mu_e(x)|\le D^{2K}\operatorname{ord}(x)
\]
for arbitrary \(x\). Summing and using (1.1) gives
\[
\boxed{
\text{(WVT)}
\quad\Longrightarrow\quad
a(n)\le D^{2K}H(n)\le n^{\,2+2\log_2D}.
}
\tag{9.3}
\]

The ordering weight is substantive. An unweighted dimension-independent terminal estimate \(D^K\) is false: take
\[
x=\{2u_1,\ldots,2u_r\}.
\]
This is terminal in every coordinate, its upper interval is \(\Pi_r\), and
\[
|\mu(x,\mathrm{top})|=(r-1)!,
\qquad K=2r.
\]
No fixed \(D^{2r}\) bounds these factorials.

Thus (WVT) is a suitable weighted vector analogue, while (CT) is an exact additional lemma that would transfer the scalar hypothesis. Neither is proved here. No reduction to finitely many directions has been established.

**10. Exact computations**

All columns below were generated from the definition, without importing previous computation code or Möbius tables:

1. enumerate vector partitions;
2. generate every distinct binary merge;
3. compute strict upper sets by transitive closure;
4. evaluate
   \[
   \mu_e(x)=-\sum_{x<y}\mu_e(y),\qquad \mu_e(\{e\})=1.
   \]

The full \(q^2\) strip computed here is:

| \(a\) | \(|V(a,2)|\) | \(a(p^a q^2)\) | Bottom \(\mu\) |
|---:|---:|---:|---:|
| 0 | 2 | 2 | −1 |
| 1 | 4 | 4 | 1 |
| 2 | 9 | 10 | −1 |
| 3 | 16 | 24 | 2 |
| 4 | 29 | 56 | −3 |
| 5 | 47 | 132 | 4 |
| 6 | 77 | 296 | −5 |
| 7 | 118 | 668 | 7 |
| 8 | 181 | 1,460 | −9 |
| 9 | 267 | 3,160 | 12 |
| 10 | 392 | 6,728 | −15 |
| 11 | 560 | 14,032 | 20 |
| 12 | 797 | 28,936 | −25 |
| 13 | 1,111 | 58,156 | 33 |
| 14 | 1,541 | 116,796 | −41 |
| 15 | 2,106 | 234,694 | 54 |
| 16 | 2,863 | 487,512 | −67 |
| 17 | 3,846 | 1,016,416 | 88 |
| 18 | 5,142 | 2,174,916 | −109 |
| 19 | 6,808 | 4,675,510 | 143 |
| 20 | 8,973 | 10,123,710 | −177 |

The diagonal computations are:

| \(a\) | \(|V(a,a)|\) | \(a((pq)^a)\) | Bottom \(\mu\) |
|---:|---:|---:|---:|
| 1 | 2 | 2 | −1 |
| 2 | 9 | 10 | −1 |
| 3 | 31 | 66 | −3 |
| 4 | 109 | 516 | −8 |
| 5 | 339 | 4,286 | −18 |
| 6 | 1,043 | 37,250 | −4 |
| 7 | 2,998 | 329,854 | 344 |
| 8 | 8,406 | 3,076,460 | 3,250 |
| 9 | 22,652 | 30,742,368 | 20,880 |

For another fixed transverse exponent, the full-column values for \(b=3\), \(a=3,\ldots,12\), are
\[
66,\ 176,\ 452,\ 1136,\ 2768,\ 6608,\ 15456,\ 35472,\ 79256,\ 174256.
\]
The independently implemented core recurrence also computed bottom values through:

- \(a=30\) for \(b=2,3\);
- \(a=20\) for \(b=4\);
- \(a=14\) for \(b=5\).

For example,
\[
\mu_{\mathrm{bottom}}(19,4)=-698,\qquad
\mu_{\mathrm{bottom}}(20,4)=1470.
\]
These are finite exact computations, not asymptotic conclusions.

The fresh vector-column instances covered the union of
\[
\begin{gathered}
(a,1):1\le a\le10,\qquad
(a,2):0\le a\le20,\qquad
(a,3):2\le a\le12,\\
(a,4):a\in\{4,5,8\},\qquad
(a,a):1\le a\le9,\\
(a,2,2):2\le a\le6,\qquad
(a,1,1),(a,1,2):0\le a\le6.
\end{gathered}
\]
This is 69 column instances containing 80,349 values; zero-coordinate and coordinate-permuted instances are included in that count. Fresh scalar columns for \(2\le k\le20\) contain another 2,712 values.

The verification results were:

| Check | Range or interpretation | Cases | Failures |
|---|---|---:|---:|
| Direct bin assignment versus merge reachability | \(1\le a\le6,\ 1\le b\le\min(a,4),\ a+b\le9\) | 98,255 relations | 0 |
| Upper-column identities using direct packing | Same range | 897 values | 0 |
| Independent core recurrence versus full columns | Generated vector columns with total degree at most 10 | 4,719 values | 0 |
| Simple-prime pointwise formula | \((a,1),1\le a\le10\) | 422 values | 0 |
| Simple-prime mass | Same range | 10 columns | 0 |
| Fixed-\(m\) rational mass formulas (2.8) | \(0\le a\le6\) | 14 columns | 0 |
| One-marked-factor formula | \((a,2),0\le a\le20\) | 10,980 values | 0 |
| Two-marked homogeneous formula | Same strip | 2,285 values | 0 |
| Bottom formula (3.7) | \(0\le a\le20\) | 21 values | 0 |
| Rational functions versus recurrence (3.6) | \(0\le d\le20,\ 0\le h\le60\) | 1,281 coefficients | 0 |
| Fibonacci pair (3.8) | \(0\le j\le30\) | 31 pairs | 0 |
| Mixed-radix embedding | Six small exponent patterns | 78 values | 0 |
| First-coordinate dilation | Eight small exponent patterns | 155 values | 0 |
| Conjectural color-transfer inequality | Generated vector columns of degree at most 20 | 67 columns | 0 |

The last row is evidence only; it is not a proof of (CT).

**11. A verified obstruction to replacing absolute values by signs**

The full columns with \((a,2)\), \(0\le a\le13\), have no sign violations. At \(a=14\), exactly one appears:
\[
x=\{q,q\}\sqcup p^{[8]}\sqcup(p^2)^{[3]},
\qquad
\boxed{\mu(x,p^{14}q^2)=-208.}
\tag{11.1}
\]
There are 13 factors, so the anticipated sign \((-1)^{13-1}\) would be positive.

This witness was independently recomputed using direct bin assignment, without binary-merge reachability. Its upper interval contains 1,474 elements; the independent calculation made 934,358 order tests.

The sums of the strict-upper Möbius values, grouped by factor count \(1,\ldots,12\), were
\[
1,\ -22,\ 196,\ -1043,\ 3736,\ -9545,\ 17956,\ -25180,\
26051,\ -18849,\ 8190,\ -1283.
\]
Their sum is \(208\), giving (11.1) by the defining recurrence.

Therefore the line
\[
a(p^a q^2)
\stackrel{?}{=}
\sum_{x\in V(a,2)}(-1)^{\ell(x)-1}\mu(x)
\]
is **WRONG**. Any generating-function argument for the whole absolute column must account for sign changes.

**12. Source audit, limitations, and remaining assertions**

The relevant source findings are:

| Source location | Verdict |
|---|---|
| ANS-077, lines 244–277: directional assembly and weighted walk estimate | **CORRECT; used explicitly.** The weighted sum allows the polynomial endpoint-count factor to be removed in §4. |
| `proofs/upper_bounds.md`, lines 302–308: fixed-length endpoint counting | **CORRECT but unnecessary for the improved bound.** Replacing individual walk estimates plus endpoint counting by the weighted walk sum gives (4.2). |
| Same file, lines 298–300: “at most \(\ell+1\) atoms at each rank” | **WRONG as stated**, as already identified in ANS-073. The labeled-chain argument (4.4) supplies the needed terminal bound. |
| ANS-075, lines 47–76: two-exceptional-part rational functions | **CORRECT.** Section 3 derives their corresponding marked-vector formulas directly. |
| ANS-075, lines 313–349: dilation and terminal sufficiency | **CORRECT.** Section 6 extends this to dilation of only the unbounded prime coordinate. |
| ANS-077, lines 523–558: residual formulation | **CORRECT.** Its residual bound is still an additional assertion; fixed transverse exponents do not bound core length. |

The prior-work search began at **2026-12-06 20:36:04 JST**. Final verification was recorded at **2026-12-06 20:45:28 JST**, both from the prescribed clock command.

I searched for A369713 with prime-exponent and polynomial-bound terms, the relevant arXiv paper, the trureturing repository, and Left to Solve pull requests. The arXiv paper and the [Left to Solve problem page](https://lefttosolve.com/p/oeis-a369713) were accessible. Direct retrieval of OEIS A369713, trureturing issue 31640, and the attempted GitHub pull-request page failed. The local `upstream/main` version of the R1 reduction was inspected with `git show`; its lines 1161–1175 still separate the prime-power hypothesis from the multiple-prime hypothesis. That reduction does not prove that the first implies the second.

These searches do not establish worldwide novelty. The fixed-core improvement is additional to the supplied estimates; the simple-prime formula and mixed-radix embedding are prior work.

Reproducibility files in the assigned working folder are:

- `compute.py` and `column_*.json`;
- `verify.py`, `verification.json`, and `verification.log`;
- `core_recursion.py`, `core_results.json`, and `core_results.log`;
- `witness.py` and `witness.json`.

The initial `nice -n 15` invocation reported `setpriority: Operation not permitted`; the process nevertheless executed. Subsequent computations ran without `nice`, as explicitly permitted by this request. No Lean process or outward write was performed.

The outstanding mathematical claims are precisely:

1. **For \(p^a q^2\):** prove (T2), uniformly over arbitrary pure-part partitions \(\lambda\). The homogeneous pure-part case is solved.
2. **For arbitrary fixed powerful \(m\):** prove \(T_\beta(a)\le L_\beta D_\beta^a\). By §6, this is equivalent to exponential growth of the entire fixed-\(m\) column.
3. **For two unbounded exponents:** prove (CT2), (VT2), or a corresponding directional residual estimate. Scalar exponential growth alone has not been transferred by the arguments here.
4. **For all integers:** prove a factorization-specific color-transfer lemma such as (CT), or the weighted vector-terminal assertion (WVT). The walk theorem controls the walk coefficients, not these missing terminal or color-transfer estimates.