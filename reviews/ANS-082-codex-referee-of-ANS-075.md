VERDICT: no error found

All eight executive-summary items marked **PROVED** in `ANS-075.md` are mathematically correct under their stated hypotheses. The independence limitation and the exact numerical verification ranges are recorded below. All line references refer to `ANS-075.md`.

| Claim and location | Verdict | Finding |
|---|---|---|
| Line 1: the two Fibonacci formulas for \((r^2,s^m)\) | **CORRECT** | Valid for every positive \(r\ne s\), including \(j=0\). |
| Line 3: “an explicit rational generating function” and the bound \(5\varphi^{m/2}\) | **CORRECT** | The hypotheses are \(p,q,s>0\), \(p,q\ne s\), and \(m\ge0\). Equality \(p=q\) is allowed and is exactly the \(d=0\) case. The bound is uniform in all these parameters. |
| Line 4: the four explicitly solved terminal families | **CORRECT** | Each follows by substitution in Theorem 2.1; zero multiplicities are included. |
| Line 5: \(287>276\) | **CORRECT** | Definition-based computation independently gives \(\mu((3^2,2^{22}),(50))=-287\). |
| Line 6: \(176>171\) | **CORRECT** | Definition-based computation independently gives \(\mu((1,3,2^{17}),(38))=176\). |
| Line 7: terminal exponential bounds are equivalent to \(S(k)\le C^k\) | **CORRECT** | Dilation preserves the entire upper interval. The displayed inequality \(B_k\le S(k)\le p(k)T_0(2k)\) holds for \(k\ge3\). |
| Line 8: the finite matrix recursion and its mass-preserving part | **CORRECT** | The sign is \(I+K_k\); \(K_k\) strictly decreases core length. At fixed mass, \(I+K_k^{(0)}\) is the refinement zeta matrix. |
| Line 9: the two survivor identities for \((2^a,3^b)\) | **CORRECT** | The stated multiplicity and length restrictions are sufficient. The survivor sets contain partitions outside the two-size family. |

**Scope and independence.** I did not read `the private project state file` or the author's `terminal-values task` working directory, and I imported none of the author's programs or computed tables. However, my first extraction of the answer displayed the proof in §2 before a separate derivation, and a later extraction included the justifications in §6. Thus those portions received a mathematical recheck and independent definition-based computation, but not a fully blind, derivation-before-reading review. This is a procedural limitation of this report.

**1. The cancellation identity and the two-exceptional-part formula — proved.**

Write
\[
\mu_k(x)=\mu_{P_k}(x,(k)).
\]
For \(x<A<(k)\), the defining Möbius identities give
\[
\sum_{z\ge x}\mu_k(z)=0,
\qquad
\sum_{z\ge A}\mu_k(z)=0.
\]
Subtracting yields
\[
\sum_{\substack{z\ge x\\z\not\ge A}}\mu_k(z)=0.
\tag{R1}
\]
In particular, \(\mu_k(x)\) is minus the sum over the strict survivors. These sums are over distinct integer partitions, not over grouping representations.

The one-exceptional-part argument at lines 82–97 is **CORRECT**. For \(r\ne s\), the cases \(n=0,1\) give \(1,-1\). For \(n\ge2\), use
\[
A=(r,2s,s^{n-2}).
\]
Any representation containing two original \(s\)-parts in one block makes its endpoint lie above \(A\). Consequently, the only possible strict survivor is
\[
(r+s,s^{n-1}).
\]
It really survives: an ordinary \(s\)-bin cannot accommodate the \(2s\)-part, and cannot accommodate the exceptional part together with any number of \(s\)-parts. Thus the exceptional part and \(2s\)-part would both have to enter the bin of size \(r+s\), which is impossible. Equation (R1) therefore proves
\[
\mu((r,s^n),(r+ns))=(-1)^n.
\tag{R2}
\]

For two exceptional parts, put
\[
x=(p,q,s^m),\qquad
A=(p,q,2s,s^{m-2}),\qquad m\ge2.
\]
The classification at lines 99–146 is **CORRECT**. A surviving grouping cannot place two original \(s\)-parts in one block. Its strict endpoint must therefore be one of the following:

| Candidate | Survivor condition |
|---|---|
| \((p+s,q,s^{m-1})\) | Always |
| \((p,q+s,s^{m-1})\) | Always; coincides with the preceding candidate exactly when \(p=q\) |
| \((p+s,q+s,s^{m-2})\) | Exactly when \(|p-q|\ne s\) |
| \((p+q,s^m)\) | Always |
| \((p+q+s,s^{m-1})\) | Exactly when \(p+q\ne s\) |

The delicate double-bump test is valid without assuming \(p,q>s\). With the ordinary assignment of exceptional parts, each exceptional bin has only \(s\) of spare capacity. An exchanged assignment, assuming \(p>q\), can accommodate \(2s\) only if
\[
p\le q+s,\qquad q+2s\le p+s.
\]
These conditions force \(p-q=s\), and then the assignment exists.

There is no additional assignment through an ordinary \(s\)-bin: a single exceptional part cannot fill it, even with additional \(s\)-parts. Both exceptional parts can fill such a bin only when \(p+q=s\); the remaining bumped exceptional bins then have nonzero residues modulo \(s\), preventing their completion using multiples of \(s\).

The merged contribution vanishes:

- If \(p+q\ne s\), equation (R2) gives contributions \((-1)^m\) and \((-1)^{m-1}\).
- If \(p+q=s\), the first merged shape is \(s^{m+1}\), whose top value is zero. Indeed, for at least three equal parts every strict coarsening lies above the partition obtained by merging one pair. The second merged shape lies above \(A\), so is excluded.

This verifies both the cancellation and the recurrence at lines 148–156:
\[
\begin{aligned}
f_s(p,q;m)
={}&-f_s(p+s,q;m-1)\\
&-[p\ne q]f_s(p,q+s;m-1)\\
&-[|p-q|\ne s]f_s(p+s,q+s;m-2).
\end{aligned}
\tag{R3}
\]

The initial values at lines 159–167 are also **CORRECT**:
\[
f_s(p,q;0)=-1,\qquad
f_s(p,q;1)=
\begin{cases}
1,&p=q,\\
2,&p\ne q.
\end{cases}
\tag{R4}
\]
At \(m=1\), the number of distinct binary coarsenings is respectively two or three; each has value \(-1\).

If \(p\not\equiv q\pmod s\), neither equality nor a gap of \(s\) can occur during the recurrence. Equations (R3)–(R4) yield
\[
f_s(p,q;m)=(-1)^{m+1}(m+1).
\]

Otherwise, symmetry permits ordering the exceptional parts and setting \(d=|p-q|/s\). Induction on \(m\) shows that the sign-normalized value depends only on \(d,m\). It satisfies
\[
u_d(m)=u_{d+1}(m-1)+[d\ge1]u_{d-1}(m-1)
-[d\ne1]u_d(m-2),
\]
with the initial values in the answer. Thus the formal-series equations at lines 188–195 are correct. Substitution verifies
\[
U_0(t)=\frac{1-t^2+t^3}{(1-t)(1-t^2-t^4)}
\]
and
\[
U_d(t)=\frac1{(1-t)^2}
+\frac{t^{d+3}}{(1-t)^2(1-t^2-t^4)}
\quad(d\ge1).
\]
Uniqueness follows coefficient by coefficient from the recurrence; no convergence or boundary condition as \(d\to\infty\) is required.

For clarity, the generating function of the **signed** Möbius values themselves is
\[
\sum_{m\ge0}f_s(p,q;m)t^m=
\begin{cases}
-\dfrac1{(1+t)^2},&p\not\equiv q\pmod s,\\[2mm]
-U_d(-t),&p\equiv q\pmod s.
\end{cases}
\]

The exclusions \(p,q\ne s\) cannot simply be removed. Direct definition-based computations give:

| Parameters \((p,q,s,m)\) | Actual value | Value from the invalid extension |
|---|---:|---:|
| \((1,1,1,1)\) | \(\mu((1,1,1),(3))=0\) | \(1\) |
| \((1,2,1,1)\) | \(\mu((1,1,2),(4))=1\) | \(2\) |

These are outside the theorem's domain, not counterexamples to it.

**2. Fibonacci evaluations, uniformity, and the solved families — proved.**

The coefficient identities at lines 199–219 are **CORRECT**:
\[
\begin{aligned}
u_0(2j)&=2F_{j+1}-1,
&
u_0(2j+1)&=F_{j+3}-1,\\
u_1(2j)&=F_{j+4}-2,
&
u_1(2j+1)&=2(F_{j+3}-1).
\end{aligned}
\]
They follow from
\[
\frac1{1-t^2-t^4}=\sum_{j\ge0}F_{j+1}t^{2j},
\quad
U_1(t)=\frac{1+t}{(1-t)(1-t^2-t^4)},
\quad
U_0(t)=\frac1{1-t}+t^3U_1(t).
\]

Setting \(p=q=r\ne s\), and restoring the sign, proves the first-line claim:
\[
\mu((r^2,s^{2j}),(2r+2js))=1-2F_{j+1},
\]
\[
\mu((r^2,s^{2j+1}),(2r+(2j+1)s))=F_{j+3}-1.
\]
At \(j=0\), these are \(-1\) and \(1\), respectively.

The coefficient comparisons at lines 227–242 are correct and have nonnegative right-hand sides. Together with \(U_0=(1-t)^{-1}+t^3U_1\), they establish
\[
|f_s(p,q;m)|\le u_1(m)
\]
for every permitted parameter tuple, including the noncongruent case.

The numerical constant in the second inequality is valid for both parities:
\[
u_1(2j)=F_{j+4}-2
\le\varphi^{j+3}
<5\varphi^j,
\]
and
\[
u_1(2j+1)=2(F_{j+3}-1)
\le2\varphi^{j+2}
<5\varphi^{j+1/2}.
\]
Here \(\varphi^3<5\) and \(2\varphi^{3/2}<5\). Therefore
\[
\boxed{|f_s(p,q;m)|\le5\varphi^{m/2}}
\]
is uniform in \(p,q,s,m\), with no hidden dependence on \(d\).

All four substitutions in (2.15), lines 250–258, are **CORRECT**:
\[
\begin{aligned}
\mu((2^2,3^b),(4+3b))&=(-1)^{b+1}u_0(b),\\
\mu((3^2,2^a),(6+2a))&=(-1)^{a+1}u_0(a),\\
\mu((1,3,2^a),(4+2a))&=(-1)^{a+1}u_1(a),\\
\mu((1,2,3^b),(3+3b))&=(-1)^{b+1}(b+1).
\end{aligned}
\]

The additional assertion \(M_k((p,q))=0\), lines 261–264, is **CORRECT** for \(p,q\ge2\) and \(k\ge p+q+2\): take \(s=1\) in the merged-survivor cancellation.

For each fixed congruent gap \(d\), the growth assertion at line 246 is also correct. For \(d\ge1\), the extra term in \(U_d\) gives a lower bound by a shifted Fibonacci coefficient of index \(m/2+O_d(1)\), while the uniform majorant gives the matching upper bound. For \(d=0\), the displayed Fibonacci formulas give both bounds directly. This assertion does not extend to the noncongruent case, whose absolute values are only \(m+1\).

**3. The ordering-bound counterexamples — proved and independently computed.**

The arithmetic at lines 285–295 is correct:
\[
u_0(22)=2F_{12}-1=287,\qquad
u_1(17)=2(F_{11}-1)=176,
\]
and
\[
u_1(22)=F_{15}-2=608.
\]

The ordering counts are
\[
\operatorname{ord}(3^2,2^{22})
=\frac{24!}{2!\,22!}=276,
\]
and
\[
\frac{\operatorname{ord}(1,3,2^{17})}{2}
=\frac{19!}{2\cdot17!}=171.
\]
Thus the two requested strict violations are established.

A fresh program generated distinct binary merges, formed their transitive closure, and applied the defining Möbius recursion. It did not use the formulas above to compute the values.

| Bottom partition | Total | Number of elements in its complete upper interval | Computed top value |
|---|---:|---:|---:|
| \((3^2,2^{22})\) | 50 | 12,712 | \(-287\) |
| \((1,3,2^{17})\) | 38 | 3,649 | \(176\) |
| \((1,3,2^{22})\) | 48 | 14,309 | \(-608\) |

The third row also confirms the additional counterexample in the answer: \(608>24\cdot23=552\).

The infinite-obstruction argument at lines 300–307 is **CORRECT**. For fixed \(r\ne s\), the absolute Möbius value grows as \(\varphi^{m/2}\), whereas the ordering count is \(\binom{m+2}{2}\). Hence no fixed multiple of that ordering count bounds this family.

I did not verify the claimed minimality and uniqueness of the size-38 violation.

**4. The exponential-bound equivalence — proved.**

The dilation argument at lines 313–324 is **CORRECT**. Every coarsening of \(rx\) has parts divisible by \(r\), and division by \(r\) reverses dilation. Both maps preserve and reflect refinement. Therefore
\[
[x,(k)]\cong[rx,(rk)]
\]
and
\[
\mu_{rk}(rx)=\mu_k(x).
\]

Taking \(r=2\) gives
\[
|\mu_k(x)|\le T_0(2k)
\]
for every \(x\vdash k\). Summing proves
\[
S(k)\le p(k)T_0(2k).
\]

For the other inequality, each \(M_k(y)\) sums distinct entries of the size-\(k\) Möbius column over a subset of partitions. Thus
\[
|M_k(y)|\le S(k).
\]
The terminal entries included in \(B_k\) also have absolute value at most \(S(k)\). Consequently,
\[
\boxed{B_k\le S(k)\le p(k)T_0(2k)\qquad(k\ge3).}
\]

If \(T_0(n)\le D^n\), with \(D\ge1\), then
\[
S(k)\le p(k)D^{2k}\le(2D^2)^k,
\]
using \(p(k)\le2^{k-1}\) for \(k\ge1\).

There is a direct way to establish all four equivalences listed at lines 337–349 without invoking the quantitative walk estimate. For \(k\ge3\),
\[
T_0(k)\le T_k\le B_k\le S(k).
\]
An exponential bound on any member of this chain gives one on \(T_0\); dilation then gives one on \(S\), hence on every member. The finitely many smaller sizes are absorbed into the constant.

The related scaling equality in (4.5) is also correct:
\[
\mu((2^a,1^m),(2a+m))
=\mu((4^a,2^m),(4a+2m)).
\]
The conclusion about terminal values is a reduction, not a proof that their uniform exponential bound exists.

**5. Merge-correction recursion and fixed-mass obstruction — proved.**

Use the definitions of \(M_k\), \(W_k\), and \(B_k\) in the supplied proof files. Let \(\mathcal R_k(y)\) be the set of merged survivors.

The assembly identity follows by repeatedly expanding
\[
f_k(y)=-\sum_{\text{allowed bumps }z}f_k(z)-M_k(y)
\]
until a terminal core is reached. Every bump increases mass, so this expansion is finite. Its signed path coefficients are precisely \(W_k\).

Substitution into
\[
M_k(y)=\sum_{z\in\mathcal R_k(y)}f_k(z)
\]
gives
\[
M_k(y)
=-\sum_u K_k(y,u)M_k(u)
+\sum_t H_k(y,t)f_k(t).
\]
Thus Proposition 5.1, lines 383–407, is **CORRECT**:
\[
\boxed{(I+K_k)M_k=H_kT_k^{\mathrm{vec}}.}
\]

A merged survivor has fewer core parts than its source, and bump walks preserve core length. Hence
\[
K_k(y,u)\ne0\implies\ell(u)<\ell(y).
\]
This proves nilpotence and the finite inverse formula
\[
M_k=\sum_{j\ge0}(-K_k)^jH_kT_k^{\mathrm{vec}}.
\]

Proposition 5.2, lines 413–426, is **CORRECT**. If \(|u|=|y|\), then a contributing merged survivor \(z\) and walk satisfy
\[
|y|\le |z|\le |u|=|y|.
\]
The walk is therefore empty and \(z=u\). Every proper coarsening of \(y\) at that mass survives, since the core \(y\sqcup(2)\) has larger mass and cannot pack into it. Thus
\[
K_k(y,u)=
\begin{cases}
1,&u\text{ is a proper coarsening of }y,\\
0,&\text{otherwise}.
\end{cases}
\]

For \(y=2^a\), proper coarsenings correspond to partitions of \(a\) other than \(1^a\). There are \(p(a)-1\). Positive weights depending only on mass and slack give ratio \(h(u)/h(y)=1\) on these entries, so the proposed absolute row norm is at least \(p(a)-1\). This verifies the obstruction at lines 428–474.

At fixed mass \(s\), it follows that
\[
I+K_k^{(0)}=\zeta_{\mathcal C_s},
\qquad
(I+K_k^{(0)})^{-1}=\mu_{\mathcal C_s}.
\]
Upper intervals starting at a partition without ones contain no ones, so they agree with the corresponding intervals in \(P_s\). The inverse entries ending at \((s)\) are therefore exactly the terminal values entering \(T_0(s)\).

The small examples were reproduced directly:
\[
K_8(2^3,(6))=K_8(2^3,(4,2))=1,
\qquad M_8(2^3)=0,
\]
and
\[
M_9(2,2,3)=-1.
\]
The survivor lists and individual values agree with lines 442–457.

These facts disprove the specified mass-only strict-contraction estimate. They do not rule out another weight or another cancellation argument.

**6. The two survivor identities — proved.**

Throughout the packing criterion, \(z\) must be a partition of the same total
\[
k=2a+3b.
\]
This ambient condition should be made explicit when quoting (6.1) in isolation.

For a part \(n\ge2\), representations
\[
n=2u+3v,\qquad u,v\ge0
\]
have possible \(v\)-values
\[
n\bmod2,\ n\bmod2+2,\ldots,h(n).
\]
Sums of these finite arithmetic progressions contain every integer of the appropriate parity between their endpoints. Therefore
\[
(2^a,3^b)\le z
\iff
L(z)\le b\le H(z),\quad b\equiv L(z)\pmod2.
\]
The total number of twos is then forced by the common total mass. The packing criterion at lines 492–503 is **CORRECT**.

For Proposition 6.1, a representation lies above
\[
A=(4,2^{a-2},3^b)
\]
exactly when some bin contains two original twos. The minimum number of twos in a bin of size \(n\) is
\[
0,\ 1,\ 2
\quad\text{for }n\equiv0,\ 2,\ 1\pmod3,
\]
respectively. Every other possible count increases this minimum by a multiple of three.

Consequently, an endpoint above \(x\) avoids \(A\) exactly when no part is \(1\bmod3\) and the sum of the minima is already \(a\). Equivalently,
\[
\{z\ge x:z\not\ge A\}
=
\left\{z\vdash k:
z_i\ge2,\ z_i\not\equiv1\pmod3,\
\#\{i:z_i\equiv2\pmod3\}=a
\right\}.
\]
The right-hand conditions also explicitly construct a representation with \(a\) twos and \(b\) threes. Since \(a\ge2\) and \(a+b\ge3\) ensure \(x<A<(k)\), equation (R1) gives the zero-sum identity (6.3).

For Proposition 6.2, a representation lies above
\[
C=(6,2^a,3^{b-2})
\]
exactly when some bin contains two original threes. The minimum number of threes in a bin is its parity. Thus an endpoint above \(x\) avoids \(C\) exactly when
\[
L(z)=b.
\]
Conversely, any partition without ones having exactly \(b\) odd parts admits the required representation: put one three in each odd part and fill the remaining even amounts with twos. This proves (6.4), and equation (R1) proves (6.5).

The restrictions \(a+b\ge3\) matter. If \(x=(2^2)\) or \(x=(3^2)\), the merged partition is already the top and the corresponding survivor sum is \(-1\), not zero.

The nonclosure observation at lines 562–564 is correct. For example, the first survivor set can contain \(a\) twos together with parts \(3,6,\ldots,3N\); the second can contain \(b\) threes together with \(2,4,\ldots,2N\). The number of distinct sizes is unbounded as the corresponding other multiplicity grows.

**7. Numerical verification and reproducibility.**

All Möbius values used in the checks below were computed from distinct binary merges and the recursion
\[
\mu_k((k))=1,\qquad
\mu_k(x)=-\sum_{x<z}\mu_k(z).
\]
No claimed formula was used to generate the Möbius column against which it was checked.

| Check | Exact range | Cases | Failures |
|---|---|---:|---:|
| Complete Möbius columns | Every partition, \(1\le k\le18\) | 1,596 values | 0 |
| General two-exceptional-part formula | \(1\le p\le q\), \(p,q\ne s\), \(p+q+ms\le18\), \(1\le s\le p+q+ms\) | 1,688 tuples | 0 |
| One-exceptional-part formula | \(r+ns\le18\), \(r\ne s\), \(1\le s\le r+ns\) | 529 tuples | 0 |
| Homogeneous vanishing | \(sN\le18,\ N\ge3\) | 31 tuples | 0 |
| Strict-survivor classification, merged cancellation, and recurrence (2.9) | Above two-exceptional range, \(m\ge2\) | 455 tuples | 0 |
| Packing criterion (6.1) | Every \(a,b\ge0\) with \(1\le2a+3b\le18\), every target without ones of that total | 1,151 comparisons | 0 |
| Two-twos survivor sets and zero sums | Every applicable \(a,b\), \(2a+3b\le18\) | 23 identities; 3,638 target memberships | 0 |
| Two-threes survivor sets and zero sums | Same total bound | 18 identities; 3,238 target memberships | 0 |
| Dilation of complete upper intervals and top values | Every \(x\vdash k\), every \(r\ge2\) with \(rk\le18\) | 166 intervals | 0 |
| Assembly identity | Every core, \(3\le k\le14\) | 504 rows | 0 |
| Matrix recursion | Every nonterminal core, \(3\le k\le14\) | 271 rows | 0 |
| Mass-preserving kernel | Every applicable equal-mass pair, \(3\le k\le14\) | 2,075 pairs | 0 |
| Finite inverse formula for the full correction system | \(3\le k\le14\) | 12 systems | 0 |
| Two-part merge correction \(M_k=0\) | Every applicable two-part core, \(k\le14\) | 95 cores | 0 |
| \(B_k\le S(k)\) | \(3\le k\le14\) | 12 sizes | 0 |
| \(S(k)\le p(k)T_0(2k)\) | \(3\le k\le9\) | 7 sizes | 0 |
| Fixed-mass zeta inversion | Every no-ones partition at masses \(2\le s\le12\) | 11 matrices; 76 terminal entries | 0 |
| Rational coefficients, recurrence, and \(0\le u_d(m)\le u_1(m)\) | \(0\le d\le40,\ 0\le m\le80\); recurrence for \(m\ge2\) | 3,321 coefficient positions | 0 |
| Fibonacci formulas and \(u_1(m)\le5\varphi^{m/2}\) | \(0\le m\le80\) | 81 indices | 0 |
| Additional rational-series identities used in the proof | Through degree 80; differences for \(2\le d\le40\) | 43 series equalities | 0 |

Of the 1,688 two-exceptional tuples, 861 have \(m=0\) and 827 have \(m\ge1\). The explicit bound on \(s\) is necessary to make the numerical \(m=0\) enumeration finite; total size alone does not bound this irrelevant parameter. The proof covers arbitrary \(s\) at \(m=0\).

The exponential coefficient comparison was checked with exact integer arithmetic, using
\[
2\varphi^m=L_m+\sqrt5\,F_m,
\]
rather than a floating-point tolerance. The degree-80 series checks are algebraic coefficient checks, not poset computations at those larger sizes.

The fresh programs are `referee_check.py`, `focused_checks.py`, and `interval_check.cpp`, in the designated working folder. Completed results are recorded in `small_results.json`, `focused_results.json`, and the three `counterexample_*_cpp.json` files. The size-38 counterexample was also computed by the Python implementation.

**8. Limits of this review.**

- I did not reproduce the complete columns through size 37, the reported 120,769-value comparison, or the reported 11,651-case parameter count.
- I did not verify the size-37 maxima or the previously tabulated terminal maxima through size 45.
- I did not verify that the size-38 ordering-bound violation is the first nontrivial one or the unique violation at that size.
- I did not audit the prior-work search or establish novelty. No literature-first claim is made here.
- I did not formally verify the arguments in Lean or re-audit the quantitative weighted-walk theorem. The qualitative exponential-bound equivalence above does not require that theorem.
- The requested `nice -n 15` priority change was denied. I did not undertake an extended enumeration. An initial bounded Python calculation of the size-50 interval timed out and supplied no result; the bounded compiled calculation subsequently completed.
- The derivation-before-reading limitation described above remains.

No uniform exponential bound for arbitrary terminal partitions, or for \((2^a,3^b)\) with both multiplicities unbounded, is established by this review. The explicit formulas, counterexamples, reductions, and identities audited here are proved; the larger exponential-bound problem remains unresolved.