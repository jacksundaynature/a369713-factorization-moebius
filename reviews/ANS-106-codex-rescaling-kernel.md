PROVED: Partition-indexed Möbius inversion cancels all pure scaled-core merges exactly, but the resulting identities retain a kernel at every \((r,s)=(2,3)\) target with \(a,b\ge3\); they do not close the balanced-region bound by induction on mass.

- **PROVED:** For every partition \(\lambda\), every \(s\ge2\), and every positive \(r\) with \(s\nmid r\), an exact rescaling identity expresses a sum of bumped-core generating functions as the smaller scalar value \(\mu(\lambda)\). This includes both transfer directions for \((2,3)\).
- **PROVED:** The identity uses partitions and indistinguishable bump choices, without set-partition multiplicities. Its number of bump choices is subexponential in \(|\lambda|\).
- **PROVED:** Nevertheless, every positive-degree term has the original total mass. The smaller scalar value supplies only the constant term.
- **PROVED:** For every \(a,b\ge3\), an explicit perturbation preserves all these rescaling identities through mass \(2a+3b\), fixes every smaller-mass value, and changes \(m(a,b)\) arbitrarily. Thus these identities alone cannot supply the proposed strong-induction step.
- **PROVED:** Mixed cores reintroduce signed strict-merge corrections already at core \((3,3,5)\), with one consumed two.
- **PROVED:** A simultaneous-transfer construction must retain intersection defects. At \((2^2,3^2,5)\), the defect is exactly \(\{(7,8)\}\).
- **NUMERICAL, exact:** The rescaling identity passed \(237{,}570\) positive-degree checks through mass \(60\), including both directions. Independent definition-based computations checked all \(2{,}435\) no-ones partitions through mass \(26\).
- **NUMERICAL:** All \(741\) available two-size data points, including row four through \(a=270\), row five through \(a=110\), and the diagonal through \(20\), satisfy \(|m(a,b)|\le3^{a+b}\). This is not an infinite-range bound.
- **EXACT REMAINING GAP:** No exponential estimate is established for the remaining mixed-core norms or their signed cancellation. Neither \(|m(a,b)|\le C^{a+b}\) nor \(T_0(n)\le D^n\) is proved.

**1. Definitions and the exact partition-indexed cancellation**

Let \(P_n\) be the partitions of \(n\), ordered by grouping parts. Write
\[
\mu(p)=\mu_{P_{|p|}}(p,(|p|)).
\]
Thus
\[
\sum_{q\ge p}\mu(q)=
\begin{cases}
1,&p=(|p|),\\
0,&\text{otherwise}.
\end{cases}
\tag{1}
\]
Every distinct endpoint is counted once.

For a nonempty core \(p\) not containing \(r\), put
\[
F_p^{(r)}(x)=\sum_{a\ge0}\mu(p,r^a)x^a.
\]

Write a partition of \(j\) as
\[
\lambda=(1^{m_1}2^{m_2}\cdots).
\]
For a vector \(e=(e_k)\), \(0\le e_k\le m_k\), define
\[
h(e)=\sum_k e_k,\qquad
Q_{s,r}(\lambda,e)
=\bigsqcup_k\bigl((sk)^{m_k-e_k},(sk+r)^{e_k}\bigr).
\]

**Theorem 1 — PROVED.** If \(s\ge2\) and \(s\nmid r\), then
\[
\boxed{
\sum_{0\le e_k\le m_k}
x^{h(e)}F_{Q_{s,r}(\lambda,e)}^{(r)}(x)
=\mu(\lambda).
}
\tag{2}
\]
In particular,
\[
\boxed{
\sum_{\substack{0\le e_k\le m_k\\h(e)\le a}}
\mu\!\left(r^{a-h(e)},Q_{s,r}(\lambda,e)\right)
=\mathbf1_{\{a=0\}}\mu(\lambda).
}
\tag{3}
\]

There are no binomial multiplicities in these formulas.

*Proof.* First, dilation is an interval isomorphism:
\[
[\lambda,(j)]\cong[s\lambda,(sj)].
\tag{4}
\]
All coarsenings of \(s\lambda\) remain divisible by \(s\), and division by \(s\) preserves grouping.

The repeated part \(r\) is indecomposable in the semigroup \(\langle r,s\rangle\): a decomposition without an \(r\) would make \(s\mid r\), and a decomposition containing an \(r\) cannot contain another positive summand. Consequently, a target bin of size \(r\) must be a singleton original \(r\).

For \(a\ge2\), subtract the upper-set identities for
\[
(s\lambda,r^a),\qquad(s\lambda,2r,r^{a-2}).
\]
The surviving endpoints have at most one original \(r\) in each nonsingleton bin. Their non-\(r\) cores therefore have the form
\[
s\nu_i+r\varepsilon_i,\qquad
\nu\ge\lambda,\quad \varepsilon_i\in\{0,1\}.
\]

Every such candidate survives. Indeed, an alternative representation of one of its bins satisfies
\[
s\nu_i+r\varepsilon_i=sk_i+rt_i.
\]
With \(g=\gcd(r,s)\), this implies
\[
t_i\equiv\varepsilon_i\pmod{s/g}.
\]
Since \(s/g\ge2\), nonnegativity gives \(t_i\ge\varepsilon_i\). The total number of allocated \(r\)'s is unchanged, so equality holds in every bin. No alternative representation can put two \(r\)'s in a bin.

Moreover, the endpoint determines its \(\varepsilon_i\)'s from residues modulo \(s\), and then determines its \(\nu_i\)'s. Equal occurrences contribute only the choices \(e_k=0,\ldots,m_k\).

At \(a=0,1\), the same enumeration is the complete upper-set sum. Consequently, defining
\[
G_\nu(x)=
\sum_e x^{h(e)}F_{Q_{s,r}(\nu,e)}^{(r)}(x),
\]
we obtain, for every \(\lambda\vdash j\),
\[
\sum_{\nu\ge\lambda}G_\nu(x)
=\mathbf1_{\{\lambda=(j)\}}.
\tag{5}
\]
This is a finite zeta system on \(P_j\). Its unique solution is
\[
G_\lambda(x)=\mu_{P_j}(\lambda,(j)),
\]
which proves (2)–(3). ∎

For example,
\[
F_{(3,6)}^{(2)}
+x\left(F_{(5,6)}^{(2)}+F_{(3,8)}^{(2)}\right)
+x^2F_{(5,8)}^{(2)}
=-1.
\tag{6}
\]

This performs the partition-indexed cancellation requested in the rescaling request, lines 16–21: the complete pure-merge system is inverted at once, rather than bounded one merge level at a time.

**The number of remaining choices is subexponential.** It equals
\[
N(\lambda)=\prod_k(m_k+1).
\]
Each choice determines a submultiset of \(\lambda\), hence a partition of some integer at most \(j\). Therefore
\[
N(\lambda)\le\sum_{t=0}^j p(t).
\tag{7}
\]
An elementary bound is
\[
p(t)\le e^{2\sqrt{2t}}\qquad(t\ge1).
\]
To verify it, for \(\alpha>0\),
\[
p(t)\le
\exp\!\left(
\alpha t+\sum_{m\ge1}\frac1{m(e^{\alpha m}-1)}
\right)
\le \exp(\alpha t+2/\alpha).
\]
Choose \(\alpha=\sqrt{2/t}\). Thus
\[
N(\lambda)\le(j+1)e^{2\sqrt{2j}}.
\tag{8}
\]
Likewise, the entire source vector in (5) has absolute sum at most
\[
p(j)\,T(j),\qquad
T(j):=\max_{\lambda\vdash j}|\mu(\lambda)|.
\tag{9}
\]

The subexponential counting assertion is therefore valid. The unresolved issue is recovering individual \(F_p^{(r)}\) from these sums.

**2. Why the resulting inequality does not close**

For \(\lambda=1^b\), equation (2) becomes
\[
\sum_{h=0}^b x^h
F_{(s^{b-h},(s+r)^h)}^{(r)}(x)=c_b,
\tag{10}
\]
where
\[
c_1=1,\qquad c_2=-1,\qquad c_b=0\quad(b\ge3).
\]
For the last assertion, every strict coarsening of \(1^b\) lies above \((2,1^{b-2})\), whose upper-set sum is zero when \(b\ge3\).

At positive degree,
\[
\mu(r^a,s^b)
=-\sum_{h=1}^{\min(a,b)}
\mu(r^{a-h},s^{b-h},(r+s)^h).
\tag{11}
\]
More generally, taking absolute values in (3) gives the exact inequality
\[
\boxed{
|\mu(r^a,s\lambda)|
\le
\sum_{\substack{e\ne0\\h(e)\le a}}
\left|\mu\!\left(r^{a-h(e)},Q_{s,r}(\lambda,e)\right)\right|.
}
\tag{12}
\]

The failing induction step is precisely the proposed replacement of these right-hand values by \(T(\text{smaller mass})\). Every term has mass
\[
r(a-h(e))+s|\lambda|+rh(e)
=ra+s|\lambda|.
\tag{13}
\]
Only the number of parts decreases.

Nor can the core generally be divided again. Already
\[
Q_{3,2}(1^b,e)=(3^{b-1},5)
\]
at \(h(e)=1\) has gcd one.

There is also a distinction between \(T(j)\) and the two-size problem: \(T(j)\) includes arbitrary partitions of \(j\). An induction hypothesis restricted to two-size partitions cannot supply its bound.

Thus the passage
\[
\text{partition-indexed cancellation}
\quad\Longrightarrow\quad
\text{closed smaller-mass inequality}
\]
is **GAP**, not a consequence of dilation.

**3. An explicit obstruction to closing these identities by strong induction**

The obstruction is stronger than the mass calculation alone.

**Theorem 2 — PROVED.** For every \(a,b\ge3\), the rescaling identities (3) through mass \(N=2a+3b\), together with all values of smaller mass, leave the coordinate at \((2^a,3^b)\) unrestricted.

This is a statement about the information in these identities, not about alternative genuine Möbius functions.

*Proof.* Start with the following mass-\(15\) perturbation:
\[
\begin{array}{c|l|r}
i&p_i&\Delta(p_i)\\ \hline
1&(1^9,2^3)&-1\\
2&(1^8,2^2,3)&+1\\
3&(1^7,2^2,4)&+1\\
4&(1^6,2^2,5)&-1\\
5&(1^3,2^6)&+1\\
6&(1^3,2^4,4)&-1\\
7&(2^3,3^3)&-1\\
8&(2^2,3^2,5)&+1
\end{array}
\tag{14}
\]
It is zero elsewhere. This base perturbation comes from ANS-091, lines 229–345; the additional assertion proved here is that it preserves the full scaled-core family (3).

Exactly six rows of (3) meet its support:
\[
\begin{array}{c|c|c|c|c}
r&s&\lambda&a&\text{support indices}\\ \hline
1&2&1^3&9&1,2\\
1&2&(1^2,2)&7&3,4\\
1&2&1^6&3&5,7\\
1&2&(1^4,2)&3&6,8\\
2&3&1^3&3&7,8\\
3&2&1^3&3&7,8
\end{array}
\tag{15}
\]
Every row contains one \(+1\) and one \(-1\).

To see completeness, the first six partitions contain ones. Such a one must be a singleton repeated part, forcing \(r=1\). Their twos then force \(s=2\). The last two partitions contain both 2 and 3. The only possible pairs are
\[
(r,s)=(1,2),(2,3),(3,2).
\]
For each pair, residues uniquely recover the source row. This gives exactly (15).

Now append \(i\) twos and \(j\) threes to every partition in (14), retaining the signs. Denote the result by \(\Delta_{i,j}\). Its mass is
\[
N=15+2i+3j.
\]
The four \(r=1,s=2\) rows acquire \(i+j\) additional ones in \(\lambda\), while their transfer parameter increases by \(j\). The other rows become
\[
(r,s,\lambda,a)=(2,3,1^{3+j},3+i)
\]
and
\[
(r,s,\lambda,a)=(3,2,1^{3+i},3+j).
\]
The same opposite-sign pairs cancel.

Every right-hand scalar value in an identity of mass at most \(N\) has mass at most \(N/2\), so it is unchanged by \(\Delta_{i,j}\). All smaller-mass left sides are unchanged as well.

Consequently, for any real or integer \(t\), replacing the values through mass \(N\) by
\[
\mu(p)+t\Delta_{i,j}(p)
\]
preserves all these identities and all smaller-mass values, while changing
\[
\mu(2^{3+i},3^{3+j})
\]
by \(-t\). ∎

This rules out a strong-induction proof based solely on this rescaling system and smaller-mass values, even after arbitrarily many base cases have been verified.

It also rules out an equivalent strictly contractive positive-weight formulation of that finite system without additional constraints: a contraction would have a unique solution, whereas the displayed system has a nonzero homogeneous kernel.

It does **not** rule out a transfer that adds further Möbius recurrence information.

**4. Where mixed cores reintroduce strict merges**

The partition count at an equal core cannot be reused unchanged after bumping.

For example, the reachable core
\[
(3,3,5)
\]
has two distinct two-part coarsenings,
\[
(3,8),\qquad(5,6),
\]
although there is only one partition of \(3\) into two parts, namely \((1,2)\).

The correction can be located exactly in the preconditioned transfer.

For an arbitrary core with parts greater than \(r\), let \(\mathcal R_r(p)\) be the retained survivor endpoints: group the core, bump each resulting block zero or one times, deduplicate endpoints, and remove endpoints admitting an alternative allocation with two \(r\)'s in a bin. The upper-set subtraction used above gives
\[
A(x)F=e,\qquad A(0)=Z,
\]
where \(Z\) is the ordinary coarsening zeta matrix. Put \(U=Z^{-1}\). Then
\[
F=c-\sum_{h\ge1}x^hP_hF,
\qquad c(p)=\mu(p),
\tag{16}
\]
with
\[
P_h(p,q)=
\sum_{z\ge p}\mu_{P_{|p|}}(p,z)
\,\mathbf1_{\{(q,h)\in\mathcal R_r(z)\}}.
\tag{17}
\]
This follows directly by multiplying \(A(x)F=e\) by \(U\).

For \(p=(3,3,5)\), its upper interval is
\[
p,\quad(3,8),\quad(5,6),\quad(11),
\]
and the inverse-zeta row is
\[
1,\ -1,\ -1,\ 1.
\]
At bump cost one, no survivor exclusion is possible. Deduplicating the endpoints before applying this row gives
\[
\boxed{
P_1\bigl((3,3,5),\cdot\bigr)
=\delta_{(3,3,7)}+\delta_{(3,5,5)}-\delta_{(5,8)}.
}
\tag{18}
\]

The strict term \(-\delta_{(5,8)}\) comes from two different coarsenings:
\[
(3,8)\longrightarrow(5,8),
\qquad
(5,6)\longrightarrow(5,8).
\]
The source row counts that endpoint once; the two subtracted rows count it twice.

In particular,
\[
\mu(2,3,3,5)
=-\bigl(\mu(3,3,7)+\mu(3,5,5)-\mu(5,8)\bigr)
=-3,
\tag{19}
\]
because the three values in parentheses are \(1,1,-1\).

Discarding the strict correction would give \(-2\). Thus the assertion that pure-merge cancellation leaves only unmerged bumps at every subsequent core is **WRONG**.

**5. The exact defect in a simultaneous transfer**

Let
\[
X=(p,r^a,s^b),\qquad a,b\ge2,
\]
and define
\[
A=(p,2r,r^{a-2},s^b),\quad
B=(p,r^a,2s,s^{b-2}),
\]
\[
C=(p,2r,r^{a-2},2s,s^{b-2}).
\]
Write \(U(q)\) for the upper set of \(q\), and set
\[
E=U(X)\setminus(U(A)\cup U(B)),
\]
\[
D=(U(A)\cap U(B))\setminus U(C).
\]

**Theorem 3 — PROVED.**
\[
\boxed{\sum_{q\in E}\mu(q)=\sum_{q\in D}\mu(q).}
\tag{20}
\]

*Proof.* All four lower endpoints are below the top. Inclusion–exclusion and (1) give
\[
\sum_E\mu
=\sum_{U(X)}\mu-\sum_{U(A)}\mu-\sum_{U(B)}\mu
+\sum_{U(A)\cap U(B)}\mu
=\sum_{U(A)\cap U(B)}\mu.
\]
Since \(U(C)\subseteq U(A)\cap U(B)\) and its sum is zero, this equals \(\sum_D\mu\). ∎

For an empty core and two distinct sizes, the established uniqueness argument gives \(D=\varnothing\). This property fails after a mixed core has appeared.

Take
\[
X=(2,2,3,3,5),\quad
A=(3,3,4,5),\quad
B=(2,2,5,6),\quad
C=(4,5,6).
\]
The partition \((7,8)\) lies above both \(A\) and \(B\):
\[
7=3+4,\quad8=3+5;
\qquad
7=2+5,\quad8=2+6.
\]
It does not lie above \(C\).

Indeed, the complete intersection is
\[
U(A)\cap U(B)=
\{(4,5,6),(4,11),(5,10),(6,9),(7,8),(15)\}.
\]
Consequently,
\[
\boxed{D=\{(7,8)\},\qquad \sum_E\mu=-1.}
\tag{21}
\]

A simpler failure of extending the two-size matching identity unchanged is
\[
\mu(2,3,5)+\mu(5,5)=2-1=1\ne0.
\tag{22}
\]
The pre-existing \(5\) can interact with the other parts; it cannot be treated merely as an inert extra matched pair.

Therefore an iterated two-dimensional transfer needs both:

- the additional survivor endpoints involving existing mixed cores;
- the nonprincipal-intersection correction \(D\).

No positive weight controlling both contributions exponentially is established here.

**6. A concrete missing estimate that would close the two-size bound**

For fixed \(r<s\) and \(R>3\), define
\[
\mathcal B_b^{r,s}(R)=
\sum_{h=1}^b R^{-h}
\sum_{k\ge0}
\left|\mu(r^k,s^{b-h},(r+s)^h)\right|R^{-k}.
\tag{23}
\]
These series converge for each fixed \(b\) by the previously proved fixed-core transfer bound.

Equation (10) gives
\[
\sum_{a\ge0}|\mu(r^a,s^b)|R^{-a}
\le |c_b|+\mathcal B_b^{r,s}(R).
\tag{24}
\]

Thus the following is a concrete sufficient missing statement:
\[
\boxed{
\exists R>3,\ A\ge1\quad
\forall b\ge1:\quad
\mathcal B_b^{r,s}(R)\le A^b.
}
\tag{25}
\]
It would imply
\[
|\mu(r^a,s^b)|
\le R^a(1+A^b)
\le R^a(A+1)^b.
\tag{26}
\]
Uniform constants in (25) would give a uniform two-size bound.

This is stronger than bounding the original signed sum: it takes absolute values before summing over the mixed-core parameter \(h\). It is therefore an operational sufficient estimate, rather than merely a restatement of the target.

For \((r,s)=(2,3)\), the concrete candidate
\[
\mathcal B_b^{2,3}(4)\le3^b
\tag{27}
\]
would prove \(|m(a,b)|\le4^{a+b}\). It remains **CONJECTURAL**.

The available exact data permit the truncation
\[
\mathcal B_b(4;A)=
\sum_{h=1}^{\min(b,A)}
\sum_{k=0}^{A-h}
\frac{|\mu(2^k,3^{b-h},5^h)|}{4^{k+h}}.
\]
With \(A=b\), the entire range lies within mass \(60\) for \(b\le12\):

| \(b\) | \(\sum_{a=0}^b |m(a,b)|4^{-a}\) | \(\mathcal B_b(4;b)\) |
|---:|---:|---:|
| 4 | 0.546875 | 0.984375 |
| 8 | 1.701675415 | 6.097030640 |
| 10 | 3.680836678 | 17.226063728 |
| 12 | 8.329880893 | 66.081495106 |

All twelve truncated tests satisfy (27). These are lower bounds on the infinite norms and do not certify (27). Its necessary source consequences also pass all \(709\) available positive-\(b\) points and all \(21\) available partial row norms.

**7. What remains for arbitrary no-ones partitions**

The premise of the rescaling request, item 4, has not been reached: the balanced two-size theorem remains open.

Even a two-size theorem would not automatically furnish an induction on the number of distinct sizes. Equation (11) introduces a third size, and (18) and (21) introduce further sizes and collision corrections.

An exact form of a sufficient mass-renormalization theorem would be an expansion
\[
\mu(p)=\sum_\nu c_{p,\nu}\mu(\lambda_{p,\nu}),
\tag{28}
\]
with absolute constants \(K\ge1\), \(0<\theta<1\), such that
\[
2|\lambda_{p,\nu}|\le\theta|p|,
\qquad
\sum_\nu|c_{p,\nu}|\le K^{|p|}.
\tag{29}
\]
Dilation gives
\[
|\mu(\lambda_{p,\nu})|
=|\mu(2\lambda_{p,\nu})|
\le T_0(2|\lambda_{p,\nu}|).
\]
Strong induction would then yield
\[
T_0(n)\le K^nD^{\theta n}\le D^n
\]
once \(D^{1-\theta}\ge K\), with finitely many initial cases absorbed into \(D\).

Equations (28)–(29) are a **conditional closing criterion**, not an established expansion. The exact identity (3) fails its essential mass-contraction requirement.

Another sufficient general estimate, already consistent with the distinct-size budget, is
\[
|\mu(p)|\le C^{\ell(p)}A^{d(d+1)/2},
\tag{30}
\]
where \(d\) is the number of distinct part sizes. For no-ones partitions,
\[
\ell(p)\le |p|/2,\qquad
d(d+3)/2\le |p|,
\]
so (30) would imply
\[
|\mu(p)|\le(\sqrt C\,A)^{|p|}.
\]
The missing work is a cancellation argument stable under mixed-core creation that establishes such a budget.

**8. Numerical verification and reproducibility**

All fresh Möbius computations used the definition: enumerate distinct endpoints obtained by merging pairs, take the union of their upper sets, and apply (1). Pair choices were enumerated by positions and deduplicated as partitions. Python integers provided exact arithmetic.

| Check | Range | Cases | Result |
|---|---|---:|---|
| Independent Möbius computation against inherited full data | All no-ones partitions, mass \(2\)–\(26\) | 2,435 | All agree |
| Scaled-core identity, including degree zero | \(2\le r<s,\ s|\lambda|+ra\le60\) | 41,619 | All agree |
| Scaled-core identity, both directions | \(r,s\ge2,\ s\nmid r,\ a\ge1\), mass \(\le60\) | 237,570 | All zero |
| Independent identity checks, including repeated ones | \(r\ge1,\ s\ge2,\ s\nmid r,\ a\ge1\), mass \(\le20\) | 1,854 | All zero |
| Full preconditioned recurrence (16) | \(r=2\), cores with parts \(\ge3\), total mass \(\le26\) | 1,562 | All agree |
| Simultaneous-transfer defect identity | \((2^a,3^b,5^c)\), \(a,b\ge2\), mass \(\le30\) | 91 | All agree |
| Mass-\(15\) homogeneous-kernel check | All admissible rows at that mass | 257 | All zero |
| Translated kernel checks | \(0\le i,j\le20\) | 441 perturbations; 2,646 affected rows | All zero |
| Two-size candidate \(|m(a,b)|\le3^{a+b}\) | All combined available points | 741 | No failures |

The identity checks through mass \(60\) used the inherited \(966{,}466\)-entry no-ones table; those values were not all recomputed in this task.

The mass-\(65\) table used here contains \(2{,}375\) values of \(\mu(2^a,3^b,4^c)\). Its two-size entries were incorporated, and its overlap with the mass-\(60\) table agreed. It does not supply every mixed-core value needed to extend the new identities to mass \(65\).

The combined two-size data include the requested long rows and diagonal. The first observed failure of the candidate \(2^{a+b}\), ordered by mass, is
\[
m(13,13)=74\,240\,130>2^{26}=67\,108\,864.
\]
The largest observed length root is
\[
302\,011\,977\,998\,222^{1/40}
=2.30144501918861\ldots,
\]
at \((20,20)\).

Retained artifacts:

- Definition-based checks (`verify.py`, retained working artifact) and results (`verification.json`, retained working artifact).
- Both-direction identity and kernel checks (`generalized.py`, retained working artifact) and results (`generalized.json`, retained working artifact).
- Signed collision-kernel checks (`collision_kernel.py`, retained working artifact) and mixed-norm data (`collision_kernel.json`, retained working artifact).
- Final audit (`final_audit.py`, retained working artifact), audit results (`final_audit.json`, retained working artifact), and artifact/source hashes (`artifact_sha256.json`, retained working artifact).

**9. Audit of the proposed steps and prior-work scope**

| Step | Verdict | Precise qualification |
|---|---|---|
| the rescaling request, lines 16–17: scaled equal-part coarsenings form \(P_j\) | **CORRECT** | Dilation gives the interval isomorphism (4). |
| the rescaling request, lines 18–19: organize pure merges by partitions and smaller scalar values | **CORRECT for the pure scaled-core system** | Equations (2) and (5) give the exact cancellation. |
| the rescaling request, lines 19–21: obtain a closed smaller-mass inequality | **GAP** | Equation (13) preserves total mass; Theorem 2 exhibits unrestricted coordinates in the proposed induction system. |
| Replace set-partition counts by partition counts at every later core | **WRONG** | Core \((3,3,5)\) has two length-two endpoints for one grouping-size partition. |
| Extend simultaneous transfer using \(U(A)\cap U(B)=U(C)\) after mixed cores appear | **WRONG** | Equation (21) gives the explicit extra endpoint \((7,8)\). |
| the rescaling request, lines 8–9: reverse bound for arbitrary \(r<s\) | **Needs qualification** | The earlier reverse-transfer proof requires \(r\nmid s\); ANS-102, lines 174–184, states this restriction. |

The scoped prior-work search began at **2026-12-06 22:20:10 JST**, obtained using the prescribed date command. It searched OEIS A369713, integer- and multiset-partition Möbius bounds, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests.

Hersh–Kleinberg explicitly discuss the failure of multiplicativity for ordinary multiset-partition Möbius functions; their multiplicative deformation is a different function and does not supply the needed estimate here. [Hersh–Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*](https://pages.uoregon.edu/plhersh/muquestions.pdf). The inspected Left to Solve page states the A369713 polynomial-bound problem. [A369713 problem page](https://lefttosolve.com/p/oeis-a369713).

Direct retrieval of OEIS A369713 and the two targeted GitHub issue/PR pages failed. The search was therefore incomplete, and no literature-first claim is made. Exact queries and access limitations are retained in search_record.json (`search_record.json`, retained working artifact).

Priority adjustment with `nice` and a read-only memory-information query were denied. Computation continued normally under the request’s explicit `nice` exception; the denied memory query was not worked around. No Lean process or outward write was performed.