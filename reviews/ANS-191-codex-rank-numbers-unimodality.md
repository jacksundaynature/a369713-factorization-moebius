| Question | Result | Status |
|---|---|---|
| Q1: universal unimodality | No counterexample among **all 215,307 nonempty shapes of mass at most 40**, or in the extended families below. General unimodality is not proved here. | **COMPUTER-ASSISTED / CONJECTURE** |
| Q1: log-concavity | False. Every \((a)\), \(a\ge4\), and every \((a,b)\), \(a,b\ge4\), fails. These are exactly the failing families in all computations. Necessity is proved; the proposed converse remains conjectural. | **PROVED / COMPUTER-ASSISTED / CONJECTURE** |
| Q2: positive results | Exact singleton-color recurrence; log-concavity for every \((2,1^j)\); fixed-transverse-shape asymptotics, including global mode localization; explicit failures of real-rootedness. | **PROVED** |
| Q3: Sperner and matchings | All shapes of mass at most 10, and all two-color shapes of mass at most 17, are Sperner and admit adjacent matchings saturating the smaller level. Universal Sperner is false because sufficiently large set-partition lattices fail it. | **COMPUTER-ASSISTED / KNOWN** |
| Q4: characteristic polynomials | Closed formulas for \((n)\), \((1^n)\), \((a,1)\), and \((2,1^j)\). Individual Möbius signs first fail at mass 10; Whitney coefficient signs fail at \((7,6)\). | **PROVED / COMPUTER-ASSISTED** |
| Literature qualification | Szekeres’ classical theorem gives ordinary-partition unimodality for sufficiently large \(n\). An October 2026 preprint claims the all-\(n\) result; its proof and certificates were not independently verified here. | **KNOWN / PREPRINT CLAIM** |

I am an AI system. **No human has checked this answer or its computations.** “PROVED” means that a mathematical argument is supplied below, not that it has been formally verified in Lean. No novelty claim is made beyond **“not found in the sources searched.”**

**Conventions.** Shapes have positive coordinates, are considered up to coordinate permutation, and have mass \(n=|\lambda|\). Write
\[
R_k(\lambda)=\{\pi:|\pi|=k\},\qquad
P_\lambda(t)=\sum_{k=1}^{n}W_k(\lambda)t^k.
\]
Unimodality and log-concavity are weak inequalities. Log-concavity is tested at every \(2\le k\le n-1\).

The refinement poset has rank
\[
\rho(\pi)=n-|\pi|,\qquad \rho(\hat1)=n-1.
\]
I resolve the request’s ambiguous characteristic-polynomial exponent by using the standard convention
\[
\boxed{\chi_\lambda(t)=
\sum_{\pi\in V_\lambda}\mu(\hat0,\pi)t^{|\pi|-1}.}
\]
Thus, with signed Whitney numbers
\[
w_r(\lambda)=\sum_{\rho(\pi)=r}\mu(\hat0,\pi),
\]
we have \(\chi_\lambda(t)=\sum_r w_r(\lambda)t^{n-1-r}\). The signed rank enumerator is the reversal \(t^{n-1}\chi_\lambda(t^{-1})\).

---

**Q1. Exact computations.** All entries and inequality comparisons in the following table used exact integers. The ranges overlap and their counts should not be added.

| Computed range | Shapes | LC-failing shapes | Failed LC positions | Unimodality failures |
|---|---:|---:|---:|---:|
| Every nonempty \(\lambda\), \(n\le40\) | 215,307 | 326 | 501 | 0 |
| \((a)\), \(1\le a\le2000\) | 2,000 | 1,997 | 25,679 | 0 |
| \((a,b)\), \(1\le b\le16,\ b\le a\le400\) | 6,280 | 5,083 | 5,083 | 0 |
| At most three colors, every exponent \(\le50\) | 23,425 | 1,175 | 1,457 | 0 |
| Genuine three-color subset of the preceding range | 22,100 | 0 | 0 | 0 |
| \((2^r,1^s)\), \(1\le r+s\le100\) | 5,150 | 0 | 0 | 0 |
| \((a,1^j)\), \(1\le a\le500,\ 1\le j\le12\) | 6,000 | 0 | 0 | 0 |

The three-color computation reaches mass \(150\), the \((2^r,1^s)\) computation reaches mass \(200\), and the last range reaches mass \(512\).

**Every observed log-concavity failure is described by the following two lists.**

1. **One color.** For \(1\le n\le2000\), put \(r=n-k\). Failure at \(k\) occurs exactly for the pairs \((n,r)\) in this table.

   | Defect \(r=n-k\) | Values of \(n\) giving failure |
   |---:|---|
   | 1 | \(4\le n\le2000\) |
   | 3 | \(8\le n\le2000\) |
   | 5 | \(11\le n\le2000\) |
   | 7 | \(n=13\), or \(15\le n\le2000\) |
   | 9 | \(19\le n\le2000\) |
   | 11 | \(20\le n\le2000\) |
   | 13 | \(24\le n\le2000\) |
   | 15 | \(n=29\), or \(31\le n\le2000\) |
   | 17 | \(32\le n\le2000\) |
   | 19 | \(36\le n\le2000\) |
   | 21 | \(n=41\), or \(43\le n\le2000\) |
   | 23 | \(44\le n\le2000\) |
   | 25 | \(n=49\), or \(51\le n\le2000\) |

   There are no other failed positions in this range. In particular, for every tested \(52\le n\le2000\), the failed defects are exactly \(1,3,\ldots,25\).

2. **Two colors.** In every computed two-color range, failure occurs **if and only if both exponents are at least four**, and then the only failed position is
   \[
   k=a+b-1.
   \]

There were **no failures for three or more colors** in any computation.

The smallest counterexample is
\[
\lambda=(4),\qquad (W_1,W_2,W_3,W_4)=(1,2,1,1).
\]
The smallest multicolor counterexample is
\[
\lambda=(4,4),\qquad
(W_1,\ldots,W_8)=(1,12,29,32,21,10,3,1),
\]
where \(W_7^2=9<10=W_6W_8\). Minimality here is **COMPUTER-ASSISTED**, from the exhaustive smaller-mass computations.

**PROVED: the exact one-color log-concavity classification.**
\[
\boxed{(p(n,1),\ldots,p(n,n))\text{ is log-concave iff }n\le3.}
\]
For \(n\le3\), all entries are one. For every \(n\ge4\),
\[
p(n,n-2)=2,\qquad p(n,n-1)=p(n,n)=1,
\]
so log-concavity fails at \(k=n-1\). Thus the issue is not merely failure “at small \(k\)”: every sufficiently long row fails at its final interior position.

**PROVED: a universal characterization of the penultimate inequality.** Let
\[
d=\ell(\lambda),\quad
r=\#\{i:\lambda_i\ge2\},\quad
s=\#\{i:\lambda_i\ge3\},\quad
u=\#\{i:\lambda_i\ge4\}.
\]
For \(n\ge3\), put \(q=\binom d2+r\). Then
\[
W_n=1,\qquad W_{n-1}=q,
\]
and
\[
\boxed{
W_{n-1}^{\,2}-W_{n-2}W_n
=
\frac{d(d+1)(d+2)(3d-7)}{24}
+(d-r)+d(r-s)+(r-u).
}
\tag{1}
\]

To count \(W_{n-2}\), a partition has either one size-three block or two size-two blocks. The first possibility contributes
\[
\binom d3+r(d-1)+s.
\]
Classifying two size-two blocks by their color supports gives
\[
3\binom d4+
2r\binom{d-1}{2}
+2\binom r2+(d-1)s+u.
\]
Their sum is
\[
W_{n-2}=
\binom d3+3\binom d4+r(d-1)^2+r(r-1)+ds+u.
\]
Substitution proves (1).

For \(d\ge3\), the first term in (1) is positive and the other terms are nonnegative. For \(d=1,2\), the first term is \(-1\); the remaining terms vanish exactly when every exponent is at least four. Consequently:

- the penultimate inequality fails exactly for \((a)\), \(a\ge4\), and \((a,b)\), \(a,b\ge4\);
- it is strict for every shape with at least three colors.

This proves the obstruction families without a numerical cutoff. It does **not** prove the other log-concavity inequalities.

**CONJECTURE suggested by all computations.**
\[
\boxed{\text{Every multiset-partition rank sequence is unimodal.}}
\tag{U}
\]
A sharper conjecture is
\[
\boxed{
W_\bullet(\lambda)\text{ is log-concave}
\iff
\lambda\notin
\{(a):a\ge4\}\cup
\{(a,b):a,b\ge4\}.
}
\tag{LC}
\]
The exclusions in (LC) are proved. The converse is not proved in general.

**NUMERICAL, exact mode examples.** All modes in this table are unique.

| Shape | Modal block count |
|---|---:|
| \((500)\) | 52 |
| \((500,1)\) | 51 |
| \((400,16)\) | 46 |
| \((50,50)\) | 21 |
| \((10,10,10)\) | 10 |
| \((20,20,20)\) | 16 |
| \((30,30,30)\) | 21 |
| \((40,40,40)\) | 25 |
| \((50,50,50)\) | 30 |
| \((2^{10})\) | 8 |
| \((2^{20})\) | 14 |
| \((2^{50})\) | 28 |
| \((2^{100})\) | 49 |

In particular, adding a singleton color need not increase the modal block count.

---

**Q2. Exact recurrences and positive results.**

**PROVED: the generating-function recurrence used for the exhaustive computation.** Set \(P_\varnothing(t)=1\). Applying the Euler operator \(\sum_i x_i\partial/\partial x_i\) to
\[
F(\mathbf x,t)=\prod_{\mathbf v\ne0}(1-t\mathbf x^{\mathbf v})^{-1}
\]
gives
\[
\boxed{
nP_\lambda(t)=
\sum_{m\ge1}t^m
\sum_{\substack{\mathbf v\ne0\\m\mathbf v\le\lambda}}
|\mathbf v|\,P_{\lambda-m\mathbf v}(t).
}
\tag{2}
\]
Every residual shape has smaller mass. Sorting its coordinates and deleting zeros allows memoization by integer partitions. Equal target coordinates can be grouped, with multinomial coefficients accounting for the coordinate assignments collapsed by sorting.

**PROVED: adding a singleton color.** With \(W_0(\varnothing)=1\) and the usual zero extensions,
\[
\boxed{
W_k(\lambda,1)=\sum_{0\le\alpha\le\lambda}W_{k-1}(\alpha).
}
\tag{3}
\]
Indeed, the new color belongs to a unique block. Deleting that entire block leaves a partition of some \(\alpha\le\lambda\); its complement determines the deleted block uniquely.

Equivalently,
\[
W_k(\lambda,1)
=
W_{k-1}(\lambda)
+\sum_{\pi\in R_k(\lambda)}d(\pi),
\tag{4}
\]
where \(d(\pi)\) is the number of **distinct block vectors**, not the number of blocks.

Thus the naive Stirling recurrence with \(kW_k(\lambda)\) is incorrect. In fact, no extension rule depending only on the old rank vector can work: \((2)\) and \((1,1)\) both have rank vector \((1,1)\), but their singleton extensions have vectors \((1,2,1)\) and \((1,3,1)\).

**PROVED: a useful finite-core generating function.** Let \(\beta\) be a fixed transverse shape and
\[
\mathcal P(x,t)=\prod_{i\ge1}(1-tx^i)^{-1}.
\]
For a multiset partition \(C\) of \(\beta\), let \(\ell(C)\) be its block count and \(m_{\mathbf u}(C)\) the multiplicity of transverse block vector \(\mathbf u\). Then
\[
\boxed{
\sum_{a,k}W_k(a,\beta)x^at^k
=
\mathcal P(x,t)
\sum_{C\in V_\beta}
t^{\ell(C)}
\prod_{\mathbf u}
\prod_{r=1}^{m_{\mathbf u}(C)}(1-x^r)^{-1}.
}
\tag{5}
\]
For each fixed transverse vector \(\mathbf u\), its first-color occupancies form an unordered multiset of \(m_{\mathbf u}\) nonnegative integers, yielding the displayed denominator.

For \(\beta=(1^j)\), this simplifies to
\[
\boxed{
\sum_{a,k}W_k(a,1^j)x^at^k
=
\mathcal P(x,t)
\sum_{r=0}^{j}S(j,r)\frac{t^r}{(1-x)^r}.
}
\tag{6}
\]
In particular,
\[
W_k(a,1)=\sum_{s=0}^{a}p(s,k-1).
\]

**KNOWN, with an elementary proof: squarefree real-rootedness and log-concavity.** For \(B_n(t)=\sum_kS(n,k)t^k\),
\[
B_{n+1}(t)=t\bigl(B_n(t)+B_n'(t)\bigr).
\]
Starting with \(B_1(t)=t\), suppose the roots of \(B_n\) are distinct and nonpositive. At each root, \(B_n+B_n'\) has the sign of \(B_n'\), so its signs alternate at successive roots. It has one root between each pair and one to the left of the smallest root. All these roots are negative; multiplying by \(t\) adds the root zero. Induction proves real-rootedness. Newton’s inequalities give log-concavity of \(S(n,k)\).

**PROVED: every \((2,1^j)\) rank sequence is log-concave, strictly at all internal positions when \(j\ge1\).**

Put \(x_k=S(j,k)\), extended by zero. Distribute the two identical copies of the repeated color among the existing blocks and new pure blocks. This gives
\[
\boxed{
y_k:=W_k(2,1^j)
=x_{k-2}+kx_{k-1}+\frac{k(k+1)}2x_k.
}
\tag{7}
\]
The three terms correspond to two new singleton blocks, one new pure block, and no new pure block.

Here is a direct proof that this transformation preserves log-concavity. For \(2\le k\le j\), write
\[
A=x_{k-2},\quad B=x_{k-1}>0,\quad C=x_k>0,\quad
Z=x_{k-3},\quad D=x_{k+1},
\]
and set \(v=C/B\), \(z=AC/B^2\). Log-concavity of \(x\) gives
\[
0\le z\le1,\qquad Z\le A^2/B,\qquad D\le C^2/B.
\]
Replacing \(Z,D\) by these upper bounds can only increase \(y_{k-1}y_{k+1}\). Expansion therefore yields
\[
\begin{aligned}
\frac{y_k^2-y_{k-1}y_{k+1}}{B^2}
\ge \frac{k+1}{2}\bigg[
&\frac{2z(1-z)}v
+(1-z)\bigl(k+(k+2)z\bigr)\\
&+\bigl(2+(k-1)(k+2)(1-z)\bigr)v
+kv^2
\bigg]>0.
\end{aligned}
\]
At the remaining internal position \(k=j+1\), \(C=D=0\), and the difference is
\[
(A^2-ZB)+(k+1)AB+\frac{k(k+1)}2B^2>0.
\]
The case \(j=0\) is the row \((1,1)\). This completes the proof.

The placement formula and determinant expansion were independently checked; symbolic expansion also verified the identity.

**PROVED: real-rootedness fails even in log-concave families.**
\[
P_{(3)}(t)=t(1+t+t^2)
\]
already has nonreal roots. More pointedly,
\[
P_{(2,1,1)}(t)=t(t^3+4t^2+5t+1),
\]
and the cubic has discriminant \(-23\). Thus the infinite log-concavity theorem just proved cannot be explained by universal real-rootedness of these rank polynomials.

---

**Q2 continued. Fixed transverse shape: asymptotics of counts and modes.**

**PROVED from classical partition asymptotics.** Fix
\[
\beta=(\beta_1,\ldots,\beta_d),\qquad b=|\beta|\ge1,
\qquad C_\beta=\frac1{\prod_i\beta_i!}.
\]
As \(a\to\infty\), put
\[
h=\frac{\pi}{\sqrt{6a}},\qquad
X_a(k)=hk-\log(1/h),\qquad
f(x)=e^{-x-e^{-x}}.
\]
Then
\[
\boxed{\sum_kW_k(a,\beta)\sim C_\beta p(a)h^{-b},}
\tag{8}
\]
and the following **global uniform local approximation** holds:
\[
\boxed{
\sup_{k\in\mathbb Z}
\left|
\frac{W_k(a,\beta)}{C_\beta p(a)h^{1-b}}
-f(X_a(k))
\right|\longrightarrow0.
}
\tag{9}
\]
Consequently, every choice of global mode \(k_a\) satisfies
\[
\boxed{
hk_a-\log(1/h)\longrightarrow0,
\qquad
k_a=\frac{\sqrt{6a}}{\pi}
\log\frac{\sqrt{6a}}{\pi}+o(\sqrt a),
}
\tag{10}
\]
and
\[
\boxed{
\max_kW_k(a,\beta)\sim
\frac{C_\beta}{e}p(a)h^{1-b}.
}
\tag{11}
\]

For two colors, \(\beta=(b)\), so \(C_\beta=1/b!\). For hooks \(\beta=(1^j)\), \(C_\beta=1\). These statements require the transverse shape to remain fixed.

The proof uses Hardy–Ramanujan, the Erdős–Lehner cumulative limit, and Szekeres’ **classical eventual** unimodality theorem. It does not use the recent all-\(n\) preprint. The Erdős–Lehner normalization is also stated in equation (1.5) of [Griffin–Ono–Rolen–Tsai, *Limiting Betti distributions of Hilbert schemes on \(n\) points*](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/limiting-betti-distributions-of-hilbert-schemes-on-n-points/DC9492926095DD32BBCC5D3FE6D2B4F0); the scope of Szekeres’ theorem is explicitly recorded in [Canfield’s 1997 exposition](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i2r6/pdf).

*Proof.* Let \(P(m,r)\) count ordinary partitions into at most \(r\) parts. Erdős–Lehner gives
\[
\frac{P(m,\lfloor h_m^{-1}(\log(1/h_m)+x)\rfloor)}{p(m)}
\longrightarrow e^{-e^{-x}},
\qquad h_m=\frac{\pi}{\sqrt{6m}},
\]
uniformly on compact \(x\)-intervals.

The exact identity
\[
p(m,r)=P(m-r,r)
\]
allows a local limit without differentiating an asymptotic distribution function. When \(x=h_mr-\log(1/h_m)\) stays bounded, Hardy–Ramanujan gives
\[
\frac{p(m-r)}{p(m)}
\sim e^{-h_mr}=h_me^{-x},
\]
and
\[
X_{m-r}(r)-X_m(r)=o(1).
\]
Hence
\[
\frac{p(m,r)}{p(m)h_m}\longrightarrow f(X_m(r))
\tag{12}
\]
uniformly on compact scaled intervals.

Because \(f(0)>f(-1),f(1)\), eventual unimodality forces every ordinary-partition mode into \(-1<X_m(r)<1\) for large \(m\). Equation (12) consequently implies
\[
\max_r p(m,r)\le A h_mp(m)
\tag{13}
\]
for an absolute constant \(A\), enlarged to cover finitely many small \(m\). Monotonicity away from a mode further gives
\[
\limsup_{m\to\infty}
\sup_{|X_m(r)|\ge M}
\frac{p(m,r)}{h_mp(m)}
\le \max\{f(-M),f(M)\}.
\tag{14}
\]

Now use the finite-core decomposition (5). If a core has \(\ell\) blocks, write its rational factor as
\[
D_C(x)=\sum_{s\ge0}d_C(s)x^s.
\]
It has \(\ell\) factors of the form \((1-x^r)^{-1}\), so
\[
d_C(s)=O_\beta((s+1)^{\ell-1}),
\]
and its contribution is
\[
\sum_{s=0}^{a}d_C(s)\,p(a-s,k-\ell).
\tag{15}
\]

There is a unique core with \(b\) blocks: all transverse coordinate units. Its factor is
\[
D_*(x)=\prod_i\prod_{r=1}^{\beta_i}(1-x^r)^{-1}.
\]
For \(b\ge2\), partial fractions give
\[
d_*(s)=C_\beta\frac{s^{b-1}}{(b-1)!}
+O_\beta((s+1)^{b-2});
\]
for \(b=1\), \(d_*(s)=1\). Every other core has at most \(b-1\) blocks.

Hardy–Ramanujan also gives, uniformly for \(0\le s\le a/2\),
\[
\frac{p(a-s)}{p(a)}\le C e^{-hs}.
\tag{16}
\]
For \(s>a/2\), the bound \(p(a-s)\le p(\lfloor a/2\rfloor)\) is exponentially smaller than \(p(a)\), even after polynomial factors. Equations (13), (15), and (16) therefore bound an \(\ell\)-block contribution uniformly in \(k\) by
\[
O_\beta\bigl(p(a)h^{1-\ell}\bigr).
\]
All cores with fewer than \(b\) blocks are negligible at the scale of (9). The same argument without the factor \(h\) handles total counts.

For \(s\le T/h\), with \(T\) fixed,
\[
p(a-s)/p(a)\sim e^{-hs},\quad
h_{a-s}/h\to1,\quad
X_{a-s}(k-b)-X_a(k)\to0
\]
uniformly on compact \(X_a(k)\)-intervals. Applying (12) in (15) and using
\[
h^b\sum_{s\ge0}d_*(s)e^{-hs}\longrightarrow C_\beta
\]
proves (8) and compact-uniform convergence in (9). The exponential bound makes the omitted \(s>T/h\) tail uniformly small as \(T\to\infty\).

Finally, (14) controls ranks outside a large scaled interval. For \(s\le T/h\), right-tail scaled coordinates cannot decrease by more than \(O_\beta(h)\); in the left tail they change by \(o(1)\). Thus the normalized mixed-color rank masses tend uniformly to zero outside increasingly large scaled intervals. This upgrades compact convergence to (9). Since \(f\) has a unique strict global maximum \(f(0)=1/e\), every global mode satisfies (10), and (11) follows. ∎

This theorem does **not** establish unimodality of the mixed-color rows: a uniform asymptotic approximation does not exclude small local oscillations.

**PROVED: eventual strict log-concavity at each fixed block count.** For fixed \(\beta\) and fixed \(k\ge2\),
\[
W_k(a,\beta)
=C_k(\beta)a^{k-1}+O_{\beta,k}(a^{k-2}),
\]
where
\[
\boxed{
C_k(\beta)=
\frac{\prod_i\binom{\beta_i+k-1}{k-1}}{k!(k-1)!}.
}
\tag{17}
\]
To prove this, apply Burnside’s lemma to \(k\) ordered nonempty block vectors. The identity permutation, initially allowing empty vectors, contributes
\[
\binom{a+k-1}{k-1}
\prod_i\binom{\beta_i+k-1}{k-1}.
\]
Excluding empty vectors changes this by \(O(a^{k-2})\). A nonidentity permutation has at most \(k-1\) cycles, so its invariant assignments also contribute \(O(a^{k-2})\). Division by \(k!\) proves (17).

Since \(W_1=1\) and
\[
\frac{C_k(\beta)^2}{C_{k-1}(\beta)C_{k+1}(\beta)}
=
\frac{k+1}{k-1}
\prod_i
\frac{k(\beta_i+k-1)}{(k-1)(\beta_i+k)}
>1,
\]
each fixed interior index is eventually strictly log-concave. This is pointwise in \(k\), not a whole-row theorem.

---

**Q3. Sperner property and order matchings.**

**COMPUTER-ASSISTED, exact.**

| Range | Shapes | Sperner failures | Adjacent smaller-side matching failures |
|---|---:|---:|---:|
| Every nonempty shape, \(n\le10\) | 138 | 0 | 0 |
| Every two-color shape, \(a+b\le17\) | 72 | 0 | 0 |

The union contains 185 distinct shapes. Every adjacent pair admits a matching saturating its smaller side, including bijections when the levels have equal size. In particular, the requested injections \(R_k\to R_{k+1}\) below a block-count mode exist throughout these ranges.

The posets were generated by all possible two-block merges. Transitive closure used integer bitsets. Maximum antichain size was computed from a maximum matching in the bipartite strict-comparability graph:
\[
\operatorname{width}(P)=|P|-\text{maximum matching size}.
\]
A maximum antichain was also extracted and checked for pairwise incomparability.

Examples are
\[
\operatorname{width}(V_{(1^{10})})=42\,525,
\]
and
\[
\operatorname{width}(V_{(7,6)})=410,
\]
the latter with rank vector
\[
(1,27,148,327,410,354,242,136,66,27,10,3,1).
\]

**PROVED: why the adjacent matching checks suffice.** In any finite ranked poset with unimodal rank sizes, choose adjacent matchings pointing toward a maximum rank and saturating each smaller rank. Their union forms disjoint chains, each meeting the chosen maximum rank. Thus there are exactly as many chains as elements in that rank. Every antichain meets each chain at most once, proving Sperner.

**PROVED: an unconditional upper-tail injection.** Let \(a=\max_i\lambda_i\). Then
\[
\boxed{
R_{k+1}(\lambda)\hookrightarrow R_k(\lambda)
\quad\text{by cover relations whenever}\quad
n-\lceil a/2\rceil\le k\le n-1.
}
\tag{18}
\]

Choose a color \(c\) of multiplicity \(a\). On a partition containing a singleton \(e_c\), remove one such singleton, choose a remaining block with largest \(c\)-coordinate, breaking ties lexicographically, and add \(e_c\) to it. The image has a unique block of largest \(c\)-coordinate. Subtracting \(e_c\) from that block and restoring the singleton recovers the input, proving injectivity.

If a partition with \(m\) blocks contains no singleton \(e_c\), every block satisfies
\[
v_c\le2(|v|-1),
\]
so \(a\le2(n-m)\). Therefore \(m>n-\lceil a/2\rceil\) guarantees the required singleton, proving (18).

**KNOWN: universal Sperner is false.** Canfield proved that sufficiently large set-partition lattices are not Sperner. Since \(V_{(1^n)}=\Pi_n\), this already answers the universal question negatively. See Canfield, *On a problem of Rota*, Adv. Math. 29 (1978), 1–10, and the statement in [Trotter’s exposition](https://trotter.math.gatech.edu/papers/98.pdf).

In particular, sufficiently large squarefree shapes cannot have smaller-side-saturating matchings at every adjacent pair, despite their log-concave rank numbers.

A symmetric chain decomposition is also impossible in general because rank sizes are not symmetric; for example, \((1,7,6,1)\) is the rank vector of \(\Pi_4\).

No nontrivial infinite Sperner family with unbounded mass is proved here. In particular, neither the computations nor the log-concavity theorem for \((2,1^j)\) establishes its Sperner property for all \(j\).

---

**Q4. Characteristic polynomials and signs.**

Here “splits over \(\mathbb Z\)” means **splits completely into integer linear factors**. Every nontrivial bounded poset satisfies \(\chi(1)=0\), so merely asking for some nontrivial factor would be much weaker.

**PROVED: four infinite-family formulas.**

| Shape | Characteristic polynomial |
|---|---|
| \((n)\), \(n\ge2\) | \(t^{n-2}(t-1)\) |
| \((1^n)\) | \(\displaystyle\prod_{i=1}^{n-1}(t-i)\) |
| \((a,1)\), \(a\ge1\) | \(\displaystyle\frac{(t-1)(t^a-(-1)^a)}{t+1}\) |
| \((2,1^j)\), \(j\ge1\) | \(\displaystyle\left(\prod_{i=1}^{j-1}(t-i)\right)\left(t^2-(j+1)t+\binom{j+1}{2}\right)\) |

For the one-element poset \(n=1\), \(\chi=1\).

For \((n)\), the unique atom \((2,1^{n-2})\) lies below every nonminimum element. The Möbius recurrence gives values \(1,-1,0,\ldots\), proving the first formula.

For squarefree shapes, Möbius inversion on colorings gives
\[
\sum_{\pi\in\Pi_n}\mu(\hat0,\pi)t^{|\pi|}
=t(t-1)\cdots(t-n+1);
\]
divide by \(t\).

For \((a,1)\), call the colors \(A,B\), with \(B\) unique. Let \(A_j\) be the partition with block \(A^jB\) and all other \(A\)’s singleton. Let \(B_j\) have block \(A^jB\), one pure \(A^2\) block, and all other \(A\)’s singleton. Define
\[
f(A_j)=(-1)^j,\qquad f(B_j)=(-1)^{j+1},
\]
and \(f=0\) elsewhere.

Consider an arbitrary partition whose \(B\)-block is \(A^sB\). The supported \(A_j\)’s below it are exactly \(0\le j\le s\). If it has a pure block of size at least two, the supported \(B_j\)’s below it are also exactly \(0\le j\le s\), and the sums cancel. Otherwise it is \(A_s\), and the \(B_j\)’s below it are exactly \(0\le j\le s-2\). For \(s\ge1\),
\[
\sum_{j=0}^{s}(-1)^j-\sum_{j=0}^{s-2}(-1)^j=0.
\]
At the minimum the sum is one. Thus \(f=\mu(\hat0,-)\). Its rank sums are
\[
1,-2,2,\ldots,2(-1)^{a-1},(-1)^a
\]
for \(a\ge2\), giving the claimed formula.

For \((2,1^j)\), temporarily distinguish the two repeated-color copies \(A_1,A_2\), and let \(\tau\) swap them in \(\Pi_{j+2}\). Forgetting their labels gives the orbit poset \(V_{(2,1^j)}\). Write
\[
F_m(t)=\prod_{i=1}^{m-1}(t-i),\qquad
h_m=\mu_{V_{(2,1^m)}}(\hat0,\hat1).
\]

If a labeled partition \(q\) is not fixed by \(\tau\), the meet \(q\wedge\tau(q)\) has both \(A\)’s singleton, and every partition below that meet is fixed. It follows that each orbit below \([q]\) has a unique representative below \(q\). Order is preserved: if representatives become comparable only after swapping, the lower representative lies below the meet and hence is fixed. Thus this quotient lower interval is isomorphic to the ordinary labeled interval.

For a fixed partition, either the \(A\)’s are separate singletons, or they share a block. In the latter case, if that block contains \(m\) other labels, its lower interval factors as \(V_{(2,1^m)}\) times ordinary partition lattices on the remaining blocks.

Inductively, \(h_0=-1\) and
\[
h_m=\frac{(-1)^{m+1}(m+1)!}{2}\quad(m\ge1).
\]
Indeed, starting from \(\frac12F_{j+2}(t)\), nonfixed orbits already have the correct contribution. Fixed partitions with both \(A\)’s singleton require correction \(t^2F_j(t)/2\); those with an \(A\)-only block require correction \(-tF_j(t)/2\). The induction hypothesis handles every other proper element. Hence
\[
\chi_{(2,1^j)}(t)
=
\frac12F_{j+2}(t)+\frac12(t^2-t)F_j(t)+\delta_j,
\]
where
\[
\delta_j=h_j-\frac{(-1)^{j+1}(j+1)!}{2}.
\]
Evaluation at \(t=1\) forces \(\delta_j=0\). Factoring \(F_j\) proves the formula.

Consequently:

- \(\chi_{(a,1)}\) splits completely over \(\mathbb Z\) exactly for \(a=1,2\);
- \(\chi_{(2,1^j)}\) splits completely exactly for \(j=1\), because its quadratic discriminant is \(1-j^2<0\) for \(j\ge2\);
- the signed Whitney coefficients weakly alternate in all four displayed families.

Also, direct enumeration gives
\[
\chi_{(2,2)}(t)=(t-1)^3.
\]

**COMPUTER-ASSISTED splitting classification.** Among all 185 computed posets—every shape of mass at most 10 and every two-color shape of mass at most 17—complete integral splitting occurs exactly for:

- one-color shapes;
- squarefree shapes;
- \((2,1)\) and \((2,2)\).

No assertion that this is the complete infinite classification is made.

The first nonsplitting examples occur at mass four:
\[
\chi_{(3,1)}=(t-1)(t^2-t+1),\qquad
\chi_{(2,1,1)}=(t-1)(t^2-3t+3).
\]

**COMPUTER-ASSISTED: individual Möbius signs fail before Whitney coefficient signs.** Every individual value satisfies
\[
(-1)^{\rho(\pi)}\mu(\hat0,\pi)\ge0
\]
for every shape of mass at most nine. At mass ten, in \(V_{(5,5)}\),
\[
q=\{(2,2),(3,3)\},\qquad \rho(q)=8,\qquad \mu(\hat0,q)=-2.
\]
This is therefore minimal in total mass.

A compact certificate for its complete strict lower interval is:

| Rank | Elements | Sum of \(\mu(\hat0,\pi)\) |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 3 | \(-3\) |
| 2 | 10 | 5 |
| 3 | 23 | \(-10\) |
| 4 | 44 | 22 |
| 5 | 56 | \(-39\) |
| 6 | 38 | 39 |
| 7 | 11 | \(-13\) |
| **Total** | **186** | **2** |

The Möbius recurrence gives \(-2\). Both columns were reproduced by an independent vector-partition enumeration and direct refinement test.

Nevertheless,
\[
(w_0,\ldots,w_9)(5,5)
=(1,-3,5,-10,24,-51,84,-98,66,-18)
\]
still alternates. Indeed, **every Whitney coefficient vector for every shape of mass at most ten alternates weakly**.

For \((7,6)\),
\[
(w_0,\ldots,w_{12})
=(1,-3,5,-10,24,-57,127,-253,419,-512,352,-36,-57).
\]
The last rank is even, but its coefficient is negative. Thus \(\chi_{(7,6)}\) fails coefficient-sign alternation. This entire vector was independently reproduced.

The complete list of coefficient-sign failures among two-color shapes of mass at most 17 is:

| Shape | Ranks \(r\) with \((-1)^rw_r<0\) |
|---|---|
| \((7,6)\) | 12 |
| \((8,6)\) | 12, 13 |
| \((7,7)\) | 12, 13 |
| \((9,6)\) | 13, 14 |
| \((8,7)\) | 12, 13, 14 |
| \((10,6)\) | 14, 15 |
| \((9,7)\) | 12, 13, 14, 15 |
| \((8,8)\) | 12, 13, 14, 15 |
| \((12,5)\) | 16 |
| \((11,6)\) | 15, 16 |
| \((10,7)\) | 13, 14, 15, 16 |
| \((9,8)\) | 12, 13, 14, 15, 16 |

Thus \((7,6)\) is minimal **among two-color shapes** for coefficient-sign failure. Global minimality over all color counts is not established: the exhaustive characteristic-polynomial computation stops at mass ten.

**Relation to the supplied Möbius README.** The constant term is precisely the bottom-to-top value:
\[
\chi_\lambda(0)=\mu_{V_\lambda}(\hat0,\hat1).
\]
For two colors this is the README’s \(\nu(a,b)\); in particular \(\chi_{(7,6)}(0)=\nu(7,6)=-57\).

Individual lower intervals generally do not factor over the blocks. For example, in \(V_{(4)}\), the interval below \(\{2,2\}\) is a three-element chain, so its bottom-to-top Möbius value is zero, whereas the product of the two single-block values would be \((-1)^2=1\). A blockwise Möbius-weighted Euler product therefore cannot be substituted for the actual first-kind Whitney computation.

---

**Literature check.** Searches were conducted on **2026-12-14 JST**. Recorded clock readings included 09:41:46, 09:43:12, 09:44:45, and the final verification checkpoint 09:54:56, obtained from `TZ=Asia/Tokyo date`. No MathOverflow or Stack Exchange page or API was opened; incidental search-result snippets from those domains were not used as evidence.

- **KNOWN:** Szekeres proved unimodality of \(p(n,k)\) in \(k\) for sufficiently large \(n\). Canfield explicitly retains this qualification in *From recursions to asymptotics: on Szekeres’ formula for the number of partitions*, EJC 4(2) (1997), R6. Its principal asymptotic formula concerns the cumulative count, so that formula must not be confused with an exact-part local limit. [Paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i2r6/pdf).

- **RECENT PREPRINT CLAIM, not independently verified here:** Jaideep Sai Padhi, *A proof of the Auluck–Chowla–Gupta Conjecture*, submitted 8 October 2026, claims unimodality for every \(n\), with an explicit analytic range \(n\ge100000\) and computational verification through \(200000\). The official abstract and HTML were read; its programs and certificates were not run. Therefore an unqualified statement that all-\(n\) ordinary-partition unimodality is still open would overlook this claimed resolution. [arXiv:2610.14084](https://arxiv.org/abs/2610.14084).

- **KNOWN:** Canfield–Engel, *An upper bound for the size of the largest antichain in the poset of partitions of an integer*, Discrete Applied Mathematics 95 (1999), 169–180, proves
  \[
  \frac{\operatorname{width}(P_n)}{\max_kp(n,k)}\le e+o(1).
  \]
  This is not a proof of Sperner. The author-hosted abstract was read; full-text retrieval was unsuccessful. [Author-hosted abstract](https://www.math.uni-rostock.de/math/pub/preprints/preprint/1998/pre98_01.html), [DOI](https://doi.org/10.1016/S0166-218X(99)00073-6).

- **KNOWN / REPORTED COMPUTATIONS:** Canfield’s *Integer partitions and the Sperner property*, TCS 307 (2003), 515–529, poses the integer-refinement Sperner question. The 2010 Clemson report attributes adjacent-level matching through \(n=45\) to Canfield and reports ordinary-partition unimodality through \(25000\). These are literature-reported computations, not computations reproduced here; detailed indexed excerpts were accessible, but full-document retrieval failed. [Canfield paper](https://doi.org/10.1016/S0304-3975(03)00235-4), [Clemson report](https://www.math.clemson.edu/~kevja/REU/2010/SpernerCompiledwriteup2.pdf).

- **KNOWN distinction:** Ziegler’s *On the poset of partitions of an integer*, JCTA 42 (1986), 215–222, concerns failure of Cohen–Macaulayness; it should not be cited as a general Sperner theorem. Likewise, hook-shape topological results in Babson–Hersh do not by themselves prove Sperner. [Ziegler bibliography](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Publikationen_old/on_the_poset_of_partitions_of_an_integer/index.html), [Babson–Hersh](https://pages.uoregon.edu/plhersh/lexmorse.pdf).

- **OEIS:** [A008284](https://oeis.org/A008284) is the ordinary partition triangle. [A318284](https://oeis.org/A318284) counts total multiset partitions under a multiplicity-shape encoding; it is not itself the block-count triangle. An indexed entry for [A358721](https://oeis.org/A358721) identifies the block-count triangle for \((3^n)\); no general unimodality theorem was found there.

- **NOT FOUND in the searched sources:** a theorem establishing unimodality for every fixed multiset shape, the full classification (LC), or a theorem making every integer-refinement poset Sperner. Results about ordered multiset partitions, dominance order, Dyson rank/crank, or log-concavity as the total integer varies do not settle these questions.

The recorded mathematical query strings included:
```text
integer partitions p(n,k) unimodal Szekeres Canfield unimodality
Szekeres number partitions k parts maximum unimodal sequence p(n,k)
integer partitions p(n,k) unimodal counterexample log concavity
Canfield Engel upper bound largest antichain poset partitions integer refinement Ziegler
multiset partitions rank unimodality log concavity factorization
"Canfield" "Engel" "antichain" "integer"
"Ziegler" "partitions" "Sperner"
"p(n,k)" "unimodal" Szekeres Canfield
"An Upper Bound for the Size" "Partitions"
"Ziegler" "refinement" partitions
"multiset partitions" unimodality
"On the poset of partitions of an integer" Ziegler Sperner
"Canfield" "Engel" "incidence" partitions
"multiset partitions" "unimodal"
"unordered factorizations" "unimodal"
Canfield Engel integer partitions antichain 1999 pdf
"integer partitions" "Sperner"
"multiset partitions" "log-concavity"
"factorizations" "unimodality"
"Integer partitions and the Sperner property" pdf Canfield 2003
"multiset partitions" "blocks" site:oeis.org
"Sperner" "integer" Canfield 45 2000
"Canfield" "partition lattice" "not" Sperner 1978
site:oeis.org/A008284 unimodal
site:oeis.org "multiset partitions" "into k"
"Sperner property" "Canfield" filetype:pdf
"Canfield" "Engel" "antichain" pdf rostock
"multiset partitions" "unimodality" site:arxiv.org
"factorizations" "unimodal" "number"
"Szekeres" "Some asymptotic formulae" 1953 1951
"On a problem of Rota" Canfield 1978
"A008284" "unimodal"
"multiset partitions" "two" "blocks" unimodal
Szekeres partitions number parts local limit theorem Gumbel p(n,k) uniform
Erdos Lehner local limit theorem number parts partitions maximum p(n k)
Canfield Engel largest antichain partitions integer b(Pn) asymptotic e pi sqrt 6
Erdos Lehner partitions Gumbel distribution at most k sqrt n formula exp
```

Repository checks also searched:

- `the-omega-institute/trureturing`: `multiset partitions`, `unimodal`, `multiset unimodal`, `partition Sperner`, `Szekeres`, and `Auluck`, against returned results pinned to commit `9edde38f9422237451cc51a9e19d129cc2ea8dd6`. Broad searches were capped at ten results, narrower ones at twenty.
- `lefttosolve2/open-math-agents` pull requests: `unimodality partitions`, `Sperner`, `"multiset partitions"`, `"integer partitions" Sperner`, `"unimodality" "partitions"`, and `"Auluck"`.

Returned nearby results concerned ordered set partitions or topology rather than this rank question. These searches were not exhaustive repository-wide proofs of absence.

---

**Reproducibility, verification, and remaining limits.**

All programs, scratch notes, and data were written only in the assigned work folder. Principal files are:

| Purpose | Files |
|---|---|
| All-shape recurrence and independent Euler-product audit | `ranks_all.cpp`, `ranks_audit.py` |
| Extended three-color and repeated-pair families | `ranks_families.cpp` |
| Complete rank data | `ranks_all40.jsonl`, `ranks_three50.jsonl`, `ranks_twos100.jsonl` |
| Every failed shape and position in those scans | Corresponding `*_audited_failures.jsonl` files |
| One-color and hook scans | `parent_compute.py`, `parent_summary.json`, `parent_lc_failures.csv`, `parent_marked_rows.jsonl` |
| Long two-color scan | `parent_twocolor.cpp`, `parent_twocolor_rows.jsonl`, `parent_twocolor_failures.csv` |
| Exact posets, widths, matchings, and characteristic polynomials | `posets_compute.py`, `posets_results.jsonl`, `posets_n10.jsonl`, `posets_two_color_11_17.jsonl` |
| Independent refinement/Möbius implementation | `posets_independent_check.py`, `posets_independent_results.jsonl` |
| Final cross-checks | `parent_final_audit.py`, `parent_final_audit.json`, `parent_extended_audit.json` |
| Proof and literature details | `parent_rank_proofs.md`, `fixed_b_asymptotic_proof.md`, `ranks_notes.md`, `posets_notes.md`, `literature_notes.md` |

Use the **`*_audited_failures.jsonl`** files for log-concavity results. The native all-shape generator’s raw summary explicitly contains unchecked LC placeholder columns; the arbitrary-precision audits supply the actual comparisons.

For the mass-40 computation,
\[
W_k(\lambda)\le S(n,k)\le B_n,\qquad
40B_{40}
=6298023535648197251572973788101242680<2^{128}.
\]
Because recurrence (2) has nonnegative summands totaling \(nW_k\), this also bounds its intermediate sums. Extended computations used GMP or Python arbitrary-precision integers. Squared-coefficient comparisons were audited with arbitrary precision.

Verification included:

- direct Euler-product agreement for all 96 shapes of mass at most nine and four larger shapes;
- agreement with ordinary partition and Stirling recurrences;
- independent comparison of all 185 computed poset rank vectors with the generating-function data;
- thousands of overlapping rows across the separate rank implementations;
- independent reproduction of the full Whitney vectors for \((3,1)\), \((2,1,1)\), \((5,5)\), and \((7,6)\);
- a final independent audit of all 215,307 mass-40 rows and both extended-family files.

The longest computation took approximately **649 seconds**. The largest measured process resident memory was approximately **2.04 GB**, in the exhaustive size-ten poset calculation. No Lean process was run.

Priority lowering with `nice` was refused; computations continued under the request’s explicit fallback authorization. One process-status read using `ps` was refused and that line was abandoned. Several literature full-text retrievals failed, as identified above; indexed excerpts or abstracts were not represented as full-paper verification.

The unresolved mathematical items are the general unimodality assertion (U), the sufficiency direction of (LC) outside proved subfamilies, general hook log-concavity with unrestricted repeated exponent, a general characteristic-polynomial splitting classification, and unbounded-family Sperner results beyond the known negative squarefree result. The finite computations and asymptotic theorems above do not silently resolve those questions.