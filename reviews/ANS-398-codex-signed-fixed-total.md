# REQ-398 — Signed fixed-total inversion and the problem contained in its coefficients

**PROVED:** Equation (17) has the proposed Möbius inversion, with no additional sign. Its coefficient mass is equivalent, up to a linear rescaling of the exponent vector, to the **full two-prime A369713 absolute Möbius mass**.

This is the clean theorem reached at step (1). In particular, the inverse coefficients do not admit a simple general product formula: they already contain the original balanced two-colour Möbius values and all scalar integer-partition upper Möbius values.

**COMPUTED:** The source-weighted absolute sum was evaluated throughout the \(10\times10\) rectangle. The coefficient mass alone was extended along the diagonal through \((17,17)\).

**OPEN:** Neither an exponential bound nor a superexponential obstruction for the source-weighted sum is proved here. A complete general vanishing criterion for the inverse coefficients is also not obtained. The remaining gaps are identified below.

## 1. Exact inversion — PROVED

Let
\[
\mathcal C_t=\{P:P\text{ is a core},\ \sigma(P)=t\},
\qquad t=(a,b),
\]
where every core block \((i,j)\) satisfies \(i,j\ge1\) and \(i+j\ge3\). Assume \(a,b\ge1\) and \(a+b\ge3\), so that \(T=\{t\}\) is a core.

On this fixed-total poset, comparison means **exact grouping of blocks**. Indeed, the coordinatewise capacity inequalities have zero total slack, so every receiving block must be filled exactly.

Consequently, ANS-396 (17) is
\[
g_t(P)=\sum_{\substack{Q\in\mathcal C_t\\Q\preceq P}}w(Q).
\tag{1}
\]
Writing \(\mu_t\) for the Möbius function of \(\mathcal C_t\), inversion gives
\[
\boxed{
w(P)=\sum_{\substack{Q\in\mathcal C_t\\Q\preceq P}}
\mu_t(Q,P)g_t(Q).
}
\tag{2}
\]
In particular,
\[
\boxed{
\nu(a,b)=w(T)=\sum_{P\in\mathcal C_t}\mu_t(P,T)g_t(P).
}
\tag{3}
\]

There is no extra minus sign.

The upper interval above \(P\) consists precisely of its distinct coarsenings. Thus its coefficients can be computed without smaller-total weights:
\[
\mu_t(T,T)=1,\qquad
\mu_t(P,T)=-
\sum_{\substack{R\text{ a coarsening of }P\\R\ne P}}
\mu_t(R,T).
\tag{4}
\]

Equivalently, the explicit signed-history formula is
\[
\mu_t(P,T)=
\sum_{P=P_0\prec P_1\prec\cdots\prec P_\ell=T}(-1)^\ell.
\tag{5}
\]
This sums **all strict chains**, including chains that skip ranks. Summing only saturated merge histories does not compute the inverse.

The endpoint source itself is already known from ANS-120 (8):
\[
g_t(T)=
\mathbf1_{a=b}-(-1)^{a+b}\min(a,b).
\tag{6}
\]

## 2. The coefficient mass recovers the full two-prime problem — PROVED

Define
\[
L(a,b)=\sum_{P\in\mathcal C_{(a,b)}}|\mu_t(P,T)|.
\]
Set \(L(a,b)=0\) when there are no such cores.

Let \(V_{a,b}\) be the full vector-partition poset, allowing every nonzero vector block, and define
\[
\mathcal M(a,b)=
\sum_{\pi\in V_{a,b}}
\left|\mu_{V_{a,b}}(\pi,\{(a,b)\})\right|.
\tag{7}
\]
Thus \(\mathcal M(a,b)\) is A369713 at an integer with prime signature \((a,b)\).

**Theorem.**
\[
\boxed{
L(a,b)\le \mathcal M(a,b)
\le L(2a+b,a+2b).
}
\tag{8}
\]

**Proof.** Every coarsening of a core is a core. Therefore the upper interval above a core \(P\) is identical whether computed in \(\mathcal C_t\) or in \(V_{a,b}\). Restricting the sum defining \(\mathcal M\) proves the first inequality.

For the second, use the injective linear transformation
\[
F(i,j)=(2i+j,i+2j).
\]
Every nonzero vector maps to a mixed block of size \(3(i+j)\), hence to a core block.

For any vector partition \(\pi\), applying \(F\) blockwise gives an isomorphism
\[
[\pi,\{(a,b)\}]
\cong
[F(\pi),\{(2a+b,a+2b)\}].
\]
Linearity preserves grouping, and injectivity prevents additional grouping equalities. Different \(\pi\) have different images. Summing the preserved absolute Möbius values proves the second inequality. \(\square\)

Because
\[
|(2a+b,a+2b)|=3(a+b),
\]
uniform exponential bounds for \(L\) and for \(\mathcal M\) are equivalent after changing the base.

On the diagonal this becomes
\[
\boxed{
L(k,k)\le\mathcal M(k,k)\le L(3k,3k).
}
\tag{9}
\]
Thus even a diagonal exponential bound for the inverse coefficient mass is equivalent to a diagonal exponential bound for the **whole upper Möbius mass**, rather than just \(|\nu(k,k)|\).

There is also a scalar inclusion. If \(I_m\) is the integer-partition coarsening poset and
\[
S(m)=\sum_{\lambda\vdash m}|\mu_{I_m}(\lambda,(m))|,
\]
then
\[
\lambda\longmapsto \{(2\lambda_i,2\lambda_i):i\}
\]
preserves every upper interval. Hence
\[
\boxed{S(m)\le L(2m,2m).}
\tag{10}
\]

These comparisons explain why a general closed formula or exponential estimate for the inverse coefficients would be a substantial result. Conversely, superexponential growth of \(L\) would refute the corresponding two-prime A369713 exponential bound; it would not merely exclude a proof method.

## 3. Vanishing and product structure — PROVED

### Equal-block vanishing

For a core vector \(v\),
\[
[v^r,\{rv\}]\cong I_r.
\]
For \(r\ge3\), \(I_r\) has the unique atom \((2,1^{r-2})\), strictly below its top. Therefore
\[
\boxed{
\mu_t(v^r,\{rv\})=
\begin{cases}
1,&r=1,\\
-1,&r=2,\\
0,&r\ge3.
\end{cases}}
\tag{11}
\]

This concerns the **upper inverse coefficient**, not the lower weight \(w(v^r)\). For example, the computation gives
\[
\mu_t((3,3)^3,\{(9,9)\})=0,
\qquad w((3,3)^3)=194.
\]

### Complete formulas through three blocks

Every two-block core has coefficient \(-1\).

For three blocks, the coefficient is the number of distinct pair-merge outcomes minus one. Positivity prevents different pair types from producing the same outcome in this three-block case. Thus:

| Multiplicities of the three blocks | Coefficient to the one-block top |
|---|---:|
| All equal | \(0\) |
| Exactly two equal | \(1\) |
| All distinct | \(2\) |

No complete vanishing characterization for arbitrary block counts is proved here.

### A valid product decomposition

Let \(u,v\in\mathbb N^2\) be linearly independent core vectors. For integer partitions \(\lambda\vdash A\) and \(\kappa\vdash B\), put
\[
P=\{\lambda_i u:i\}\sqcup\{\kappa_jv:j\},
\qquad R=\{Au,Bv\}.
\]
Then
\[
\boxed{
[P,R]\cong
[\lambda,(A)]_{I_A}\times[\kappa,(B)]_{I_B}.
}
\tag{12}
\]
An intermediate block assigned to \(Au\) cannot contain any \(v\)-block, and conversely. Therefore
\[
\mu_t(P,R)=
\mu_{I_A}(\lambda,(A))\,
\mu_{I_B}(\kappa,(B)).
\tag{13}
\]

This does **not** give a product formula after \(R\) is merged to the one-block endpoint.

For example, take
\[
u=(2,1),\qquad v=(1,2),\qquad P=u^Nv^N.
\]
Then
\[
[P,\{Nu,Nv\}]\cong I_N\times I_N,
\]
so its Möbius number is zero for \(N\ge3\). But
\[
[P,\{N(u+v)\}]\cong V_{N,N},
\]
and consequently
\[
\boxed{
\mu_t(u^Nv^N,\{(3N,3N)\})=\nu(N,N).
}
\tag{14}
\]

This identifies what happens to the ANS-396 construction. Its many histories through \(\{Nu,Nv\}\) cancel when their prefixes are summed with signs. Their saturated-chain count supplies no lower bound for the inverse coefficient to the final endpoint.

## 4. Counts and unconditional bounds — PROVED

Let
\[
N(a,b)=|\mathcal C_{(a,b)}|,
\qquad
Z(a,b)=\#\{P\in\mathcal C_{(a,b)}:\mu_t(P,T)\ne0\}.
\]
The exact core-count generating function is
\[
\sum_{a,b\ge0}N(a,b)x^ay^b
=
\prod_{\substack{i,j\ge1\\i+j\ge3}}
(1-x^iy^j)^{-1}.
\tag{15}
\]

Put \(n=a+b\). Then
\[
\boxed{
Z(a,b)\le N(a,b)
\le
\exp\!\left(
3\left(\frac{\zeta(3)}4\right)^{1/3}n^{2/3}
\right).
}
\tag{16}
\]

To prove the bound, the number of cores of total scalar mass \(n\), summed over all exponent vectors, has generating function
\[
F(q)=\prod_{m\ge3}(1-q^m)^{-(m-1)}.
\]
For \(s>0\),
\[
\begin{aligned}
\log F(e^{-s})
&\le
\sum_{k\ge1}\frac1k\sum_{m\ge1}m e^{-skm}\\
&\le \frac{\zeta(3)}{s^2},
\end{aligned}
\]
using \(e^{-x}/(1-e^{-x})^2\le x^{-2}\). Optimize
\(ns+\zeta(3)/s^2\) at \(s=(2\zeta(3)/n)^{1/3}\).

Equation (11) gives the sharper support bound
\[
Z(a,b)\le N(a,b)-E(a,b),
\tag{17}
\]
where
\[
E(a,b)=
\#\left\{r\mid\gcd(a,b):3\le r,\quad \frac{a+b}{r}\ge3\right\}.
\]
Every one-block and two-block core has nonzero coefficient, providing an immediate lower bound as well. These bounds do not constitute an exact general formula for \(Z\).

An unconditional coefficient bound can also be given. If \(P\) has \(r\ge2\) blocks, then
\[
\boxed{
|\mu_t(P,T)|
\le
\min\left\{
\frac{r!(r-1)!}{2},\
2^{r-2}(2n)^{4(r-1)/3}
\right\}.
}
\tag{18}
\]

For the first bound, there are at most
\(\prod_{j=2}^r\binom j2=r!(r-1)!/2^{r-1}\)
saturated chains, each with \(2^{r-2}\) endpoint-containing subchains.

For the second, let an intermediate state have \(d\) distinct block types. At most \(h^2/2\) core types have mass at most \(h\). Taking \(h=\sqrt d\), at least \(d/2\) types have mass exceeding \(\sqrt d\), so
\[
d\le(2n)^{2/3}.
\]
There are at most \(d(d+1)/2\le d^2\le(2n)^{4/3}\) distinct binary merge choices at each step. Count saturated chains and then their subchains.

Since \(r\le\lfloor n/3\rfloor\), (16) and (18) imply
\[
\boxed{
\log\max\{1,L(a,b)\}
\le \frac49n\log n+O(n).
}
\tag{19}
\]

This is an unconditional upper bound established here. It is not an exponential bound, and no optimality claim is made.

## 5. The source-weighted absolute sum

Define the quantity requested in step (2):
\[
A_t=
\sum_{P\in\mathcal C_t}
|\mu_t(P,T)|\,|g_t(P)|.
\tag{20}
\]
Equation (3) gives \(|\nu(a,b)|\le A_t\).

There is a useful distinction from ANS-396. Put
\[
D_t=\max_{P\in\mathcal C_t}
|\mu_t(P,T)g_t(P)|.
\]
By (16),
\[
\boxed{
D_t\le A_t\le
\exp\!\left(
3\left(\frac{\zeta(3)}4\right)^{1/3}|t|^{2/3}
\right)D_t.
}
\tag{21}
\]

Thus an exponential bound for \(A_t\) is equivalent, after changing the base, to an exponential bound for its largest individual summand.

**Any second superexponential obstruction must therefore come from large individual products, not from the number of source cores.** The superexponential history multiplicity used in ANS-396 has been removed by inversion.

Uniform exponential bounds on both inverse coefficients and sources would suffice. Neither is established here in the required generality. No second obstruction is proved, so the conditional premise of task (3) has not been reached.

## 6. Exact computations — COMPUTED

The source-weighted computation covers all 99 mixed non-atomic totals with
\[
1\le a,b\le10.
\]
It enumerated all 59,521 states of \(V_{10,10}\), containing 4,499 core states including the empty core.

Here \(N=|\mathcal C_t|\), \(Z\) counts nonzero inverse coefficients, and \(A_t\) is (20).

| \(k\) | \(N(k,k)\) | \(Z(k,k)\) | \(L(k,k)\) | \(A_{(k,k)}\) | Signed sum \(=\nu(k,k)\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 | 1 | \(-1\) |
| 3 | 2 | 2 | 2 | 3 | \(-3\) |
| 4 | 5 | 5 | 5 | 8 | \(-8\) |
| 5 | 11 | 11 | 12 | 22 | \(-18\) |
| 6 | 25 | 24 | 32 | 72 | \(-4\) |
| 7 | 55 | 55 | 92 | 532 | \(344\) |
| 8 | 120 | 119 | 267 | 4,166 | \(3,250\) |
| 9 | 258 | 257 | 800 | 30,754 | \(20,880\) |
| 10 | 547 | 546 | 2,431 | 212,500 | \(117,708\) |

At \((6,6)\), positive summands total \(34\), and absolute values of negative summands total \(38\). Hence the signed answer is \(-4\), while the new triangle bound is \(72\).

The only zero coefficient there belongs to
\[
P=\{(2,2),(2,2),(2,2)\}.
\]

Computing inverse coefficients alone avoids the lower-interval calculation and extends further:

| \(k\) | \(N(k,k)\) | \(Z(k,k)\) | \(L(k,k)\) | Largest \(|\mu_t(P,T)|\) |
|---:|---:|---:|---:|---:|
| 11 | 1,144 | 1,144 | 7,493 | 60 |
| 12 | 2,365 | 2,362 | 23,387 | 180 |
| 13 | 4,830 | 4,830 | 73,643 | 357 |
| 14 | 9,761 | 9,760 | 234,141 | 720 |
| 15 | 19,521 | 19,519 | 749,437 | 1,263 |
| 16 | 38,660 | 38,658 | 2,415,475 | 3,383 |
| 17 | 75,867 | 75,867 | 7,831,159 | 10,211 |

Throughout the \(10\times10\) rectangle and on the additional diagonal through \(k=17\), all observed zero coefficients are exactly the equal-block cases covered by (11).

That is a **finite observation**, not a general vanishing theorem. The data also do not distinguish exponential from slowly superexponential growth of \(A_t\).

## 7. Verification and reproducibility

The primary computation starts from binary vector splits, computes lower Möbius weights from their defining recurrence, and enumerates upper coarsenings separately. It checks (3) at every computed total.

An independent small-range verifier uses direct bin packing and labelled set partitions rather than splitting reachability. Its completed checks were:

| Check | Completed range/count |
|---|---:|
| Full states in \(V_{6,6}\) | 1,043 |
| Core states, including empty | 163 |
| Strict comparisons checked by direct packing | 91,286 |
| Smaller-total sources independently checked against (1) | 162 |
| Endpoint inverse coefficients independently checked | 25 |

Every check passed. In particular, the source checks evaluate ANS-396 (16) directly from the eight atomic-subset contributions; they do not merely reconstruct the sources by inversion.

Additional checks:

- Separate direct core generation reproduced diagonal core counts, nonzero counts and coefficient masses through \(k=10\).
- The transformation \(F\) preserved every upper coarsening set for every partition in \(V_{k,k}\), \(1\le k\le5\).
- The mass sandwich (9) held in those computations.

The larger computations use one Möbius algorithm; they do not have a second independent verification.

Programs and outputs (not published):

| Files | Purpose |
|---|---|
| `compute.py`, `exact-6.json`, `exact-8.json`, `exact-9.json`, `exact-10.json` | Full lower weights, sources and signed inversion |
| `core_mu.py`, `coefficients-11.json` through `coefficients-17.json` | Coefficient-only diagonal extension |
| `independent.py`, `independent.json` | Independent definition-level verification through \((6,6)\) |
| `structural_checks.py`, `structural.json` | Embedding and separate core-enumeration checks |

The final independent and structural verification runs both returned `PASS`.

## 8. Prior work and exact remaining gap

The requested sources were read:

- `negative_results.md`;
- ANS-116, especially its saturated-history obstruction;
- ANS-120, especially the support theorem, signed aggregation identity and reduced recurrence;
- ANS-125, especially the distinction between signed histories and positive transfer bounds;
- ANS-396, including its fixed-total system.

The published README and ANS-075 already record scalar dilation and the scalar exponential problem. The embedding arguments above use that established principle; no priority claim is made.

External searches on **2026-12-24 JST** covered OEIS A369713, integer- and multiset-partition Möbius functions, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull-request paths. The [OEIS entry](https://oeis.org/A369713) states the absolute Möbius-mass definition and polynomial-growth conjecture. The searches did not supply a general exponential estimate for the present inverse coefficients. Repository-scoped searches were not exhaustive audits; direct opening of the OEIS page and the located Hersh–Kleinberg PDF was unavailable through the web tool.

The working folder of another, independent run was not read. No Lean run or outward write was performed.

The precise unresolved statements are:

1. **Coefficient mass:** prove or refute \(L(a,b)\le C^{a+b}\). By (8), this is equivalent to the full two-prime absolute-mass bound, up to changing constants.
2. **Source-weighted mass:** prove or refute \(A_t\le B^{|t|}\).
3. **Vanishing:** characterize zero inverse coefficients beyond the proved equal-block family.
4. **Further cancellation:** only if statement 2 fails must one retain additional cancellations between different source-core summands in (3). No universal minimal grouping of those summands is established here.

The proved advance is the exact inversion and comparison theorem, together with the subexponential source-count bound. The ANS-396 history obstruction does not establish a second obstruction after those histories have been summed with signs.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* Refereed in [ANS-398-claude-referee.md](ANS-398-claude-referee.md): (1)–(21) are correct, with three corrections of wording. (1) Lines 3 and 451: only exponential boundedness of the two masses is equivalent. (2) Line 5: what is proved is that a formula for all inverse coefficients would contain formulas for ν(a,b) and for all scalar integer-partition upper Möbius values. (3) Line 351: by (8), an exponential bound for the coefficients alone would already imply the exponential bound for ν, so this route is not easier than the original problem. The results, with full proofs, are in Appendix B of [paper 2](../papers/moebius-order/paper.md). Two phrases on working folders were reworded. SHA-256 of the report before these changes: `12f26ea58fa5f144c2cdec1f583913f4f6b65094b1c1594e2b6525b79ba1f080`.
