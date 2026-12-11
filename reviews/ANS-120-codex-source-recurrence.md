PROVED: \(\nu(2m,2)=1-2F_{m+1}\) and \(\nu(2m+1,2)=F_{m+3}-1\) for every \(m\ge0\), where \(F_0=0,F_1=1\); an exact reduced recurrence for arbitrary \(\nu(a,b)\) is also established below.

**Executive summary**

- **PROVED:** All values with \(\min(a,b)\le2\) have explicit formulas. In particular,
  \[
  \sum_{a\ge0}\nu(a,2)x^a
  =\frac{-1+x^2+x^3}{(1+x)(1-x^2-x^4)}.
  \]
- **PROVED:** A support theorem eliminates every partition containing a pure-colour block of size at least three, or a repeated block of size two. Adding one previously absent size-two block negates the Möbius value.
- **PROVED:** These eliminations give an exact recurrence involving only multisets of mixed blocks of size at least three. Its coefficients belong to \(\{-2,-1,0,1\}\).
- **PROVED:** The signed generating function of the resulting interval weights is
  \[
  \frac{1+x+y}{(1+x)(1+y)(1-xy)}.
  \]
  This aggregates multiblock intervals; it is **not** the generating function of \(\nu(a,b)\).
- **NUMERICAL:** Independently reproduced every supplied diagonal value through \(k=13\), and \(\nu(6,7)=-57\). Extended the diagonal to
  \[
  \nu(14,14)=527466250,\qquad \nu(15,15)=5207967512.
  \]
- **NUMERICAL:** The stronger bound with \(A=2\) fails:
  \[
  |\nu(13,14)|=150098316>134217728=2^{27}.
  \]
  Two different implementations agree on this value and on \(\nu(14,14)\).
- **PROVED:** The orbit-space Euler characteristic has an explicit character formula, and its difference from \(\nu\) is an alternating sum of chain-lifting multiplicities.
- **REMAINING GAP:** The existence of some absolute \(A\), the diagonal asymptotics, and diagonal values \(k=16,\ldots,25\) remain unresolved. The recurrence improves enumeration substantially but does not make \(k=25\) practical in the implemented representation.

**1. A common poset for all lower intervals**

Let \(\mathcal P\) consist of finite multisets of vectors \(v\in\mathbb N^2\) with \(|v|:=v_1+v_2\ge2\), including the empty multiset.

Define \(Q\preceq P\) when the blocks of \(Q\) can be assigned to the blocks of \(P\) so that, in each receiving block, their sum is coordinatewise at most its capacity. Unused capacity is filled by singleton blocks.

This is a locally finite poset. Indeed,
\[
r(P)=\sum_{v\in P}(|v|-1)
\]
strictly increases along strict comparisons. To see this, consider a receiving block \(v\), containing \(s\) assigned nonsingleton blocks and \(t\) remaining singletons. Its contribution to the rank difference is \(s+t-1\). This is nonnegative, and equality occurs only when the receiving block is unchanged.

Write
\[
w(P)=\mu_{\mathcal P}(\varnothing,P).
\]
Thus
\[
w(\varnothing)=1,\qquad
\sum_{Q\preceq P}w(Q)=0\quad(P\ne\varnothing). \tag{1}
\]

Deleting singleton blocks identifies any lower interval in \(V_{a,b}\) with the corresponding interval in \(\mathcal P\): padding with the uniquely determined numbers of singleton blocks gives the inverse identification. Consequently,
\[
\nu(a,b)=w(\{(a,b)\})\qquad(a+b\ge2). \tag{2}
\]

This identification also proves that adding singleton blocks to an upper endpoint does not change its lower-interval Möbius value.

**2. Support and atomic-factor theorems**

Let
\[
\mathcal A=\{(2,0),(1,1),(0,2)\}.
\]

**Theorem 1.** Fix \(z\in\mathcal A\), and suppose \(P\) contains no copy of \(z\). Then
\[
w(P\sqcup\{z\})=-w(P), \tag{3}
\]
and
\[
w(P\sqcup\{z^k\})=0\qquad(k\ge2). \tag{4}
\]

*Proof.* Induct on rank, proving both assertions together.

A nonsingleton block other than \(z\) cannot fit inside a block \(z\). Therefore, for every \(Q\) containing no \(z\), and every \(k\ge1\),
\[
Q\preceq P\sqcup\{z^k\}
\iff Q\preceq P,
\]
and
\[
Q\sqcup\{z\}\preceq P\sqcup\{z^k\}
\iff Q\preceq P.
\]

In the Möbius sum for \(P\sqcup\{z^k\}\), all proper predecessors containing at least two copies of \(z\) have weight zero by induction. The remaining predecessors occur in pairs
\[
Q,\quad Q\sqcup\{z\}.
\]

For \(k=1\), all pairs except the pair containing the endpoint cancel by induction. Equation (1) therefore gives
\[
w(P)+w(P\sqcup\{z\})=0.
\]
For \(k\ge2\), all these pairs consist of proper predecessors and cancel. Equation (1) then gives (4). ∎

**Theorem 2.** If \(P\) contains \((s,0)\) or \((0,s)\) with \(s\ge3\), then \(w(P)=0\).

*Proof.* Induct on rank. Suppose \(P\) contains \((s,0)\), and replace that block by \((2,0)\), obtaining \(P'\prec P\).

By induction and Theorem 1, every proper predecessor \(Q\) with nonzero weight has no pure-colour block larger than two and has at most one \((2,0)\). Thus the only nonsingleton block of such a \(Q\) that can occupy the distinguished pure block of \(P\) is a single \((2,0)\). Hence
\[
Q\preceq P\iff Q\preceq P'
\]
for all proper predecessors with nonzero weight. Since \(P'\ne\varnothing\),
\[
w(P)
=-\sum_{Q\prec P}w(Q)
=-\sum_{Q\preceq P'}w(Q)
=0.
\]
The other colour is symmetric. ∎

Call a multiset a **core** if all its blocks satisfy
\[
v_1\ge1,\qquad v_2\ge1,\qquad |v|\ge3.
\]
Include the empty core, and denote the class of cores by \(\mathcal C\).

The two theorems imply that every possibly nonzero weight has the form
\[
w(P\sqcup S)=(-1)^{|S|}w(P),
\qquad P\in\mathcal C,\quad S\subseteq\mathcal A. \tag{5}
\]
Every other weight is zero.

In particular, the pure-colour formulas follow:
\[
\nu(1,0)=1,\qquad \nu(2,0)=-1,\qquad
\nu(a,0)=0\quad(a\ge3),
\]
and symmetrically in the other colour.

**3. An exact rational generating function for core weights**

For a multiset \(P\), write \(\sigma(P)=\sum_{v\in P}v\). Define
\[
W(x,y)=\sum_{P\in\mathcal P}w(P)x^{\sigma(P)_1}y^{\sigma(P)_2}.
\]

Padding nonsingleton blocks with singleton blocks gives
\[
[x^ay^b]\frac{W(x,y)}{(1-x)(1-y)}
=\sum_{\pi\in V_{a,b}}\mu(\hat0,\pi).
\]
The right side is zero for \(a+b\ge2\), and is one for the empty or singleton multiset. Therefore
\[
W(x,y)=(1-x)(1-y)(1+x+y). \tag{6}
\]

Now put
\[
H(x,y)=\sum_{P\in\mathcal C}w(P)x^{\sigma(P)_1}y^{\sigma(P)_2}.
\]
Equation (5) gives
\[
W(x,y)=(1-x^2)(1-xy)(1-y^2)H(x,y).
\]
Consequently,
\[
\boxed{H(x,y)=\frac{1+x+y}{(1+x)(1+y)(1-xy)}.} \tag{7}
\]

There is a particularly simple coefficient form:
\[
\boxed{
\sum_{\substack{P\in\mathcal C\\\sigma(P)=(a,b)}}w(P)
=\mathbf1_{a=b}-(-1)^{a+b}\min(a,b).
} \tag{8}
\]
Indeed,
\[
H(x,y)=\frac1{1-xy}
-\frac{xy}{(1+x)(1+y)(1-xy)},
\]
and the second term contributes
\((-1)^{a+b}\min(a,b)\).

For mixed \((a,b)\ne(1,1)\), separating the one-block core gives the exact identity
\[
\boxed{
\nu(a,b)=
\mathbf1_{a=b}-(-1)^{a+b}\min(a,b)
-\!\!\sum_{\substack{P\in\mathcal C,\ \sigma(P)=(a,b)\\|P|\ge2}}w(P).
} \tag{9}
\]

For \(b=1\), there is at most one core block. Thus (8), together with the atomic case \(a=1\), proves
\[
\nu(a,1)=(-1)^a\qquad(a\ge0). \tag{10}
\]

The same argument works for \(d\) colours. With cores defined by excluding pure blocks and all size-two blocks, their signed generating function is
\[
\frac{\prod_{i=1}^d(1-x_i)(1+x_1+\cdots+x_d)}
{\prod_{\substack{v\in\mathbb N^d\\|v|=2}}(1-x^v)}.
\]
This is an aggregation identity, not an absolute-value estimate.

**4. Two blocks with one unit of the second colour**

Set
\[
f(i,j)=w(\{(i,1),(j,1)\}),\qquad 1\le i\le j.
\]

**Theorem 3.**
\[
\boxed{
f(i,i)=F_{i-1},\qquad
f(i,j)=(-1)^{i+j}F_{i+1}\quad(i<j).
} \tag{11}
\]

*Proof.* The atomic theorem and (10) give
\[
f(1,1)=0,\qquad f(1,j)=(-1)^{j+1}\quad(j\ge2). \tag{12}
\]

Suppose \(2\le i\le j\). Every nonzero predecessor of
\[
P=\{(i,1),(j,1)\}
\]
has zero, one, or two mixed blocks, each having second coordinate one. Its only possible pure nonsingleton block is a single \((2,0)\).

Predecessors with zero or one mixed block cancel with the predecessors obtained by adding \((2,0)\): an unused receiving block has first-coordinate capacity at least two.

Consider two mixed blocks \((k,1),(l,1)\), where \(k\le l\). They fit precisely when
\[
k\le i,\qquad l\le j.
\]
Their contributions cancel with those having an additional \((2,0)\), unless **every** feasible assignment leaves first-coordinate residual at most one in each receiving block.

In the sorted assignment this requires
\[
k\in\{i-1,i\},\qquad l\in\{j-1,j\}.
\]
When \(l\le i\), the swapped assignment must also leave residuals at most one.

These conditions yield the following complete lists of uncancelled pairs:

- If \(j=i\): \((i-1,i-1),(i-1,i),(i,i)\).
- If \(j=i+1\): \((i-1,i+1),(i,i),(i,i+1)\).
- If \(j\ge i+2\): all four pairs in
  \(\{i-1,i\}\times\{j-1,j\}\).

Using (1), we obtain
\[
f(i,i)=-f(i-1,i)-f(i-1,i-1), \tag{13}
\]
\[
f(i,i+1)=-f(i-1,i+1)-f(i,i), \tag{14}
\]
and
\[
f(i,j)=-f(i-1,j)-f(i,j-1)-f(i-1,j-1)
\quad(j\ge i+2). \tag{15}
\]

These recurrences and (12) determine every value by induction on \(i+j\). Substitution of (11), using the Fibonacci recurrence, verifies all three equations. ∎

For example,
\[
w(\{(2,1),(3,1)\})=-2,
\]
whereas
\[
\nu(2,1)\nu(3,1)=-1.
\]
Thus even after the support reduction, blockwise multiplicativity fails.

**5. The complete \(b=2\) formula and its asymptotics**

Taking the coefficient of \(y^2\) in (7) gives
\[
[y^2]H(x,y)=\frac{x(1+x^2)}{1+x}. \tag{16}
\]

A core of second-coordinate total two consists either of one block \((a,2)\), or two blocks \((i,1),(j,1)\) with \(2\le i\le j\). Consequently,
\[
[y^2]H(x,y)
=\sum_{a\ge1}\nu(a,2)x^a+T(x),
\]
where, by Theorem 3,
\[
T(x)=
\sum_{i\ge2}F_{i-1}x^{2i}
+\sum_{i\ge2}\sum_{j>i}(-1)^{i+j}F_{i+1}x^{i+j}.
\]

The Fibonacci generating function gives
\[
\sum_{i\ge2}F_{i-1}x^{2i}
=\frac{x^4}{1-x^2-x^4},
\]
and
\[
\sum_{i\ge2}\sum_{j>i}(-1)^{i+j}F_{i+1}x^{i+j}
=-\frac{x}{1+x}\,
\frac{2x^4+x^6}{1-x^2-x^4}.
\]
Thus
\[
T(x)=
\frac{x^4(1-x-x^3)}
{(1+x)(1-x^2-x^4)}.
\]

Subtracting this from (16), then adding \(\nu(0,2)=-1\), proves
\[
\boxed{
\sum_{a\ge0}\nu(a,2)x^a
=\frac{-1+x^2+x^3}{(1+x)(1-x^2-x^4)}.
} \tag{17}
\]

To extract the coefficients, use
\[
\sum_{m\ge0}F_{m+1}t^m=\frac1{1-t-t^2},
\qquad
\sum_{m\ge0}F_{m+3}t^m=\frac{2+t}{1-t-t^2}.
\]
The even and odd parts of (17) are respectively
\[
\sum_{m\ge0}(1-2F_{m+1})x^{2m},
\qquad
\sum_{m\ge0}(F_{m+3}-1)x^{2m+1}.
\]
This proves the formulas in the first line.

Writing \(\phi=(1+\sqrt5)/2\), Binet’s formula also gives the **proved strip asymptotics**
\[
\nu(2m,2)\sim-\frac{2\phi^{m+1}}{\sqrt5},
\qquad
\nu(2m+1,2)\sim\frac{\phi^{m+3}}{\sqrt5}. \tag{18}
\]
In particular,
\[
\lim_{a\to\infty}|\nu(a,2)|^{1/a}=\sqrt\phi.
\]

**6. An exact recurrence for arbitrary \((a,b)\)**

For cores \(P,Q\), define
\[
c(P,Q)=
\sum_{S\subseteq\mathcal A}
(-1)^{|S|}\mathbf1_{Q\sqcup S\preceq P}. \tag{19}
\]

**Theorem 4.** For every nonempty core \(P\),
\[
\boxed{
w(P)=-\sum_{\substack{Q\in\mathcal C\\Q\prec P}}c(P,Q)w(Q),
\qquad w(\varnothing)=1.
} \tag{20}
\]
Moreover,
\[
c(P,Q)\in\{-2,-1,0,1\}. \tag{21}
\]

*Proof.* Apply the support theorem to the sum (1). Every nonzero summand is uniquely a core \(Q\) together with a subset \(S\subseteq\mathcal A\), and has weight \((-1)^{|S|}w(Q)\). Grouping by \(Q\) gives (20), since \(c(P,P)=1\).

For fixed feasible \(Q\), the subsets \(S\) that fit form a downward-closed family on three vertices. If this family has \(v\) vertices, \(e\) edges, and \(t\) triangles, then
\[
c(P,Q)=1-v+e-t.
\]
For \(v=0,1,2,3\), the possible values are respectively
\[
\{1\},\quad\{0\},\quad\{-1,0\},\quad\{-2,-1,0,1\}.
\]
If \(Q\) is infeasible, the coefficient is zero. ∎

The following implementation avoids testing every pair \(P,Q\).

Let \(\kappa(R)\) delete from \(R\) all blocks that are not core blocks, and let
\[
D(P)=\{Q\in\mathcal C:Q\preceq P\}.
\]

The proper core downset of \(P\) satisfies
\[
D(P)\setminus\{P\}
=
\bigcup_{\substack{\text{split one block of }P\\v=u+z,\ u,z\ne0}}
D\!\left(\kappa((P\setminus\{v\})\sqcup\{u,z\})\right). \tag{22}
\]

To justify completeness, pad a proper core predecessor with singletons and take the last step of a saturated refinement chain to \(P\). That last step reverses a two-way split. Core blocks cannot occupy any of the discarded noncore blocks, so deleting them preserves feasibility for core predecessors.

For nonempty \(S\subseteq\mathcal A\), assign its at most three atoms to receiving blocks of \(P\), subject to coordinatewise capacity. For each assignment, subtract the assigned atoms, obtaining residual capacities \(R\). Then
\[
\{Q\in\mathcal C:Q\sqcup S\preceq P\}
=\bigcup_{\text{feasible assignments}}D(\kappa(R)). \tag{23}
\]

Both directions follow by separating the atomic blocks from the core blocks in a packing. These are **unions**, not sums over assignments: different packings of the same multiset must be counted once.

Equations (20), (22), and (23) constitute an exact algorithm using core states and bitset unions. Processing in increasing \(r(P)\) makes every dependency earlier.

For computing the whole rectangle \(a\le A,b\le B\), the number of core states is
\[
K(A,B)=
[x^Ay^B]\frac1{(1-x)(1-y)}
\prod_{\substack{i,j\ge1\\i+j\ge3}}(1-x^iy^j)^{-1}. \tag{24}
\]

The measured state-count reduction is substantial:

| \(k\) | All states in \(V_{k,k}\) | States after support elimination | Core states \(K(k,k)\) |
|---:|---:|---:|---:|
| 10 | 59,521 | 13,319 | 4,499 |
| 13 | 927,622 | 140,134 | 44,900 |
| 14 | 2,224,235 | 297,628 | 93,977 |
| 15 | 5,236,586 | 623,579 | 194,216 |
| 25 | 12,999,299,705 | 571,064,269 | 161,088,372 |

The counts through \(k=25\) were computed by generating-function dynamic programming. **Möbius values were not computed through \(k=25\).** The implemented downset-bitset representation still has quadratic worst-case storage in the number of retained states.

**7. The orbit-space quantity and its exact discrepancy**

Put \(n=a+b\ge2\), and let
\[
E(a,b)=
\widetilde\chi\!\left(
\Delta(\overline{\Pi_n})/(S_a\times S_b)
\right).
\]
Write \(\mu_{\rm ar}\) for the arithmetic Möbius function.

Using the standard partition-lattice homology representation specified in the request,
\[
\widetilde H_{n-3}(\Delta(\overline{\Pi_n}))
\cong \operatorname{Lie}_n\otimes\operatorname{sgn},
\]
one obtains
\[
\boxed{
E(a,b)=\frac1n
\sum_{d\mid\gcd(a,b)}
\mu_{\rm ar}(d)(-1)^{n/d-1}
\binom{n/d}{a/d}.
} \tag{25}
\]

Here is the derivation. Rank preservation prevents inversions of simplices, so Burnside averaging applies to the alternating face count. Averaging the homological character therefore extracts the \(S_a\times S_b\)-invariant multiplicity.

The Frobenius characteristic is
\[
\operatorname{ch}(\operatorname{Lie}_n)
=\frac1n\sum_{d\mid n}\mu_{\rm ar}(d)p_d^{n/d}.
\]
Equivalently, this follows from the cyclic-induction description: grouping powers of an \(n\)-cycle by their order produces the Ramanujan sum \(\mu_{\rm ar}(d)\).

The sign twist multiplies \(p_d^{n/d}\) by \((-1)^{n-n/d}\). Multiplication by the homological Euler sign \((-1)^{n-3}\) leaves \((-1)^{n/d-1}\). Finally, substituting \(p_d=x^d+y^d\) and extracting \(x^ay^b\) gives (25).

This is not generally \(\nu(a,b)\). For an open chain \(C\) in \(V_{a,b}\), let \(t(C)\) be its number of vertices and let \(r(C)\) be the number of \(S_a\times S_b\)-orbits of labelled chains projecting to it. Every quotient-poset chain lifts: choose representatives successively, transporting an already lifted initial chain by a group element when necessary.

Therefore
\[
\boxed{
\nu(a,b)-E(a,b)
=\sum_{\substack{C\text{ a nonempty chain}\\\text{in }\overline{V_{a,b}}}}
(-1)^{t(C)}(r(C)-1).
} \tag{26}
\]

The empty-face contributions cancel. Equation (26) identifies exactly the information discarded by replacing chain orbits with chains of element orbits.

Multiple lifts occur already for the edge
\[
\{(2,0),(1,0),(1,0),(0,1)\}
<
\{(2,1),(2,0)\}
\]
in \(V_{4,1}\). The original red pair can either remain the final pure red pair or join the blue singleton to become the mixed block. These possibilities cannot lie in the same chain orbit.

A proved numerical discrepancy follows from the strip formula:
\[
\nu(5,2)=4,\qquad E(5,2)=3.
\]
Thus the character calculation misses one unit even in this small example.

Also, (25) gives \(|E(a,b)|\le2^{a+b}\): each binomial in the sum is at most \(\binom na\), and there are at most \(n\) summands. The unresolved part of the orbit approach is the correction (26).

**8. Numerical results and verification**

The following are exact integer computations. The \(E(k,k)\) column was evaluated from (25).

| \(k\) | \(\nu(k,k)\) | \(E(k,k)\) |
|---:|---:|---:|
| 1 | −1 | −1 |
| 2 | −1 | −1 |
| 3 | −3 | −3 |
| 4 | −8 | −8 |
| 5 | −18 | −25 |
| 6 | −4 | −75 |
| 7 | 344 | −245 |
| 8 | 3,250 | −800 |
| 9 | 20,880 | −2,700 |
| 10 | 117,708 | −9,225 |
| 11 | 661,048 | −32,065 |
| 12 | 4,751,910 | −112,632 |
| 13 | 47,924,458 | −400,023 |
| 14 | 527,466,250 | −1,432,613 |
| 15 | 5,207,967,512 | −5,170,575 |

Additional values include
\[
\nu(6,7)=-57,
\]
\[
\nu(13,14)=-150098316,
\qquad
\nu(14,15)=-1609338730.
\]

In particular,
\[
150098316>2^{27}=134217728,
\]
and
\[
527466250>2^{28}=268435456.
\]
Thus the observed \(A=2\) bound does not persist. The \(k=15\) value forces any valid uniform constant to satisfy
\[
A\ge 5207967512^{1/30}\approx2.108089.
\]
This does not rule out a larger absolute constant.

The verification performed was:

- Direct single-block-splitting enumeration reproduced the supplied values through \(k=10\) and \(\nu(6,7)\).
- A separately constructed merging enumeration and pairwise bin-packing comparison checked all 339 interval weights in \(V_{5,5}\).
- All 22,652 interval weights in \(V_{9,9}\) agreed with the support-eliminated calculation; all 2,020 core weights agreed with the core recurrence.
- The support-eliminated implementation reproduced the entire supplied diagonal through \(k=13\).
- The support-eliminated and core implementations agreed on all 195 mixed non-atomic values in the \(14\times14\) rectangle.
- The \(15\times15\) core computation was repeated. All 224 mixed non-atomic values agreed, and each one-block result was additionally checked using the independently proved signed-sum identity (8).
- The \(b=2\) formula agreed with recurrence computations for every \(1\le a\le40\). The same run checked 399 instances of the two-block Fibonacci formula.
- Equation (8) was checked directly for all 100 coefficients with \(0\le a,b\le9\).

Programs and results are retained in the assigned working folder:

| File | Purpose |
|---|---|
| `enumerate.py` | Full splitting-based enumeration |
| `reduced.py`, `fast_reduced.py` | Support-eliminated computation |
| `core.py`, `fast_core.py` | Core recurrence |
| `checked_core.py` | Core recurrence with signed-sum checks |
| `strip2.py` | Fibonacci-strip checks |
| `verify.py` | Independent packing and cross-implementation checks |
| `counts.py` | State counts through \(k=25\) |
| `popcount.c`, `fastbits.py` | Exact population-count acceleration |
| `checked-core-15-15.json` | Final computed mixed rectangle through \(15\times15\) |
| `verify.log` | Verification output |

The final comparison completed on **2026-12-07 at 10:22:43 JST**.

**9. Literature check and limitations**

The literature search located the distinction between the ordinary Möbius function and a multiplicative deformation in [*A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*](https://plhersh.math.ncsu.edu/muquestions.pdf). The deformation must not be substituted for the ordinary function studied here.

Ziegler’s [*On the poset of partitions of an integer*](https://www.sciencedirect.com/science/article/pii/0097316586900920) establishes failures of Cohen–Macaulayness and sign regularity for intervals of integer-partition refinement posets.

The recent paper [*The Möbius function of factorizations with a simple prime factor*](https://arxiv.org/html/2611.18194v1) treats the simple-prime case and gives small two-prime data. Its Conjecture 8 asserts a general sign rule. The independently reproduced value \(\nu(6,7)=-57\) contradicts that sign rule, which would require a positive value when \(a+b=13\).

Searches on 2026-12-07 JST included:

- Möbius functions of multiset-partition and integer-factorization posets;
- Hersh–Kleinberg and Ziegler;
- multiset partitions together with Fibonacci and Möbius;
- OEIS searches using the supplied large diagonal terms;
- searches scoped to `the-omega-institute/trureturing` and Left to Solve pull requests.

No matching Fibonacci-strip formula was found in the returned results. Direct OEIS and GitHub search-page requests were unavailable through the web tool, so this is **not a complete novelty certification**.

The blind restrictions were respected. No Lean process or outward write was used. `nice -n 15` was refused by the sandbox, so computation continued without it as explicitly permitted. A later read-only memory-capacity probe was also refused; that probe was not pursued.

**10. Exact remaining gap**

The signed core identity is exceptionally small:
\[
\sum_{\sigma(P)=(a,b)}w(P)
=\mathbf1_{a=b}-(-1)^{a+b}\min(a,b),
\]
while individual terms can be large. It therefore gives no bound on their absolute values.

The invalid step would be to infer absolute convergence, or a bound on individual core weights, from the rational signed series (7). Blockwise multiplicativity cannot repair this: Theorem 3 gives exponentially growing two-block weights even though each individual \(\nu(i,1)\) has absolute value one.

One explicit sufficient missing estimate for this approach is the existence of \(B\) such that
\[
\sum_{\substack{P\in\mathcal C,\ |P|\ge2\\
\sum_{v\in P}|v|=n}}
|w(P)|\le B^n
\qquad(n\ge1). \tag{27}
\]
Equation (9) would then prove the requested exponential bound. Estimate (27) is stronger than the original conjecture and is **not proved here**.

For the character approach, the exact missing estimate is an exponential bound on the correction in (26). Setting that correction to zero is already disproved by \((a,b)=(5,2)\).

The implemented recurrence reaches \(k=15\), not \(k=25\). No diagonal asymptotic or extrapolated value is claimed.