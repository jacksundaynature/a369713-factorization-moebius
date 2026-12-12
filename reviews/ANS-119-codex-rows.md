PROVED: Every fixed source row is rational, with exponential growth rate at most \(3\); the fourth row and its comparison with \(m(a,4)\) are explicit; primitive-core counting is subexponential. The two required uniform exponential bounds remain open.

**Executive summary**

- **PROVED:** An exact upper-interval recurrence computes \(\nu(a,b)\) without enumerating \(V_{a,b}\). Its states retain positive-secondary-coordinate cores and the number of remaining first-coordinate units.
- **PROVED:** Every fixed row is rational. Explicit reduced functions are given below for \(b\le4\), and explicit finite, unevaluated rational representations for \(b=5,6\).
- **PROVED:** The exact rates for \(b=1,2,3,4\) are \(1,\ 1.272019649\ldots,\ 1.475807428\ldots,\ 1.631004417\ldots\). Certified upper bounds for rows \(5,6\) are \(1.753287496\) and \(1.852476563\).
- **PROVED:** The gaps identified in the earlier row draft’s rationality and spectral arguments can be filled. In particular, \(\Gamma_b\le3^{1-1/b}\).
- **NUMERICAL:** Fresh transfer computations reach \(a=179,110,60\) for \(b=4,5,6\), respectively. The certified fourth-row function was also checked through \(a=1000\).
- **NUMERICAL:** The current public record supplies the diagonal through
  \[
  \nu(20,20)=65\,196\,773\,447\,548.
  \]
  I reran the core computation through \(17\times17\). Values for \(k=18,19,20\) were reconciled with the original completed output, but were not recomputed independently here.
- **NUMERICAL:** \(A=2\) first fails at total degree \(27\): \(\nu(13,14)=\nu(14,13)=-150\,098\,316\). The diagonal value at \(20\) requires \(A\ge2.214907800\ldots\).
- **PROVED:** The equal-block-stabilizer description in the request, lines 24–25, is false; its smallest counterexample has total size \(5\). Naive Burnside averaging first gives a wrong Möbius value at total size \(7\).
- **PROVED:** The factorial amplitude problem persists in the absolute-value majorant. No exponential amplitude bound for the actual source is established.
- **NUMERICAL:** All \(708\) entries of the supplied scalar table now have source comparisons. The correction can exceed either value and can change its sign.
- **PROVED:** Nevertheless, \(m(a,4)/\nu(a,4)\to1\), with exponentially decreasing relative error.
- **PROVED:** Primitive cores give an exact formula for \(K\); their number is at most \(\exp(\pi\sqrt{2(a+b)})\). A uniform exponential bound for \(K\) is equivalent to one for each individual padded-core weight.
- **PROVED:** The row results extend to any number of primes. A singleton exponent gives the known multinomial formula and \(|\nu(n)|\le n^2\). Bounded exponents also admit an elementary polynomial bound independent of the number of primes.
- **EXACT REMAINING GAP:** Uniform bounds for the signed source amplitudes and the individual padded-core weights are missing. Reduced expanded functions and exact source rates for rows \(5,6\) are also not obtained.

**1. Definitions and the lower-interval correction**

Write
\[
U=(1,0),\qquad V=(0,1),
\]
and let \(\mathcal U(W)\) be the poset of distinct vector multisets obtainable by merging a multiset \(W\). Its top is the single vector \(\sum W\). Thus
\[
\nu(a,b)=\mu_{\mathcal U(U^a\sqcup V^b)}(U^a\sqcup V^b,\{(a,b)\}).
\]
Only for generating functions, set \(\nu(0,0)=0\).

For a scalar partition \(q\), let
\[
M(q)=\mu_{\mathcal U(q)}(q,\{|q|\}),\qquad m(a,b)=M(2^a,3^b).
\]

The following distinction is essential.

| Assertion | Verdict |
|---|---|
| Lower intervals are ordinary products over blocks | **WRONG**, first at total size \(4\) |
| Dividing that product by permutations of equal blocks always repairs it | **WRONG**, first at total size \(5\) |
| Flattening the product and identifying all equal flattened refinements gives the lower interval | **CORRECT** |

For an endpoint \(v=\{b_1,\ldots,b_k\}\), consider
\[
F:\prod_{i=1}^k V_{b_i}\longrightarrow[0,v],
\qquad
F(u_1,\ldots,u_k)=u_1\sqcup\cdots\sqcup u_k.
\]
This map is surjective. Its fibers consist of **all allocations of a refinement to the indexed target blocks**.

Moreover, the order on \([0,v]\) is exactly the existential quotient order. If \(x\le y\le v\), first group \(y\) into the indexed blocks \(b_i\), then group \(x\) into \(y\). Assign each block of \(x\) to the same \(b_i\) as its containing \(y\)-block. This constructs comparable lifts in the product. The converse follows by flattening.

Permuting equal target blocks identifies only some of these allocations.

For the smallest counterexample, take the one-color endpoint
\[
v=\{2,3\}.
\]
The product \(V_2\times V_3\) has six elements, and there are no equal target blocks to permute. Its image has only five:
\[
11111,\quad2111,\quad221,\quad311,\quad32.
\]
Indeed,
\[
(2\mid111)\quad\text{and}\quad(11\mid21)
\]
both flatten to \(2111\).

For minimality, remove coordinate-unit target blocks, which have forced refinements. At total size at most \(4\), there is at most one nonunit block, except for two size-two blocks. Distinct size-two blocks give four distinct product points; equal size-two blocks identify exactly the two middle points by their interchange. Thus size \(5\) is minimal for the stabilizer assertion.

The original product assertion already fails at \(v=\{2,2\}\): its lower interval is a three-element chain, with Möbius value \(0\), whereas the product of the two block values is \(1\).

**2. An exact source transfer**

Let \(p\) be a multiset of \(j\ge1\) vectors \((i,t)\) with \(t>0\). Define
\[
f_p(a)=\mu_{\mathcal U(p\sqcup U^a)}(p\sqcup U^a,\{\textstyle\sum p+aU\}),
\qquad
F_p(x)=\sum_{a\ge0}f_p(a)x^a.
\]

Construct \(\mathcal S(p)\) as follows:

1. Partition the occurrences of \(p\) into nonempty groups and sum each group.
2. Add either \(0\) or \(U\) to each resulting group.
3. Deduplicate the resulting pairs \((q,h)\), where \(h\) is the number of additions.
4. Delete a candidate if some assignment of the original cores to its bins leaves residuals \((r,0)\), all \(r\ge0\), with at least one \(r\ge2\).

Include \((p,0)\). Then
\[
\boxed{\sum_{(q,h)\in\mathcal S(p)}x^hF_q(x)=\mathbf1_{\{j=1\}}.}
\tag{1}
\]

**Proof.** For \(a\ge2\), subtract the upper-set Möbius identities at
\[
p\sqcup U^a,\qquad p\sqcup\{2U\}\sqcup U^{a-2}.
\]
Both endpoints are strictly below the common top. A surviving endpoint admits no grouping with two original \(U\)'s in one bin. Consequently, its pure bins are singleton \(U\)'s, and its other bins arise from grouping cores and adding at most one \(U\) per bin. Membership in the subtracted upper set is exactly the deletion test above.

At \(a=0,1\), the same expression is the complete upper-set sum; deletion requires at least two units and therefore changes neither coefficient. This gives the stated right-hand side. ∎

In particular,
\[
F_p(x)=\frac1{1+x}\qquad(j=1).
\tag{2}
\]
Every nonidentity coefficient dependency either decreases \(a\), or leaves \(a\) unchanged and decreases \(j\). Thus (1) terminates.

This is an endpoint recurrence: neither grouping histories nor allocations are counted with multiplicity.

For same-length candidates, every positive-tag target must receive a core. Since the numbers of cores and targets are equal, assignments are bijections matching the exact tags. Within each equal-tag class, let \(b_s\) count bumps across \(s\to s+1\). Every feasible nonnegative matching has these same boundary-crossing counts. A displacement of at least two requires consecutive positive crossings. Conversely, if \(b_s,b_{s+1}>0\), exchange the recipients of one bumped occurrence at each site, producing displacements \(2,0\). Therefore:
\[
\boxed{\text{A same-length candidate survives iff its occupied bump sites are nonconsecutive in every tag class.}}
\tag{3}
\]

The implementation also uses the following exact packing acceleration. For sorted lists \(r_i,q_i\), a matching with \(r_{\sigma(i)}\le q_i\) exists iff \(r_i\le q_i\) for every \(i\). Cut after \(i\) whenever \(r_{i+1}>q_i\). In a component \([s,t]\), the maximum possible displacement is \(q_t-r_s\): it is attained by matching \(r_s\) to \(q_t\), and \(r_{i+1}\) to \(q_i\) for \(s\le i<t\). Thus a forbidden displacement exists iff one component has \(q_t-r_s\ge2\).

For arbitrary strict merges, enumerate the distinct coarsenings of the original cores and apply this matching criterion within their tag classes. This is equivalent to exhaustive packing because any assignment first groups the original cores according to their receiving bins.

**3. Finite transfer, rationality, and growth**

Separate (1) into same-length and strict-merge operators:
\[
\mathcal K_jF_j=-\sum_{\ell<j}\mathcal M_{j\ell}F_\ell.
\tag{4}
\]
Here \(\mathcal K_j=I+O(x)\), and every retained endpoint contributes once. Put \(\mathcal H_j=\mathcal K_j^{-1}\).

The homogeneous kernel is the capacity-boundary kernel of ANS-098, with exact secondary tags replacing residue classes. Its inverse has
\[
\mathcal H_j(p,q)=(-x)^hN(p,q),
\qquad
h=\sum q_1-\sum p_1,
\tag{5}
\]
where \(N(p,q)\ge0\) has the following finite spatial scan.

In one tag class, let \(n_i,m_i\) be source and target occupancies at position \(i\), and
\[
c_i=\sum_{k\le i}(n_k-m_k).
\]
Negative \(c_i\) gives zero. At position \(i\), choose a word with \(c_{i-1}\) left letters and \(c_i\) right letters, subject to
\[
n_i+\#L-\#R\ge0
\]
at every prefix. The right-adjacency mask of the preceding word must be disjoint from the current left-adjacency mask. Exterior words are empty. Multiply the independent counts over tag classes.

For completeness, the inverse identity comes from the clique expansion in boundary moves \(B_i\):
\[
\mathcal K=\sum_{I\text{ independent}}\prod_{i\in I}\sum_{r\ge1}(xB_i)^r.
\]
In the partially commuting word monoid, the alternating clique sum inverts the sum of all traces: the subsets of the nonempty set of initial letters of a nonempty trace have alternating sum zero. Contracting repeated-letter runs, separated only by commuting letters, and reversing this contraction by positive run inflation gives the reduced-trace expansion (5). Adjacent two-letter projections determine a trace; prefix legality is particle availability, and disjoint adjacency masks express reducedness. This proves the scan description.

Repeated substitution in (4) gives the exact expression
\[
\boxed{
F_b(x)=
e_{V^b}
\sum_{b=j_0>\cdots>j_t=1}
(-1)^t
\mathcal H_{j_0}\mathcal M_{j_0j_1}
\cdots
\mathcal H_{j_{t-1}}\mathcal M_{j_{t-1}1}
\frac1{1+x}.
}
\tag{6}
\]

**Rationality — proved.** Here are the details missing from the earlier draft.

Fix a length chain in (6). There are finitely many secondary tags, because their total is \(b\). Introduce variables for the first coordinates of every homogeneous target and strict-merge output.

Fix, in turn:

- the secondary tags;
- the equality and order patterns of all marked positions;
- the source-occurrence groupings and bump choices;
- the truth values of all alternative-assignment tests;
- the finitely many word-interface states.

Every constraint is an affine integer equality or inequality. For example, grouping imposes equality between a target coordinate and a sum of source coordinates plus a fixed bump; a forbidden assignment requires nonnegative residuals and one residual at least two. Deduplication is also a finite Boolean combination of such equalities. Splitting these Boolean combinations gives finitely many rational polyhedra.

Between marked positions, the crossing count is fixed. The scan there is a power \(A_s^{L_s(z)}\) of a fixed finite integer matrix, with affine nonnegative gap length. A cell contribution is therefore a product of matrix entries times \(x^{H(z)}\).

At fixed cost \(H\), every intermediate first-coordinate total is bounded: homogeneous moves increase that total, and strict merges preserve it except for their nonnegative bumps. Hence every intermediate coordinate is bounded. Consequently, every nonzero recession ray has **strictly positive** \(H\)-slope.

Homogenize each polyhedron, triangulate its pointed cone, and use fundamental parallelepipeds of the simplicial cones. Slicing at homogenizing coordinate \(1\) expresses its integer points as a finite signed sum of affine free semigroups
\[
z=z_0+\sum_i n_iv_i,\qquad n_i\ge0.
\]
Gap slopes are nonnegative and nonzero-ray cost slopes are positive. Summation over one such semigroup is a matrix entry of
\[
x^{H(z_0)}
\left(\bigotimes_s A_s^{L_s(z_0)}\right)
\prod_i
\left(
I-x^{H_{\rm lin}(v_i)}
\bigotimes_s A_s^{L_{s,\rm lin}(v_i)}
\right)^{-1}.
\tag{7}
\]
The ray matrices commute, being tensor products of powers of the same matrices. Every inverse is formally defined and rational by the adjugate formula. Finite summation proves
\[
\boxed{F_b(x)\in\mathbb Q(x).}
\tag{8}
\]

**Spectral bound — proved.** At an empty position with crossing count \(c\), the legal words are Dyck words with \(c\) letters of each kind. Let
\[
(T_c)_{W,Z}=
\mathbf1_{\{\operatorname{adj}_R(W)\cap\operatorname{adj}_L(Z)=\varnothing\}},
\qquad
\Gamma_b=\max_{1\le c\le b}\rho(T_c)^{1/c}.
\tag{9}
\]

Fix \(S>\Gamma_b\). For each \(c\le b\), powers of \(T_c\) are bounded by \(C_{b,S}S^{cL}\). A homogeneous scan has at most \(2j\) marked positions; their matrices and interfaces belong to a finite set. Thus
\[
N(p,q)\le C'_{j,S}S^h
\tag{10}
\]
uniformly in all positions.

At cost \(h\), sorted matched displacements bound the number of targets by
\[
\binom{h+j-1}{j-1}.
\]
For any \(R>S\), summing (10) against \(R^{-h}\) is finite. Strict \(j\to\ell\) merges have at most
\[
S(j,\ell)\binom{\ell}{s}
\]
endpoints with \(s\) bumps. Induction on \(j\), using the convergent homogeneous sum, therefore bounds all coefficients by a constant times \(R^a\). Letting \(R\downarrow\Gamma_b\) proves
\[
\boxed{\limsup_{a\to\infty}|\nu(a,b)|^{1/a}\le\Gamma_b.}
\tag{11}
\]

The sharper universal estimate needs the extra argument noted by the referee. Give a word weight
\[
t(W)=2^{-|\operatorname{adj}_R(W)|}.
\]
For a preceding right mask of size \(m\), there are at most \(2^{c-1-m}\) compatible left masks. The sum of weights of all right masks is \((3/2)^{c-1}\). A Dyck word starts with \(L\) and ends with \(R\); its two masks determine its alternating runs uniquely. Thus no factor two for the initial letter is needed:
\[
(T_ct)(W)\le
2^{c-1-m}(3/2)^{c-1}
=3^{c-1}t(W).
\]
Therefore
\[
\boxed{\Gamma_b\le3^{1-1/b}<3.}
\tag{12}
\]
This fills the gaps identified in ANS-125, lines 22, 26–27. It does not identify the actual source rate when dominant poles might cancel.

**4. The rows \(b\le6\)**

Put \(F_b(x)=\sum_{a\ge0}\nu(a,b)x^a\). Then
\[
F_0(x)=x-x^2,\qquad F_1(x)=\frac1{1+x},
\tag{13}
\]
and
\[
\boxed{
F_2(x)=-\frac{1-x^2-x^3}{(1+x)(1-x^2-x^4)}.
}
\tag{14}
\]
Equivalently, with Fibonacci numbers \(F_0^{\rm Fib}=0,F_1^{\rm Fib}=1\),
\[
\nu(2j,2)=1-2F_{j+1}^{\rm Fib},\qquad
\nu(2j+1,2)=F_{j+3}^{\rm Fib}-1.
\]

A direct verification uses the two equal-tag core gap \(d\). Its survivor recurrence is
\[
f_d(a)=
-f_{|d-1|}(a-1)
-\mathbf1_{d>0}f_{d+1}(a-1)
-\mathbf1_{d\ne1}f_d(a-2).
\]
The initial values are \(f_d(0)=-1\), and \(f_d(1)=1\) for \(d=0\), \(2\) otherwise. Substitution gives
\[
F_d(x)=
-\frac1{(1+x)^2}
-\frac{(-x)^{d+3}}{(1+x)^2(1-x^2-x^4)}
\quad(d\ge1),
\tag{15}
\]
and (14) at \(d=0\). Coefficient termination proves uniqueness.

The third row is
\[
\boxed{
F_3(x)=
\frac{-x-x^2-x^4-2x^5+x^6+6x^7+4x^8-3x^{10}-2x^{11}}
{(1+x)^3(1-x^3)(1+3x^3-x^6-x^9)}.
}
\tag{16}
\]
This follows from source symmetry, the boundary identity
\(\nu(3,a)=m(3,a)\), and the proved third-row formula in ANS-093/ANS-102. The boundary identity follows from the scalar block residues modulo \(3\): either a scalar endpoint has a unique vector lift, or all positive-first-coordinate blocks can be merged by an ascending closure operator whose image has a minimum. Thus every proper lower fiber is contractible.

For row \(4\), define
\[
J(z)=1-5z-16z^2+7z^3+17z^4-8z^5-2z^6+z^7
\]
and
\[
Q_4(x)=
(1-x)(1+x)^4(1+x^4)(1-x^2-x^4)^2
(1-3x^4-x^8+x^{12})J(x^4).
\]
Then
\[
\boxed{F_4(x)=P_4(x)/Q_4(x),}
\tag{17}
\]
in reduced form, with degrees \(52,57\). The coefficients of \(P_4\), in ascending order, are
```text
[0, 1, 0, -4, -1, -2, 1, 29, 10, -54, -10, 29, -21,
 71, 24, -180, -53, 312, 60, -358, 140, 56, -165, 211,
 83, -395, -205, 494, 21, -194, 41, -92, 103, 189, 87,
 -202, -86, 76, 10, 33, -50, -41, -13, 27, 32, -5,
 -3, -6, 0, 2, 1, 0, -1]
```

Here is the finite proof certificate underlying (17).

First, three cores whose tags are not all equal satisfy
\[
\boxed{
F_p(x)=\frac{2-\mathbf1_{\{p\text{ contains two equal vectors}\}}}{(1+x)^3}.
}
\tag{18}
\]
For three distinct tags, the three bipartitions have distinct tag pairs. Each complete two-core kernel contributes \(-1\), and the singleton contribution is \(1\); the homogeneous operator is the product of three independent unit-bump operators. This gives \(2/(1+x)^3\).

For tags \(j,j,k\), \(j\ne k\), let \(d\) be the gap between the two \(j\)-cores. The bipartition grouping those two cores cancels the singleton contribution. The other two bipartitions have retained bump polynomials
\[
C_0=(1+x)^2,\qquad C_1=2+3x,\qquad C_d=2(1+x)^2\ (d\ge2).
\]
These follow by listing the two singleton choices: at gap zero they coincide; at gap one one single-bump endpoint coincides and both double-bump endpoints are forbidden; at larger gaps neither occurs. The equal-tag two-particle kernel applied to \(G_0=1,G_d=2\) gives exactly these three expressions. The third core contributes \(1+x\), proving (18) by coefficient uniqueness.

Now write a homogeneous four-core target as
\[
(u,u+d_1,u+d_1+d_2,u+d_1+d_2+d_3),
\]
all tags \(1\). Classify each variable as \(0,1,2\), or \(3+n\), \(n\ge0\). This gives \(256\) affine chambers.

The strict forcing is obtained by enumerating all three-bin and two-bin parents, correcting duplicate endpoints and forbidden alternative assignments, and substituting (2), (15), and (18). The symbolic checker accepts affine equalities only when identically true, rejects them only by a fixed strict sign or divisibility obstruction, and raises an error otherwise. All chambers complete without unresolved comparisons.

With \(y=-x\) and
\[
L(y)=(1-y)^3(1-y^2-y^4),
\]
the forcing consists of \(304\) terms with denominator \(L\). The maximum of baseline bump cost plus numerator degree is \(40\). The empty-gap determinants are
\[
\begin{aligned}
D_1(z)&=1-z,\\
D_2(z)&=1-z-z^2,\\
D_3(z)&=(1+z)(1-3z-z^2+z^3),\\
D_4(z)&=(1+z)J(z).
\end{aligned}
\]
Their actual denominator products have common multiple
\[
\begin{aligned}
C(y)={}&(y-1)^4(y+1)(y^4+1)^2(y^2-y+1)(y^4+y^2-1)^2\\
&\times(y^9-y^6-3y^3+1)(y^{12}-y^8-3y^4+1)J(y^4),
\end{aligned}
\]
of degree \(72\). Hence
\[
\deg\bigl(C(y)F_4(-y)\bigr)\le72-7+40=105.
\tag{19}
\]
Exact division shows \(Q_4(-y)\mid C(y)\), with the proposed cleared numerator of degree \(67\). Therefore coefficients \(0,\ldots,105\) suffice to prove (17). The fresh computation checked all \(180\) coefficients through \(179\), and exact polynomial gcd verified coprimality. This is a finite certificate, not rational interpolation.

**Rows \(5,6\): explicit finite rational specifications.** Their reduced expanded numerators and denominators have not been computed. The following gives actual finite rational representations.

For \(b\in\{5,6\}\), set
\[
V_b=b^2-1,\quad G_b=b(b+1)-2,\quad
R_b=V_b!(100b)^{V_b}.
\]
Let
\[
A_b=\operatorname{diag}(T_0,T_1,\ldots,T_b),\quad T_0=(1),
\]
\[
S_b=\sum_{c=0}^b\operatorname{Catalan}(c),\qquad M_b=S_b^{G_b}.
\]
Thus
\[
(V_b,G_b,S_b)=(24,28,65)\quad\text{or}\quad(35,40,197).
\]
Define the finite integer polynomial
\[
Q_b^*(y)=
(1-y)
\prod_{h=1}^{R_b}
\prod_{e\in\{0,\ldots,R_b\}^{G_b}}
\det\!\left(
I_{M_b}-y^h\bigotimes_{i=1}^{G_b}A_b^{e_i}
\right)^{V_b+1}.
\tag{20}
\]
Write \(d_b=\deg Q_b^*\) and
\[
N_b=d_b+(V_b+2)R_b+(V_b+1)R_bM_b.
\]
If \(C_b(a)\) denotes the finite coefficient algorithm (1) at \(p=V^b\), put
\[
P_b^*(y)=
\operatorname{trunc}_{\le N_b}
\left[
Q_b^*(y)\sum_{a=0}^{N_b}(-1)^aC_b(a)y^a
\right].
\]
Then the requested rows are specified by
\[
\boxed{F_b(x)=P_b^*(-x)/Q_b^*(-x),\qquad b=5,6.}
\tag{21}
\]

To justify the explicit bounds, the longest length chain introduces
\[
\sum_{j=2}^b(j+j-1)=b^2-1
\]
position variables and at most \(G_b\) empty gaps. All cell constraints have integer coefficients and constants bounded by \(100b\). Cofactor bounds for the homogenized cones bound primitive ray coordinates by \(R_b\). Fundamental-parallelepiped bases in the height-one slice have coordinates at most \((V_b+2)R_b\). There are at most \(V_b+1\) free rays; each has cost slope \(1,\ldots,R_b\) and gap slopes \(0,\ldots,R_b\).

Its ray matrix is an invariant block of a tensor product appearing in (20). Thus its denominator divides the displayed product; the exponent covers repeated factors. Adjugates contribute degree at most \(R_bM_b\) per ray. Consequently
\[
\deg\bigl(Q_b^*(y)F_b(-y)\bigr)\le N_b,
\]
which proves (21). The specification is enormous but finite; its numerator coefficients have not been evaluated.

The growth conclusions are:

| \(b\) | Source exponential rate |
|---:|---|
| 1 | Exactly \(1\) |
| 2 | Exactly \(\sqrt{\varphi}=1.272019649\ldots\) |
| 3 | Exactly \(\rho_3^{-1/3}=1.475807428\ldots\), where \(1-3\rho_3-\rho_3^2+\rho_3^3=0\) and \(\rho_3\) is the smallest positive root |
| 4 | Exactly \(\rho_4^{-1/4}=1.631004417\ldots\), where \(\rho_4\) is the smallest positive root of \(J\) |
| 5 | At most \(1.753287496\) |
| 6 | At most \(1.852476563\) |

The matrices \(T_c\) are primitive: the alternating word has empty masks and supplies a two-step route between any two states. Perron–Frobenius, the reduced denominators, and absence of pole cancellation give the exact rates in rows \(2\)–\(4\). Exact integer Collatz bounds using \(T_c^{120}\mathbf1\) give the stated decimal enclosures. For rows \(5,6\), equality remains unproved.

**5. What the amplitude argument proves—and where it fails**

The scan weight also gives
\[
N(p,q)\le3^h,\qquad
\sum_{\operatorname{cost}=h}N(p,q)
\le3^h\binom{h+j-1}{j-1}.
\tag{22}
\]
Indeed, for a site with \(a\) incoming and \(b\) outgoing crossings, the total compatible next-word weight is at most
\[
2^a(3/2)^b
\]
times the preceding weight. Multiplication over the scan uses
\(\sum a=\sum b=h\), with empty exterior words of weight one.

For \(R>3\), define
\[
D_1(R)=1,\qquad
D_j(R)=
(1-3/R)^{-j}
\sum_{\ell<j}S(j,\ell)(1+R^{-1})^\ell D_\ell(R).
\tag{23}
\]
Strict-endpoint counting and (22) prove
\[
\boxed{|f_p(a)|\le D_j(R)R^a}
\tag{24}
\]
uniformly over the vector coordinates of every \(j\)-core state.

An elementary estimate is
\[
D_j(R)\le
2^{j-1}(j!)^2
\left(\frac{R+1}{R-3}\right)^{(j(j+1)-2)/2}.
\tag{25}
\]
For a proof, put \(t=(R+1)/(R-3)\), divide \(D_j\) by \(t^{j(j+1)/2-1}\), and use
\[
S(j,\ell)\le\binom j\ell\ell^{j-\ell}.
\]
The induction comparison with \(2^{j-1}(j!)^2\) has total ratio bounded by
\(\sum_{r\ge1}2^{-r}/r!<1\).

Taking \(R=4j+3\) or \(R=4\), respectively, gives
\[
|\nu(a,b)|\le4^k(k!)^2(4k+3)^M,
\qquad
|\nu(a,b)|\le10^{k^2}4^M,
\tag{26}
\]
where \(k=\min(a,b)\), \(M=\max(a,b)\). For the second bound, use
\(j!\le2^{j(j-1)/2}\) in (25). In particular,
\[
\boxed{k^2\le M\implies|\nu(a,b)|\le40^{a+b}.}
\tag{27}
\]

The factorial obstruction persists in this majorant. At \(R=4\), retaining only \(\ell=j-1\) yields
\[
D_j(4)\ge
4\binom j2\,5^{j-1}D_{j-1}(4),
\]
and hence
\[
D_j(4)\ge
2^{j-1}5^{j(j-1)/2}j!(j-1)!.
\tag{28}
\]
This is a lower bound on the constructed majorant, not on \(\nu\).

The failing step is the absolute-value replacement
\[
|F_j|
\le|\mathcal H_j|
\sum_{\ell<j}|\mathcal M_{j\ell}|\,|F_\ell|.
\tag{29}
\]
It loses cancellation between different strict-merge histories. Eliminating scalar arithmetic coincidences does not restore those signs.

A bound depending exponentially only on the number of arbitrary vector cores is impossible: cores \((2^i,1)\) have distinguishable subset sums, so their upper interval is a partition lattice and its value has magnitude \((j-1)!\). A source estimate must retain either the position budget or additional cancellation.

Finally,
\[
\sup_a|\nu(a,b)|\Gamma^{-a}\le B^b
\]
for fixed \(B,\Gamma\) is equivalent to the desired uniform exponential source bound, up to replacing the constant by \(\max(B,\Gamma)\). Thus exponential amplitudes are the unresolved theorem itself.

**6. The reduced core computation and the diagonal**

The current public record contains a complementary recurrence from ANS-120, which is much more effective near the diagonal.

Delete singleton blocks and order nonsingleton multisets by capacity packing. Let \(w(P)\) be the lower Möbius value from the empty multiset. Put
\[
\mathcal A=\{(2,0),(1,1),(0,2)\}.
\]

The support rules are:

- If \(z\in\mathcal A\) is absent from \(P\), then \(w(P\sqcup\{z\})=-w(P)\).
- Two or more copies of a size-two block force weight zero.
- A pure-color block of size at least three forces weight zero.

For the first two assertions, pair predecessors without \(z\) with those having one \(z\). No other nonsingleton block can fit inside a \(z\)-bin; induction on rank cancels all proper pairs. For a larger pure block, replace it by the size-two block of that color. Every potentially nonzero predecessor packs into the original endpoint iff it packs into the replacement, so its lower Möbius sum is zero.

Consequently, only multisets \(P\) of mixed blocks \((i,j)\), \(i,j\ge1\), \(i+j\ge3\), remain, together with optional distinct atoms. For such cores,
\[
c(P,Q)=\sum_{S\subseteq\mathcal A}(-1)^{|S|}
\mathbf1_{\{Q\sqcup S\preceq P\}},
\]
and
\[
\boxed{
w(P)=-\sum_{Q\prec P}c(P,Q)w(Q),\qquad w(\varnothing)=1.
}
\tag{30}
\]
The feasible atomic subsets form a downward-closed family on three vertices, giving
\[
c(P,Q)\in\{-2,-1,0,1\}.
\]

There is also a useful exact check:
\[
\boxed{
\sum_{P\text{ mixed core}}w(P)x^{\sigma(P)_1}y^{\sigma(P)_2}
=\frac{1+x+y}{(1+x)(1+y)(1-xy)}.
}
\tag{31}
\]
To prove it, the generating function of all nonsingleton weights is
\((1-x)(1-y)(1+x+y)\), since padding by units produces the defining lower Möbius sums. Factoring out the three optional atoms gives (31). Thus
\[
\sum_{\sigma(P)=(a,b)}w(P)
=\mathbf1_{a=b}-(-1)^{a+b}\min(a,b).
\tag{32}
\]
This signed identity is not an absolute-value estimate.

The diagonal is:

| \(k\) | \(\nu(k,k)\) | \(k\) | \(\nu(k,k)\) |
|---:|---:|---:|---:|
| 1 | −1 | 11 | 661,048 |
| 2 | −1 | 12 | 4,751,910 |
| 3 | −3 | 13 | 47,924,458 |
| 4 | −8 | 14 | 527,466,250 |
| 5 | −18 | 15 | 5,207,967,512 |
| 6 | −4 | 16 | 43,572,269,696 |
| 7 | 344 | 17 | 295,067,901,249 |
| 8 | 3,250 | 18 | 1,546,806,628,271 |
| 9 | 20,880 | 19 | 6,961,199,440,431 |
| 10 | 117,708 | 20 | 65,196,773,447,548 |

**Numerical provenance.** The fresh \(17\times17\) run processed \(801\,701\) core states, passed every check (32), and reproduced all \(288\) mixed non-atomic entries. The original completed \(20\times20\) output contains \(399\) entries; all agree with the public table after coordinate symmetry. That original run processed \(6\,235\,144\) cores. The values at \(18,19,20\) retain their original single-algorithm provenance.

The restarted upper transfer at \((14,14)\) reached the 600-second limit without producing a value. Thus the two methods have substantially different practical behavior near the diagonal.

The complete available triangle \(a+b\le36\) gives the first failures of \(A=2\):
\[
|\nu(13,14)|=|\nu(14,13)|=150\,098\,316>2^{27}.
\]
No larger universal constant is disproved.

**Heuristic only.** The eight-step diagonal window rates
\[
\left|\frac{\nu(k,k)}{\nu(k-8,k-8)}\right|^{1/16},
\qquad k=15,\ldots,20,
\]
range from \(2.7473\) to \(2.8104\). They are compatible with growth near \(2.8^{a+b}\), but do not exclude slowly superexponential growth.

**7. Comparison with \(m\), and shift formulas**

The completed comparison covers all \(708\) entries of `numeric_mab.csv` (an earlier scalar table), including \(658\) positive-coordinate entries.

| \((a,b)\) | \(\nu(a,b)\) | \(m(a,b)\) | \(m-\nu\) |
|---|---:|---:|---:|
| \((8,5)\) | 50 | 47 | −3 |
| \((11,5)\) | −82 | −22 | 60 |
| \((15,8)\) | 30,776 | 107,227 | 76,451 |
| \((18,8)\) | −106,060 | −1,359,109 | −1,253,049 |
| \((9,14)\) | −26,690 | 149 | 26,839 |
| \((15,15)\) | 5,207,967,512 | 10,814,602,406 | 5,606,634,894 |
| \((20,20)\) | 65,196,773,447,548 | 302,011,977,998,222 | 236,815,204,550,674 |

The largest relative corrections in this overlap are
\[
\frac{|m-\nu|}{|\nu|}=\frac{1\,253\,049}{106\,060}
\quad\text{at }(18,8),
\]
and
\[
\frac{|m-\nu|}{|m|}=\frac{26\,839}{149}
\quad\text{at }(9,14).
\]
There are three opposite-sign pairs. These are finite comparisons, not balanced asymptotics.

There is a sharper fixed-row theorem:
\[
\boxed{
\frac{m(a,4)}{\nu(a,4)}\longrightarrow1.
}
\tag{33}
\]
Writing \(\Gamma=\rho_4^{-1/4}\),
\[
\limsup_a|m(a,4)-\nu(a,4)|^{1/a}=\Gamma^{2/3},
\]
\[
\limsup_a
\left|\frac{m(a,4)-\nu(a,4)}{\nu(a,4)}\right|^{1/a}
=\Gamma^{-1/3}.
\tag{34}
\]
The respective certified intervals are
\[
[1.385596438,1.385596439],
\qquad
[0.849535674,0.849535675].
\]

**Proof.** Exact subtraction of the established scalar fourth-row function and (17) gives a reduced difference with numerator degree \(72\), denominator degree \(80\), and denominator
\[
\begin{aligned}
D(x)={}&(1-x)^2(1+x)^4(1+x^4)(1-x^2-x^4)^2\\
&\times(1-x^4-x^8)(1-3x^4-x^8+x^{12})J(x^6).
\end{aligned}
\]
All non-\(J\) factors have smaller coefficient growth than \(\Gamma^{2/3}\). The smallest-modulus root of \(J\) is simple and unique; coprimality excludes cancellation of the resulting dominant poles.

For division by \(\nu\), write \(Q_4=J(x^4)B\) and calculate
\[
A=P_4B^{-1}\pmod{J(x^4)}
=\sum_{r=0}^3x^rA_r(x^4).
\]
Exact gcd checks give \(\gcd(A_r,J)=1\) for every \(r\). Hence each residue class has a nonzero leading amplitude:
\[
\nu(4k+r,4)\sim
-\frac{A_r(\rho_4)}{\rho_4J'(\rho_4)}\rho_4^{-k}.
\]
Thus \(|\nu(a,4)|\) is bounded above and below by positive constant multiples of \(\Gamma^a\) for all sufficiently large \(a\). Combining this with the difference poles proves (33)–(34), including
\[
(m-\nu)/\nu=O(\Gamma^{-a/3}).
\]
The exact polynomial and residue certificates are in `rows_ratio.json`; their computation and all \(180\) available direct coefficient comparisons were rerun.

**No constant-coefficient shift formula — proved.** Suppose constants \(c_t\), independent of \(a,b\), satisfied
\[
m(a,b)=
\sum_{\substack{t\in\mathbb Z\\a+3t\ge0,\ b-2t\ge0}}
c_t\nu(a+3t,b-2t)
\tag{35}
\]
for all positive \(a,b\).

At \((1,1)\), only \(t=0\) occurs, so \(c_0=1\). At \((1,2k+1)\), induction and \(m(1,b)=\nu(1,b)\) force
\[
c_k\nu(1+3k,1)=0,
\]
hence \(c_k=0\). At \((3k+1,1)\), the same induction forces \(c_{-k}=0\). Equation (35) would therefore imply \(m=\nu\), contradicted by \((8,5)\).

This excludes every translation-invariant constant-coefficient formula of the proposed type. It does not exclude parameter-dependent weights or more general marked-poset values. The unweighted forward/all-shift sum already fails at \((1,3)\), scalar mass \(11\).

**8. Burnside averaging: valid quantity and smallest failure**

Let a finite group \(G\) act on a bounded poset \(P\), fixing its endpoints. Burnside’s lemma and Hall’s chain formula give
\[
\frac1{|G|}\sum_{g\in G}\mu_{P^g}(0,1)
=
\sum_C(-1)^{|C|-1},
\tag{36}
\]
where the right sum is over **orbits of proper-part chains** of \(P\), including the empty chain.

An automorphism stabilizing a finite chain fixes each vertex, which proves (36) directly. The right side need not equal the corresponding sum over chains of the orbit poset.

Every chain in the multiset-partition quotient lifts. If \(t(C)\) is the number of labeled-chain orbits over a quotient chain \(C\), then
\[
\boxed{
\nu=
\frac1{|G|}\sum_g\mu_{P^g}(0,1)
-\sum_C(-1)^{|C|-1}(t(C)-1).
}
\tag{37}
\]
This is the exact missing correction.

Multiple chain lifts occur already at size \(5\), for \(2111<32\): the fine pair may lie in the coarse pair or in the coarse triple. The excess chain contributions cancel at that size.

The first numerical discrepancy is
\[
\boxed{\nu(5,2)=4,\qquad
\frac1{5!\,2!}\sum_{g\in S_5\times S_2}\mu_{\Pi_7^g}(0,1)=3.}
\tag{38}
\]

Here the average has a short direct evaluation. If a permutation has unequal cycle lengths, every atom of its fixed partition lattice stays within one cycle-length stratum. An invariant equivalence joining cycles of distinct lengths contains a nontrivial proper invariant equivalence within one of those cycles, so cannot be an atom. The join of the atoms is then below a proper partition, and the atom crosscut identity makes the top Möbius value zero.

If \(\gcd(m_1,\ldots,m_d)=1\), the only color-preserving permutation whose cycles all have the same length is the identity. Therefore the average is
\[
(-1)^{L-1}\frac{(L-1)!}{\prod_i m_i!}.
\]
At \((5,2)\), this is \(720/(120\cdot2)=3\), whereas (14) gives \(4\).

Fresh enumeration of all \(43\) multiplicity patterns of totals \(2\) through \(7\) found exactly two discrepancies:
\[
(5,2):4\ne3,\qquad (3,2,2):31\ne30.
\]
Thus size \(7\) is minimal, by exhaustive verification. The Burnside shortcut in the request, lines 21–22, cannot remove the chain-allocation correction.

**9. Primitive cores and \(K(a,b)\)**

Let \(f:V_{a,b}\to P_{(2^a,3^b)}\) replace every vector block \((i,j)\) by \(2i+3j\). Put
\[
w(v)=\mu_V(0,v),\qquad
e_q=-\sum_{f(v)\le q}w(v).
\]
For proper interior \(q\), this is the lower-fiber defect.

Indeed, setting \(g(p)=\sum_{f(v)=p}w(v)\), Möbius inversion of its lower sums gives
\[
\boxed{
m(a,b)=\nu(a,b)+\sum_{0<q<1}e_qM(q).
}
\tag{39}
\]

Let \(\mathcal D(i,j)\) consist of the proper scalar endpoints \(r\) above \((2^i,3^j)\), with neither \(2\) nor \(3\), and with nonzero defect \(e_r^{i,j}\). The coordinate totals are part of the indexing.

Then
\[
\boxed{
K(a,b)=
\sum_{\substack{0\le i\le a\\0\le j\le b}}
\ \sum_{r\in\mathcal D(i,j)}
|e_r^{i,j}|\,
\left|M(2^{a-i},3^{b-j},r)\right|.
}
\tag{40}
\]

**Proof.** Every scalar endpoint decomposes uniquely as \(q=(2^u,3^v,r)\), with \(r\) having no \(2\) or \(3\). A target \(2\) consumes exactly one vector unit \(U\), and a target \(3\) exactly one \(V\). Deleting those forced units is an order isomorphism of the corresponding lower ideals, so
\[
e_q^{a,b}=e_r^{a-u,b-v}.
\]
The residual endpoint cannot be top when its defect is nonzero, because its lower ideal would have a maximum. The upper interval depends only on the padded scalar partition itself. This proves (40) by a bijective reindexing. ∎

Put \(L=a+b\), and let \(N(a,b)\) count the summands in (40). Padding gives an injection into the scalar partitions of \(2a+3b\); the counts of \(2\)'s and \(3\)'s recover the indexing totals. Hence
\[
N(a,b)\le p(2a+3b)\le\exp(\pi\sqrt{2L}).
\tag{41}
\]
For completeness, the Euler product gives
\[
p(n)\le\exp\!\left(un+\frac{\pi^2}{6u}\right),
\]
since \(e^{ur}-1\ge ur\). Minimize at \(u=\pi/\sqrt{6n}\), then use \(n\le3L\).

Let \(W(a,b)\) be the largest individual summand in (40), or zero if there are none. Then
\[
\boxed{
W(a,b)\le K(a,b)\le e^{\pi\sqrt{2L}}W(a,b).
}
\tag{42}
\]
Thus uniform exponential control of \(K\) is equivalent to
\[
\boxed{
|e_r^{i,j}M(2^u,3^v,r)|
\le C^{i+j+u+v}
}
\tag{43}
\]
for every primitive core and every padding.

An explicit constant conversion is available: the padding image consists of partitions with parts at least \(2\), which inject into compositions with parts at least \(2\). Their count is \(F_{2a+3b-1}^{\rm Fib}<5^L\). Therefore (43) implies \(K(a,b)\le(5C)^L\).

Counting is consequently not the unresolved exponential obstacle. The weights are.

The smallest nonzero defects occur at scalar mass \(31\):
\[
\begin{array}{c|c|c|c}
(i,j)&r&e_r&M(r)\\ \hline
(8,5)&(7,11,13)&-1&2\\
(8,5)&(15,16)&1&-1
\end{array}
\]
They give \(m-\nu=-3\) and \(K=3\).

Several weight shortcuts fail:

| Proposed bound | Smallest failure by scalar mass |
|---|---|
| \(|e_r|\le\#\text{lifts}\) | \((i,j)=(8,7)\), \(r=(18,19)\), \(|e_r|=4>3\), mass \(37\) |
| \(|e_r|\le2^{\#\text{core blocks}}\) | \((10,6)\), \(r=(18,20)\), \(6>4\), mass \(38\) |
| \(|e_r|\le(\#\text{lifts})!\) | \((10,6)\), \(r=(13,25)\), \(3>2\), mass \(38\) |
| \(|e_r|\le2^{\#\text{lifts}}\) | \((11,6)\), \(r=(15,25)\), \(16>8\), mass \(40\) |

These minimalities were freshly checked over every positive pair of scalar mass at most \(40\).

Bare-core upper weights do not control padded weights. Already
\[
e_{(15,16)}^{8,5}=1,\qquad |M(15,16)|=1,
\qquad |M(2,15,16)|=2.
\]
The latter interval is \(\Pi_3\), since its three pair sums are distinct. The first possible nonzero-core instance is mass \(33\).

No counterexample to the desired exponential estimate (43) is established.

**10. More primes**

All row-transfer results extend when the secondary tag is a nonzero vector in \(\mathbb N^{d-1}\). Same-length assignments must match the entire secondary tag, and the fixed secondary total permits only finitely many tags.

For \(L=\sum_i m_i\), let \(M=\max_i m_i\) and \(k=L-M\). If \(k\ge1\),
\[
\boxed{
|\nu(m_1,\ldots,m_d)|\le D_k(R)R^M.
}
\tag{44}
\]
The constants \(D_k\) are independent of \(d\). Every one-variable section is rational, and the preceding unbalanced estimates apply. The case \(k=0\) is the pure-prime formula.

A useful exact marked-block theorem is also available. Let \(v\) be one source vector and \(M_0\) a multiset of \(N\) other nonzero vectors. Suppose
\[
v+\sum A\ne\sum B
\tag{45}
\]
for every pair of submultisets \(A,B\) of indexed occurrences of \(M_0\). Then
\[
\boxed{
\mu_{\mathcal U(\{v\}\sqcup M_0)}
=(-1)^N\frac{N!}{\prod_u\operatorname{mult}_{M_0}(u)!}.
}
\tag{46}
\]

Here is a self-contained proof. Condition (45) recognizes the unique block containing \(v\) in every endpoint, independently of its grouping realization. For \(N\ge1\), put \(z=\{v,\sum M_0\}<1\). If an endpoint’s distinguished block is \(v+s\), split it into \(v,s\), omitting zero. The resulting endpoint is \(x\wedge z\): any common refinement must keep \(v\) separate, and its remaining blocks assigned to \(v+s\) can be grouped into \(s\).

In any finite bounded poset with all these meets, define
\[
h(t)=\sum_{x:x\wedge z=t}\mu(x,1).
\]
For \(y\le z\),
\[
\sum_{t\ge y}h(t)=\sum_{x\ge y}\mu(x,1)=0.
\]
Downward induction gives \(h(t)=0\). The endpoints with \(x\wedge z=0\) are the bottom and the atoms merging \(v\) with one distinct vector type \(u\). Therefore
\[
\mu(\{v\}\sqcup M_0)
=-\sum_{u\in\operatorname{supp}M_0}
\mu(\{v+u\}\sqcup(M_0-\{u\})).
\]
Condition (45) persists in every summand. Induction, using \(\sum_u\operatorname{mult}(u)=N\), proves (46).

In particular,
\[
\boxed{
\nu(m_1,\ldots,m_d,1)
=(-1)^L\frac{L!}{m_1!\cdots m_d!}.
}
\tag{47}
\]
This singleton-exponent result is already Theorem 1 of Mirzavaziri–Yaqubi; it is not a novelty claim. Their theorem concerns the ordinary Möbius function. [Mirzavaziri–Yaqubi, arXiv:2611.18194](https://arxiv.org/html/2611.18194v1)

For \(n=q\prod_i p_i^{m_i}\), with all primes distinct,
\[
\frac{L!}{\prod_i m_i!}\prod_i p_i^{-2m_i}
\le\left(\sum_i p_i^{-2}\right)^L\le1,
\]
because
\[
\sum_{k\ge2}k^{-2}
<
\sum_{k\ge2}\frac1{k(k-1)}=1.
\]
Consequently,
\[
\boxed{|\nu(n)|\le(n/q)^2\le n^2,}
\tag{48}
\]
with exponent independent of \(d\).

For the narrower family \(n=p^a q_1\cdots q_r\),
\[
|\nu(n)|=\frac{(a+r-1)!}{a!}
=(r-1)!\binom{a+r-1}{r-1}\le n.
\tag{49}
\]
Indeed, the binomial is at most \(2^{a+r}\), and the ordered distinct \(q_i\) satisfy
\(\prod_iq_i\ge2^r(r-1)!\).

Adding a singleton exponent does not dominate all source values. The first failures of
\[
|\nu(a,b)|\le|\nu(a,b,1)|=\binom{a+b}{a}
\]
occur at total degree \(22\), at
\[
(3,19),\ (5,17),\ (6,16)
\]
and their transposes. For example \(1727>1540\) at \((3,19)\). The complete check through degree \(26\) covers \(377\) nonempty coordinate pairs.

There is also an elementary bounded-exponent result. If every exponent is at most \(E\ge1\), then
\[
\boxed{|\nu(n)|\le n^{\,2+2\log_2E}.}
\tag{50}
\]
To prove it, let \(L=\Omega(n)\). Every quotient-poset chain lifts to a labeled partition-lattice chain. There are
\[
L!(L-1)!/2^{L-1}
\]
maximal labeled chains, each with at most \(2^{L-2}\) proper-part subchains. Hall’s formula therefore gives
\[
|\nu(n)|\le L!(L-1)!\le(L!)^2
\]
for \(L\ge2\), with \(L=1\) immediate.

List the prime factors with repetitions increasingly as \(r_1,\ldots,r_L\). Multiplicity at most \(E\) implies \(r_j\ge j/E\), so
\[
L!\le E^L n.
\]
Since \(n\ge2^L\), this yields (50). Its exponent is independent of the number of primes, but depends on the exponent cap \(E\).

Neither (44) nor (50) supplies a fixed \(c\) for unrestricted powerful integers. That remaining case includes the unresolved two-prime diagonal.

**11. Verification, provenance, and remaining work**

The restart completed the following fresh checks:

| Check | Completed coverage |
|---|---:|
| Definition-based arbitrary upper intervals versus source transfer | \(6\,671\) cases; core total first coordinate \(0\ldots6\), secondary total \(1\ldots6\), repeated units \(0\ldots6\) |
| Summed sizes of those unshifted intervals | \(1\,501\,756\) vertices |
| Independent same-length endpoint tests | \(8\,443\) |
| Nontrivial shear-isomorphism tests | \(6\,671\) |
| Two-core formula tests | \(1\,512\) |
| Sorted matching criterion versus exhaustive permutations | \(296\,437\) one-tag and \(19\,489\) mixed-tag cases |
| Optimized versus reference transition multisets | \(6\,671\) cases, \(200\,217\) transitions |
| Complete source/scalar/defect enumeration | All \(120\) positive pairs with \(2a+3b\le40\) |
| Defects and padded-core identities in that range | \(156\) nonzero defects, \(65\) primitive entries |
| Quotient versus fixed-poset Burnside calculation | All \(43\) multiplicity patterns of totals \(2\ldots7\) |
| Distinguished-block formula | \(462\) dominant-tag and \(391\) nondominant-tag cases |
| One-repeated-prime singleton family | \(86\) cases; largest poset \(28\,629\) elements |
| Mixed-triple formula from binary merges | \(240\) cases |
| Fourth-row symbolic certificate | All \(256\) affine chambers; \(180\) transfer coefficients |
| Additional fourth-row forcing audit | \(768\) exact rational comparisons |
| Fresh transfer rows | \(b=4:a\le179;\ b=5:a\le110;\ b=6:a\le60\) |
| Fresh core rectangle | All \(288\) mixed non-atomic points of \(17\times17\) |
| Original core-\(20\) output versus current public table | \(399\) exact matches after symmetry |
| Complete scalar comparison | \(708\) points, including \(658\) positive-coordinate points |

The recurrence-generated fourth-row coefficients through \(1000\) agree with the stored certified series. These are rational-function computations, not full-poset enumerations.

Fresh outputs and reconciliation scripts are in `restart/`, especially `current_audit.json`, `current_comparison.csv`, `core17.csv`, `row4_179.jsonl`, `row5_110.jsonl`, `row6_60.jsonl`, the verification JSON files, and `checksums.json`. The symbolic fourth-row and asymptotic certificates remain in the named row scripts and JSON artifacts.

The literature check was performed on **2026-12-12 JST**. It included OEIS A369713, arXiv multiset-partition searches, the specified public repository, trureturing, and Left to Solve pull-request searches. Hersh–Kleinberg explicitly distinguish their multiplicative deformation from ordinary Möbius values; that distinction is respected here. [Hersh–Kleinberg](https://pages.uoregon.edu/plhersh/muquestions.pdf)

The earlier public sign counterexample was confirmed in trureturing issue 31640. No priority claim is made for it or for the singleton formula. [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640)

Direct OEIS access, the GitHub search pages, and the attempted Zenodo record were unavailable. Thus this is not an exhaustive novelty certification. No Lean process was used.

The unresolved requirements are precise:

| Request | Remaining gap |
|---|---|
| Request, line 27: uniform source bound | Control signed strict-merge amplitudes exponentially in the secondary multiplicity; (29) loses the needed cancellation |
| Request, line 25: small explicit rows \(5,6\) | Evaluate and reduce their rational functions; (21) currently gives finite but enormous specifications |
| Request, line 26: growth | Exact row-\(5,6\) rates and diagonal asymptotics remain unknown |
| Request, line 31: exponential \(K\) bound | Prove the individual padded-core estimate (43); the counting factor is already subexponential |
| Request, lines 33–35: unrestricted polynomial bound | Obtain a constant independent of all prime exponents in the powerful-integer case |
| Numerical independence | A second algorithm for \(\nu(18,18),\nu(19,19),\nu(20,20)\) remains outstanding |

The two sufficient global estimates
\[
|\nu(a,b)|\le A^{a+b},
\qquad
K(a,b)\le B^{a+b}
\]
are **not proved** by these results.

---

*Editorial note (added on publication; not part of the report; lines 16, 634, 769, 1019 and 1025–1029 were neutralized: references to the private task statement ("the request"; its line numbers are kept), a private file path, and process settings).* Source version sha256 15eb027a5f22e34667731be09e11fcab5750c7bce17950f1c457fa1b08dc703a (1037 lines). This is the completed report ANS-119 by OpenAI Codex. The earlier, unfinished draft of the same number is `reviews/ANS-119-codex-rows-draft.md` and stays unchanged. Refereed in `reviews/ANS-167-codex-referee-round3-and-119.md` (Document 2) by OpenAI Codex, the same model as the author, in a separate session: **ACCEPT** for the fixed-row rationality proof, the growth bound limsup_a |ν(a,b)|^(1/a) ≤ Γ_b ≤ 3^(1−1/b) < 3, and the rows 1–4 functions and rates, with no errors and two editorial clarifications (name the row-4 certificate files at lines 336–386; explain at line 439 that the total transfer cost telescopes). This closes, for those statements, the two GAPs that ANS-125 found in the draft. All other PROVED statements here are **not refereed**; NUMERICAL items are as labelled. The literature remarks near the end are the author's and are not an exhaustive search; no novelty is claimed. The programs, data and logs named in the report are not part of this repository. See `proofs/results_2026-12-12g.md` §5. No human has checked this report.
