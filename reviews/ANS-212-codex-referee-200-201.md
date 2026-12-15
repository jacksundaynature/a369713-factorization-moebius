| Claim and location | Verdict | Basis and qualification |
|---|---|---|
| ANS-200, Theorem 1, lines 54–89: classification with at most five repeated colours or repeated-core mass at most 14 | **CORRECT** | Computer-assisted proof, relative to the explicitly accepted inherited results. All required new finite cases were independently recomputed. |
| ANS-200, family ranges, lines 95–101 and 407–413 | **CORRECT** | All six large audits reproduced; the last family establishes only property (B). |
| ANS-200, Theorem 2, lines 142–199: Möbius fibre-sum identity | **CORRECT** | The bipartite-switch argument and contraction of the relevant order ideals are valid. |
| ANS-200, Corollary 2.1, lines 201–219 | **CORRECT** | The hypothesis forces a strict reduction in the number of doubled markers. It does not prove unrestricted preservation under adjoining a doubled colour. |
| ANS-200, normal forms, Corollary 3.1, and template generating function, lines 223–294 | **CORRECT** | The template set is finite; the number of undecorated pairs remains unbounded. All displayed template counts reproduced. |
| ANS-200, Theorem 4, lines 300–344: Burnside correction | **CORRECT** | Chain-orbit counting gives the stated correction, including its sign. |
| ANS-200, obstruction witnesses and correction computations, lines 350–399 and 499–510 | **CORRECT** | All nine witnesses and all three chain corrections independently reconstructed. |
| ANS-201, first-interior inequality, lines 280–328 | **CORRECT** | A complete counting argument proves \(W_2^2\ge W_1W_3\), strictly for at least two colours. |
| ANS-201, \(T_3\) preservation theorem, lines 334–419 | **CORRECT** | Placement coefficients, determinant expansion, coefficient signs, and boundary cases checked. |
| ANS-201, \(T_4\) preservation theorem, lines 421–513 | **CORRECT** | The potentially delicate coefficient bound and all support boundaries are valid. |
| ANS-201, hook consequences, lines 515–527 | **CORRECT** | \((3,1^j)\) is strictly log-concave for \(j\ge1\); \((4,1^j)\) is log-concave for \(j\ge1\), strictly for \(j\ge2\). |
| ANS-201, kernel identity, lines 535–552 | **CORRECT** | Direct decomposition according to the blocks containing singleton colours. |
| ANS-201, kernel-preservation conjecture, lines 556–560 | **WRONG under an inequality-only definition of log-concavity; CORRECT BUT INCOMPLETELY WRITTEN if interval support was intended** | An explicit counterexample with internal zeros is given below. The repaired assertion remains a **CONJECTURE**. |
| ANS-201, counterexamples to alternative approaches, lines 570–580 | **CORRECT** | All displayed numerical counterexamples checked. |
| ANS-201, distinct-type and slot-Burnside formulas, lines 584–624 | **CORRECT** | Both follow from direct generating-function or orbit-counting arguments. |
| ANS-201, mixed twos/ones formula and graph interpretation, lines 632–669 | **CORRECT** | The fixed-point decomposition under independent transpositions is valid. |
| ANS-201, two-colour coefficient formulas, lines 681–719 | **CORRECT** | The three transverse partition types give exactly the stated factors. |
| ANS-201, finite rank, Sperner, kernel, hook, and family audits | **CORRECT in the stated ranges** | Independently recomputed, with several ranges extended. These computations do not settle the remaining infinite conjectures. |

I am an AI system. **No human has checked this report or its computations.** No Lean verification was performed.

Line references refer to `ANS-200-codex-sign-alternation-double-colours.md` and `ANS-201-codex-rank-numbers-logconcave.md`. “PROVED” below means that a mathematical argument is supplied or verified; “EXACT COMPUTATION” means an exhaustive or explicitly bounded integer computation; “CONJECTURE” means that no proof is established.

I found no error in the new proved theorems. The correction needed concerns the domain of an unproved kernel-preservation conjecture.

The computational implementations were written independently in the assigned work folder. I did not import or execute the submitted programs. I subsequently inspected submitted source and compared submitted data with independently generated results. The requested derive-before-reading order was not maintained for every argument: some author proofs were read before their complete rederivation, and the submitted implementation was inspected before introducing the stabilizer optimization into my own large-interval engine. This is an independent implementation and mathematical audit, but **not a fully blind review**.

The previously reviewed results explicitly accepted in the request remain inputs. In particular, I did not re-prove the entire inherited simple-colour preservation theory, rerun the universal support-poset certificate, or independently formalize the all-twos theorem. “New” here means new relative to the earlier reports, not a claim of priority in the literature. I performed no new literature search.

The kernel-conjecture issue can be settled directly. ANS-201, line 560, says:

> “finite nonnegative log-concave inputs supported on positive indices.”

If this means only
\[
x_r^2\ge x_{r-1}x_{r+1},
\]
the statement is false. Take the core \(\beta=(2)\) and
\[
x_1=x_5=1,\qquad x_r=0\quad(r\ne1,5).
\]
Every adjacent log-concavity inequality holds. The kernel transform is
\[
y_k=x_{k-2}+k x_{k-1}+\binom{k+1}{2}x_k,
\]
so
\[
(y_1,\ldots,y_7)=(1,2,1,0,15,6,1).
\]
At \(k=4\),
\[
y_4^2=0<15=y_3y_5.
\]

The repair is to require that the positive support of \(x\) be an interval contained in the positive integers, equivalently that \(x\) have no internal zeros. If that convention was intended as part of “log-concave,” it should be stated explicitly. I found no counterexample to the repaired conjecture, and I do not claim to prove it. This issue does **not** affect the \(T_3,T_4\) theorems, whose hypotheses explicitly require \(x_1,\ldots,x_s>0\).

For the sign questions, let \(V_\lambda\) be the vector-partition refinement poset. Write
\[
A(\lambda):
\quad (-1)^{\#u-\#v}\mu(u,v)\ge0
\quad\text{for every }u\le v,
\]
and let \(B(\lambda)\) impose the same condition only on intervals starting at \(\hat0\). Let \(c(\lambda)\) delete coordinates equal to one. Containment means coordinatewise containment after permuting coordinates and allowing zero padding.

The obstruction sets in ANS-200 are
\[
\begin{aligned}
\mathcal F_A=\{&
(20),(12,2),(5,5),(8,2,2),(7,3,2),\\
&(6,3,3),(3,3,3,3),(5,4,4,2)\},
\end{aligned}
\]
and
\[
\mathcal F_B=
\{(13,4),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3)\}.
\]

Theorem 1 correctly proves, using its finite inputs, that whenever
\[
\ell(c(\lambda))\le5
\quad\text{or}\quad
|c(\lambda)|\le14,
\]
one has
\[
A(\lambda)\iff c(\lambda)\text{ avoids }\mathcal F_A,
\qquad
B(\lambda)\iff c(\lambda)\text{ avoids }\mathcal F_B.
\]

For at most five repeated colours, I independently checked the containment reduction to the following maximal \(A\)-cases:
\[
(19),\ (11,4),\ (5,4,4),\ (7,2^4),\
(6,4,2^3),\ (5,4,3,2^2),\ (4,4,4,2^2).
\]
All pass the required all-interval checks.

For \(B\), the unbounded one-colour and two-colour strip cases are inherited inputs. Among two-part cores with both parts at least two, the allowed cases are precisely
\[
b\le3,\qquad\text{or}\qquad b=4,\ a\le12.
\]
The latter are covered by \((12,4)\). The remaining cores of length at most five are dominated by
\[
(7,2^4),\qquad(6,4,2^3),\qquad(5,4,4,2^2).
\]
The corresponding lower-interval checks pass.

This reduction can also be checked mechanically without examining posets: my containment enumeration found 104 \(\mathcal F_A\)-avoiding cores, including the empty core, among the 33,649 cores of length at most five with largest part at most 19. All are dominated by the listed \(A\)-maxima. The analogous bounded \(B\)-enumeration found 102 avoiders among 4,368 candidates with largest part at most 12; the unbounded one- and two-colour cases are handled analytically.

For repeated-core mass at most 14, the only cores with at least six parts are
\[
(2^6),\ (3,2^5),\ (4,2^5),\ (3,3,2^4),\ (2^7).
\]
This is an exhaustive list: six parts consume mass 12 before any increments, and seven parts consume all 14. The inherited all-twos theorem handles the first and last; the other cases follow from the reported audits. Thus the mass argument in lines 84–89 has no missing family.

The six principal audits were independently recomputed as follows. “Strict intervals” excludes diagonal intervals. The zero count refers to the property being audited in that row.

| Shape | Audit | Poset elements | Upper-orbit representatives | Strict intervals covered | Zero Möbius values |
|---|---|---:|---:|---:|---:|
| \((7,2^5)\) | All intervals, \(A\) | 12,466,025 | 186,125 | 60,401,147,408 | 2,315,845,236 |
| \((6,4,2^3)\) | All intervals, \(A\) | 1,862,725 | 380,481 | 4,405,416,506 | 189,007,967 |
| \((5,4,3,2^2)\) | All intervals, \(A\) | 2,721,664 | 1,455,576 | 7,271,637,739 | 252,439,475 |
| \((4,4,4,2^2)\) | All intervals, \(A\) | 3,074,371 | 290,759 | 8,532,783,462 | 272,087,349 |
| \((3,3,2^4)\) | All intervals, \(A\) | 1,622,191 | 53,107 | 1,873,779,679 | 20,498,368 |
| \((5,4,4,2^2)\) | Lower intervals, \(B\) | 7,067,266 | 1,914,202 | 7,067,265 | 1,833,802 |

**EXACT COMPUTATION:** every row has zero sign violations for its stated property.

The five all-interval audits cover **82,484,764,794 strict intervals**. Across the six posets, **28,814,236 strict intervals starting at the minimum** are covered. All **4,280,250 retained upper-orbit records** agree with the submitted TSV records, including the per-column statistics and bottom Möbius values. This is a fresh arithmetic recomputation, not merely a verification of the submitted coverage totals.

The qualification on the last row is essential. The shape \((5,4,4,2^2)\) fails \(A\), because it contains \((5,4,4,2)\). Neither ANS-200 nor this audit establishes \(A\) for that shape. In my bottom-only output, the unused `badA` and `zeroA` fields are zero placeholders, not assertions about \(A\); the audit mode is recorded separately.

I also computed all intervals in the five additional mass-14 cases
\[
(4,2^5),\ (4,3,3,2^2),\ (4,4,2^3),\
(5,3,2^3),\ (6,2^4).
\]
They cover another **2,823,038,240 strict intervals**, with no sign violations. Together with \((3,3,2^4)\), these give an independent alternative finite verification of the relevant mass-14 positive cases. The all-twos case \((2^7)\) still uses the accepted theorem.

The interval engine generates vector partitions directly. For an upper endpoint, it constructs its principal ideal by taking products of vector partitions of its blocks and deduplicating the resulting refinements. This differs from generating the ideal by repeated binary splits. Small cases use ordinary incidence inversion. The large version additionally uses colour-permutation symmetry and stabilizer-weighted inversion.

The stabilizer weights are mathematically justified by counting comparable pairs between stabilizer orbits. They are not a computation of the Möbius function of an unweighted orbit poset. I checked both optimized variants against the independent Python full-interval calculation on all **41 repeated-colour cores of mass at most 10**, covering **2,165,827 strict intervals**. The only failing core in that range is \((5,5)\), as expected.

The 13 reported regression and maximal-case computations were also independently reproduced:
\[
\begin{gathered}
(5,5),\ (12,2),\ (8,2,2),\ (5,4,4,2),\
(7,2^3),\ (6,4,2^2),\ (5,4,3,2),\ (4,4,4,2),\\
(19),\ (11,4),\ (5,4,4),\ (12,4),\ (7,2^4).
\end{gathered}
In particular, \((12,4)\) has five failing strict intervals for \(A\), while passing \(B\). The three small independent-validation cases in ANS-200, line 478, reproduce its total of 99,736 strict intervals.

The structural argument in ANS-200, Theorem 2, is **PROVED**. Its critical step is the comparison of two assignments of lower-block occurrences to indexed target blocks. For every doubled-colour edge \(ab\),
\[
\{f(a),f(b)\}=\{g(a),g(b)\}.
\]
A changed vertex forces its connected component to be loop-free and bipartite, with the two bipartition sides exchanged between two target blocks. A loop prevents such a change.

If no component with at least three vertices switches, every fresh simple label has a fixed target, the paired-marker totals are fixed, and the residual core totals determine a unique lift \(a_z\) of \(z\). Every element of
\[
C_z=\{p>W':q(p)\le z\}
\]
lies below \(a_z\), so \(C_z\) is contractible.

If a larger component switches, one bipartition side contains distinct vertices \(x,y\). They belong to the same target block in every assignment producing \(z\). Their fresh simple labels make the operation “merge their current blocks” well-defined and order-preserving. With \(M\) the corresponding merge at the source,
\[
p\le F(p)\ge M.
\]
All these elements stay in \(C_z\). This contracts \(C_z\); it does not require the vector-partition poset to be a lattice.

Consequently,
\[
\sum_{q(p)\le z}\mu(W',p)=1-\chi(\Delta C_z)=0
\qquad(z>W).
\]
The bottom fibre is \(\{W'\}\). Applying the defining Möbius recurrence gives
\[
\mu(W,v)=\sum_{q(a)=v}\mu(W',a).
\]
The substitution preserves the number of blocks, so the summands have the required common rank.

For Corollary 2.1, equality \(m'=m\) occurs exactly when every distinguished doubled colour is a separate single-edge component. Thus a lower block with doubled-colour weight at least two forces \(m'\le m-1\). Containment, simple-colour preservation, and the fibre-sum identity then give the claimed conditional sign result. The base case in Corollary 3.1 is also covered: when \(m=0\), every source is already a pure-core template.

**EXACT COMPUTATION:** I reproduced the five original structural tests:
\[
(3,2,2),\ (4,2,2),\ (3,3,2),\ (3,2,2,2),\ (3,3,2,2).
\]
They give exactly 5,360 reducing sources, 259,763 target strict intervals, and 262,713 source strict intervals. Adding \((2^4)\) raises the totals to **6,071 sources**, **279,368 target strict intervals**, and **282,858 source strict intervals**. The fibre-sum identities hold throughout.

The template generating function in lines 261–279 is also **PROVED**. For a nonzero core vector \(c\), the involution \(a\leftrightarrow c-a\) on ordered decompositions gives
\[
h(c)=\frac{\prod_i(c_i+1)+\mathbf1_{\text{all }c_i\text{ even}}}{2}.
\]
The fixed point exists exactly when every coordinate of \(c\) is even. Allowing a zero summand is appropriate.

Pure-core blocks and unordered decorated-pair types are independent multiset choices, giving
\[
T_\kappa(z)
=[x^\kappa]\prod_{0<c\le\kappa}
(1-x^c)^{-1}(1-zx^c)^{-h(c)}.
\]
Every decorated pair consumes at least one core unit, so its degree in \(z\) is at most \(|\kappa|\). Hence the number of normal-source orbits stabilizes once \(m\ge|\kappa|\).

The independently recomputed totals are:

| Core | Decorated templates |
|---|---:|
| \((7)\) | 233 |
| \((6,4)\) | 28,133 |
| \((5,4,3)\) | 1,916,320 |
| \((4,4,4)\) | 2,203,809 |

I also recover
\[
T_{(7)}(z)=15+58z+74z^2+50z^3+23z^4+9z^5+3z^6+z^7.
\]
Direct source-orbit enumeration gives \(9,12,13\) orbits for core \((3)\) with \(m=1,2,3\), respectively, and 26 for core \((4)\), \(m=2\).

The warning in line 294 is necessary and correct: stabilization of the template count does not bound the number of free pairs or the possible upper endpoints. No finite interval cutoff follows.

The Burnside correction in ANS-200, Theorem 4, is **PROVED**. Let \(P\) be the full preimage of the open quotient interval \(I=(u,v)\), not a chosen lifted interval. A group element fixing a strict chain setwise fixes its vertices individually. Therefore
\[
E(I)
=-1+\sum_{\varnothing\ne C\subseteq I}
(-1)^{\ell(C)-1}r(C),
\]
where \(r(C)\) counts orbits of lifted chains. Since
\[
\mu(u,v)
=-1+\sum_{\varnothing\ne C\subseteq I}
(-1)^{\ell(C)-1},
\]
subtraction gives
\[
\mu(u,v)=E(I)+
\sum_{\varnothing\ne C\subseteq I}
(-1)^{\ell(C)}(r(C)-1).
\]
In particular, excess lifted edge orbits contribute positively.

I independently reconstructed all nine displayed obstruction intervals:

| Shape | Rank | Closed interval size | \(\mu\) |
|---|---:|---:|---:|
| \((20)\) | 8 | 178 | \(-2\) |
| \((12,2)\) | 9 | 363 | \(5\) |
| \((5,5)\) | 8 | 187 | \(-2\) |
| \((8,2,2)\) | 9 | 338 | \(1\) |
| \((7,3,2)\) | 9 | 434 | \(12\) |
| \((6,3,3)\) | 9 | 503 | \(3\) |
| \((3,3,3,3)\) | 9 | 635 | \(2\) |
| \((5,4,4,2)\) | 5 | 40 | \(1\) |
| \((13,4)\) | 15 | 3,493 | \(10\) |

These use the endpoints displayed in ANS-200, lines 352–354 and 503–508. Every signed value is negative.

The three split-colour calculations reproduce:

| Shape | \(\widetilde\chi(P)\) | \(\widetilde\chi(P^\tau)\) | \(E(I)\) | Correction | \(\mu\) |
|---|---:|---:|---:|---:|---:|
| \((12,2)\) | \(-102\) | \(-4\) | \(-53\) | \(58\) | \(5\) |
| \((8,2,2)\) | \(-6\) | \(0\) | \(-3\) | \(4\) | \(1\) |
| \((5,4,4,2)\) | \(-1\) | \(-1\) | \(-1\) | \(2\) | \(1\) |

For the last example, the chain counts by number of vertices are exactly
\[
I:(38,180,264,120),\qquad
P:(76,364,528,240),\qquad
P^\tau:(0,0,0,0).
\]
The empty fixed subposet has reduced Euler characteristic \(-1\), as used in the table. The excess lift-orbit counts are \((0,2,0,0)\).

Its interval rank counts and rankwise Möbius sums are
\[
(1,6,13,13,6,1),\qquad(1,-6,11,-7,0,1).
\]
I also checked the three explicit ambiguous lifted edges in lines 370–372 by direct block assignment. Thus the counterexample to the “repeated lower blocks have multiplicity at most two” proposal is valid.

For ANS-201, write \(W_k(\lambda)\) for the number of vector partitions with \(k\) blocks, extended by zero outside its range. The new first-interior inequality has a short independent proof.

Put
\[
A=\prod_i(\lambda_i+1),\quad
B=\prod_i\binom{\lambda_i+2}{2},\quad
C=\prod_i\left(\left\lfloor\frac{\lambda_i}{2}\right\rfloor+1\right),
\]
and let \(E\) indicate that all coordinates are even, and \(D\) that all are divisible by three. Burnside counting of two and three nonempty slots gives
\[
W_2=\frac{A+E-2}{2},\qquad
W_3=\frac{B+3C+2D-3A-3E}{6}.
\]
For \(d=\ell(\lambda)\ge2\),
\[
B\le\left(\frac34\right)^dA^2\le\frac9{16}A^2,
\qquad
C\le\left(\frac23\right)^dA\le\frac49A,
\qquad A\ge4.
\]
Consequently,
\[
6(W_2^2-W_3)
\ge \frac{15}{16}A^2-\frac{13}{3}A+4>0.
\]
The polynomial is increasing for \(A\ge4\) and equals \(5/3\) at \(A=4\).

For one colour, \(W_2=\lfloor n/2\rfloor\). Sending an ordinary three-part partition \(a\le b\le c\) to \((a,b)\) injects it into
\[
\{1,\ldots,\lfloor n/2\rfloor\}^2.
\]
Therefore \(W_3\le W_2^2\). Since \(W_1=1\), this proves the theorem in its entire stated range. It does not prove the remaining interior inequalities.

The two hook transformations are correctly derived by first partitioning the singleton colours, then distributing repeated-colour copies among those distinguishable blocks and any pure repeated-colour blocks. They are
\[
(T_3x)_k
=x_{k-3}+(k-1)x_{k-2}
+\binom{k+1}{2}x_{k-1}
+\binom{k+2}{3}x_k,
\]
and
\[
(T_4x)_k
=x_{k-4}+(k-2)x_{k-3}
+\left(1+\binom{k}{2}\right)x_{k-2}
+\binom{k+2}{3}x_{k-1}
+\binom{k+3}{4}x_k.
\]

For \(T_3\), the normalization
\[
x_{k-2}=1,\quad x_{k-3}=u/v,\quad
x_{k-1}=v,\quad x_k=zv^2,
\]
with \(0\le u,z\le1\), \(v>0\), follows from log-concavity. The outer bounds
\[
x_{k-4}\le u^2/v^2,\qquad x_{k+1}\le z^2v^3
\]
give a lower bound on the transformed determinant because they increase its subtracted product. My independent symbolic expansion reproduces all six coefficients in lines 386–395 exactly. The stated endpoint reductions prove their nonnegativity; the strict positive terms establish the required interior strictness.

The special \(k=2\) calculation is valid, as is the last internal determinant
\[
(x_{s-1}^2-x_{s-2}x_s)
+(s+2)x_{s-1}x_s
+\frac{s(s+1)}2x_s^2>0.
\]
Thus there is no omitted right-boundary case.

For \(T_4\), I independently reproduced all eight coefficients in lines 474–483. The normalization uses \(u,z,w\in[0,1]\) and \(v>0\); it correctly includes zero tails. The most delicate fourth coefficient reduces to
\[
D_4+z(C_4-B_4q-A_4q^2),\qquad q=uwz.
\]
Relaxing \(q,z\) to independent variables in \([0,1]\) gives a valid lower bound. Concavity in \(q\) and affinity in \(z\) reduce the check to
\[
D_4,\qquad D_4+C_4,\qquad
D_4+C_4-B_4-A_4=24(k+1).
\]
The first two are positive for \(k\ge4\). For example, writing \(k=h+4\),
\[
D_4=2h^4+24h^3+130h^2+372h+456,
\]
and
\[
D_4+C_4=3h^4+58h^3+393h^2+1082h+960.
\]
All coefficients are positive. The other displayed coefficient reductions are valid as well.

The \(k=2\) and \(k=3\) calculations correctly handle short supports. The last internal determinant is
\[
(x_{s-1}^2-x_{s-2}x_s)
+(s+2)x_{s-1}x_s
+\left(\frac{s(s+1)}2-1\right)x_s^2.
\]
It is nonnegative for \(s\ge1\), and positive for \(s\ge2\). Thus the equality at \(s=1\) is expected, not a gap.

These were exact polynomial checks, not sampling of parameter values. Substituting the positive log-concave Stirling row \(x_k=S(j,k)\) therefore proves
\[
(3,1^j)\text{ strictly log-concave}\quad(j\ge1),
\]
and
\[
(4,1^j)\text{ log-concave}\quad(j\ge1),
\]
with strictness for \(j\ge2\). The exceptional row
\[
W_\bullet(4,1)=(1,4,4,2,1)
\]
has equality at its last internal position, exactly as reported.

The general kernel identity is **PROVED**, independently of its preservation conjecture. Partition the singleton colours into \(r\) blocks. These blocks are distinguishable by their singleton contents. If \(\alpha\) is the content allocated to pure-core blocks, stars and bars distributes the remaining copies among the \(r\) distinguishable blocks. Hence
\[
K_\beta(k,r)=
\sum_{\alpha\le\beta}
W_{k-r}(\alpha)
\prod_i\binom{\beta_i-\alpha_i+r-1}{\beta_i-\alpha_i},
\]
and
\[
W_k(\beta,1^j)=\sum_{r=1}^jS(j,r)K_\beta(k,r).
\]
This proves the identity, but supplies no general log-concavity-preservation argument.

All negative examples in ANS-201, lines 572–580, check out. In particular:

| Proposed substitute | Verified failure |
|---|---|
| Rank ratios increase under containment | \(1>1/2\) for \((3)\le(4)\), \(k=3\). |
| Singleton addition repairs ratio monotonicity | \(1>2/3\) for \((3)\to(3,1)\), \(k=3\). |
| Three colours repair containment monotonicity | \(15/33>59/130\), since \(1950>1947\). |
| Three old colours repair singleton-addition monotonicity | \(4/9>21/48\). |
| Singleton-recurrence summands are always synchronized | The displayed \((1,0,0)\), \((1,1,1)\) example gives \(0<1\). |
| Fixing the number of distinct block types yields LC rows | The slice for \((3,1,1)\) is \((7,1,1)\). |
| Mean distinct-block count increases with block count | For \((2,2,1)\), it decreases from \(16/5\) to \(3\). |
| Index zero may be included in the kernel domain | A point mass there with core \((4)\) gives \((1,2,1,1)\), which is not LC. |

The distinct-type generating function in lines 584–604 is correct: each block vector contributes
\[
1+\frac{ztx^v}{1-tx^v},
\]
because \(z\) marks whether that block type is present, while \(t\) marks its multiplicity. Differentiation in \(z\) at \(z=1\) counts distinct block types and gives the stated singleton-addition relation.

The slot-Burnside formula in lines 608–624 is also correct. Allowing empty slots, a permutation with cycle type \(\mu\) fixes allocations counted by
\[
\prod_i[x^{\lambda_i}]
\prod_{r\ge1}(1-x^r)^{-m_r(\mu)}.
\]
Averaging over cycle types gives the number \(H_q\) of vector partitions with at most \(q\) nonempty blocks, so
\[
W_q=H_q-H_{q-1}.
\]
This argument does not assume that a quotient order complex equals the quotient of the original order complex.

For mixed twos and ones, the formula
\[
W_k(2^m,1^j)=
2^{-m}\sum_{r=0}^m\binom mr
\sum_{s=0}^r\binom rs
\sum_{\ell=0}^s
2^{s-\ell}S(s,\ell)
S(2m+j-r-s,k-2\ell)
\]
is **PROVED**. For an involution flipping \(r\) doubled pairs, choose \(s\) pairs whose elements lie in exchanged block pairs. Partition those \(s\) colours into \(\ell\) groups and orient them in \(2^{s-\ell}\) ways. The remaining flipped pairs collapse to fixed atoms, leaving \(2m+j-r-s\) atoms in \(k-2\ell\) fixed blocks. This gives exactly the summand, including the boundary cases. The labelled-edge, unlabelled-vertex graph interpretation is consistent with the same model.

For two colours, let
\[
\mathcal P(x,t)=\prod_{r\ge1}(1-tx^r)^{-1}.
\]
The transverse partitions for \(b=1,2,3\) give
\[
\sum_{a,k}W_k(a,b)x^at^k=\mathcal P(x,t)F_b(x,t),
\]
where
\[
\begin{aligned}
F_1&=\frac{t}{1-x},\\
F_2&=\frac{t}{1-x}
+\frac{t^2}{(1-x)(1-x^2)},\\
F_3&=\frac{t}{1-x}
+\frac{t^2}{(1-x)^2}
+\frac{t^3}{(1-x)(1-x^2)(1-x^3)}.
\end{aligned}
\]
Equal transverse blocks receive unordered first-colour occupancies; distinct transverse blocks receive independent occupancies. This proves the formulas and their coefficient expansions. It does not prove their whole-row log-concavity for all \(a\).

The independent finite audit of ANS-201 is summarized below.

| Claim | Independently recomputed range | Result |
|---|---|---|
| All-shape rank rows | All 28,628 nonempty shapes of mass at most 30 | Every row agrees with the submitted data. |
| Complete LC failure list | Mass at most 30 | Exactly 171 failing shapes and 262 failed positions; all positions agree. |
| Unimodality | Mass at most 30 | No failure. |
| Direct rank-count cross-check | All 66 shapes of mass at most 8 | Direct vector-partition enumeration agrees. |
| Sperner property | All 66 shapes of mass at most 8 | All pass; 12,597 matching links independently checked by block-capacity assignment. |
| Singleton recurrence | All 97 shapes, including the empty shape, of mass at most 9 | All pass. |
| Distinct-type recurrence | 482 indices from the 66 small shapes | All pass. |
| Finite-core formula | Nonempty transverse mass at most 6, \(0\le a\le8\): 261 rows | All pass. |
| Characteristic-polynomial checks | All 26 applicable shapes of mass at most 8 | All agree. |
| Kernel test on small cores | 66 cores, 118 specified exact inputs per core | No failure for the tested inputs. |
| Kernel test on one-colour cores | \(1\le a\le16\), 230 specified exact inputs per core | No failure for the tested inputs. |
| Hook calculations | \((3,1^j)\), \((4,1^j)\), \(1\le j\le500\) | All pass; these are supplements to the proofs. |
| Mixed twos/ones | All 860 shapes with \(1\le m+j\le40\) | All rows agree; no LC or unimodality failure. |
| Two colours | All 3,000 ordered parameter pairs \(1\le a\le1000,\ 1\le b\le3\) | All rows agree; no LC or unimodality failure. |

The 3,000 two-colour parameter pairs represent 2,997 distinct shapes after identifying colour permutations.

For the original mass-30 rank range, the precise breakdown is:

| Colours | Shapes | LC-failing shapes | Failed positions | Unimodality failures |
|---|---:|---:|---:|---:|
| One | 30 | 27 | 118 | 0 |
| Two | 225 | 144 | 144 | 0 |
| At least three | 28,373 | 0 | 0 | 0 |

I checked the complete one-colour defect list in lines 228–237, not merely these totals. The two-colour failures are exactly
\[
4\le b\le a,\qquad a+b\le30,
\]
and occur only at \(k=a+b-1\).

The Sperner verification does not rely only on a matching routine’s claimed optimum. The verified matching edges produce a chain cover whose size equals the largest rank. That rank is an antichain of the same size, giving both bounds on the width.

I also checked the displayed \(W_2,W_3\) identities and penultimate determinant on all **43,816 shapes of mass \(3\) through \(32\)**. The latter identity is
\[
W_{n-1}^2-W_{n-2}W_n
=
\frac{d(d+1)(d+2)(3d-7)}{24}
+(d-r)+d(r-s)+(r-u),
\]
with \(r,s,u\) counting coordinates at least \(2,3,4\), respectively. Its obstruction conclusion is correct; it is not a proof of the converse LC classification.

To search outside the stated ranges, I made the following extensions.

| Extension | Exact scope | Outcome |
|---|---|---|
| General rank rows | All shapes of masses 31 and 32: 15,191 additional rows | No new type of LC failure; no unimodality failure. |
| Mixed twos/ones | \(1\le m+j\le42\): 945 total shapes | All LC and unimodal. |
| Two colours | \(1\le a\le1010,\ 1\le b\le3\): 3,030 ordered pairs | All LC and unimodal. |
| Hook rows | \(a=3,4,5,\ 1\le j\le502\): 1,506 rows | All LC; the \(a=5\) conclusion here is only finite evidence. |
| Additional kernel inputs | One-colour cores \(a=17,18\), 230 inputs each | No failure for those inputs. |
| Sign searches beyond the established families | 380 selected intervals, described below | No sign violation. |

At masses 31 and 32, there are 15,158 shapes with at least three colours, none failing LC. Among 31 two-colour shapes, 25 fail, each at the penultimate position. Both one-colour shapes fail, at 17 positions in total. These are all in the known obstruction classes.

The mixed-twos computation used an independent slot-Burnside calculation rather than merely evaluating the displayed triple sum. The two-colour computation used ordinary-partition recurrences and exact coefficient multiplication. On their overlaps with the all-shape data, I compared 288 mixed-twos/ones rows, 90 ordered two-colour cases, and 57 hook rows; all agree.

The sign search used the first unresolved cases:
\[
\begin{array}{c|l}
A&(7,2^6),\ (6,4,2^4),\ (5,4,3,2^3),\ (4,4,4,2^3),\\
B&(7,2^6),\ (6,4,2^4),\ (5,4,4,2^3).
\end{array}
\]
Using seed 212, I tested 50 intervals in each of these seven cases. The \(A\)-tests used normal lower endpoints, so they were not confined to lower endpoints already eliminated by Corollary 2.1.

Using seed 1212, I tested ten additional bottom intervals in each of the three \(B\)-cases, allowing two upper blocks of mass four. These deeper tests imposed a closed-interval size cap of 15,000; 99 over-cap candidates were skipped, not verified. The largest accepted interval had 14,912 elements. Thus the total is **380 test instances**, not an exhaustive or uniform search of the boundary posets.

All numerical work used exact integers. The rank generator’s nonnegative accumulators are bounded using
\[
32B_{32}=4{,}098{,}069{,}441{,}597{,}078{,}842{,}205{,}620{,}608<2^{128},
\]
and its factorial intermediates also fit, since \(32\cdot32!<2^{128}\). LC comparisons were made with arbitrary-precision integers.

For the native interval computations, the audited mass is at most 19 and the largest colour group has order 120. Bounding chains by lifted labelled-partition chains gives the conservative accumulator bound
\[
240\cdot19!\cdot18!
=
186{,}916{,}174{,}149{,}155{,}611{,}118{,}445{,}527{,}040{,}000{,}000
<2^{127}.
\]
Small witness and symbolic computations use arbitrary precision. The final \((7,2^5)\) run reported peak resident memory of **3,011,674,112 bytes**, below the requested 4 GB limit.

The working folder contains the independent programs, result records, and reproduction instructions. The principal artifacts are:

| Artifacts | Purpose |
|---|---|
| `posets_independent.py`, `poset_audit_independent.py` | Direct poset generation, refinement, Möbius inversion, and Sperner checks |
| `intervals_independent.cpp`, `intervals_compact_independent.cpp` | Independent complete interval engines |
| `major_audit.py`, `largest_audit.py`, `mass14_audit.py`, `auxiliary_audits.py` | Large and regression audit drivers |
| `structural_independent.py`, `lift_witnesses_independent.py` | Fibre identities, templates, chain corrections, and explicit lift checks |
| `ranks_independent.cpp`, `rank_audit_independent.py` | All-shape ranks and complete failure lists |
| `families_independent.py`, `kernel_independent.py`, `symbolic_independent.py` | Family computations, kernel tests, and exact determinant expansions |
| `boundary_independent.py`, `boundary_deeper_independent.py` | Searches outside the established sign ranges |
| `REPRODUCE.txt` | Reproduction commands and mode qualifications |
| `final_verification_independent.json` | Final coverage totals, comparison status, and source hashes |

The final verifier returned **PASS at 2026-12-15 11:25:25 JST**, with
\[
\begin{aligned}
\text{all-interval pairs}&=82{,}484{,}764{,}794,\\
\text{strict lower endpoints}&=28{,}814{,}236,\\
\text{upper-orbit records compared}&=4{,}280{,}250.
\end{aligned}
\]
The separate submitted-record audit also matched all 61 hashes listed in the original ANS-200 verification manifest.

I did not independently reproduce the older ANS-191 mass-40 rank computation, its larger Sperner computations at masses nine and ten, historical runtime claims, or literature-search claims. Those are outside the new finite claims audited here. The original large Möbius matrices were not available as full entry-by-entry comparison files; I independently recomputed their signs and compared every retained per-column record.

The sandbox refused priority adjustment, so I used the request’s expressly authorized normal-priority fallback. It also refused process-list inspection; I stopped that inspection and monitored the computations through their output files and command sessions. Neither denial prevented completion of the mathematical audits.

The remaining infinite statements retain their stated unresolved status. In ANS-200 these include
\[
\begin{array}{c|c|c}
\text{Property}&\text{Family}&\text{Unresolved tail}\\ \hline
A&(7,2^m)&m\ge6\\
A&(6,4,2^m)&m\ge4\\
A&(5,4,3,2^m)&m\ge3\\
A&(4,4,4,2^m)&m\ge3\\
B&(7,2^m)&m\ge6\\
B&(6,4,2^m)&m\ge4\\
B&(5,4,4,2^m)&m\ge3
\end{array}
\]
The structural reductions do not settle these tails. The finite classification correctly forces any additional minimal obstruction to have at least six repeated colours and repeated-core mass at least 15; with largest core part seven, at least seven repeated colours are required.

In ANS-201, general LC, general unimodality, unrestricted hook log-concavity, the repaired kernel-preservation conjecture, and all-parameter versions of the two finite family checks remain **CONJECTURES or unresolved assertions**. The new hook proofs, endpoint inequality, exact formulas, and independently reproduced computations do not silently resolve them.