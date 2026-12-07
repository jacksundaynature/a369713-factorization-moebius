VERDICT: no error found

All items labelled **PROVED** in `ANS-115.md` are correct. The requested source values and the defect calculations in the ranges below were independently reproduced. I did **not** reproduce the particular seed-zero matching polynomial with value \(59{,}962\); I checked its arithmetic and independently constructed another valid matching tree exceeding \(3^{10}\).

All line references below refer to `ANS-115.md`, unless otherwise specified. **PROVED** denotes an argument valid throughout its stated domain; **NUMERICAL** denotes exact finite computation.

The proof verdicts are:

| Lines | Claim | Verdict |
|---|---|---|
| 56–68 | Unit cancellation gives an isomorphism of lower intervals | **CORRECT** |
| 70–107 | Terminal-core identity \((1-x)(1-y)(1+x+y)\), including the \(d\)-coordinate extension | **CORRECT** |
| 111–146 | Block multiplicativity fails first at total coordinate size \(4\) | **CORRECT** |
| 154–179 | Axis values and \(\nu(a,1)=(-1)^a\) | **CORRECT** |
| 183–241 | Two-mark recurrence, rational generating function, and Fibonacci formulas for \(\nu(a,2)\) | **CORRECT** |
| 324–344 | Lower-fibre Euler characteristic and quotient correction formula | **CORRECT**, with the stated nontrivial-interval convention |
| 346–362 | Deleting scalar \(2\)’s and \(3\)’s preserves defects | **CORRECT** |
| 364–403 | Contractibility when \(a\le3\) or \(b\le2\), and consequently \(m=\nu\) | **CORRECT**, for \(q>\hat0\) as defined |
| 409–435 | Inclusion–exclusion over common-refinement ideals | **CORRECT**, including empty intersections |
| 442–469 | \(E(a,b)\le |P|S_{\rm low}(a,b)\le e^{4L^{2/3}}S_{\rm low}(a,b)\) | **CORRECT** |
| 541–555 | Positive matching recurrence and evaluation at \(-1\) | **CORRECT** |
| 561–572 | Open-neighbourhood inclusion permits deletion of \(w\) | **CORRECT** |
| 630–663 | Conditional implications of exponential source, correction, or matching bounds | **CORRECT**; the required uniform estimates remain unproved |

**Independent mathematical checks.** The following arguments explain the verdicts and the potentially delicate points.

**Unit cancellation and the generating identity.** A coordinate-unit target block must receive exactly one identical source block in every refinement. Deleting one copy therefore gives a bijection of lower intervals. It preserves and reflects order: any grouping before deletion can reserve a unit source block for the unit target, and any grouping after deletion extends by restoring that block. Indistinguishability of repeated units causes no ambiguity in the resulting multisets.

Thus every vector partition has the same lower Möbius value as its terminal core. With the empty partition assigned weight \(1\),
\[
\sum_v w(v)x^{\sum v_1}y^{\sum v_2}
=\frac{H(x,y)}{(1-x)(1-y)}.
\]
For a fixed total, the sum of lower Möbius values is \(0\) unless bottom equals top. Those exceptional totals are \((0,0),(1,0),(0,1)\). Consequently,
\[
H(x,y)=(1-x)(1-y)(1+x+y)
=1-x^2-xy-y^2+x^2y+xy^2.
\]
The same argument proves the stated \(d\)-coordinate identity. This is an aggregate identity; it does not isolate the one-block value \(\nu(a,b)\).

**Failure of multiplicativity.** Below \(\{(1,1),(1,1)\}\), the only elements are
\[
\{(1,0)^2,(0,1)^2\}
<
\{(1,1),(1,0),(0,1)\}
<
\{(1,1)^2\}.
\]
The lower Möbius value is therefore \(0\), whereas \(\nu(1,1)^2=1\). The one-colour witness \(\{(2,0)^2\}\) works identically. At total size at most \(3\), there is at most one non-unit block, so unit cancellation proves multiplicativity there. The claimed minimal size \(4\) is correct.

**The first two source strips.** In the one-colour poset, every strict coarsening of the bottom lies above its unique atom. For \(a\ge3\), that atom belongs to the proper part, making it a cone. This proves
\[
\nu(1,0)=1,\qquad \nu(2,0)=-1,\qquad \nu(a,0)=0\quad(a\ge3).
\]

For \(\nu(a,1)\), subtracting the upper Möbius sum at the atom formed by merging two first-coordinate units from the sum at bottom leaves precisely two endpoints: bottom and
\[
\{(1,1),(1,0)^{a-1}\}.
\]
The latter upper interval is isomorphic to \(V_{a-1,1}\): subtract one first-coordinate unit from the unique block having positive second coordinate. Hence
\[
\nu(a,1)=-\nu(a-1,1),
\]
and the stated initial values give \((-1)^a\).

For Proposition 4, I checked the endpoint classification underlying
\[
f_d(a)=
-f_{|d-1|}(a-1)
-\mathbf1_{d>0}f_{d+1}(a-1)
-\mathbf1_{d\ne1}f_d(a-2).
\]
The exceptional cases are correctly handled:

- When \(d=0\), the two single-bump endpoints coincide.
- When \(d=1\), the double-bump endpoint has an alternative allocation containing the merged pair of pure units, so it does not survive the subtraction.
- When \(d\ge2\), that alternative allocation is impossible.

The two endpoints with merged marked blocks cancel. The displayed rational functions satisfy the resulting generating-function equations and initial conditions. Coefficientwise uniqueness follows because the recurrence decreases \(a\). This proves both
\[
\nu(2j,2)=1-2F_{j+1},\qquad
\nu(2j+1,2)=F_{j+3}-1
\]
and the rational generating function in line 194.

**Defect cancellation and boundary contractibility.** Every scalar target \(2\) forces a vector unit \((1,0)\), and every scalar target \(3\) forces \((0,1)\). Deleting the forced units gives an order isomorphism of the lower ideals, carrying bottom to bottom. Removing bottom consequently proves
\[
e_q^{a,b}=e_{q^\circ}^{a-u,b-v}.
\]

For contractibility, consider first \(a\le3\). The residue of a target block’s first coordinate modulo \(3\) is fixed by its scalar size. If \(a<3\), there is only one vector lift, so the lower fibre has a maximum.

If \(a=3\), the sum of the least nonnegative residues is either \(3\) or \(0\). The first case again has a unique lift. In the second, every target block has first coordinate divisible by \(3\), so all positive-first-coordinate source blocks must enter the same target block.

Merging all such source blocks defines an order-preserving closure operator \(C\) on \(X_q\). It satisfies
\[
w\le C(w),\qquad C^2(w)=C(w).
\]
Its image has minimum
\[
h=\{(3,0),(0,1)^b\}.
\]
Indeed, \(h\) refines every lift of \(q\), belongs to \(X_q\), and is fixed by \(C\). Thus \(X_q\) is contractible.

The argument for \(b\le2\) uses second-coordinate residues modulo \(2\); in the ambiguous boundary case its closure image has minimum
\[
\{(1,0)^a,(0,2)\}.
\]
This establishes contractibility, not merely vanishing Euler characteristic.

**The correction formula and inclusion–exclusion.** Since \(I_q\) is an ideal,
\[
e_q=-\sum_{v\in I_q}w(v).
\]
Writing \(g(q)=\sum_{f(v)=q}w(v)\), Möbius inversion gives
\[
m(a,b)=\nu(a,b)+
\sum_{\hat0<q<\hat1}e_q\,\mu_P(q,\hat1).
\]
The signs in lines 333–340 are correct. For total coordinate size \(1\), the interval is a singleton and \(m=\nu=1\) directly.

Every chain of \(X_q\) lies below some lift \(u\in F_q\), so
\[
\Delta X_q=\bigcup_{u\in F_q}\Delta(\hat0,u].
\]
For nonempty \(S\subseteq F_q\), the corresponding intersection is
\(\Delta(J_S\setminus\{\hat0\})\). Because \(J_S\) is an ideal, its lower Möbius values are the ambient \(w(v)\), and hence
\[
\widetilde\chi\!\left(\Delta(J_S\setminus\{\hat0\})\right)
=-\sum_{v\in J_S}w(v)
=\mu_{J_S\cup\{*\}}(\hat0,*).
\]
Reduced Euler characteristic obeys the stated inclusion–exclusion formula, with value \(-1\) for the empty complex. Singleton terms vanish because they are cones. No product decomposition of the intersection ideals is needed or justified.

**The counting bound and matching fold.** The triangle inequality immediately gives \(E\le |P|S_{\rm low}\). Surjectivity gives \(|P|\le |V|\). For
\[
G(t)=\prod_{k\ge1}(1-t^k)^{-(k+1)},
\]
the elementary estimates
\[
\sum_{k\ge1}e^{-kv}\le v^{-1},
\qquad
\sum_{k\ge1}ke^{-kv}\le v^{-2}
\]
give
\[
\log G(e^{-u})\le \zeta(3)u^{-2}+\zeta(2)u^{-1}.
\]
Taking \(u=L^{-1/3}\) yields
\[
\log |V_{a,b}|
\le (1+\zeta(3))L^{2/3}+\zeta(2)L^{1/3}
<4L^{2/3}
\]
for \(L\ge1\), proving the claimed bound.

For Proposition 8, \(N(v)\subseteq N(w)\) implies that \(v,w\) are nonadjacent. After deleting \(N[w]\), the vertex \(v\) survives and is isolated. Matching at \(v\) annihilates that branch, leaving \(\Phi_{G-w}\). The underlying matching recurrence is valid: splitting faces by membership of \(w\) preserves acyclicity, and matched faces cancel in reduced Euler characteristic.

**NUMERICAL: methods and coverage.** I wrote new programs from the merging definition and did not read `author working folder` or reuse its code or artifacts. The computations used canonical multisets, distinct binary-merge endpoints, exact reachability, and integer Möbius recurrences. A separate recursive assignment algorithm checked comparability by packing blocks directly into target blocks.

The complete source/target/defect audit covered the union
\[
\begin{aligned}
\mathcal R={}&
\{(a,b)\in\mathbb N^2:2\le a+b\le20,\ a\le3\text{ or }b\le2\}\\
&\cup\{(a,b)\in\mathbb Z_{\ge1}^2:2a+3b\le40\}\\
&\cup\{(7,9),(8,9),(9,8),(9,9)\}.
\end{aligned}
\]
This contains **183 parameter pairs**. Singleton axis cases were also checked separately.

| Independent check | Exact coverage |
|---|---:|
| Full lower-fibre calculations in \(\mathcal R\) | 215,190 fibres \(q>\hat0\), including top |
| Boundary cases \(2\le a+b\le20,\ a\le3\) or \(b\le2\) | 123 pairs; 89,608 fibres |
| Positive mass-\(40\) sweep | All 120 pairs |
| Nonzero defects in \(\mathcal R\) | 361 entries in 22 parameter pairs |
| Unit deletion and reverse padding | All 361 nonzero entries, from 133 cores |
| Direct vector-packing comparisons | 65,539 ordered pairs, all totals \(1\le a+b\le8\) |
| Direct scalar-packing comparisons | 57,127 ordered pairs, all positive pairs \(a+b\le8\) |
| Unit-cancellation weight comparisons | 16,766 comparisons through total degree \(12\) |
| Terminal-core coefficients | All 91 coefficients of total degree at most \(12\), including the constant |
| Explicit boundary cone/closure audits | 2,011 fibres for positive pairs \(a+b\le10\) |
| Nontrivial closure-map checks | 3,600 elements and 10,905 merge edges |
| Inclusion–exclusion | All 25,502 fibres in 50 parameter cases; 123,852 nonempty subsets |
| Two-mark recurrence | 88 cases: \(0\le a\le10,\ 0\le d\le12-a\) |

The inclusion–exclusion cases were all positive pairs with \(a+b\le10\), together with \((8,5),(8,7),(7,7),(8,8),(9,9)\).

Every boundary case had \(e_q=0\) for every lower fibre and \(m(a,b)=\nu(a,b)\). Every case in \(\mathcal R\) satisfied the quotient correction identity and both proposed finite-range inequalities
\[
E(a,b)\le2^{a+b},\qquad K(a,b)\le2^{a+b}.
\]
Including the top fibre does not change either sum because its defect is zero.

**NUMERICAL: requested source values.** All entries below agree with lines 263–271.

| \(k\) | \(|V_{k,k}|\) | \(\nu(k,k)\) | \(S_{\rm low}(k,k)\) |
|---:|---:|---:|---:|
| 1 | 2 | \(-1\) | 2 |
| 2 | 9 | \(-1\) | 8 |
| 3 | 31 | \(-3\) | 28 |
| 4 | 109 | \(-8\) | 100 |
| 5 | 339 | \(-18\) | 364 |
| 6 | 1,043 | \(-4\) | 1,238 |
| 7 | 2,998 | 344 | 5,046 |
| 8 | 8,406 | 3,250 | 32,856 |
| 9 | 22,652 | 20,880 | 263,882 |

I also obtained
\[
\nu(6,7)=\nu(7,6)=-57.
\]
The complete positive range \(a+b\le13\) confirms that these are the first failures of
\[
(-1)^{a+b-1}\nu(a,b)\ge0.
\]
No value \(\nu(0,0)\) is needed; the empty partition’s weight \(1\) is the generating-function convention.

**NUMERICAL: nonzero defect checks.**

| \((a,b)\) | \(\nu(a,b)\) | \(m(a,b)\) | \(E(a,b)\) | \(K(a,b)\) |
|---|---:|---:|---:|---:|
| \((8,5)\) | 50 | 47 | 2 | 3 |
| \((9,5)\) | \(-75\) | \(-63\) | 6 | 12 |
| \((8,6)\) | 173 | 181 | 2 | 8 |
| \((7,7)\) | 344 | 343 | 1 | 1 |
| \((8,7)\) | \(-1,018\) | \(-1,016\) | 14 | 32 |
| \((8,8)\) | 3,250 | 3,193 | 43 | 109 |
| \((9,9)\) | 20,880 | 19,671 | 416 | 2,265 |
| \((11,5)\) | \(-82\) | \(-22\) | 18 | 64 |
| \((12,5)\) | \(-120\) | \(-231\) | 28 | 123 |

The intersection calculations specifically reproduced:

| Parameters and target | Intersection contributions | Result |
|---|---|---:|
| \((8,5)\), \(q=(7,11,13)\) | Two singleton terms \(0\); pair-intersection value \(1\) | \(e_q=-1\) |
| \((8,5)\), \(q=(15,16)\) | Three singleton terms \(0\); one pair value \(-1\); all other terms \(0\) | \(e_q=1\) |
| \((8,7)\), \(q=(18,19)\) | Three singleton terms \(0\); one pair value \(4\); all other terms \(0\) | \(e_q=-4\) |

Thus the numerical witnesses in lines 439–440 and 526–529 are confirmed, including \(|e_q|>|F_q|\) at \((8,7)\).

**NUMERICAL: the matching-polynomial limitation.** The reported polynomial
\[
2t^2+126t^3+1546t^4+8278t^5
+20013t^6+21568t^7+8429t^8
\]
does satisfy
\[
\Phi(1)=59{,}962>59{,}049=3^{10},
\qquad -\Phi(-1)=-18.
\]
These arithmetic checks do not establish that the polynomial comes from the reported seed-zero run. The report does not fully specify vertex ordering, tie-breaking, and random-number consumption, and the implementation directory was excluded from this audit. I therefore leave that particular run **NOT INDEPENDENTLY REPRODUCED**.

The claimed failure of a pivot-independent base-three bound was nevertheless independently reproduced. On the 279-vertex incomparability graph for \((5,5)\), I used this deterministic policy:

1. Order proper scalar partitions by decreasing number of parts, then lexicographically.
2. Match an isolated vertex whenever one exists.
3. Otherwise choose a minimum-degree pivot, breaking ties by that order.
4. Branch on its minimum-degree neighbour, using the same tie-breaking.

The resulting polynomial was
\[
4t^2+385t^3+4585t^4+21274t^5
+45375t^6+44400t^7+16113t^8,
\]
with
\[
\Phi(1)=132{,}136>3^{10},
\qquad -\Phi(-1)=-18.
\]
This verifies the existence of bad pivot choices. It makes no claim about optimal choices.

**What was not verified.** I did not reproduce the complete mass-\(60\) sweep, all 365 source-grid entries, the diagonal values beyond \(k=9\), the largest defect \(27{,}101\), or the full matching-policy sweep and its minimality claims. The best-count polynomial with value \(164\) was not reconstructed. No finite check here proves a uniform exponential bound.

For the limited attribution check, I read Hersh–Kleinberg’s paper: §2 explicitly contains the one-colour four-element obstruction to ordinary block multiplicativity. [Hersh–Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*](https://pages.uoregon.edu/plhersh/muquestions.pdf) Direct access to the OEIS entry failed. These accesses occurred on 2026-12-07 JST. I did not perform a comprehensive arXiv, trureturing, or Left to Solve priority search, and make no novelty claim.

The independent programs and result records remain in the assigned working folder, principally `independent.py`, `verify_structures.py`, `matching.py`, `extended_results.json`, `extended_nonzero.json`, `structural_results.json`, and `summary.json`. The final consistency checks exited successfully. `nice -n 15` was refused; computation continued using the request’s explicit fallback. No Lean process was run, neither prohibited location was read, and no answer file or outward publication was written.