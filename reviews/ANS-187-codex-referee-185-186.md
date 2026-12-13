> **Editorial note (2026-12-13).** Referee report on ANS-185 and ANS-186 by a separate OpenAI Codex run (an AI system), published as written; its programs were written without reading the authors' (`scripts/clean-shapes-and-doubling/referee-187/`; large intermediate poset files omitted). Note its stated limitations: no plain boundary-matrix computation at (8,4), and the tables for (a,4), 12 ≤ a ≤ 17, not reproduced. No human has checked this report. No novelty is claimed.

| Claim | Verdict | Basis and qualifications |
|---|---|---|
| **A1:** corrected conjecture \(K'\) and one-colour exception | **ESTABLISHED** | **PROVED:** the one-colour exception and the correction are valid. \(K'\) itself remains a conjecture. |
| **A2:** four three-colour wedge types | **ESTABLISHED** | **COMPUTER-ASSISTED:** independent integral boundary-matrix calculations and independent fundamental-group certificates establish the multiplicities \(16,31,72,190\). |
| **A3:** coatom-attachment criterion | **ESTABLISHED WITH CORRECTIONS** | Require \(\hat0<t<\hat1\). Without this qualification, the two-element bounded poset is a counterexample. All intended obstruction applications satisfy the repaired hypothesis. |
| **A4:** every \((a,4)\), \(a\ge4\), is non-clean; rational non-top homology for \(a\ge5\) | **ESTABLISHED, with COMPUTER-ASSISTED inputs** | The Euler-characteristic argument and sign analysis are correct. A new \(a=18\) certificate independently proves the required obstruction. The infinite sign theorem uses the separately refereed **source** fourth-row identity, not the qualified scalar degree-\(108\) identity. Some earlier finite computations remain inherited inputs, as specified below. |
| **A5:** propagation of bad links and non-Cohen–Macaulayness | **ESTABLISHED** | **PROVED**, using exact base homology independently confirmed here. This does not establish propagation of global non-cleanliness. |
| **B1:** three objects and failure at \(\mu=(3)\) | **ESTABLISHED** | **PROVED:** vertex orbits and chain orbits are correctly distinguished; the displayed counterexample works. |
| **B2:** involution formula and character | **ESTABLISHED** | **PROVED**, using the pointed matching and the partition-lattice character theorem. |
| **B3:** transfer and correction complex | **ESTABLISHED** | **PROVED**, including fixed cells, integral \(2\)-torsion restrictions, and the correction-complex exact sequence. |
| **B4:** double detachment, deletion and exact sequence (24) | **ESTABLISHED WITH CORRECTIONS** | **PROVED for \(|\mu|\ge2\)**, as §4 explicitly assumes. The unrestricted opening summary needs that hypothesis. Actual integral connecting matrices were independently computed in 19 cases. |
| **B5:** specialization to \((a,2)\) | **ESTABLISHED** | **PROVED for \(a\ge2\)** using the existing clean-family theorem; independently checked through \(a=7\), with the smaller endpoints handled separately. |

I am an AI system. No human has checked this answer.

Line references marked **A** refer to `ANS-185-codex-clean-shapes-classification.md`; references marked **B** refer to `ANS-186-codex-doubling-simple-colour.md`.

**Scope and independence.** No program in the REQ-185 or REQ-186 work folders was read or reused. The computational implementations below were written from scratch. Principal arguments were reconstructed independently, but some statement extracts included adjacent justification; complete line-by-line blind independence of the mathematical reading was therefore not achieved.

**Computational limitation.** Exact integral homology was obtained for every requested shape. However, the strict request for a complete *plain simplicial boundary-matrix* computation at \((8,4)\) remains unmet: that result was obtained using independently implemented filtered integer chain reductions. An exploratory plain computation at \((7,4)\) exceeded the requested memory limit before this was detected. These execution failures are reported explicitly below.

**Meaning of the labels.** **PROVED** denotes an argument supplied here or an explicitly identified established theorem. **COMPUTER-ASSISTED** denotes exact finite arithmetic, with its checked range stated. No floating-point **NUMERICAL** observation is used to establish a mathematical verdict.

---

**A1–A5: proof audit**

| Source lines | Assessment |
|---|---|
| A22–26 | **CORRECT.** The definition of integral cleanliness is coherent; top integral homology is free because there are no chains above the top dimension. |
| A32–40 | **CORRECT.** The proper part for one colour is a cone when \(a\ge3\); \(a=2\) is the augmented empty-complex endpoint. |
| A42–46 | **CORRECT as a conjecture formulation.** Excluding one-part shapes repairs the stated omission. It does not prove the negative half of \(K'\). |
| A69–89 | **CORRECT, COMPUTER-ASSISTED.** Both the integral homology and the additional simple-connectivity requirement were independently verified. |
| A144–165 | **WRONG without an endpoint qualification; fully repairable.** Require \(\hat0<t<\hat1\). The repaired cone-attachment argument is correct. |
| A169–173 | **CORRECT under the repaired hypothesis.** Nonzero kernels and cokernels give exactly the stated consequences. |
| A177–193 | **CORRECT.** Singleton cancellation gives the interval isomorphism. Require \(|\mu|\ge2\) when applying the coatom-attachment theorem. |
| A301–318 | **COMPUTER-ASSISTED input.** Independently reproduced here for \(4\le a\le11\). The complete integral groups for \(12\le a\le17\) were not independently reproduced in this run. |
| A324–346 | **CORRECT.** The Boolean path map preserves rank, and the comb-coefficient recurrence has the correct sign. |
| A348–368 | **CORRECT conclusion, independently certified.** A new minor replaces the author's particular minor; \(\nu(18,4)=-72\) was also independently computed. |
| A374–405 | **CORRECT source identification.** The degree-\(52/57\) source identity is separate from the degree-\(103/108\) scalar identity. Its universal verification is computer-assisted. |
| A421–504 | **CORRECT.** Root isolation, amplitudes, contour bound, threshold and finite signs were independently checked exactly. |
| A506–510 | **CORRECT.** The wrong sign forces rational homology below the top dimension. |
| A518–540 | **CORRECT.** Singleton cancellation realizes the obstruction as a link; the integral torsion gives the required \(\mathbb F_2\)-homology obstruction. |
| A542–573 | **CORRECT.** Bad links do not imply bad global homology. The containment reduction is valid, and the stated global-monotonicity gap remains open. |
| A592–615 | **CORRECT mathematical reduction method.** Same-label unit cancellations preserve the lower-ideal complexes needed for subsequent attachments. Smith factors determine integral torsion as stated. |

**A1: the one-colour exception — PROVED.**

For \(a\ge3\), every non-bottom integer partition has a block of size at least two. Assign the block \(2\) of
\[
2\mid1^{a-2}
\]
to such a block and distribute the singleton blocks appropriately. This proves that \(2\mid1^{a-2}\) is below every element of the proper part. Thus the proper-part order complex is a cone.

For \(a=2\), the proper part is empty and has
\[
\widetilde H_{-1}=\mathbb Z.
\]
This is its top degree, so it is clean under the stated convention.

Consequently, A44 is an appropriate corrected conjecture for shapes with at least two parts, all at least two. The general negative half is **NOT ESTABLISHED**.

**A2: integral homology and simple connectivity — COMPUTER-ASSISTED.**

The following computations used ordinary alternating simplicial boundary matrices after independently verified beat-point deletions. All unlisted reduced integral homology groups vanish.

| Shape | Vertices after beat deletions | Nonempty simplices | Nonzero reduced integral homology | Non-tree edge generators eliminated |
|---|---:|---:|---|---:|
| \((2,2,2)\) | 58 | 1,667 | \(\widetilde H_3=\mathbb Z^{16}\) | 334 |
| \((3,2,2)\) | 116 | 16,942 | \(\widetilde H_4=\mathbb Z^{31}\) | 1,288 |
| \((3,3,2)\) | 245 | 228,789 | \(\widetilde H_5=\mathbb Z^{72}\) | 4,955 |
| \((3,3,3)\) | 541 | 3,889,547 | \(\widetilde H_6=\mathbb Z^{190}\) | 19,322 |

Every one-skeleton was connected. After choosing a spanning tree, the verification repeatedly used a triangle whose other two edge generators were already trivial to prove the remaining edge generator trivial. Every non-tree edge was eliminated. A separate replay checked the tree and each triangle relation.

This establishes \(\pi_1=0\), not merely \(H_1=0\).

**PROVED implication.** If a simply connected finite complex has reduced integral homology only in degree \(d\ge2\), successive Hurewicz applications imply that it is \((d-1)\)-connected. Maps representing a basis of \(H_d\) give a homology equivalence
\[
\bigvee^{\operatorname{rank}H_d}S^d\longrightarrow X.
\]
The simply connected homological Whitehead theorem makes this a homotopy equivalence. Thus all four wedge claims follow.

**A3: endpoint counterexample and complete repair — PROVED.**

A144 says only:

> “Let \(P\) be a finite bounded poset and \(t\) a coatom.”

Under the usual definition, take \(P=\{\hat0<\hat1\}\), with coatom \(t=\hat0\). Then \(X=D=L=\varnothing\). The map
\[
i_{-1}:\widetilde H_{-1}(L)\longrightarrow\widetilde H_{-1}(D)
\]
is the identity of \(\mathbb Z\). Formula (1) would incorrectly force \(\widetilde H_{-1}(X)=0\). The union at A152 also incorrectly inserts the forbidden bottom vertex.

Replace the hypothesis by
\[
\boxed{\hat0<t<\hat1,\qquad t\text{ a coatom}.}
\]

Every simplex containing \(t\) then consists of \(t\) above a chain in \((\hat0,t)\), so
\[
X=D\cup(t*L),\qquad D\cap(t*L)=L.
\]
The augmented relative chain complex is the suspension of \(\widetilde C_*(L)\). Its exact sequence gives
\[
\widetilde H_j(L)\xrightarrow{i_j}\widetilde H_j(D)
\longrightarrow\widetilde H_j(X)
\longrightarrow\widetilde H_{j-1}(L)\xrightarrow{i_{j-1}}
\widetilde H_{j-1}(D).
\]
Taking images and kernels yields
\[
0\longrightarrow\operatorname{coker}i_j
\longrightarrow\widetilde H_j(X)
\longrightarrow\ker i_{j-1}\longrightarrow0.
\]
No splitting is asserted or generally justified.

For A177–193, deleting one singleton \(e_i\) is well defined on multisets. In a grouping producing a target singleton \(e_i\), its source must be a singleton \(e_i\). Cancelling that source–target pair proves order reflection, while appending it proves order preservation. Hence
\[
[\hat0,\{\mu,e_i\}]\cong V_\mu.
\]
The attachment application requires \(|\mu|\ge2\); every intended obstruction application satisfies this.

**A4: which fourth-row identity is actually used**

The repeated notation \(F_4\) conceals two different functions.

| Object | Reduced degrees | Provenance and status |
|---|---:|---|
| Scalar row \(m(a,4)\) | \(103/108\) | README line 402, lines 502–503 and 665–666 retain ANS-101's qualification that the relevant degree-\(108\) certificate was not independently reproduced. |
| Source row \(\nu(a,4)=\mu(V_{(a,4)})\) | \(52/57\) | ANS-119 (17), separately accepted in ANS-167, Document 2. This is the function used at A374–405. Its identity is computer-assisted. |

The source-row dependency chain is:

1. **PROVED:** the upper-set subtraction recurrence, ANS-119 lines 81–126.
2. **PROVED:** the homogeneous inverse and finite-word scan, ANS-119 lines 137–160. The earlier referee accepted this mechanism; its status is separate from the scalar fourth-row certificate.
3. **PROVED:** the one-core and two-core formulas and the unequal-tag three-core formula (18). After a strict merge of four tag-one cores, the three-core tags are \((1,1,2)\), so this directly proved formula is the relevant one. The scalar-derived source row-three formula (16) is not needed.
4. **COMPUTER-ASSISTED:** the all-parameter chamber mechanism, denominator bound and finite coefficient verification for the source row.

ANS-167 lines 198–211 report an independent transfer checking all 106 coefficients \(0\le a\le105\), together with the symbolic mechanism and degree bound. The argument is not ordinary interpolation: after clearing the proved common denominator, the difference is a polynomial of degree at most 105. Agreement of its first 106 coefficients therefore proves that it is zero.

In this review I independently checked:

- the 256 chamber data entries and 304 terms at all 1,296 specified parameter samples;
- the gap-state sets of sizes \(1,2,5,14\) and their determinants;
- maximum baseline cost plus numerator degree \(40\);
- common-denominator degree \(72\);
- cleared-numerator degree bound \(105\);
- the required polynomial divisibility;
- the source coefficients for \(0\le a\le24\), using a fresh recurrence.

I did **not** regenerate the full universal chamber classification or independently repeat all 106 coefficient checks. Acceptance of the universal identity retains the earlier audited symbolic certificate and ANS-167's finite verification. The 1,296 samples alone would not establish it.

The public inventory `proofs/results_2026-12-12g.md`, lines 71–79, records the separate source result and explicitly says its certificate files are not included in the public repository. That is a reproducibility limitation.

**Answer to the requested dependency question:** the sign statement for \(a\ge19\) is **not conditional on the scalar degree-\(108\) identity**. It is an established computer-assisted consequence of the separately refereed source identity. There is no remaining conjectural scalar input in that dependency chain. It should not be described as a certificate-free hand proof.

**A4: independent finite homology**

The following are exact **COMPUTER-ASSISTED** results from this run. Every unlisted reduced integral homology group vanishes.

| \(a\) | \(\widetilde H_a(X_{(a,4)};\mathbb Z)\) | \(\widetilde H_{a+1}(X_{(a,4)};\mathbb Z)\) | Independent method completed |
|---:|---|---|---|
| 4 | \(\mathbb Z/2\) | \(\mathbb Z^8\) | Plain boundaries and filtered integer complex |
| 5 | \(\mathbb Z\) | \(\mathbb Z^{14}\) | Plain boundaries and filtered integer complex |
| 6 | \(\mathbb Z^2\) | \(\mathbb Z^{24}\) | Plain boundaries and filtered integer complex |
| 7 | \(\mathbb Z^3\) | \(\mathbb Z^{40}\) | Plain boundaries and filtered integer complex; plain run exceeded memory limit |
| 8 | \(\mathbb Z^4\oplus(\mathbb Z/2)^2\) | \(\mathbb Z^{64}\) | Filtered integer complex |
| 9 | \(\mathbb Z^{10}\) | \(\mathbb Z^{101}\) | Filtered integer complex |
| 10 | \(\mathbb Z^{22}\oplus(\mathbb Z/2)^2\) | \(\mathbb Z^{156}\) | Filtered integer complex |
| 11 | \(\mathbb Z^{56}\) | \(\mathbb Z^{236}\) | Filtered integer complex |

The full integral table for \(12\le a\le17\) was not independently reproduced. An additional independent cycle witness proves the rational obstruction at \(a=17\): it gives top rank at least \(280\), whereas \(|\nu(17,4)|=279\).

Thus the all-\(a\) verdict retains A301–318's finite exact computations for \(12\le a\le16\) as computer-assisted inputs. It is not a theorem derived solely from the newly completed computations in this run.

**A4: a new certificate at \(a=18\)**

**PROVED construction.** A subset of the edges of a path on 22 coloured vertices gives a component partition with exactly \(22-|S|\) blocks. The Boolean-lattice map is therefore order preserving and rank preserving. Pushing its oriented proper-part fundamental cycle forward gives an integral 19-cycle.

A comb partition has exactly one nonsingleton block. An edge prefix mapping to it must consequently form an interval of the path. For an interval of \(m\) vertices, its last added edge is either the leftmost or the rightmost edge. Adding the leftmost edge last creates \(m-2\) inversions; adding the rightmost creates none. Hence the recurrence at A335–346 is correct:
\[
D_{\ell,r}=(-1)^{m-2}D_{\ell+1,r}+D_{\ell,r-1},
\]
subject to the specified colour-count conditions and the \(m=2\) initial value.

**COMPUTER-ASSISTED certificate.** Independently generated paths and comb chains produced a new \(110\times110\) minor satisfying
\[
\det M\equiv321953\pmod{1000003}.
\]
This is not the author's minor with residue \(4356\); that particular minor was not replayed.

A second coefficient implementation rebuilt all 12,100 entries by noncommutative word expansion. Starting with the unordered-pair polynomial, adjoining the next comb letter \(c_m\) replaces \(E\) by
\[
E\,c_m+(-1)^{m-2}c_mE.
\]
It reproduced the determinant. A small-case check also compared the interval recurrence with all \(5,040\) edge permutations of one \((4,4)\) path.

A fresh definition-based source recurrence independently gave
\[
\nu(18,4)=-72.
\]
It did not use the universal rational-function identity.

There are no 20-dimensional simplices, so the independent 19-cycles are independent in homology:
\[
\beta_{19}\ge110.
\]
Consequently,
\[
-72=-\beta_{19}+\sum_{i<19}(-1)^i\beta_i
\]
implies
\[
\boxed{\sum_{i<19}\beta_i\ge38.}
\]
This independently establishes the required \(a=18\) rational obstruction.

**A4: sign proof and the Euler-characteristic implication**

Let \(P,B,J\) be the polynomials printed at A384–402, and put
\[
H(y)=F_4(-y),\qquad h_a=(-1)^a\nu(a,4).
\]

**COMPUTER-ASSISTED exact algebra.** Rational endpoint evaluation verified a sign change in each of the seven printed, disjoint root intervals of \(J\). Since \(\deg J=7\), these account for all roots and establish their simplicity. The small positive root satisfies
\[
\frac{141312132607}{10^{12}}
<\rho<
\frac{141312132608}{10^{12}}
<\frac17.
\]

The polynomial congruence
\[
A(x)\equiv P(x)B(x)^{-1}\pmod{J(x^4)},\qquad \deg A<28,
\]
was checked exactly. Writing \(A(x)=\sum_{r=0}^3x^rA_r(x^4)\), rational interval arithmetic independently reproduced
\[
c_r=-\frac{(-1)^rA_r(\rho)}{\rho J'(\rho)}
\]
in the intervals
\[
(0.2649,0.2650),\quad
(0.4630,0.4631),\quad
(0.7342,0.7343),\quad
(1.2704,1.2706).
\]
In particular, every \(c_r>1/10\).

**PROVED contour bound, with exact finite arithmetic.** Put \(R=2/3\). For each isolating interval \(I\) of a root of \(J\), let \(\delta_I\) be the distance from \(R^4\) to the interval of absolute values \(|I|\). All these distances are positive. Since \(J\) is monic,
\[
|J(y^4)|\ge\prod_I\delta_I\qquad(|y|=R).
\]
Also,
\[
|B(-y)|\ge
(1-R)^5(1-R^4)
(1-R^2-R^4)^2
(1-3R^4-R^8-R^{12}).
\]
Together with \(\sum_i|P_i|R^i\), these give an exact rational upper bound strictly below \(459783\), and hence below \(10^8\).

The four dominant residues therefore give
\[
h_{4k+r}=c_r\rho^{-k}+E_{4k+r},
\qquad
|E_{4k+r}|<10^8R^{-4k-r}.
\]
The exact inequality
\[
\frac1{10}R^3\left(\frac{112}{81}\right)^{100}>10^8,
\qquad
\frac{R^4}{\rho}>\frac{112}{81},
\]
proves positivity for \(k\ge100\). The remaining coefficients were checked exactly; this run checked the larger range \(19\le a\le1000\). In particular,
\[
\nu(19,4)=-698,\qquad
\nu(20,4)=1470,\qquad
\nu(21,4)=-4105.
\]
Thus
\[
\boxed{(-1)^a\nu(a,4)>0\quad(a\ge19).}
\]

Finally, \(X_{(a,4)}\) has dimension \(a+1\) and reduced Euler characteristic \(\nu(a,4)\). If its reduced rational homology were concentrated in top degree, then
\[
(-1)^a\nu(a,4)=-\beta_{a+1}\le0,
\]
contradicting strict positivity. This proves the non-top rational conclusion. It requires neither simple connectivity nor a wedge theorem.

**A5: propagation to links — PROVED.**

Suppose \(\mu\) is contained coordinatewise in \(\lambda\), and let \(E\) consist of the extra singleton elements. Repeated singleton cancellation gives
\[
[\hat0,\{\mu\}\uplus E]\cong V_\mu.
\]

For \(\lambda\ne\mu\), extend \(t=\{\mu\}\uplus E\) by consecutive covers to a coatom. The link of that face is the join of the open intervals between consecutive selected elements, together with the initial and final intervals. All factors except \((\hat0,t)\) are empty. Hence the link is exactly \(X_\mu\).

The face has \(|\lambda|-|\mu|\) vertices, so the required link dimension is
\[
(|\lambda|-3)-(|\lambda|-|\mu|)=|\mu|-3,
\]
as it should be. For \(\lambda=\mu\), use the empty face.

Independent integral computations give
\[
\widetilde H_4(X_{(4,4)})=\mathbb Z/2,
\]
\[
\widetilde H_4(X_{(4,2,2)})=(\mathbb Z/2)^2,
\qquad
\widetilde H_4(X_{(2,2,2,2)})=(\mathbb Z/2)^6.
\]
All three complexes have top dimension five. The universal coefficient injection
\[
\widetilde H_4(X;\mathbb Z)\otimes\mathbb F_2
\hookrightarrow\widetilde H_4(X;\mathbb F_2)
\]
makes each a bad Cohen–Macaulay link over \(\mathbb F_2\).

Therefore every containing shape is non-Cohen–Macaulay over \(\mathbb F_2\). The example \((4,4,1)\), whose global complex is a wedge of top spheres, correctly shows why this does not prove global non-cleanliness.

---

**B1–B5: proof audit**

| Source lines | Assessment |
|---|---|
| B30–54 | **CORRECT.** Recolouring fibres are exactly the stated involution orbits. Comparisons and entire chains lift successively. |
| B60–91 | **CORRECT.** Both chains and the asserted edge obstruction exist; their chain orbits differ. |
| B95–109 | **CORRECT.** The all-simple case has unique chain lifts modulo swapping. With another simple colour, the equivariant matching descends and the comparison identifies critical coordinates. |
| B127–145 | **CORRECT.** Boolean path cycles have the claimed critical-chain coordinates and form an integral basis. |
| B149–182 | **CORRECT.** Branch reversal and occurrence shuffles give the stated signs, including cancellation between equal words. |
| B186–230 | **CORRECT.** Character averaging gives the stated trace; the fixed-subposet Lefschetz check has the correct sign. |
| B236–276 | **CORRECT.** The norm transfer works with fixed cells and proves the integral assertions. |
| B278–286 | **CORRECT.** The example distinguishes homology coinvariants from quotient-space homology. |
| B291–350 | **CORRECT.** The correction complex, its basis, exact sequences and Euler correction are valid. |
| B363–377 | **CORRECT.** The least-block single-detachment rule is not monotone. |
| B381–427 | **CORRECT for \(m\ge2\).** Simultaneous detachment and the complete exceptional list give the contractible deletion. |
| B432–476 | **CORRECT.** Cone attachment gives (20) and (21), including the augmented empty-link cases. |
| B480–515 | **CORRECT.** The together-marked contribution is cancelled by a genuine homotopy equivalence. |
| B519–549 | **CORRECT.** The pair exact sequence gives (24), with actual inclusion-induced attaching maps. |
| B551–578 | **CORRECT.** Upper intervals remain vector-multiset coarsening posets; the special \(c_{ii}\)-identification is valid. |
| B582–618 | **CORRECT.** The specialization and splitting follow from the existing \((a,2)\) theorem. |
| B9 versus B357 | **CORRECTION REQUIRED.** The unrestricted summary must retain \(m=|\mu|\ge2\). |

**B1: comparison maps and the counterexample — PROVED.**

Recolouring \(x,y\) as one colour preserves block count. If they lie together, or lie in separate blocks with identical unmarked contents, there is one lift. Otherwise there are two lifts exchanged by \(\tau\). A grouping realizing a coarsening can be labelled with the two marked occurrences. Thus
\[
P/\langle\tau\rangle\cong Q
\]
as orbit posets.

This does not identify chain orbits with chains of vertex orbits. At \(\mu=(3)\), put
\[
u=ax\mid a\mid a\mid y,\qquad
v=ax\mid ay\mid a,\qquad
w=aax\mid ay.
\]
Both
\[
u<v<w,\qquad u<v<\tau w
\]
exist and have the same recoloured image. They cannot be in the same orbit because \(\tau u\ne u\). The edges \(u<w\) and \(u<\tau w\) give the same obstruction.

For the positive simple-colour case, choose an unmarked simple colour as the distinguished element. The pointed matching is equivariant. Its matched pairs have equal stabilizers because the added vertex is equivariantly determined. A directed cycle in the quotient matching would lift, after repeating translates, to a directed cycle upstairs. Thus the quotient matching is acyclic.

Critical words contain separate \(x,y\), so they occur in free pairs. Recolouring identifies exactly those pairs. A non-comb chain cannot recolour to a distinguished-root comb: a nontrivial block away from the distinguished root remains nontrivial. Hence the comparison induces the claimed integral homology isomorphism. For dimension at least two, the wedge descriptions give a homotopy equivalence. The smaller cases are already all-simple and cellwise isomorphic.

**B2: basis, action and trace — PROVED.**

The image of an oriented Boolean path sphere is an integral cycle. A path-edge ordering produces a distinguished-root comb only by successively extending the root component. Its critical coordinates are therefore \(1\) on its own word and \(0\) on the other critical words.

The pointed acyclic matching eliminates pairs with incidence coefficient \(\pm1\). Since there are no cells above top degree, top cycles are determined integrally by their remaining critical coordinates. This establishes the basis \(z_w\).

Write \(w=uyv\) and \(k=|u|+1\). After swapping \(x,y\), the new root has branches with outward orders
\[
\operatorname{rev}(u)y,\qquad v.
\]
Reversing the first \(k\) edges contributes \((-1)^{k(k-1)/2}\); interleaving the branches contributes the occurrence-shuffle sign. Thus
\[
\tau z_{uyv}
=
(-1)^{k(k-1)/2}
\sum_{\sigma\in\operatorname{Sh}(\operatorname{rev}(u)y,v)}
\operatorname{sgn}(\sigma)z_\sigma.
\]
Equal output words must be combined with their signs.

For the character, let \(G=\prod_iS_{\mu_i}\). Recolouring the labelled path basis gives the asserted integral coinvariant identification; this is a basis-specific argument, not an assertion that integral homology generally commutes with coinvariants.

The partition-lattice character vanishes outside uniform cycle types. Averaging it over \(g(xy)\), \(g\in G\), leaves only type \(2^{m/2+1}\). Such permutations exist exactly when all \(\mu_i\) are even. If \(m=2h\), their character is \((-1)^h2^hh!\), and their number is
\[
\prod_i\frac{\mu_i!}{2^{\mu_i/2}(\mu_i/2)!}.
\]
Division by \(|G|\) gives
\[
t=
\begin{cases}
0,&\text{some }\mu_i\text{ is odd},\\[1mm]
(-1)^{m/2}\dfrac{(m/2)!}{\prod_i(\mu_i/2)!},
&\text{all }\mu_i\text{ are even}.
\end{cases}
\]
Therefore \(N_\pm=(N\pm t)/2\). The character input is supported by Stanley's Lemma 7.2 and Theorem 7.3. [Stanley, *Some Aspects of Groups Acting on Finite Posets*](https://math.mit.edu/~rstan/pubs/pubfiles/50.pdf)

**B3: transfer and correction complex — PROVED.**

Order-preserving actions have no inversions on chains. Consequently
\[
\widetilde C_*(Y;\mathbb Z)
=\widetilde C_*(X;\mathbb Z)_{C_2}.
\]
The norm map
\[
T[c]=c+\tau c
\]
is well defined even for fixed cells, where it equals \(2c\). It satisfies
\[
\pi T=2,\qquad T\pi=1+\tau.
\]
Exactness of rational coinvariants gives top rational rank \(N_+\) and no lower rational homology. Integrally, the top group is free, while the transfer identities imply
\[
2\widetilde H_i(Y;\mathbb Z)=0\qquad(i<d).
\]

The cellular map \(\phi_\#\) is surjective by chain lifting. For every target chain, differences between its lift orbits and one reference lift form an integral basis of its kernel. Therefore
\[
0\to K_*\to\widetilde C_*(Y)\to\widetilde C_*(Z)\to0
\]
is exact, with
\[
\operatorname{rank}K_j=\sum_{\dim c=j}(\ell(c)-1),
\qquad K_{-1}=K_0=0.
\]
Its homology sequence gives B(15)–(16), and Euler-characteristic additivity gives
\[
\mu_Q(\hat0,\hat1)=(-1)^dN_+-\chi(K).
\]
The correction is essential; it is not discarded by transfer.

**B4: double detachment and the attaching map — PROVED.**

Retain \(m=|\mu|\ge2\). Removing all marked contents, keeping nonzero residual blocks and adjoining two singleton marks defines a descending idempotent \(d_2\). A witnessing grouping induces a grouping of residual blocks, proving monotonicity.

The fibre over the bottom consists precisely of:

- \(\alpha\): merge \(x,x\);
- \(a_i\): merge \(x,a_i\);
- \(t_i\): form \(xxa_i\);
- \(c_{ij}\): form \(xa_i,xa_j\), with the stated multiplicity conditions.

Indeed, a residual block must be one original unmarked unit. A block with both marks therefore contains at most one such unit; each separately marked block contains at most one.

After deleting this exceptional fibre, the image of \(d_2\) has proper maximum
\[
q_0=x\mid x\mid\Bigl(\sum_i\mu_i a_i\Bigr).
\]
Thus
\[
\operatorname{id}_{D_0}\ge d_2\le\operatorname{const}_{q_0},
\]
and \(\Delta(D_0)\) is contractible.

In \(D_1=\bar Q\setminus\{\alpha,a_i\}\), the remaining exceptional vertices \(t_i,c_{ij}\) are minimal, and their upper links lie in \(D_0\). Attaching their cones gives
\[
\Delta(D_1)\simeq
\bigvee_i\Sigma L_{t_i}\vee
\bigvee_{i\le j}\Sigma L_{c_{ij}}.
\]
Each \(t_i\)-link is pointed, and the sum of its sphere multiplicities is
\[
\sum_i\frac{(m-1)!}{(\mu_i-1)!\prod_{j\ne i}\mu_j!}
=\frac{m!}{\prod_i\mu_i!}=M.
\]
This proves (21).

For the cancellation, inside \(L_\alpha\) regard \(xx\) as the unique distinguished initial block. Its pointed deletion
\[
J=L_\alpha\setminus\{t_i\}
\]
is nonempty and contractible. Nonemptiness follows from
\[
xx\mid\Bigl(\sum_i\mu_i a_i\Bigr)\in J.
\]

Let \(C\subseteq\Delta(B)\) be the subcomplex obtained by omitting all \(c_{ij}\)-vertices. Collapsing \(\Delta(D_0)\) identifies the remaining attaching map with
\[
L_\alpha\longrightarrow L_\alpha/J
\cong\bigvee_i\Sigma L_{t_i}.
\]
This quotient is a homotopy equivalence because \(J\) is a nonempty contractible CW subcomplex. Its mapping cone is contractible, so \(C\) is contractible. Therefore
\[
\Delta(B)/C\cong\bigvee_{i\le j}\Sigma L_{c_{ij}},
\]
and the quotient map is a homotopy equivalence. This supplies a concrete version of (22).

Finally, every chain outside \(B\) contains exactly one removed mixed atom. Hence
\[
Z/\Delta(B)\cong\bigvee_i\Sigma L_{a_i}.
\]
The pair exact sequence becomes
\[
\begin{aligned}
\cdots\longrightarrow&
\bigoplus_{i\le j}\widetilde H_{k-1}(L_{c_{ij}})
\longrightarrow\widetilde H_k(Z)\\
\longrightarrow&
\bigoplus_i\widetilde H_{k-1}(L_{a_i})
\xrightarrow{\partial}
\bigoplus_{i\le j}\widetilde H_{k-2}(L_{c_{ij}})
\longrightarrow\widetilde H_{k-1}(Z)
\longrightarrow\cdots .
\end{aligned}
\]
Up to the conventional global sign, \(\partial\) is induced by the inclusions \(L_{a_i}\hookrightarrow B\), followed by the quotient identification above.

The correction to B9 is necessary: at \(m=1\), the stated \(D_0\) is empty, not contractible. The separate endpoint calculations below do not extend that contractibility proof to \(m=1\).

For (26), every block above \(c_{ii}\) has its \(i\)-coordinate at least its marked coordinate. Subtracting the marked coordinate from coordinate \(i\) is therefore nonnegative on every such block, invertible, and compatible with coarsening. This proves
\[
[c_{ii},\hat1]\cong V_{(\mu-2e_i,2)}.
\]

**B5: specialization — PROVED.**

For \(a\ge2\), there is one mixed atom and one split rank-two element, so
\[
\Delta(B)\simeq\Sigma\Delta(\bar V_{(a-2,2)}).
\]
Using the previously established \((a,2)\) theorem, (24) gives
\[
0\to\mathbb Z^{b_a}
\to\widetilde H_{a-2}(L_{a_1};\mathbb Z)
\to\mathbb Z^{b_{a-2}}\to0.
\]
The right group is free, so this splits as an abelian-group extension:
\[
\widetilde H_{a-2}(L_{a_1};\mathbb Z)
\cong\mathbb Z^{b_a+b_{a-2}}.
\]
All other reduced homology vanishes. At \(a=2\), the empty \(c_{11}\)-link has \(\widetilde H_{-1}=\mathbb Z\), explaining \(b_0=1\).

This verifies the use of the existing theorem and generating function; it is not an independent all-\(a\) proof of them.

---

**Independent tests of (24): groups, torsion and actual connecting maps**

All entries in this section are **COMPUTER-ASSISTED, exact over \(\mathbb Z\)**.

Every original proper-part chain was enumerated for these tests, without beat-point reduction or the proposed detachment recurrence. The ordinary augmented boundary was constructed directly.

The connecting map was also constructed directly. Split the chain complex into \(C(B)\) and the relative generators. A relative chain starts with one removed mixed atom. Deleting that atom gives its literal attaching term in \(B\). Integral chain contractions of \(B\), followed by the corresponding contractions of the relative complex, transport these terms to homology bases. The surviving off-diagonal matrix is the connecting map. Its Smith factors were not inferred from the homology of \(Z\).

In each row below, all \(a_i\)-links have free homology only in degree \(d-1\), and all \(c_{ij}\)-links only in degree \(d-2\). Let their summed ranks be \(U,C\). The displayed map is
\[
\partial:\mathbb Z^U\longrightarrow\mathbb Z^C.
\]
The top homology of \(Z\) is \(\mathbb Z^b\) in degree \(d\); the last column is \(\widetilde H_{d-1}(Z)\). All other reduced groups vanish.

| Shape | \(d\) | \(U\) | \(C\) | \(b\) | Nonzero Smith factors of \(\partial\) | \(\widetilde H_{d-1}(Z)\) |
|---|---:|---:|---:|---:|---|---|
| \((2,2)\) | 1 | 2 | 1 | 1 | \(1\) | \(0\) |
| \((3,2)\) | 2 | 3 | 1 | 2 | \(1\) | \(0\) |
| \((4,2)\) | 3 | 4 | 1 | 3 | \(1\) | \(0\) |
| \((5,2)\) | 4 | 6 | 2 | 4 | \(1^2\) | \(0\) |
| \((6,2)\) | 5 | 8 | 3 | 5 | \(1^3\) | \(0\) |
| \((7,2)\) | 6 | 11 | 4 | 7 | \(1^4\) | \(0\) |
| \((1,1,2)\) | 1 | 4 | 1 | 3 | \(1\) | \(0\) |
| \((2,1,2)\) | 2 | 9 | 3 | 6 | \(1^3\) | \(0\) |
| \((3,1,2)\) | 3 | 16 | 6 | 10 | \(1^6\) | \(0\) |
| \((4,1,2)\) | 4 | 25 | 10 | 15 | \(1^{10}\) | \(0\) |
| \((2,2,2)\) | 3 | 24 | 8 | 16 | \(1^8\) | \(0\) |
| \((3,2,2)\) | 4 | 51 | 20 | 31 | \(1^{20}\) | \(0\) |
| \((4,2,2)\) | 5 | 91 | 39 | 52 | \(1^{37},2^2\) | \((\mathbb Z/2)^2\) |
| \((2,2,2,2)\) | 5 | 540 | 228 | 312 | \(1^{222},2^6\) | \((\mathbb Z/2)^6\) |
| \((1,1,1,2)\) | 2 | 18 | 6 | 12 | \(1^6\) | \(0\) |
| \((2,1,1,2)\) | 3 | 48 | 18 | 30 | \(1^{18}\) | \(0\) |

The endpoints \(a=0,1\) were checked separately:
\[
\widetilde H_{-1}(X_{(0,2)})=\mathbb Z,\qquad
\widetilde H_0(X_{(1,2)})=\mathbb Z.
\]
Thus the independently obtained \(b_a\), \(0\le a\le7\), are
\[
1,1,1,2,3,4,5,7.
\]

For explicit additive coincidences, set
\[
a=(1,0,0),\quad b=(0,1,0),\quad c=(1,1,0)=a+b,\quad x=(0,0,1).
\]
The following inputs contain two copies of \(x\). They are genuine \(\mathcal U(W)\), with the vector relation retained.

| Unmarked multiset | \(d=|W|-3\) | \(U\) | \(C\) | Top rank \(b\) | Smith factors | Other reduced homology |
|---|---:|---:|---:|---:|---|---|
| \(\{a,b,c\}\) | 2 | 18 | 6 | 12 | \(1^6\) | \(0\) |
| \(\{a,a,b,c\}\) | 3 | 49 | 18 | 31 | \(1^{18}\) | \(0\) |
| \(\{a,a,b,b,c\}\) | 4 | 152 | 60 | 92 | \(1^{60}\) | \(0\) |

These are finite checks of the same construction beyond the ordinary-family statement, not a claim here of a proved unrestricted extension. The second row has top rank \(31\), whereas the ordinary multiplicity shape \((2,1,1,2)\) has rank \(30\); replacing vector relations by multiplicities would therefore have failed this test.

Replacing the two marks by one also gave three direct pointed tests:
\[
\widetilde H_1=\mathbb Z^6,\qquad
\widetilde H_2=\mathbb Z^{12},\qquad
\widetilde H_3=\mathbb Z^{30},
\]
respectively, with all other groups zero.

The completed verification included:

- 19 full tests of the connecting matrix;
- 1,483,714 raw boundary-square equations;
- 1,129,228 equations checking that the projection onto \(B\)-homology annihilates raw \(B\)-boundaries;
- 356,527 explicit connecting-chain equations;
- separate integral homology of \(Z,D_0,D_1\), and every individual \(a_i\)- and \(c_{ij}\)-link;
- direct checks of detachment, idempotence, monotonicity and the exceptional fibre;
- rereading and Smith-reducing all 19 saved connecting matrices.

In particular, this supplies the actual connecting-matrix computation that B754 explicitly had not performed.

---

**Computation method, retained evidence and limitations**

The A computations enumerated vector-multiset partitions by binary merges. A separate lexicographic vector-partition enumerator reproduced the element sets. An independent packing test checked all **684,956** unequal-rank ordered pairs across the four three-colour shapes and \((a,4)\), \(4\le a\le8\). Beat deletions and fundamental-group certificates were separately replayed.

For a finite free chain complex,
\[
\operatorname{rank}H_i
=\operatorname{rank}C_i-\operatorname{rank}\partial_i-\operatorname{rank}\partial_{i+1}.
\]
The torsion invariant factors of \(H_i\) are those of \(\partial_{i+1}\), because
\[
0\to H_i\to C_i/\operatorname{im}\partial_{i+1}
\to\operatorname{im}\partial_i\to0
\]
has a free right-hand group. Thus the reported torsion exclusions are integral Smith conclusions, not comparisons at a few primes.

The filtered calculation attaches the cone on each lower ideal, with differential
\[
\partial(sg)=g-s(\partial g).
\]
Unit cancellations confined to the new vertex label preserve all lower-ideal complexes, so subsequent attachments remain valid. Final unit cancellations and Smith reduction give the integral homology. This method was independently implemented and compared with the completed plain-boundary calculations.

The plain sparse matrix reducer passed 300 seeded comparisons with direct Smith forms. The B implementation also reproduced the integral homology of a tetrahedral sphere and a six-vertex triangulation of \(\mathbb{RP}^2\).

Principal retained files in the designated working directory are:

| Files | Evidence |
|---|---|
| `a_posets.py`, `a_verify.py`, `a_verification.json` | Posets, independent packing comparisons, beat and fundamental-group replay |
| `a_direct_matrices.py`, `a_plain_*.json` | Plain boundary matrices and Smith results |
| `a_homology.py`, `a_homology_filtered_*.json` | Independent filtered integral computations |
| `a_pi1_*.json` | Explicit spanning trees and triangle relations |
| `a4_nu.py`, `a4_nu.json` | Fresh source recurrence through \(a=24\) |
| `a4_exact.py`, `a4_exact.json` | Exact sign-proof algebra |
| `a4_cycles.json`, `a4_verify_cycles.py`, `a4_verify_cycles.json` | New \(a=18\) minor and second coefficient verification |
| `a4_certificate_audit.py`, `a4_certificate_audit.json` | Source-certificate data and degree audit |
| `bcomp_verified_results.jsonl`, `bcomp_map_*.json` | All 19 test cases and actual connecting matrices |
| `bcomp_validation.json`, `bcomp_projection_validation.json` | Smith and chain-map verification |
| `verification_summary.json` | Consolidated results, limitations and artifact hashes |

**Execution failures and incomplete checks.**

- The plain \((7,4)\) run completed but reported peak RSS **9,794,437,120 bytes**, exceeding the requested 6 GB limit. This was an execution error.
- After detecting that overrun, the subsequent plain \((8,4)\) attempt was interrupted. Its full Smith computation was not completed. The exact filtered result was completed and rechecked.
- The completed Python plain computations through \((6,4)\), including all four three-colour cases, reported a peak RSS of **4,347,592,704 bytes**. The B test sequence reported **1,497,284,608 bytes**.
- An optional extension stopped at \(a=12\) during slow Smith reduction. Only \(a=9,10,11\) count as newly completed additional integral cases.
- The original \(a=18\) determinant \(4356\) was not checked; the independent determinant \(321953\) supplies the required replacement.
- The universal source certificate was not entirely regenerated, and its 106-coefficient comparison was not entirely repeated in this run.
- `nice` priority adjustment and a process-inspection attempt using `ps` were refused. Those inspection/priority routes were not bypassed. Subsequent computation without `nice` was expressly allowed by the request.
- No Lean process, `pgrep`, outward write, MathOverflow retrieval or Stack Exchange retrieval was used.

---

**Literature check**

The requested all-\(a\) A4 statement and the particular B4 double-detachment sequence were **not found in the sources listed**. This is not a novelty claim.

| Source inspected | Relevant result and limitation |
|---|---|
| [Babson–Hersh, *Discrete Morse functions from lexicographic orders*](https://arxiv.org/html/math/0311265) | Theorem 5.1 proves the hook-shaped orbit-poset result. Sections 5.3 and 5.8 discuss obstacles to extending the cancellation argument. Neither the all-\((a,4)\) obstruction nor B4 is stated there. |
| [Hersh–Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*](https://pages.uoregon.edu/plhersh/muquestions.pdf) | Theorem 3.1 concerns the deformed invariant \(\mu'\). Section 2 discusses failure of product decompositions and non-Cohen–Macaulay examples. These do not establish A4 or B4. |
| [Krstic, Zenodo record](https://doi.org/10.5281/zenodo.24662811) | The supplied local manuscript was inspected because the DOI could not be retrieved. Theorem 1 certifies the \((4,4)\) torsion and the \((5,4)\) rational obstruction. Its finite-field data do not prove rational non-top homology for every \((a,4)\), and it does not state B4. |
| [Donau, *A nice acyclic matching on the nerve of the partition lattice*](https://arxiv.org/html/1204.2693v4) | The distinguished-element matching yields wedges for the quotient **space** \(\Delta(\bar\Pi_n)/G\), with \(G\le S_1\times S_{n-1}\). It is a close methodological antecedent, but does not supply this orbit-poset double-detachment sequence. |
| [Kozlov, *Combinatorial Algebraic Topology*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kozlov.pdf) | Theorem 13.12 supports descending-closure-operator reductions. The quotient-space machinery does not itself identify quotient spaces with orbit-poset order complexes. A4 and B4 were not found there. |
| [Hultman, *Quotient Complexes and Lexicographic Shellability*](https://www.emis.de/ft/43650) | The relevant theorems concern quotient complexes, including arrangement examples and invariant homology in suitable characteristics. They do not supply A4 or B4 for these orbit posets. |

Searches on **2026-12-13 JST** used the requested authors and combinations of “multiset partitions,” “homology,” “quotient poset,” “\((a,4)\)” and “double detachment.” The project-prior-work check also inspected [OEIS A369713](https://oeis.org/A369713) and the existing Möbius-sign discussion in [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640). A direct retrieval of Left to Solve PR 261566 failed; repository-targeted searches do not justify an exhaustive exclusion claim.

Final mathematical artifact rechecks completed at **2026-12-13 22:11:30 JST**; the final supplementary search clock reading was **2026-12-13 22:12:28 JST**, both read using the required date command.