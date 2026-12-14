| Area | Verdict | Principal finding |
|---|---|---|
| Theorems A–C | **CORRECT**, subject to the explicit revisions below | I found no counterexample or unresolved mathematical gap in the classification arguments. |
| Containment and simple-colour detachment | **CORRECT** | The constructions work on arbitrary intervals, including fixed-block and low-rank cases. |
| All-twos theorem | **CORRECT BUT INCOMPLETELY WRITTEN** | The quotient comparisons and induction work. Their equivariance and naturality should be made more explicit. |
| Shellability and CL-shellability preservation | **CORRECT** | The RAO prefix argument and decreasing-rank cone insertion establish the required preservation results. |
| Required finite inputs | **CORRECT: exact computational verification passed** | Core P1–P5, integral supplementation, recursive-order certificates, and the global example all passed. |
| Babson–Hersh comparison | **The alleged contradiction is real in the accessible text** | Proposition 5.1 predicts zero at \((4,1)\), whereas direct incidence recursion gives \(1\). |
| Other literature and priority | **Partly verified** | Ziegler’s full article, Krstic’s source, and the OEIS entry could not be verified directly in this review. |
| Ancillary assertions | **Corrections required** | Line 80 omits a necessary simple-connectivity qualification; line 934 asserts unsupported minimality. |
| Rendering | **Corrections required** | Unescaped mathematical vertical bars break table rows at lines 114, 118, and 720. |
| Recommendation | **MINOR REVISION** | The required changes are localized; I do not presently see a need to replace a principal theorem or finite certificate. |

I am an AI system, and I am another run of the same model family as the manuscript’s author. **No human has checked this report.** This is not independent human peer review.

This report concerns the supplied 934-line `paper.md`, SHA-256:

```text
86c7f96bd9c14a51b06aa076bee87765f94c4378930ce0d54af2b7ba75c80035
```

All manuscript line references below refer to that version. I consulted the manuscript, its supplied `certificates/` and `verify/`, and accessible external sources. I did not consult the earlier review reports or `inconsistencies.md`. All scratch programs and replay outputs were written inside the assigned working folder. The manuscript was not modified.

I distinguish **proof conclusions**, **exact finite computations**, and **unverified historical or priority assertions** throughout.

**A. Mathematical correctness, proof by proof**

| Statement or step | Lines | Verdict | Reason or required addition |
|---|---:|---|---|
| Proposition 2.1: grouping, covers, rank | 64–68 | **CORRECT** | Grouping composition proves transitivity; equal block counts force equality; every grouping factors into binary merges. |
| CM interval characterization | 76–78 | **CORRECT** | Chain links are joins of interval complexes. The PID splitting argument handles integral coefficients and localization. |
| Homotopy-CM interval characterization | 80 | **CORRECT**, but its alternative explanation is **WRONG as worded** | Connectedness and homological concentration alone do not imply a wedge model in dimension at least two. Simple connectivity is needed. |
| Proposition 2.2: interval heredity | 97–99 | **CORRECT** | The link construction and restriction of rooted CL-labellings work. Dual CL heredity follows by reversal. |
| Proposition 3.1: interval decomposition | 125–132 | **CORRECT** | Composing occurrence groupings proves the union-of-images description. Injectivity is appropriately not asserted. |
| Counterexamples to product/type-only descriptions | 134–138 | **CORRECT** | The examples distinguish indexed groupings from their unlabelled images. |
| Rank-two bound | 140 | **CORRECT BUT INCOMPLETELY WRITTEN** | The signed-multiset argument is compressed. Explain explicitly how cancellation reduces the alternatives to the triple-merge case. |
| Lemma 4.1: containment | 146–150 | **CORRECT** | Reserved singleton occurrences can be cancelled from grouping witnesses. Arbitrary nonsingleton cancellation is not used. |
| Lemma 4.2: detachment | 156–168 | **CORRECT** | The map is well-defined and monotone; the deleted subcomplex is nonempty and contractible; cone attachment gives the stated suspension decomposition. |
| Lemma 4.3: CM and homotopy-CM preservation | 170–176 | **CORRECT** | Fixed-block deletion and strong rank induction cover all intervals. The same argument preserves a uniform homology annihilator. |
| Proposition 4.4: pointed global theorem | 178–182 | **CORRECT** | Distinct unmarked vector values index distinct atoms, and the recurrence counts multiset words. |
| Proposition 4.5: five obstructions | 186–210 | **CORRECT: computer-assisted** | Replayed integral reductions support the complete homology groups. |
| Proposition 4.6: positive maxima | 214–225 | **CORRECT: computer-assisted** | The supplied RAOs and complete shelling establish homotopy-CM of every interval. Historical connectivity files are unnecessary for this route. |
| Theorem A and minimal forbidden list | 227–233 | **CORRECT** | The core case distinction is exhaustive, and the listed predecessor cores are positive. |
| Lemma 5.2: bipartite switches | 247–257 | **CORRECT** | Coordinate-wise equality forces alternating exchanges on exactly the stated components. |
| Lemma 5.3: lower-endpoint reduction | 259–277 | **CORRECT** | The meet argument contracts the lower fibres. Relative homology gives the direct sum without a degree shift. |
| Lemma 5.4: squarefree endpoint comparison | 281–309 | **CORRECT BUT INCOMPLETELY WRITTEN** | The argument works; explicitly identify the local-factor product and its equivariant retraction before invoking the cube quotient. |
| Lemma 5.5: together-marked comparison | 313–356 | **CORRECT BUT INCOMPLETELY WRITTEN** | The deletion, cancellation, and link arguments work. Add an explicit naturality diagram for the two relative pairs and the equivariant cancellation. |
| Theorem 5.1: induction and \(2^m\) bound | 358–370 | **CORRECT** | The induction decreases the number of doubled types or splits one doubled colour. Each involution quotient introduces only one factor of two. |
| Proposition 5.6: finite positives away from two | 374–385 | **CORRECT: computer-assisted** | The integral supplement, together with the integral positive bases, supplies the claimed coefficient-uniform result. |
| Proposition 5.7: finite negatives | 387–410 | **CORRECT: computer-assisted** | Full residual chain complexes support the asserted groups, not merely nonvanishing witnesses. |
| Two-hexagon obstruction | 412–429 | **CORRECT** | There are exactly two pair-type groupings, with disjoint proper parts and no crossing comparabilities. |
| Theorem B and minimal forbidden list | 431–435 | **CORRECT** | The positive alternatives and forbidden cases exhaust all cores. |
| Theorem 6.1: RAO preservation | 443–457 | **CORRECT** | Both the parent witness condition and the recursive prefix condition are checked. |
| Lemma 6.2: cone insertion | 461–463 | **CORRECT** | Every appended cone facet meets the preceding complex in a union of ridges containing its base. |
| Theorem 6.3: shellability preservation | 465–475 | **CORRECT** | The insertion link is exactly the stated join and always has codimension one. |
| Proposition 6.4: finite shellability/recursive decisions | 479–514 | **CORRECT: computer-assisted** | Positive orders, a complete shelling, and exhaustive failed-prefix certificates were replayed. |
| Theorem C | 516–520 | **CORRECT** | Shellability and CL conclusions follow from the appropriate distinct positive bases and hereditary obstructions. |
| Dual refinements | 522–531 | **CORRECT: computer-assisted** | The supplied dual certificates establish the claims with zero or one simple colour. Arbitrarily many simple colours are appropriately left open. |
| Corollary 7.1 | 535–539 | **CORRECT** | The one-colour conclusions follow from the classifications; global contractibility is separately justified. |
| Proposition 7.2 and the \((4,4)\) example | 541–545 | **CORRECT** | The pointed example follows mathematically; the whole \((8,2)\) computation includes simple connectivity; the \((4,4)\) degrees match the integral records. |

The following explanations address the transitions most likely to conceal a substantive error.

**Containment and detachment.** In Lemma 4.1, a target singleton can only receive one identical singleton source. This permits cancellation of the reserved excess units, even when identical singleton occurrences are indistinguishable. It proves order reflection as well as bijectivity. The empty-shape case is separately covered.

For Lemma 4.2, the marked coordinate identifies a unique marked block in every grouping. Consequently, detachment depends only on the resulting vector multiset. If \(z\le z'\), the residual of the marked block of \(z\), together with the unmarked blocks subsequently merged into it, forms the residual marked block of \(z'\). This proves monotonicity without choosing a persistent labelled grouping.

The only proper elements detached to \(u\) are marked atoms: detachment increases block count by at most one. Removing them leaves a descending closure with image maximum \(d(v)\). In the growing-block case and rank at least two,

\[
u<d(v)<v.
\]

Thus the contracted subcomplex is genuinely nonempty. The proof uses a homotopy equivalence obtained by collapsing a contractible subcomplex, not an unjustified elementary simplicial collapse.

At rank two, the remaining complex consists of the single fixed-block atom, and the whole interval has \(\lvert A\rvert+1\) vertices. Rank one has the augmented empty complex. These cases are handled correctly.

In Lemma 4.3, a fixed marked block cannot absorb a positive unmarked vector in a grouping between fixed-block elements. Deletion therefore reflects order. Its remaining content is coordinatewise contained in \(\mu\). In the growing case, every upper interval after a marked atom has smaller rank. Suspension shifts both the prescribed top dimension and homology degree by one. This proves the homological and annihilator claims.

For the homotopy version, the required simple connectivity is supplied by the homotopy-CM hypothesis in dimensions at least two. It is not being inferred merely from integral homology. This is why the imprecise shortcut at line 80 does not invalidate Lemma 4.3.

**The problem at line 80.** The phrase

> “replacing a connected homologically concentrated complex by its wedge model”

is insufficient in dimensions at least two. A triangulated Poincaré homology three-sphere is connected and has the homology of \(S^3\), but its nontrivial fundamental group prevents a homotopy equivalence to \(S^3\). Replace the phrase by a statement requiring simple connectivity in those dimensions, with graphs and the augmented low-dimensional conventions handled separately. Line 101 already states the appropriate stronger hypothesis.

**Bipartite switches and lower-endpoint reduction.** For a coordinate occurring in two distinct source vertices \(a,b\), equality of indexed target sums gives

\[
\{f(a),f(b)\}=\{g(a),g(b)\}.
\]

Once one vertex changes its assignment, this equality forces its neighbour to exchange the same two target labels. Propagation gives a bipartite component with constant assignments on its two classes. A leg, loop, or odd cycle prevents the exchange. Conversely, exchanging such a component preserves every coordinate sum. This proves Lemma 5.2.

For Lemma 5.3, a switch component with two vertices represents equal source vectors, so its exchange disappears after quotienting by permutations of equal occurrences. If the abstract fibre contains more than one element, some larger component must switch. A bipartition class of size at least two remains internally grouped in every indexed lift. Hence their common meet is above bottom.

The meet is invariant under exchanges of equal occurrences. The join map therefore descends and gives

\[
p\le p\vee M\ge M
\]

inside the required fibre. The subsequent relative chain decomposition is valid: adjoining each maximal lift attaches a cone over its lower interval. The relative degree shift is cancelled by the long exact sequence of the contractible total fibre. Equation (18) correctly has **no net degree shift**.

The induction decrease \(b<m\) at line 277 is also valid. Having \(m\) doubled block types would require at least \(2m\) nonzero blocks in content of mass \(2m\), forcing the original bottom.

**Squarefree upper endpoints.** I find Lemma 5.4 valid, including its distinction between a quotient space and an orbit-poset complex.

When \(J<\hat1\), each \(p\in T_z\) lies above a lift \(a\) of \(z\). Since \(a\le J\), one has \(a\le p\wedge J\). The meet stays in \(T_z\), remains above bottom, and gives the claimed equivariant contraction.

When \(J=\hat1\), the key structural facts are:

1. Joining lifts cannot join labels belonging to different source graph components.
2. Thus all labels incident to a target vertex belong to one source component; connectivity propagates this over a target component.
3. A target component with at least three vertices admits no switching ambiguity. Its unique lift must already be the local top.
4. A two-vertex target component is a pair of equal slots. An ambiguous component has precisely two local lifts exchanged by that slot swap, and their join is the local top.

For each ambiguous factor, a non-top element lies above exactly one of the two lifts. Sending it to that lift, while fixing the local top, is an order-preserving equivariant retraction. Taking products and deleting the global top yields the proper face poset of a cube. Independent reflections give the contractible quotient described in (23).

The manuscript should state this product retraction explicitly rather than compress it into “In the product … We obtain” at line 297.

The final fibre argument at line 301 is correctly formulated on **chain orbits**. Rank preservation prevents a simplex stabilizer from permuting its vertices or identifying distinct faces of that simplex. Passing to the quotient cell face poset is therefore legitimate. The map using the minimum of a chain has precisely the asserted lower fibres after reversing the target order.

The chain norm is also valid integrally despite fixed cells. Stabilizer multiplicities must be retained, as the manuscript does. The identity

\[
\pi N=\lvert H\rvert\,\mathrm{id}
\]

then gives the \(2^h\) annihilator. No free-action transfer theorem is being misapplied.

**Together-marked endpoints and cancellation.** Lemma 5.5 correctly separates the cases where the proposed deletion might be empty.

For rank at most two, the quotient is empty or a discrete set, and recolouring gives the correct vertex-orbit identification. If the upper marked block is exactly \(xx\), the marked factor is independent of the remaining content and the interval comparison is an isomorphism.

In the remaining case, double detachment removes at most two merges. Thus \(d_2(v)\) lies strictly between the endpoints when the interval rank is at least three. The exception list is exhaustive: for double detachment to reach bottom, every nonzero unmarked residual must be a single original unit.

Restoring the rank-two exceptions attaches cones along upper links. Restoring \(\alpha\) then cancels the together-marked summands because its attaching map becomes the quotient

\[
L_\alpha\longrightarrow L_\alpha/J,
\]

where \(J\) is nonempty and contractible. Above \(\alpha\), the two simple colours are already together, so recolouring is an isomorphism and the involution acts trivially. This is the reason the cancellation is compatible with the comparison map.

For clarity, when applying the marked-block argument to \(xx\), explicitly regard its \(x\)-coordinate as a new marked unit, or divide that coordinate by two throughout this upper interval.

The three remaining link cases are correct:

- At \(a_i^*\), a nontrivial distinguished switch separates the two \(x\)-occurrences at the upper endpoint. The hypothesis excludes it, giving a unique abstract lift.
- At \(c_{ij}\), \(i\ne j\), the same argument applies to the four-vertex path.
- At \(c_{ii}\), the two equal target vectors become one new doubled type, reducing \(m\) by one.

The actual relative-chain maps in (29), rather than merely equality of homology-group dimensions, are essential. The manuscript recognizes this. Add a commutative diagram of the source and target long exact sequences and explicitly identify the quotient maps used in the cancellation. These additions make the naturality argument inspectable; I do not regard them as an unresolved gap.

**The all-twos induction.** The cases at lines 362–366 are exhaustive and noncircular:

- A non-bottom lower endpoint reduces the number of doubled block types.
- A squarefree upper endpoint is handled by Lemma 5.4.
- Otherwise, splitting a together-marked colour gives a source with \(m-1\) doubled colours, and the involution norm contributes one additional factor of two.
- Simple colours are adjoined only after the pure case at that value of \(m\) has been established.

The universal coefficient argument correctly gives vanishing in every odd characteristic. The sharper global annihilator \(2\) follows because the split whole-poset source is already an integral wedge of top-dimensional spheres. The manuscript does not incorrectly extend this exponent-two conclusion to all intervals.

**RAO and shellability preservation.** Theorem 6.1 addresses the recursive prefix requirement, which is often omitted in purported RAO proofs.

For an unmarked parent atom, a marked child cover detaches exactly to that parent atom, so it cannot lie above a distinct earlier unmarked atom. Therefore the prescribed child prefix comes entirely from the chosen recursive ordering of the fixed-block interval.

For a marked parent atom, every child cover lies above its detached unmarked atom. All child atoms are consequently required to be in the prefix, imposing no relative-order restriction. Rank induction supplies the child RAO. This proves the strengthened extension statement, not merely the parent’s second axiom.

For Theorem 6.3, decreasing-rank insertion gives exactly

\[
\Delta((u,d(z)])*\Delta((z,v))
\]

as the old link of the new vertex. The lower factor contains precisely the old fixed-block vertices; all nonfixed lower vertices have yet to be inserted. Every upper vertex is already present. Both factors are shellable, and the dimension calculation includes \(d(z)=u\) and coatom cases using the augmented conventions.

**Completion of the classifications.** The case distinctions in Theorems A and B contain no missing core family.

For Theorem B, in particular, four or more core parts either produce \((3,2,2,2)\) or are all twos. Three parts split into the \((5,2,2)\), \((4,3,2)\), \((4,2,2)\), and below-\((3,3,3)\) cases. Two parts split at second part four and first part nine exactly as claimed.

The maximal proper predecessor cores of the six forbidden shapes in Theorem B are covered by:

\[
\begin{array}{c|l}
(15)&(14)\\
(9,2)&(8,2),(9)\\
(5,4)&(4,4),(5,3)\\
(5,2,2)&(4,2,2),(5,2)\\
(4,3,2)&(3,3,2),(4,2,2),(4,3)\\
(3,2,2,2)&(2,2,2,2),(3,2,2).
\end{array}
\]

All are positive. Newly created simple colours are handled by the reduction lemma.

For Theorem C, the only integral-CM core outside the downward closure of \((14),(7,3),(3,3,2)\) is \((3,3,3)\). The forward and dual rejection certificates therefore establish precisely the asserted exceptions. The additional one-simple-colour dual certificates do not establish arbitrary RCO preservation, and the manuscript correctly avoids that conclusion.

**B. Computational verification and certificate coverage**

I ran the supplied programs in a copied package inside the assigned working folder, with assertions enabled, using Python 3.9.6 and SymPy 1.14.0.

| Command | Result | Verified scope |
|---|---|---|
| `python3 -B verify/verify.py` | **Exit 0; P1–P5 PASS** | Integral obstructions, positive RAOs, complete shelling, modular positive intervals, and enumeration sanity checks |
| `python3 -B verify/check_recursive.py` | **Exit 0; 14 certificates PASS** | Eleven positive recursive-order certificates and three exhaustive negative certificates |
| `python3 -B verify/check_definitions.py` | **Exit 0** | Raw obstruction face counts, the two-hexagon interval, the fourteen-element example, and the 138-shape table |
| `python3 -B verify/check_global82.py` | **Exit 0; PASS** | Integral whole-complex homology and simple connectivity at \((8,2)\) |
| `python3 -B verify/check_integral_maxima.py` | **Exit 0; all three maxima PASS** | All 27,131 strict intervals of \((4,4),(4,2,2),(8,3)\), integrally |
| `python3 -B verify/audit_manuscript.py` | **Exit 0; PASS** | Editorial arithmetic, equation numbering, table inclusion, and required-file coverage |

The priority adjustment requested through `nice` was refused. The mathematical programs nevertheless executed and completed successfully; subsequent commands used ordinary priority. I did not run Lean, use `pgrep`, or perform outward writes. I make no independently measured peak-memory claim.

The core verifier reported:

- P1: all five integral obstruction certificates passed.
- P2: RAOs with 596 and 814 records passed; the \((3,3,3)\) shelling had **482,598 facets and 4,994,304 faces**, including the empty face.
- P3: all six free obstructions and all modular positive intervals passed.
- P4: the three required forward RAOs passed.
- P5: **30 core shapes through mass nine**, including the empty core, and **4,659,265 ordered comparisons** passed.

The integral supplement verified:

| Shape | Strict intervals | Intervals with below-top torsion |
|---|---:|---:|
| \((4,4)\) | 1,808 | 2 |
| \((4,2,2)\) | 5,946 | 2 |
| \((8,3)\) | 19,377 | 2 |
| Total | 27,131 | 6 |

Every below-top group was free-rank zero, with torsion factors equal to \(2\). The replay compared complete integral homology records and Möbius values.

The negative recursive certificates passed with exactly the stated counts:

| Rejection | Failed states | Failed prefix sets |
|---|---:|---:|
| RAO at \((3,3,3)\) | 550 | 8,898 |
| RCO at \((14)\) | 87 | 377 |
| RCO in the 274-element interval (35) | 118 | 1,221 |

These are exhaustive rejection certificates, not unsuccessful heuristic searches. The checker reconstructs the order and tests every eligible continuation from every certified dead prefix.

The whole \((8,2)\) program verified integral homology \(\widetilde H_7=\mathbb Z^9\), with all lower groups zero, and eliminated all fundamental-group generators through spanning-tree and triangle relations. Its regenerated certificate was byte-identical to the supplied file.

**What the programs do—and do not—establish**

| Proposition | Coverage assessment |
|---|---|
| 4.5 | **Fully covered by supplied, checkable data.** The verifier reconstructs integral Morse differentials, replays contractions, and checks residual matrices. Together with the raw face counts, these determine the displayed groups and raw boundary ranks. |
| 4.6 | **Fully covered through shellability.** P2 does not replay 12,321 separate historical simple-connectivity certificates. It establishes shellability of the three whole proper parts, which passes to the links realizing all intervals and implies homotopy-CM. |
| 5.6 | **Fully covered only with the integral supplement.** P3 alone proves rational and characteristic-1009 vanishing, not vanishing in every odd characteristic. The additional integral replay supplies the missing strength. |
| 5.7 | **Fully covered for the claimed homology.** The residual complexes give the complete groups. The historical intermediate Morse counts at lines 406–410 are not the intermediate dimensions produced by the current core checker. |
| 6.4 | **Fully covered for its classification inputs only when `check_recursive.py` is included.** Core P4 checks positive forward RAOs; it does not establish nonexistence. |
| 7.2 | **Fully covered.** The \((8,2)\) program includes the necessary simple-connectivity check. |
| Appendix A | **Correctly limited to formula enumeration.** It is not an independent homology audit of all 138 shapes. |

There are several precise distinctions worth retaining.

First, `verify.py`, lines 343–352, explicitly asserts the designated obstruction group and the structure of the residual differential. It does not separately compare a complete homology dictionary against every entry in the manuscript’s tables. However, it checks the entire residual matrices against supplied data. I inspected their dimensions, which give exactly:

| Obstruction | Nonzero reduced integral homology |
|---|---|
| \((4,4)\), specified interval | \(H_3=\mathbb Z/2\) |
| \((4,2,2)\), specified interval | \(H_3=(\mathbb Z/2)^2,\ H_4=\mathbb Z^4\) |
| \((2,2,2,2)\), specified interval | \(H_3=(\mathbb Z/2)^6,\ H_4=\mathbb Z^{15}\) |
| \((8,2)\), specified interval | \(H_3=\mathbb Z/2,\ H_4=\mathbb Z^6\) |
| \((15)\), specified interval | \(H_3=\mathbb Z,\ H_4=\mathbb Z^{23}\) |
| \((9,2)\), specified interval | \(\widetilde H_0=\mathbb Z,\ H_1=\mathbb Z^2\) |
| \((5,4)\), whole proper part | \(H_5=\mathbb Z,\ H_6=\mathbb Z^{14}\) |
| \((5,2,2)\), whole proper part | \(H_5=\mathbb Z^6,\ H_6=\mathbb Z^{84}\) |
| \((4,3,2)\), whole proper part | \(H_5=\mathbb Z,\ H_6=\mathbb Z^{143}\) |
| \((3,2,2,2)\), whole proper part | \(H_5=\mathbb Z^9,\ H_6=\mathbb Z^{840}\) |

Thus this is not a missing mathematical certificate, but an opportunity to make the executable assertions match the full proposition more directly.

Second, the current core Morse dimensions for \((3,2,2,2)\), in degrees \(-1,\ldots,6\), are

\[
(0,0,0,0,0,31,176,976),
\]

before the supplied final cancellations. They are not the historical dimensions at lines 406–410. Both can represent valid chain reductions, but those historical intermediate numbers are not reproduced merely by running P3. The final checked residual groups agree with Proposition 5.7.

Third, the historical connectivity files and second-shelling files listed at lines 912 and 927 are not supplied. They are explicitly optional and are not needed for the current classification proof. Their historical execution claims were not independently verified here.

Fourth, no supplied certificate establishes the **minimality** of the 192-element dual obstruction described at line 934. Calling it “minimal” is an unsupported ancillary assertion.

**Additional checks written for this review**

The following are **exact finite computations**, not substitutes for the general proofs:

- `independent_checks.py` constructs coarsenings from labelled set partitions and imports none of the supplied programs.
- It computed the full incidence Möbius table at \((4,1)\).
- It checked detachment structure on all **44**, **127**, and **4,089** strict intervals of \((4,1)\), \((2,2,1)\), and \((2,2,2,1)\), respectively.
- It checked the switch description for all **66** source multisets coarsening \((2,2,2)\): **3,540 indexed assignment fibres**, containing **9,732 assignments**.
- It checked the common-meet assertion on **559** nontrivial fibres, including the **nine** with multiple abstract lifts.
- `quotient_checks.py` constructed the actual recolouring chain maps in Lemma 5.5, including chain-orbit cells. Their augmented mapping cones were acyclic over \(\mathbb F_2\) and \(\mathbb F_3\) for all together-marked upper endpoints with \(m=1,2,3\): **31 intervals** in total.
- A separate scalar check examined **13,708 rank-two intervals** in \(V_{(n)}\), \(1\le n\le18\), finding between one and six middle elements whenever such an interval existed.

The quotient tests check the maps themselves over the stated fields, rather than merely comparing Betti numbers. They do **not** establish the integral comparison for arbitrary \(m\).

**C. Literature, novelty, and honesty**

**The Babson–Hersh contradiction is verified.** The accessible arXiv text explicitly defines \(\Pi_n/S_\lambda\) as the poset of multiset partitions. Its Proposition 5.1 asserts, for a hook shape,

\[
\mu_P(\hat0,\hat1)=0
\quad\Longleftrightarrow\quad
\lambda_1>3\bigl(\ell(\lambda)-1\bigr),
\]

where \(\ell(\lambda)\) counts the parts. The same assertion appears on page 23 of the author-hosted PDF. It concerns the ordinary incidence Möbius function of the orbit poset, not the Euler characteristic of a different quotient complex. [Babson–Hersh, §5.7](https://arxiv.org/html/math/0311265#S5.SS7), [author-hosted PDF](https://plhersh.math.ncsu.edu/lexmorse.pdf).

Here is a direct check, independent of Proposition 4.4. Write \(a\) for the repeated colour and \(b\) for the simple colour. The twelve elements of \(V_{(4,1)}\), with their incidence values from bottom, are:

| Element \(z\) | \(\mu(\hat0,z)\) |
|---|---:|
| \(a\mid a\mid a\mid a\mid b\) | \(1\) |
| \(a^2\mid a\mid a\mid b\) | \(-1\) |
| \(ab\mid a\mid a\mid a\) | \(-1\) |
| \(a^3\mid a\mid b\) | \(0\) |
| \(a^2\mid a^2\mid b\) | \(0\) |
| \(a^2b\mid a\mid a\) | \(1\) |
| \(ab\mid a^2\mid a\) | \(1\) |
| \(a^4\mid b\) | \(0\) |
| \(a^3b\mid a\) | \(-1\) |
| \(ab\mid a^3\) | \(0\) |
| \(a^2b\mid a^2\) | \(-1\) |
| \(a^4b\) | \(1\) |

These values follow from

\[
\mu(\hat0,z)=-\sum_{\hat0\le y<z}\mu(\hat0,y).
\]

The sum over proper predecessors of the top is \(-1\), so the top value is \(1\). But \(4>3(2-1)\), and the displayed Babson–Hersh criterion predicts zero.

Reversing the poset convention would not remove the contradiction: the bottom-to-top Möbius invariant is unchanged under duality. The discrepancy is also not a confusion with the deformed function \(\mu'\).

**Line 44 need not be deleted.** It should instead cite the exact consulted version and include a short direct calculation such as the one above. This contradicts Proposition 5.1’s vanishing criterion; it does not contradict the qualitative wedge-or-collapsible conclusion of their Theorem 5.1.

The other references have the following status.

| Reference | Verification status | Assessment of the manuscript’s description |
|---|---|---|
| [Z86] Ziegler | **Could not verify the full article; accessible abstract verified** | The abstract supports failure of universal CM and interval sign alternation. It does not establish or exclude the threshold fourteen. The priority reservation is necessary. [Abstract](https://www.sciencedirect.com/science/article/pii/0097316586900920). |
| [H87] Hibi | **Verified against accessible text** | The discussion on pp. 116–117 contains the \(n=9,10\) shellability attribution to Ziegler. It does not supply a sharp threshold fourteen. [Full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00401028243C378736D3239A4D1F3C8C/S0027763000002567a.pdf/union-and-glueing-of-a-family-of-cohen-macaulay-partially-ordered-sets.pdf). |
| [BH05] Babson–Hersh | **Verified against accessible text** | The global hook theorem and global question are described correctly. The specific vanishing criterion is contradicted as detailed above. |
| [HK09] Hersh–Kleinberg | **Verified against accessible text** | The lower-interval product warning and distinction between \(\mu\) and \(\mu'\) are correct. Theorem 3.1 concerns the deformation, not a CM classification. [Full text](https://plhersh.math.ncsu.edu/muquestions.pdf). |
| [MY26] Mirzavaziri–Yaqubi | **Verified against accessible text** | Theorems 1 and 6 give the stated ordinary Möbius formulas, including pointed vector coarsening posets. They do not give the manuscript’s local topological classification. [Full text](https://arxiv.org/html/2611.18194). |
| [K26] Krstic | **Could not verify** | The DOI/record retrievals failed, and the cited source text is not among the permitted supplied materials. I cannot certify the attribution, theorem numbering, or \(-57\) claim from accessible text. This is not evidence that the reference is false. |
| [BW83] Björner–Wachs | **Could not verify the original article; formulation verified through [W07]** | Wachs’s Definition 4.2.1 and Theorem 4.2.2 give the recursive conditions and equivalence used here. |
| [W07] Wachs | **Verified against accessible text** | The cited RAO formulation, CL equivalence, and Quillen fibre theorem support the uses in the manuscript. [Full text](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf). |
| [D12] Donau | **Verified against accessible text** | Proposition 4.3 is equivariant, and Corollary 5.4 concerns the quotient **space**. The manuscript correctly avoids identifying it automatically with an orbit-poset order complex. [Full text](https://arxiv.org/html/1204.2693v4). |
| [O] OEIS A369713 | **Could not verify directly** | Both direct and internal-entry retrieval failed. Its description is consistent with [MY26], but that is not direct verification of the entry. |
| [T26] trureturing issue 31640 | **Verified against accessible text** | The issue concerns the sign clause of a factorization Möbius conjecture, not the CM/shellability classification. [Issue](https://github.com/the-omega-institute/trureturing/issues/31640). |

The external audit was conducted on **2026-12-14 JST**. Searches included the exact Ziegler title and DOI; multiset-partition shellability and CM classification terms; the threshold fourteen; arXiv; the named OEIS entry; the Krstic title and identifiers; and searches restricted to trureturing and Left to Solve pull requests. No MathOverflow or Stack Exchange page was opened.

This was not an exhaustive priority search. I did not establish novelty of the classifications, and I did not determine whether Ziegler already stated the one-colour cutoff.

The manuscript’s provenance language is generally responsible:

- Lines 567–573 distinguish independent implementations from reused engines.
- Line 628 correctly calls the integral supplement a fresh replay, not a new implementation.
- Lines 704–706 disclose the common model family and absence of human verification.
- Lines 671–688 distinguish historical Lean claims from the topological theorems and from a new compilation.

I can inspect differences between the supplied algorithms, but I cannot authenticate every historical claim about who wrote which implementation or what an earlier run read. Those remain provenance assertions.

The definite overclaim is at line 934:

> “The minimal 192-element dual obstruction”

No supplied certificate proves minimality. **Verdict: GAP in an ancillary claim.** Replace “minimal” by “smaller reported,” or supply a precisely scoped minimality proof. Similarly, the historical assertions about separate two-colour reports at line 692 should remain explicitly attributed and outside the proved content of this manuscript.

**D. Self-containedness and exposition**

The principal mathematical argument stands without the earlier internal reports. The supplied certificate package is sufficient for its required finite premises. The following improvements are nevertheless needed.

1. **Define the remaining topological notation.** Near lines 72–80, define \(\bar P=P\setminus\{\hat0,\hat1\}\), specify the suspension convention, and state how \(\Sigma\{\varnothing\}\) is interpreted. The existing augmented conventions are sound but scattered.

2. **Correct the wedge-model shortcut at line 80.** This is a substantive hypothesis correction, even though later proofs use the stronger condition correctly.

3. **Expand the two quotient comparisons.** Lines 291–301 need a more explicit local-factor decomposition. Lines 334–356 need the naturality diagram described above. These are central proofs and deserve more space than the historical bookkeeping.

4. **Make the dependency order explicit.** Proposition 4.6 can be justified by the independently verified finite shellings stated later in Proposition 6.4. Say this directly in its proof. There is no actual circularity: the finite shelling verification does not depend on Theorem A.

5. **Separate theorem evidence from historical evidence.** The counts of historical connectivity checks, old intermediate Morse complexes, and two former shelling orders are not additional premises. Mark them consistently as historical observations, not as outputs of the current command sequence.

6. **Clarify the literature access labels.** “Full text read” records an author’s consultation, not necessarily a source delivered to the reader. For [K26], provide an accessible source or a stable supplied text before publication. The failure of this review to retrieve it should not be concealed.

7. **Remove unsupported minimality.** Line 934 is stronger than the carefully limited descriptions at lines 492, 725, and 730.

The length is not fully justified in its present distribution. The audited manuscript contains approximately **17,650 whitespace-delimited words**. Sections 4–6 warrant detailed treatment. Much of §§2.4, 8, 9, and 11 concerns internal production history rather than the mathematical argument.

I would retain a short provenance statement and one certificate dependency table, moving detailed report identifiers, byte inventories, historical alternative runs, and the full 138-row shape table to supplementary material. The current repetitions make it harder to distinguish what proves a theorem from what merely records the project’s history.

The numbered equations run consecutively from (1) through (40), and the editorial audit found no missing required certificate path. I found no theorem-numbering error. The P1–P5/program-versus-proposition distinction is correctly explained at line 901.

**E. GitHub Markdown rendering**

This was a source-level rendering audit, not an actual GitHub-hosted visual preview.

| Lines | Issue | Action |
|---|---|---|
| 114 | `$|u|$` contains raw table-delimiter characters. | Use `\lvert u\rvert`. |
| 118 | `$|\Delta P|/G$` contains raw table-delimiter characters. | Use `\lvert\Delta P\rvert/G`. |
| 720 | `$|\mu|\ge2$` contains raw table-delimiter characters. | Use `\lvert\mu\rvert\ge2`. |
| 26 | A display begins inside a numbered list immediately after the item text. | Put the display in a clearly indented list block, preferably with a blank line or a fenced `math` block. Verify that item 5 retains the display. |
| 168, 324, 350, 461, 463 | Inline joins or starred symbols contain `*`, sometimes near subscripts or Markdown emphasis. | Use GitHub’s protected inline math delimiters where necessary, or `\ast` for superscript stars. |
| 308, 472 | Display expressions contain `*`, including `C_*`. | These are legitimate mathematical expressions; retain them inside an unambiguous display-math block. |
| 262–263, 340–342, 344–345, 413–414, 416–417, 598–599 | Display mathematics spans source lines. | Keep each expression in one properly delimited display. Source newlines are not mathematical line-break commands. |
| Numbered displays throughout | `\tag` is used forty times. | The numbering is consistent. Do not label `\tag` unsupported merely because a generic Markdown preview fails; test the intended MathJax renderer. |

GitHub documents both ordinary dollar-delimited inline math and the protected dollar-plus-backtick form for expressions containing Markdown-sensitive characters. It also supports fenced `math` blocks. [GitHub mathematical-expression documentation](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions).

I found **no literal double-backslash line-break commands** in the manuscript, no custom `\newcommand` definitions, and no demonstrated unsupported custom macro. Underscores alone are not evidence of broken rendering. The three raw vertical-bar table cases are concrete defects; the other entries are specific preview risks.

The successful `audit_manuscript.py` run does not certify rendering. Its checks do not detect those malformed table cells.

**F. Required changes, optional improvements, and recommendation**

Required changes, in priority order:

1. **Correct line 80.** Require simple connectivity for the higher-dimensional wedge-model argument, and retain separate graph and augmented cases.

2. **Make the structural step in Lemma 5.4 explicit.** At lines 291–301, state the local-factor decomposition, the equivariant product retraction, and why deleting the global top gives the proper cube-face poset.

3. **Make naturality in Lemma 5.5 explicit.** At lines 334–356, add the diagram of relative pairs or their long exact sequences, explain why cancellation commutes with recolouring, and clarify the uniquely marked interpretation of \(xx\).

4. **Support the Babson–Hersh correction directly.** Keep the conclusion at line 44, but identify the consulted version and include a short incidence computation at \((4,1)\). Do not broaden the correction into a claim that their qualitative hook wedge theorem is false.

5. **Remove or prove “minimal” at line 934.** The current package supports neither the asserted minimality nor an exhaustive minimality search.

6. **Fix the mathematical vertical bars in table rows 114, 118, and 720**, then preview the list display at line 26 and the starred inline expressions in the intended renderer.

7. **Clarify archival versus currently replayable evidence.** In particular, distinguish the historical intermediate Morse dimensions at lines 406–410 and the missing optional alternative files from the successful current proof route.

8. **Resolve access to [K26] for publication.** Supply a stable accessible text or accurately qualify the corresponding source descriptions and detailed attributions. Preserve the unresolved-priority qualification concerning Ziegler.

Optional improvements:

- Have `verify.py` explicitly compute and assert the complete homology dictionaries, including top ranks and absence of other groups.
- Produce one consolidated verification summary covering core, integral, recursive, and global checks.
- Define \(\bar P\), \(\Sigma\), and the low-dimensional suspension conventions together.
- Move internal report history, detailed byte counts, and redundant alternative audits to supplementary material.
- Replace line 655’s reference to standalone “negative search summaries” with a direct statement that the current core verifier does not check recursive-order nonexistence.
- Expand the signed-multiset cancellation argument at line 140 if the rank-two bound is retained as a proved assertion.

**Recommendation: MINOR REVISION.** The main proofs survive this review, and every required finite computational input passed its supplied verification path. The corrections concern a localized false explanatory shortcut, clarification of two delicate but repairable proof presentations, unsupported ancillary minimality, literature accessibility, and rendering. I do not recommend publication unchanged, but I have not found grounds to reject or substantially weaken Theorems A, B, or C.