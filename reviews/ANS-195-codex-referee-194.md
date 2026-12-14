| Claim or requested audit | Verdict | Finding |
|---|---|---|
| **(1)** Every interval of \(V_{(2^m,1^k)}\) has \(\mathbb Z[1/2]\)-homology concentrated in its prescribed top degree | **ESTABLISHED** | The grouping reduction, both quotient comparisons, and the induction are valid. |
| **(2)** Below-top integral homology is annihilated by \(2^m\), and by \(2\) for the whole proper part of \(V_{(2^m)}\) | **ESTABLISHED** | The integral norm maps give exactly these bounds, including actions with fixed cells. |
| **(3)** The six forbidden shapes give the complete rational and odd-characteristic CM classification | **ESTABLISHED, with finite computer-assisted inputs** | Independently checked all 59,522 intervals of the five positive maxima and all six negative witnesses integrally. |
| Bipartite-switch description | **ESTABLISHED** | Exhaustive independent verification on all requested pairs \(u\le v\), including all indexed grouping assignments. |
| Quotient-space versus orbit-poset comparisons | **ESTABLISHED in the stated all-twos setting** | The hypotheses excluding the ANS-186 failure are present and are verified for restricted intervals. |
| Formula (18), the double-block top-rank formula | **ESTABLISHED WITH CORRECTION** | State its strict-interval range as \(m\ge2\). At \(m=1\), the displayed upper endpoint is the bottom element. |
| Optional larger integral computations | **GAP in independent reproduction** | The all-interval \(m=5\) audit and the asserted \(m=6\) torsion multiplicities were not reproduced. The \(m=6\) element count and Möbius value were reproduced. |

I am an AI system. No human has checked this report.

References to line numbers below mean `ANS-194-codex-rational-cm-all-twos.md`, unless another document is named. **PROVED** refers to mathematical arguments; **exact computer-assisted** refers to finite calculations with the stated coverage. No extrapolation from small cases is used to accept the all-\(m\) theorem.

**Scope and independence.** I read ANS-194 in full, ANS-190, ANS-193, and the relevant constructions in ANS-186. This was not a blind proof review: the initial full-document reading preceded completion of my independent derivations. I did not read or reuse programs from REQ-194 or another research task. All audit programs were written independently in the designated working folder.

**1. Line-by-line proof audit**

| Lines | Step | Verdict |
|---|---|---|
| 14–34 | Rank convention and main theorem | **CORRECT.** Binary merges give the stated interval rank and proper-part dimension. |
| 40–46 | Coordinatewise containment | **CORRECT.** Reserved singleton occurrences can be cancelled from grouping witnesses. |
| 48–56 | Simple-colour detachment and preservation of an annihilator | **CORRECT.** Formula (3) uses rank at least two; rank-one intervals are handled directly, as in ANS-190. |
| 58–96 | Lemma 1: bipartite switches | **CORRECT.** The statement is exact for indexed assignments with coordinate totals at most two. |
| 98–142 | Lemma 2: contractible lower fibres | **CORRECT.** The meet argument survives all grouping choices and descends through permutations of equal initial vectors. |
| 144–176 | Lemma 2: interval reduction and decrease in doubled colours | **CORRECT.** Formula (7) has the correct degree, with no extra suspension. |
| 178–250 | Lemma 3: squarefree-upper fibres | **CORRECT.** Both the join-below-top contraction and the cube-boundary case work. |
| 252 | Face-poset application of Quillen’s lemma | **CORRECT.** Here \(T_z/H\) must mean the quotient space \(|\Delta(T_z)|/H\), not the order complex of an orbit poset. |
| 254–266 | Product topology and transfer | **CORRECT.** The bound is \(2^h\), hence divides \(2^m\). |
| 268–305 | Lemma 4: base cases and restricted double detachment | **CORRECT.** The fixed upper block \(xx\) is properly separated from the growing-block case. |
| 307–328 | Deletion, relative decompositions, and compatibility | **CORRECT.** The constructions concern the actual recolouring maps, not merely abstractly isomorphic homology groups. |
| 330–350 | Comparisons of the remaining links | **CORRECT.** The first two rows have unique upper lifts; the diagonal row is the smaller instance of Lemma 4. |
| 352–354 | Passage through the long exact sequences | **CORRECT.** The required maps on subspaces and relative pairs have been supplied. |
| 356–395 | Induction and interval-closed class | **CORRECT.** The induction is well founded and retains arbitrary upper bounds. |
| 397–415 | Coefficient restriction and sharper whole-poset exponent | **CORRECT.** The sharper exponent uses integral vanishing in the pointed source. |
| 417–447 | Whole-poset rational top rank | **CORRECT.** The character averaging and arithmetic agree. |
| 449–464 | Double-block comparison and top rank | **CORRECT with the restriction \(m\ge2\).** |
| 468–539 | Classification and exhaustive cases | **CORRECT**, using the independently verified finite inputs below. |

No unresolved logical gap remains in the three main claims.

**2. Lemma 1: the exact switch statement**

Let \(W=(w_1,\dots,w_s)\), and fix indexed target blocks. Fix one assignment \(f\) realizing their contents.

A connected component is *switchable for \(f\)* precisely when:

1. it has no leg or loop and is bipartite;
2. \(f\) is constant on each bipartition class;
3. those two constants are distinct target indices.

Then every other assignment with the same indexed target contents is obtained by switching an arbitrary subset of these components. Conversely, every such subset gives another valid assignment.

**PROVED.** For an edge \(ab\), its coordinate gives
\[
\{f(a),f(b)\}=\{g(a),g(b)\}.
\]
If \(f(a)\ne g(a)\), this forces
\[
f(b)=g(a),\qquad g(b)=f(a).
\]
Thus the disagreement propagates through the entire component, alternates between two target values, and excludes odd cycles, legs and loops. Different components involve disjoint coordinates, so their switches are independent.

The distinction at line 96 is also correct. A switchable two-vertex component consists of equal vectors: every coordinate incident with either vertex joins the same two vertices. Larger switchable components have a bipartition class of size at least two.

**Exact computer-assisted verification.** Indexed set partitions and vector sums generated every grouping. For each \(u\le v\), I compared the entire set of indexed assignments with the switch orbit of one assignment.

| Shape | Elements | Pairs \(u\le v\) | Indexed assignments |
|---|---:|---:|---:|
| \((2)\) | 2 | 3 | 4 |
| \((2,2)\) | 9 | 31 | 50 |
| \((2,2,2)\) | 66 | 625 | 1,156 |
| \((2,2,2,2)\) | 712 | 21,028 | 43,247 |
| \((2,2,1)\) | 26 | 153 | 224 |
| \((2,2,2,1)\) | 249 | 4,338 | 7,351 |
| **Total** | **1,064** | **26,178** | **52,032** |

There were no mismatches. Equality of the complete assignment sets covers all **185,658 ordered pairs of assignments** within these fibres. The empty shape has only its trivial equality pair and causes no exception.

**3. Lemma 2 and its Quillen fibres**

The potentially delicate sentence is line 126:

> “Both sides of its bipartition are collapsed internally in every member of \(F_z\).”

This is **CORRECT**, not merely a statement about the two initially selected groupings.

Fix an indexed assignment representing one member of \(F_z\). Every other member can be indexed against the same target-block list. Lemma 1 then describes every change by whole-component switches. A particular switchable component is collapsed along its two bipartition classes in every assignment, whether that component is switched or left unchanged.

If all changes come from two-vertex components, they are permutations of equal initial vectors, so \(F_z\) is one \(S\)-orbit. Otherwise a larger switchable component exists, and two vertices on one side remain together in every member of \(F_z\). Consequently
\[
M=\bigwedge_{\pi\in F_z}\pi>\hat0.
\]

The remaining details also hold:

- \(F_z\) is \(S\)-invariant, so \(M\) is fixed by \(S\).
- Every indexed \(p\) with \(q(p)\le z\) refines some member of \(F_z\), by composition of grouping witnesses.
- Therefore \(p\vee M\) stays in the required fibre.
- Since \(M\) is fixed by \(S\), the operation descends to \(P_W\).

Thus the displayed contraction proves actual contractibility, integrally and independently of coefficient choices.

For \(q:D_v\to(W,v)\), its lower fibre over \(z<v\) is exactly \(C_z\). Quillen’s homotopy fibre lemma therefore applies. It requires contractible lower fibres, not averaging over a group or a field hypothesis. See [Wachs, Theorem 5.2.1](https://math.miami.edu/~wachs/papers/toolnotes.pdf).

Finally,
\[
H_{i+1}(C_v,D_v)
 \cong \bigoplus_{a\in A_v}\widetilde H_i(\hat0,a),
\]
because the added vertices are incomparable maxima. Contractibility of \(C_v\) identifies this relative group with \(\widetilde H_i(D_v)\). This verifies the **same-degree** isomorphism (7).

The independent grouping audit found **608 fibres with more than one repeated-type orbit**. Every one had a nontrivial meet.

For the decrease in \(m\), \(b\) repeated block types require at least \(2b\) initial block occurrences. If \(b=m\) in content \(2m\), every occurrence must be a singleton and there can be no other block. Hence \(u=\hat0\). Thus \(u>\hat0\) indeed implies \(b<m\).

**4. Lemma 3: the quotient-space comparison**

This lemma does not identify an orbit-poset complex with a quotient complex without proof.

For squarefree upper blocks \(B_1,\dots,B_t\), equal upper blocks occur only in pairs. Such a pair uses both occurrences of every colour in its support, so different pairs have disjoint supports. Therefore
\[
H\cong(C_2)^h,\qquad h\le m.
\]

For \(z\in(\hat0,v)\), every element of \(T_z\) lies above a lift of \(z\): compose a grouping of \(z\) into its image with the assignment to upper-block slots.

If the join \(J\) of all lifts is below \(\hat1\), then
\[
p\longmapsto p\wedge J
\]
is an \(H\)-equivariant contraction. It remains above a lift of \(z\), hence remains in \(T_z\).

When \(J=\hat1\), the component argument at lines 225–238 is valid:

- Joining lifts cannot combine edges from different components of \(G_z\).
- Thus each component of \(G_v\) receives all its edges from one component of \(G_z\).
- A component of \(G_v\) with at least three vertices has a unique assignment, which must be its local top.
- A two-vertex component contributes either its top alone or two exchanged lifts whose join is the top.

The ambiguous components are independent. Their retracted product, with the global top removed, is the proper nonempty face poset of a cube. Coordinate reflections give a contractible quotient. Explicitly, the quotient of the cube boundary is
\[
\{t\in[0,1]^k:\max_i t_i=1\},
\]
which is homeomorphic to a simplex by normalization with \(\sum_i t_i\).

The application at line 252 is legitimate. A rank-preserving action cannot identify distinct faces of one simplex: their rank sets differ. The quotient is consequently a regular cell complex. On its face poset, the map
\[
[c]\longmapsto q(\min c)\in(\hat0,v)^{\mathrm{op}}
\]
is order preserving. Its lower fibres are the face posets of the **quotient spaces**
\[
|\Delta(T_z)|/H.
\]
This proves the claimed homotopy equivalence.

**Exact computer-assisted verification.**

| \(m\) | Squarefree upper endpoints | Proper fibres examined | Fibres with \(J=\hat1\) |
|---:|---:|---:|---:|
| 2 | 3 | 1 | 1 |
| 3 | 16 | 52 | 10 |
| 4 | 139 | 1,956 | 108 |
| **Total** | **158** | **2,009** | **119** |

Every join-top fibre had the stated independent two-lift structure. No structural counterexample was found.

**5. Lemma 4: why ANS-186 does not invalidate this comparison**

The essential hypotheses are:

- every original colour occurs at most twice;
- the two marked occurrences lie in the **same block of the specified upper endpoint**.

Both are used for the restricted interval, not only for the whole poset.

The small-rank cases are correct. If the marked upper block is exactly \(xx\), its refinement is an independent split/join choice, recolouring is an order isomorphism, and the involution acts trivially.

In the remaining case, double detachment has exactly the listed exceptional elements. Since the marked upper block contains an unmarked unit and the interval rank is at least three,
\[
\hat0<d_2(v)<v.
\]
The deletion is therefore genuinely contractible, equivariantly in the source.

The cancellation at line 305 also works after restricting the upper endpoint. Inside the \(\alpha\)-link, the combined marked block \(xx\) grows. Its detachment deletion \(J\) is nonempty and contractible. After collapsing the common detached subcomplex, the \(\alpha\)-cone attaches to the together-marked summands through
\[
L_\alpha\longrightarrow L_\alpha/J.
\]
It does not attach to separated summands, because \(\alpha\) cannot refine a partition with its marked occurrences separated.

These collapses commute with recolouring. Thus equations (12)–(14) describe the actual maps on the deletion and relative pairs.

For the remaining links:

| Link | Verification |
|---|---|
| \(a_i\) | The relevant target component has vertices \(xa_i,x,a_i\). A nontrivial switch separates the two \(x\)'s at the upper endpoint, which is forbidden. |
| \(c_{ij}\), \(i\ne j\) | Its component has vertices \(xa_i,xa_j,a_i,a_j\). Again, a nontrivial switch separates the two \(x\)'s. |
| \(c_{ii}\) | Replacing \(x_1a_i,x_2a_i\) by two simple units, then identifying them, gives exactly the smaller comparison with \(m-1\) doubled colours. Their upper blocks remain together. |

In the first two rows, the split-source initial vectors are independent apart from unchanged repeated pairs. The source coarsening poset is therefore the displayed abstract \(P_W\). The unique upper lift makes the restriction of \(q\) itself a homotopy equivalence by Lemma 2. This supplies a comparison of maps, not just an equality of homology ranks.

The long exact sequences of the pairs now prove that the canonical \(\phi\) is an integral homology isomorphism. This induction uses Lemma 2 and smaller instances of Lemma 4; it does not assume CM.

ANS-186’s \(\mu=(5)\) example lies outside the coordinate-total-at-most-two hypothesis. The present argument supplies precisely the extra control missing there.

**Exact computer-assisted verification.**

- All **413 together-marked upper fibres** in the six atom configurations and four off-diagonal configurations for \(m=2,3,4\) had a unique abstract upper lift.
- Independently constructed **chain-orbit correction complexes** gave:

| \(m\) | Together-marked intervals | Kernel generators, summed over those intervals | Result |
|---:|---:|---:|---|
| 2 | 4 | 0 | Acyclic |
| 3 | 26 | 40 | Acyclic |
| 4 | 249 | 26,994 | Acyclic |
| **Total** | **279** | **27,034** | **All integrally acyclic** |

The \(m=1\) case was also checked and has zero correction complex. Every generated kernel differential satisfied \(\partial^2=0\). These calculations used orbits of chains, not chains in an orbit poset.

**6. Transfer, exact exponents, and the induction**

For these rank-preserving actions, quotient cellular chains are chain coinvariants. The integral norm is
\[
N([c])=\sum_{g\in G}gc.
\]
It is well defined and satisfies
\[
\pi N=|G|\,\mathrm{id}.
\]
Fixed cells cause no problem: their stabilizer multiplicities remain in the sum. No division by stabilizer orders is being performed.

Consequently, if \(e\) annihilates source homology in a degree, then \(e|G|\) annihilates quotient homology in that degree.

This verifies both applications:

- In Lemma 3, the product of partition lattices has zero integral homology below top degree, so \(2^h\) annihilates the target’s lower homology.
- In Lemma 4, the source’s lower homology is annihilated by \(2^{m-1}\); the involution norm therefore gives \(2^m\).

The main induction is well founded:

1. \(m=0\) gives ordinary partition lattices.
2. A non-bottom lower endpoint reduces to \(b<m\).
3. A bottom interval has either squarefree upper blocks or a doubled colour together in an upper block.
4. Simple colours are adjoined afterward. Their detachment formula preserves a uniform annihilator through suspensions and direct sums.

The vector-configuration class in (15) is closed under taking subintervals because coarsening preserves total content. The argument retains the upper endpoint; it does not replace arbitrary intervals by unrestricted upper intervals.

For the whole proper part, the split source has a simple colour. In every proper upper interval leading to the global top, its marked block must grow. Repeated pointed detachment therefore gives integral homology only in the prescribed top degree. The source’s lower homology is zero, so one norm map gives the sharper annihilator \(2\).

Localization at \(2\) removes all these lower groups. The universal coefficient theorem then gives vanishing over every odd-characteristic field.

**Exact computer-assisted all-interval tests.**

| Shape | Elements | Strict intervals | Intervals with nonzero below-top integral homology |
|---|---:|---:|---:|
| \((2)\) | 2 | 1 | 0 |
| \((2,2)\) | 9 | 22 | 0 |
| \((2,2,2)\) | 66 | 559 | 0 |
| \((2,2,2,2)\) | 712 | 20,316 | 2 |
| \((2,2,1)\) | 26 | 127 | 0 |
| \((2,2,2,1)\) | 249 | 4,089 | 0 |
| **Total** | | **25,114** | **2** |

The two exceptional intervals are
\[
\begin{array}{c|cc}
\text{Interval}&\text{Below-top homology}&\text{Top homology}\\ \hline
(\hat0,abcd\mid abcd)&\widetilde H_3=(\mathbb Z/2)^6&
\widetilde H_4=\mathbb Z^{15}\\
\overline{V_{(2,2,2,2)}}&\widetilde H_4=(\mathbb Z/2)^6&
\widetilde H_5=\mathbb Z^{312}.
\end{array}
\]
All unlisted groups vanish. Thus the requested bounds survive every required small integral test.

**7. Top-rank formulas and larger computations**

The character calculation in lines 429–441 is correct. Averaging over the other \(m-1\) swaps gives
\[
N=\frac{(2m-1)!}{2^{m-1}},
\qquad
\operatorname{tr}(\tau)=(-1)^{m-1}(m-1)!.
\]
The required partition-lattice character is zero on nonuniform cycle types; its uniform-cycle values give the stated trace. This agrees with [Stanley, Lemma 7.2 and Theorem 7.3](https://math.mit.edu/~rstan/pubs/pubfiles/50.pdf).

Hence formula (17) and its values
\[
1,\ 1,\ 16,\ 312,\ 11352,\ 623640
\]
are correct.

For the double-block endpoint, formula (18) is correct for \(m\ge2\):
\[
\beta_{2m-4}
=
\frac{((m-1)!)^2+(-1)^{m-1}(m-1)!}{2}.
\]
The restriction is necessary because at \(m=1\) the proposed upper endpoint equals the bottom element.

The independent double-block computations gave:

| \(m\) | Closed interval elements | Möbius value | Integral reproduction |
|---:|---:|---:|---|
| 3 | 15 | 3 | \(\widetilde H_2=\mathbb Z^3\) |
| 4 | 117 | 15 | \(\widetilde H_3=(\mathbb Z/2)^6,\ \widetilde H_4=\mathbb Z^{15}\) |
| 5 | 1,293 | 300 | Full integral homology not reproduced |
| 6 | 18,776 | 7,140 | Full integral homology not reproduced |

For \(m=6\), the independent ordinary order-complex count was **17,102,134,241 nonempty simplices**. I did not complete an integral reduction of this complex. In particular, I do **not** certify independently the asserted multiplicities
\[
\widetilde H_5=\widetilde H_7=(\mathbb Z/2)^{120}.
\]
The accepted theorem and the computed Möbius value do certify the free top rank \(7140\); Lemma 3 also ensures that any lower integral homology here is annihilated by \(2\).

For \(V_{(2^5)}\), I independently counted **10,457 elements** and **1,038,612 strict intervals**. Its whole proper part still had **1,429,088,881 simplices after the implemented vertex deletions**. I did not perform the optional orbit-representative integral audit. Neither optional omission is an input to the accepted general proof.

**8. The finite classification inputs**

**Exact computer-assisted positive checks.** Every strict interval of every requested positive maximum was checked integrally.

| Shape | Elements | Strict intervals | Below-top free homology | Intervals with below-top torsion |
|---|---:|---:|---|---:|
| \((14)\) | 135 | 5,173 | None | 0 |
| \((8,3)\) | 401 | 19,377 | None | 2 |
| \((3,3,3)\) | 686 | 27,218 | None | 0 |
| \((4,4)\) | 109 | 1,808 | None | 2 |
| \((4,2,2)\) | 269 | 5,946 | None | 2 |
| **Total** | | **59,522** | **None** | **6** |

Every nonunit Smith factor found was \(2\). Thus these checks establish positivity over \(\mathbb Q\) and every odd-characteristic field, rather than merely at selected primes.

All 19,377 intervals of \((8,3)\) were additionally checked over \(\mathbb F_{1,000,003}\). Their Betti numbers agreed with the integral results, and all interval Euler characteristics agreed with independently calculated Möbius values.

**Exact computer-assisted negative checks.** All six witnesses were reproduced:

| Forbidden shape | Witness | Top dimension | Nonzero below-top group | Top group | \(\widetilde\chi\) |
|---|---|---:|---|---|---:|
| \((15)\) | Specified interval below \(7\mid8\) | 4 | \(\widetilde H_3=\mathbb Z\) | \(\mathbb Z^{23}\) | 22 |
| \((9,2)\) | Specified rank-three interval | 1 | \(\widetilde H_0=\mathbb Z\) | \(\mathbb Z^2\) | \(-1\) |
| \((5,4)\) | Whole proper part | 6 | \(\widetilde H_5=\mathbb Z\) | \(\mathbb Z^{14}\) | 13 |
| \((5,2,2)\) | Whole proper part | 6 | \(\widetilde H_5=\mathbb Z^6\) | \(\mathbb Z^{84}\) | 78 |
| \((4,3,2)\) | Whole proper part | 6 | \(\widetilde H_5=\mathbb Z\) | \(\mathbb Z^{143}\) | 142 |
| \((3,2,2,2)\) | Whole proper part | 6 | \(\widetilde H_5=\mathbb Z^9\) | \(\mathbb Z^{840}\) | 831 |

All unlisted reduced groups vanish, and no torsion occurs in these six witnesses.

For \((15)\), the lower endpoint is
\[
1\mid1\mid1\mid2\mid2\mid2\mid3\mid3.
\]
The closed witness interval has 77 elements.

For \((9,2)\), the stated endpoints are correct:
\[
u=a\mid a^2\mid a^2\mid a^3\mid b\mid ab,
\qquad
v=a^4\mid a^2b\mid a^3b.
\]
The \(b\)-free target \(a^4\) uses either \(a+a^3\) or \(a^2+a^2\); each choice forces the other two groups. Their proper Boolean images are disjoint hexagons. The calculation returned 12 proper vertices and 12 edges.

The largest witness, \((3,2,2,2)\), completed a full integral Morse-chain reduction. Its critical-cell counts in degrees \(1,\dots,6\) were
\[
1662,\ 47079,\ 316491,\ 814719,\ 889944,\ 347130,
\]
and the corresponding boundary ranks were
\[
0,\ 1662,\ 45417,\ 271074,\ 543645,\ 346290.
\]
There were no nonunit Smith factors. In particular,
\[
347130-346290=840,
\qquad
889944-543645-346290=9.
\]

An additional nine-link double-detachment audit agreed with this result. It also exposed why one must not assume those links are all CM: the atom merging the marked colour with the multiplicity-three colour has
\[
\widetilde H_4=\mathbb Z^7,\qquad
\widetilde H_5=\mathbb Z^{630}.
\]
This lies outside Lemma 4’s all-twos hypothesis and is not a counterexample to that lemma.

**9. Exhaustiveness of the classification**

After deleting simple colours, write the core in decreasing order. Every remaining part is at least two.

| Number of core parts | Exhaustive alternatives |
|---|---|
| At least four | A part at least three forces \((3,2,2,2)\); otherwise the core is all twos. |
| Three | Largest part at least five forces \((5,2,2)\). Largest part four either forces \((4,3,2)\) or gives \((4,2,2)\). Otherwise the core lies below \((3,3,3)\). |
| Two | Second part at least four gives either \((4,4)\) or containment of \((5,4)\). Otherwise the second part is two or three; first part at least nine forces \((9,2)\), and the remaining cases lie below \((8,3)\). |
| One | At most fourteen, or containment of \((15)\). |
| Zero | An ordinary partition lattice. |

This case distinction is exhaustive.

Containment propagates the verified positive cases downward and the six obstructions upward. Simple-colour detachment handles all deleted parts equal to one. The all-twos theorem handles the sole infinite remaining core family.

Each negative witness has a nonzero free integral group below top degree, so the obstruction survives over every field. Each positive case has only \(2\)-primary lower homology, which disappears in characteristic zero and every odd characteristic.

Therefore
\[
\boxed{
V_\lambda\text{ is CM over }K
\iff
\lambda\text{ contains none of }
(15),(9,2),(5,4),(5,2,2),(4,3,2),(3,2,2,2)
}
\]
for every field \(K\) of characteristic zero or odd characteristic.

**10. Verification methods, artifacts, and limits**

The independent programs used:

- nondecreasing vector-partition enumeration and binary-merge reachability;
- separate occurrence-packing checks of the order;
- homotopy-preserving dominated-vertex deletions;
- ordinary augmented simplicial boundaries;
- integral unit elimination and residual Smith normal forms;
- an explicit acyclic vertex matching with integral boundary projection for larger complexes;
- genuine chain-orbit correction complexes for the quotient comparison.

Implementation checks included:

- **400 random integer matrices** against full SymPy Smith normal forms;
- **5,394 occurrence-packing order comparisons**;
- **783 intervals** comparing unreduced boundaries with reduced/cleared calculations;
- **774 intervals** comparing Morse and ordinary integral calculations;
- a separate torsion-bearing \(V_{(2^4)}\) comparison;
- complete interval-coverage and Euler-characteristic checks.

The retained principal artifacts are:

| Files | Purpose |
|---|---|
| `audit195.py`, `validate195.py` | Independent posets, integral boundaries, modular checks, and validation |
| `graph195.py`, `graph_results.json` | Exhaustive grouping-switch and meet tests |
| `squarefree195.py`, `squarefree_results.json` | Squarefree-upper fibre structure |
| `links195.py`, `links_results.json` | The 413 unique-upper-lift tests |
| `comparison195.py`, `comparison*.json` | Integral correction complexes |
| `morse195.py`, `morse3222_0.json` | Integral Morse reduction, including the largest negative witness |
| `all_*.json`, `records_*.jsonl` | Complete all-interval results |
| `witness195.py`, `witness*.json`, `witness_links195.py` | Six obstructions and additional link checks |
| `double195.py`, `double*.json`, `m5_feasibility.json` | Larger-case counts and disclosed reproduction limits |
| `final195.py`, `verification195.json` | Final coverage checks and 44 artifact hashes |

Final verification returned **PASS**, covering **84,636 exact interval records**, all six witnesses, and the structural comparisons, at **2026-12-14 10:57:17 JST**, read with `TZ=Asia/Tokyo date`.

The longest completed calculation took approximately **500.25 seconds**. The largest recorded peak RSS among completed runs was **3,222,683,648 bytes**, below 4 GB. Earlier exploratory calculations were stopped or reached a memory guard; their incomplete outputs were not treated as completed homology computations. Priority adjustment was refused, and execution continued as expressly permitted.

No Lean, `pgrep`, outward writes, MathOverflow retrieval, or Stack Exchange retrieval was used. The answer file was not written manually. External inspection was limited to the cited Wachs and Stanley sources; this report makes no novelty claim.