| Claim in ANS-202 | Referee conclusion | Verdict |
|---|---|---|
| **P1: lattice** | Exactly \((1^n)\), \((2),(3),(4),(2,1),(2,2)\) | **ESTABLISHED** |
| **P2: global upper diamond condition** | Every shape | **ESTABLISHED** |
| **P2: global lower diamond condition** | \((n),(n,1)\) for arbitrary \(n\ge1\), and \((1^n)\) for \(n\le3\) | **ESTABLISHED** |
| Upper diamond condition in every interval | \((a,1^j)\), \(1\le a\le3\), and shapes contained in \((7),(4,2),(2,2,2)\) | **ESTABLISHED**, including independent verification of the finite bases |
| Lower diamond condition in every interval | \((n)\), \(n\le7\); \((n,1)\), \(n\le4\); and \((1^n)\), \(n\le3\) | **ESTABLISHED**, including independent verification of the finite bases |
| Atomistic | Exactly \((1^n),(2),(2,1)\) | **ESTABLISHED** |
| Coatomistic | Exactly \((2^m,1^j)\), \(0\le m\le2\) | **ESTABLISHED** |
| Complemented as a bounded poset | Exactly \((2^m,1^j)\), with arbitrary \(m,j\) | **ESTABLISHED** |
| **P3: rank-two interval types** | Exactly six, with \(1,\ldots,6\) middle elements | **ESTABLISHED** |
| **P3: rank-three interval types** | Exactly **1,421**; the independently generated isomorphism catalogue agrees with the supplied catalogue | **ESTABLISHED WITH CORRECTION**: add the translation argument explaining the \((2,2,2)\) equality-signature reduction |
| Disconnected rank-three proper parts | Exactly \(C_6\sqcup C_6\), with \(\mu=-1\) | **ESTABLISHED** |
| Every rank-three interval connected | Exactly the shapes avoiding \((19),(9,2),(5,5),(5,2,2),(3,2,2,2)\) | **ESTABLISHED**; clarify “two groupings” as “two pair-type groupings” |
| **P4: characteristic polynomial splits over \(\mathbb Z\)** | Exactly \((n),(1^n),(2,1),(2,2)\) | **ESTABLISHED** |
| **P5: rank symmetry and self-duality** | Both hold exactly when \(|\lambda|\le3\) | **ESTABLISHED** |

I am an AI system. No human has checked this report.

All line references below refer to [ANS-202](ANS-202-codex-lattice-properties.md), unless another document is named. Shapes are nonempty, and containment means coordinatewise containment after sorting and padding with zeros. The conclusions marked **proved** have mathematical arguments; those marked **numerical** are exact finite computations with their ranges stated. No conjectural step is used to establish a classification.

The verification programs were written independently. No program in REQ-202 was read or executed. Its rank-three **data catalogue** was opened only after the independent census had produced 1,421 types. This was a referee audit with ANS-202 available, not a blind discovery exercise.

**1. Preliminary definitions and inheritance are correct.**  
**Proved — lines 20–50.** Covers are precisely elementary merges of two block occurrences, and the rank is \(N-\#\text{blocks}\). For \(\mu\preceq\lambda\), adjoining the surplus singleton multiset \(E\) identifies \(V_\mu\) with the lower interval below \(\{\mu\}\uplus E\).

Order reflection deserves the cancellation argument given in the report: in any grouping into a target containing the prescribed singleton blocks \(E\), each such target must receive an identical singleton source. Removing these source–target pairs leaves a grouping between the remaining partitions. This works even when surplus singletons have repeated colours.

Consequently, the uses of lower-interval inheritance for latticehood, atomisticity, and the global lower diamond condition are valid. The interval-wise diamond conditions and local interval assertions are also inherited. This argument does **not** justify cancellation of arbitrary common nonsingleton blocks; the later normalization proof correctly addresses that separate issue.

**Proved — lines 52–72.** The simple-colour table follows from the classifications. The interval below \(ab\mid ab\) in \(V_{(2,2)}\) is a three-element chain, establishing the stated limitations on interval inheritance. Likewise,
\[
[1\mid1\mid1\mid4,\ 7]\cong V_{(3,1)}:
\]
the block containing the original \(4\) is uniquely recognizable by its size, while all other blocks together have mass at most three. Thus integral splitting is not generally interval-hereditary.

**2. P1: the lattice classification is correct.**  
**Proved — lines 74–127.** Each of the three claimed minimal obstructions has two distinct common upper bounds one rank above the two chosen elements. These bounds are therefore minimal, so the join does not exist.

The requested six negative shapes have the following explicit certificates. Here juxtaposition denotes the contents of one block.

| Shape | Two elements | Two minimal common upper bounds |
|---|---|---|
| \((5)\) | \(1\mid1\mid3,\quad1\mid2\mid2\) | \(1\mid4,\quad2\mid3\) |
| \((3,1)\) | \(a\mid a\mid ab,\quad a\mid a^2\mid b\) | \(a\mid a^2b,\quad a^2\mid ab\) |
| \((2,1,1)\) | \(a\mid b\mid ac,\quad a\mid ab\mid c\) | \(a\mid abc,\quad ab\mid ac\) |
| \((3,2)\) | \(a\mid a\mid ab\mid b,\quad a\mid a^2\mid b\mid b\) | \(a\mid a^2b\mid b,\quad a^2\mid ab\mid b\) |
| \((2,2,1)\) | \(a\mid b\mid ac\mid b,\quad a\mid ab\mid c\mid b\) | \(a\mid abc\mid b,\quad ab\mid ac\mid b\) |
| \((2,2,2)\) | \(a\mid b\mid ac\mid b\mid c,\quad a\mid ab\mid c\mid b\mid c\) | \(a\mid abc\mid b\mid c,\quad ab\mid ac\mid b\mid c\) |

**Numerical.** Every displayed upper bound was independently checked to cover both corresponding elements.

Only the first three shapes are containment-minimal. Avoiding them leaves precisely the proposed positive list:

- Squarefree shapes give ordinary partition lattices.
- \(V_{(2)}\) and \(V_{(3)}\) are chains.
- \(V_{(2,1)}\cong B_2\).
- \(V_{(4)}\) is a Boolean diamond above its unique atom, with a minimum adjoined below it.
- For \(V_{(2,2)}\), the incidence table at lines 108–116 is correct. Every pair of distinct atoms has exactly one common coatom, every pair of distinct coatoms has at most one common atom, and an incomparable atom–coatom pair has only the endpoints as common bounds.

These observations prove both joins and meets in every positive case. No additional minimal nonlattice shapes are needed.

**3. P2: both global diamond classifications are correct.**  
**Proved — lines 131–163.** For the upper condition, label the block occurrences of the common lower element. Two distinct covers correspond to distinct pair merges. Disjoint pairs can both be merged; intersecting pairs can be replaced by a triple merge. In either case the resulting element covers both given covers.

For the lower condition, the three negative certificates are:

| Shape | Two coatoms with no common atom |
|---|---|
| \((2,2)\) | \(a^2\mid b^2,\quad ab\mid ab\) |
| \((2,1,1)\) | \(a^2\mid bc,\quad ab\mid ac\) |
| \((1^4)\) | \(ab\mid cd,\quad ac\mid bd\) |

These are rank-three posets, so the absence of a common atom is exactly the absence of a common lower cover.

Avoiding these shapes gives the asserted positive families. For \((n)\) and \((n,1)\), splits of distinct block occurrences can be performed independently. For distinct splits of the same block \(B\), choose the pure side when \(B\) contains the unique simple colour, and the smaller side otherwise. Writing the two chosen sizes as \(i<j\), the three nonzero blocks
\[
a^i,\qquad a^{j-i},\qquad B-a^j
\]
give a common lower cover. The remaining squarefree cases have mass at most three.

**4. P2: both interval-wise diamond classifications are correct.**  
**Proved and numerical — lines 165–239.** I checked all six upper obstruction certificates at lines 198–203, including:

1. both designated elements cover the lower endpoint;
2. both refine the upper endpoint;
3. their global common cover is unique;
4. that cover does not refine the designated upper endpoint.

The six unique common covers are exactly those listed at lines 207–212. Both lower certificates at lines 220–224 also pass: their unique global common lower covers lie outside the relevant intervals.

Thus the minimal exclusions are indeed
\[
\begin{array}{c|l}
\text{total upper}&(8),(5,1),(4,1,1),(3,3),(3,2,1),(2,2,1,1),\\
\text{total lower}&(8),(5,1),(2,2),(2,1,1),(1^4).
\end{array}
\]

For the infinite upper-positive family \((a,1^j)\), \(a\le3\), the grouping argument at line 226 is valid. Blocks containing simple colours have forced destinations. The remaining pure blocks have total mass at most three. Unit occurrences are interchangeable, and a block of size at least two can fit in at most one residual destination. Therefore the endpoint grouping is unique up to equal occurrences. Lifts of both cover merges can be placed in this grouping and completed there.

The remaining positive cases are supplied by the following independently reproduced finite checks.

| Base | Elements | Condition | Forks | Fork–bound pairs |
|---|---:|---|---:|---:|
| \((7)\) | 15 | Total upper | 19 | 60 |
| \((4,2)\) | 29 | Total upper | 82 | 237 |
| \((2,2,2)\) | 66 | Total upper | 342 | 1,116 |
| \((7)\) | 15 | Total lower | 19 | 97 |
| \((4,1)\) | 12 | Total lower | 16 | 43 |
| \((1,1,1)\) | 5 | Total lower | 3 | 3 |

Every common bound was checked. These computations verify the stronger interval-wise conditions, not just their global versions.

**5. P2: atomisticity, coatomisticity, and complementedness are correct.**

**Proved — atomisticity, lines 241–266.** An atom is a feasible unordered pair type. It lies below a partition precisely when some block contains that pair. The three negative examples work:

- The top of \(V_{(3)}\) has just one atom below it.
- \(ab\mid ab\) in \(V_{(2,2)}\) has just the \(AB\) atom below it.
- The atoms below \(ab\mid ac\) in \(V_{(2,1,1)}\) also lie below the incomparable \(a\mid abc\).

Lower-interval inheritance propagates these failures. The remaining squarefree and small Boolean cases are atomistic.

**Proved — coatomisticity, lines 268–282.** The subset-sum criterion
\[
q\le C\text{ for every coatom }C\ge p
\iff S(p)\subseteq S(q)
\]
is correct: a nonzero proper subset sum \(s\) determines the coatom \(s\mid(\lambda-s)\), up to complementation.

If a colour occurs at least three times, its double atom lies below every coatom, so the bottom is not their meet. For \((2,2,2)\),
\[
p=ab\mid ac\mid bc,\qquad q=a\mid b\mid c\mid abc
\]
satisfy \(S(p)\subseteq S(q)\), but \(q\nleq p\). Adding surplus singletons preserves both facts.

The positive proof is valid, but the residual-cut step benefits from this explicit expansion. For **every subset** of the \(p\)-blocks, a subset-sum witness in \(q\) must select exactly the simple-colour-containing \(q\)-blocks forced to those destinations. Subtracting them shows that every subset sum of the residual capacities remains a subset sum of the unforced blocks.

There are at most two residual colours, each occurring at most twice:

- With no mixed block, assign each colour separately.
- With two mixed blocks, both are \(ab\), and every residual bin has equal coordinates.
- With one mixed block, some bin contains both colours. Otherwise the cut consisting of all bins containing \(a\) would require all \(a\)'s and no \(b\)'s, which is impossible. A doubled coordinate in the mixed block uses both available copies; the corresponding singleton-bin cut therefore forces enough capacity for that whole block.

The mixed block can thus be placed, and remaining singletons fill the bins. This proves \(q\le p\), as required.

**Proved — complementedness, lines 284–288.** The negative argument works for every multiplicity at least three. A candidate complement of the double-\(a\) atom must separate all \(a\)'s into distinct blocks. Merging two such blocks gives a common upper bound strictly below the top.

For the positive construction, each colour belongs wholly to one component of the graph on the blocks of \(p\). The proposed \(q\) introduces no pair type already present in a \(p\)-block, so the only common lower bound is the bottom.

For the upper-bound argument, fix any grouping from \(p\) to a common upper bound \(v\). A split repeated colour has both copies together in \(q\), so its two endpoint blocks in \(p\) must go to the same block of \(v\). Hence each graph component has one destination. The final merged \(q\)-block contains a colour from every component, forcing all these destinations to coincide. Therefore \(v=\hat1\).

This proves complementedness without assuming a common labelling for two unrelated grouping witnesses. Intersecting with P1 gives the complemented-lattice list at lines 290–296.

**Numerical.** For all 20 nonempty shapes \((2^m,1^j)\) with \(m+j\le5\), every one of the **16,594 elements** had a verified complement. Both complete common-bound sets were checked.

**6. P3: the six rank-two types and the width thresholds are correct.**  
**Proved — lines 311–331.** A rank-two grouping consists of either one triple merge or two pair merges.

If a two-pair grouping has an output equal to an active input, the equality crosses its two fibres and allows regrouping into a triple merge. If no triple grouping exists, there is no such cancellation, so the endpoint difference fixes the four active inputs. The unordered equality
\[
\{x+y,z+w\}=\{x+z,y+w\}
\]
forces equal pair types. There are therefore at most two middle elements in this case.

For a triple grouping with seeds \(x,y,z\), put \(T=x+y+z\). There is one ordinary middle element for each distinct omitted seed value. Any additional middle must first merge that omitted seed with an existing spectator equal to the complementary pair sum, producing \(T\), and subsequently recreate that spectator.

This description is exhaustive: an alternative two-pair grouping must have precisely this cancellation pattern. Ordinary middle elements produce a proper subsum of \(T\); additional ones produce \(T\). Distinct omitted seed values give distinct additional pair types. Thus there are at most three of each kind, giving the bound six.

The Möbius value is
\[
\mu=m-1
\]
for \(m\) middle elements.

An explicit width-six interval already occurs in \(V_{(18)}\):
\[
u=1\mid2\mid3\mid3\mid4\mid5,\qquad
v=3\mid4\mid5\mid6.
\]
Its six middle elements are
\[
\begin{gathered}
3\mid3\mid3\mid4\mid5,\qquad
2\mid3\mid4\mid4\mid5,\qquad
1\mid3\mid4\mid5\mid5,\\
2\mid3\mid3\mid4\mid6,\qquad
1\mid3\mid3\mid5\mid6,\qquad
1\mid2\mid4\mid5\mid6.
\end{gathered}
\]

**Proved and numerical — lines 333–390.** The complete threshold table is correct:

| Threshold \(M(\lambda)\ge m\) | Containment-minimal shapes |
|---:|---|
| 1 | \((3),(2,1),(1^3)\) |
| 2 | \((4),(2,1),(1^3)\) |
| 3 | \((6),(3,1),(2,2),(1^3)\) |
| 4 | \((9),(6,1),(4,2),(3,3),(2,2,1)\) |
| 5 | \((13),(7,2),(6,3),(5,4),(3,2,2)\) |
| 6 | \((18),(9,3),(6,6),(3,3,3)\) |

The larger thresholds follow from the contents
\[
2x+2y+z,\qquad 3x+2y+2z,\qquad 3(x+y+z)
\]
for three distinct seeds, together with the two-equal-seed possibility \(5x+2y\) for width four. The coordinate arguments at lines 358–366 give precisely the displayed minima.

For width six, the seed triples
\[
(1,2,3),\quad(A,2A,B),\quad(A,B,A+B),\quad(A,B,C)
\]
give the four minima, respectively. Direct enumeration verified six middles in each case. The subthin, thin, and constant-width consequences at lines 368–390 also follow correctly, including the vacuous cases.

**7. P3: the finite reduction is valid, with an explicit configuration bound.**  
**Proved — lines 430–450.** Choose an endpoint grouping maximizing singleton fibres. Let \(A\) be its active source occurrences and let \(q\) be its active targets. For rank difference three,
\[
|A|=3+q,\qquad 1\le q\le3.
\]
No active source equals an active target: making that source a singleton fibre and substituting the target’s former inputs into its previous fibre would increase the singleton count.

For any saturated chain, compose its grouping witnesses and relabel equal occurrences to maximize fixed spectator pairs. A disturbed spectator cannot be a singleton input or have a singleton fibre: swapping the appropriate equal sources or targets would fix another spectator without breaking a fixed pair.

Identifying a disturbed spectator’s source with its target gives a forest. Mass strictly increases along its internal edges, so cycles are impossible. Its leaves are active sources, roots are active targets, and every internal vertex has at least two children. Thus there are at most \(3-q\) disturbed spectators in any one forest.

The final cancellation step at line 450 is also justified. Normalize a saturated chain through an element to obtain surjectivity after removing surplus spectators. Normalize a saturated chain through a comparable pair to obtain order reflection. A spectator fixed in the composed grouping cannot have been merged at any intermediate stage. This is the necessary argument that unrestricted common-block cancellation would not supply.

The resulting bounds can be made explicit:

| Profile | Active leaves | Bound on retained spectators | Bound on lower blocks |
|---|---:|---:|---:|
| \((4)\) | 4 | 10 | 14 |
| \((3,2)\) | 5 | 9 | 14 |
| \((2,2,2)\) | 6 | 0 | 6 |

For \((4)\), the possible spectator subsets are the six labelled pairs and four labelled triples. Retaining the maximum necessary multiplicity of each value uses at most ten occurrences.

For \((3,2)\), every forest disturbs at most one spectator, whose value is a pair sum. If the ten possible pair sums have at most nine distinct values, the bound is immediate. If all ten are distinct, each of the two target values permits at most one distinguished pair. There are then at most two active groupings and at most six spectator values from their complementary triples.

Consequently every rank-three interval has a representative with at most **14 lower blocks and 11 upper blocks**.

There is also an explicit finite scalar-mass bound independent of the catalogue. Project the \(k\) active leaves generically to positive rationals, preserving all subset-sum equalities and fixing all strict comparison signs. Scale so that the strict inequalities and positivity constraints have right-hand side one. Choose a vertex of the face minimizing the sum of the weights. Its \(k\) independent tight equations have coefficients in \(\{-1,0,1\}\) and right-hand sides in \(\{0,1\}\). Cramer’s rule and Hadamard’s inequality, followed by multiplication by the determinant, give positive integer leaf weights at most
\[
\left\lfloor k^{k/2}\right\rfloor=16,\ 55,\ 216
\]
for \(k=4,5,6\), respectively.

Including retained spectators gives mass bounds
\[
448,\qquad1265,\qquad1296.
\]
Thus **mass 1,296 is a sufficient a priori scalar bound**. The smaller bound 168 in ANS-202 is a separately verified property of its catalogue representatives.

**8. P3: one explanation in the equality-signature reduction needs correction.**  
**ESTABLISHED WITH CORRECTION — lines 463–484.** The first and last merge pair types determine atoms and coatoms because the signed change
\[
e_{x+y}-e_x-e_y
\]
uniquely determines the unordered input pair. The comparisons listed for profiles \((4)\) and \((3,2)\) suffice.

For \((3,2)\), the apparently missing pair–triple comparison is correctly handled at line 476. Distinct candidate pairs either have equal sums or their sums add to the total. Disjoint pairs cannot satisfy the latter condition; overlapping pairs reduce it to one leaf equalling the sum of two other leaves.

The \((2,2,2)\) row at line 473 lists only “Pair–pair,” besides individual-leaf equalities. Add the following justification:

> Translate all six scalar leaf weights by the same sufficiently large positive integer. This preserves individual-leaf equalities and all pair–pair equalities, while making every pair sum larger than every individual leaf. Hence every relevant signature has a representative with no active-source/active-target cancellation.

Without this sentence, the table does not explain why omitted singleton–pair comparisons cannot affect admissibility. With it, the reduction is complete. My independent generator explicitly performs this translation.

The exact feasibility argument at lines 478–484 is correct. After writing distinct scalar values in terms of positive gaps, feasibility is equivalent to
\[
Eg=0,\quad g>0
\iff
Eh=-E\mathbf1,\quad h\ge0.
\]
A feasible nonnegative support can be reduced to independent columns and extended to a column basis. Exact rational basis enumeration is therefore sufficient. No floating-point feasibility decisions were used in the independent census.

**9. P3: the independent census reproduces 1,421 types exactly.**  
**Numerical, exhaustive after the proved reduction.** The independently generated equality signatures and graph counts are:

| Profile | Feasible signatures | Isomorphism types produced |
|---|---:|---:|
| \((4)\) | 36 | 1,270 |
| \((3,2)\) | 406 | 160 |
| \((2,2,2)\) | 296 | 4 |
| Union | — | **1,421** |

The implementation enumerated **37,773 configurations**. It constructed incidence graphs by enumerating merge chains within every admissible forest, then used exact bipartite graph canonicalization. Isomorphisms preserve the atom and coatom ranks.

After this census was complete, comparison with the permitted ANS-202 data file established:

- identical sets of 1,421 canonical graph forms;
- identical multisets of
  \[
  (\#\text{atoms},\#\text{coatoms},\#\text{covering pairs},\mu);
  \]
- **520 distinct invariant quadruples**, with matching multiplicities;
- the claimed range of one through 25 vertices in each middle rank;
- exactly the claimed Möbius values \(-41,-40,\ldots,0\).

For \(k=0,\ldots,41\), the independently reproduced number of types with \(\mu=-k\) is
```text
5,11,18,24,37,45,49,49,64,69,67,56,69,59,
59,64,65,63,65,53,54,55,54,40,35,36,38,19,
19,21,15,12,7,7,6,3,4,1,1,1,1,1
```

Every supplied representative was additionally reconstructed directly: atoms were generated by merging lower blocks, potential coatoms by splitting upper blocks, and incidences by one further merge. All **1,421** reconstructions matched their records. The maximum supplied mass is **168**, and the maximum number of lower blocks is **14**.

The inspected catalogue has the stated SHA-256:
```text
2eb34301aad6850629ad57eeb7ad81c8a74557071a06175ea46036a6c2e50e2f
```

The formula at lines 408–411,
\[
\mu=a+b-e-1,
\]
is correct: each coatom contributes its degree minus one to the bottom Möbius recurrence.

**10. P3: the disconnected type and its five minimal shapes are correct.**  
**Proved — lines 547–577.** Every individual forest image has connected proper part: its labelled source is a rank-three product of partition lattices, and any two atoms there have a join of rank at most two. The rank-preserving image remains connected.

A forest using spectators shares an atom with its flattened active grouping. Profile \((4)\) has only one active grouping. Any two active groupings of profile \((3,2)\) share an atom. Therefore disconnectedness requires profile \((2,2,2)\).

Distinct pair-type matchings cannot share a pair type, by the rank-two uniqueness argument after removing that pair. There are at most two such matchings. If three existed, a smallest scalar leaf \(a\) would have three distinct partners \(b,c,d\), and the targets would be \(a+b,a+c,a+d\). The remaining two leaves would sum to \(2a\), hence both equal \(a\). Whether or not one partner equals \(a\), these sources force a unique pair-type matching, a contradiction.

A matching containing a repeated pair type cannot have a disjoint second matching: its two equal targets cannot use any of the four occurrences in the repeated pairs without reproducing that pair type. The other two occurrences cannot fill both targets.

Thus a disconnected proper part consists of exactly two ordinary \(B_3\) proper parts:
\[
C_6\sqcup C_6,\qquad \mu=6+6-12-1=-1.
\]

**Numerical — lines 511–540.** All five supplied witnesses were independently reconstructed.

| Shape | Lower endpoint | Upper endpoint |
|---|---|---|
| \((19)\) | \(1\mid2\mid2\mid3\mid5\mid6\) | \(4\mid7\mid8\) |
| \((9,2)\) | \(a\mid a^2\mid a^2\mid a^3\mid b\mid ab\) | \(a^4\mid a^2b\mid a^3b\) |
| \((5,5)\) | \(a\mid a^2\mid b\mid b^2\mid ab\mid ab\) | \(ab^2\mid a^2b\mid a^2b^2\) |
| \((5,2,2)\) | \(a\mid b\mid c\mid a^2\mid ab\mid ac\) | \(abc\mid a^2b\mid a^2c\) |
| \((3,2,2,2)\) | \(b\mid c\mid d\mid ab\mid ac\mid ad\) | \(abc\mid abd\mid acd\) |

Each has six atoms, six coatoms, twelve incidences, and two six-vertex components with every vertex of degree two.

**Wording correction — line 521.** Replace “exactly two groupings” by “exactly two pair-type groupings.” The labelled source-pairing counts are respectively
\[
3,\ 3,\ 3,\ 2,\ 2,
\]
while the number of pair-type groupings is two in every case. This does not change the interval graphs or the theorem.

**Proved — lines 555–586.** The minimality argument is valid. The alternating six-cycle gives sources
\[
b_1+p,b_2+p,b_3+p,\qquad b_1+q,b_2+q,b_3+q,
\]
where the \(b_i\) are distinct, \(p,q\) have disjoint support, \(h=p+q\ne0\), and
\[
\nu=2(b_1+b_2+b_3)+3h.
\]
No target may equal a source.

Every positive coordinate of \(\nu\) is at least two and one is at least three. Four or more coordinates therefore force \((3,2,2,2)\). The remaining exclusions can be checked explicitly:

- With three coordinates, avoiding \((5,2,2)\) bounds every coordinate by four. A two-sided shift leaves insufficient capacity for three distinct seeds. The only one-sided possibility has seeds \(A,B,A+B\) and shift \(C\), producing a target–source collision.
- With two coordinates, avoiding \((9,2)\) and \((5,5)\) bounds the content by \((8,4)\). The surviving seed-capacity case is again \(A,B,A+B\), with shift \(A\), producing a collision. A shift on the second coordinate makes the required distinct pure seeds exceed the available capacity.
- With one coordinate and mass at most 18, the only possibilities are shift \(1\) with seeds \(1,2,3\) or \(1,2,4\), and shift \(2\) with seeds \(1,2,3\). Each has a target equal to a source.

The five witnesses and lower-interval embedding prove the converse. They form a containment antichain, establishing minimality.

**11. The rank-three classification is consistent with ANS-190.**  
The rational-CM obstructions in ANS-190, lines 332–367, are
\[
(15),(9,2),(5,4),(5,2,2),(4,3,2),(3,2,2,2).
\]

Every disconnected-rank-three obstruction contains one of these: \((19)\) contains \((15)\), \((5,5)\) contains \((5,4)\), and the other three occur on both lists.

Conversely, \((15),(5,4),(4,3,2)\) avoid all five rank-three obstructions. Their rational-CM failures arise in higher rank:

| Shape | Witness rank | Nonzero homology below top dimension |
|---|---:|---|
| \((15)\) | 6 | \(\widetilde H_3(-;\mathbb Q)\ne0\), top dimension 4 |
| \((5,4)\) | 8 | \(\widetilde H_5(-;\mathbb Q)\ne0\), top dimension 6 |
| \((4,3,2)\) | 8 | \(\widetilde H_5(-;\mathbb Q)\ne0\), top dimension 6 |

**Numerical.** Exact rational boundary-rank computations independently reproduced Betti number one in each indicated dimension. Thus connectedness of every rank-three interval is strictly weaker than rational CM. The rank-three result does not resolve the remaining rational-CM family discussed in ANS-190.

**12. P4: the negative proof applies to every excluded shape.**  
**Proved — lines 623–701.** This proof does not infer nonsplitting from a bad lower interval.

Let \(s,a,b\) count colours of multiplicity one, at least two, and at least three, respectively, and put \(d=s+a\). For \(N\ge3\), write
\[
\chi_\lambda(t)=t^{N-1}-At^{N-2}+Et^{N-3}+\cdots.
\]
The pair-type count and rank-two count give
\[
A=\binom d2+a,
\qquad
D:=E-\binom A2
=-\binom d3+a\binom{d-1}{2}+b(d-1).
\]

The forced-root argument at lines 625–651 is correct. Merging the blocks of two specified simple colours defines a closure operator. For every fixed point \(y\), its closure fibre has total bottom Möbius weight zero. Applied to partitions separating a chosen set of simple colours, this gives
\[
\chi_\lambda(t)=\prod_{i=1}^{s-1}(t-i)\,R_\lambda(t),
\qquad R_\lambda(t)\in\mathbb Z[t],
\]
with an empty product when appropriate.

If all roots are integers, then every residual root \(r\), including a negative integer, satisfies
\[
\binom r2=\frac{r(r-1)}2\ge0.
\]
Vieta’s formulas therefore imply
\[
0\le\sum_{r\text{ root of }R_\lambda}\binom r2
=-D-\binom s3.
\]
But
\[
D+\binom s3
=
\sum_{j=s}^{d-1}
\left(\binom{d-1}{2}-\binom j2\right)
+b(d-1).
\]
This is positive whenever \(a\ge2,d\ge3\), or \(b\ge1,d\ge2\), excluding all those shapes.

Apart from \((2,2)\), the remaining mixed family is \((2,1^s)\). Equality in the preceding inequality forces all residual integer roots to lie in \(\{0,1\}\). For \(s\ge1\), the residual polynomial has degree two and root sum
\[
A-\binom s2=s+1.
\]
For \(s\ge2\), this exceeds two, giving the required contradiction. The case \(s=0\) is the one-colour shape \((2)\).

This exhausts **all** excluded shapes.

The positive formulas at lines 607–618 are correct:
\[
\begin{array}{c|c}
\lambda&\chi_\lambda(t)\\ \hline
(1)&1\\
(n),\ n\ge2&t^{n-2}(t-1)\\
(1^n)&\prod_{i=1}^{n-1}(t-i)\\
(2,1)&(t-1)^2\\
(2,2)&(t-1)^3.
\end{array}
\]
The minimal failures are explicitly
\[
\chi_{(3,1)}=(t-1)(t^2-t+1),\qquad
\chi_{(2,1,1)}=(t-1)(t^2-3t+3).
\]
Both quadratic discriminants are \(-3\).

The ancillary formulas at lines 703–712 and the modular-chain explanation for \(V_{(2,2)}\) at lines 714–720 also check out.

**Numerical.** Full characteristic-polynomial coefficient vectors were independently computed for **all 271 shapes of mass at most 12**. Exact integer-root division found precisely **25** completely split polynomials, exactly the stated list.

**13. P5: rank symmetry and self-duality are correctly classified.**  
**Proved — lines 740–758.** For \(N\ge2\), the atom and coatom counts are
\[
A=\binom d2+a,\qquad
C=\frac{\prod_i(\lambda_i+1)-2+
\mathbf1_{\text{all }\lambda_i\text{ even}}}{2}.
\]
The second formula counts proper nonzero subvectors modulo complementation, including the unique fixed subvector when all multiplicities are even.

For \(d\ge3\),
\[
C\ge2^{d-1}(3/2)^a-1
\ge2^{d-1}-1+2^{d-2}a.
\]
This exceeds \(A\) for \(d\ge4\), and for \(d=3,a>0\). The remaining two-colour and one-colour calculations at line 756 leave only mass at most three.

Thus every shape of mass at least four fails rank symmetry already at the atom/coatom ranks, and consequently cannot be self-dual. Every bounded graded poset of rank at most two is self-dual by interchanging its endpoints and fixing its middle elements. The one-point case uses the identity.

**Numerical.** The complete rank vectors for all 271 shapes through mass 12 have exactly six symmetric cases, namely the six listed at lines 735–738.

**14. Independent computational coverage and reproducibility.**

| Computation | Completed range | Result |
|---|---|---|
| P1/P2 direct order-property checks | All 96 shapes of mass at most 9; 101,448 elements | Every classification agrees |
| Additional P1/P2 checks | All 41 nonsquarefree shapes of mass 10; 332,181 elements | Every classification agrees; the remaining squarefree shape follows from the partition-lattice proof |
| Extended P1/P2 checks | All 64 one-/two-colour shapes of masses 11–18; 254,326 elements | Every classification agrees |
| Requested complement family | All 20 nonempty shapes with \(m+j\le5\); 16,594 elements | Every element has a verified complement |
| Direct local-interval scan | All 138 shapes of mass at most 10; 549,604 elements | 14,335,600 rank-two and 19,824,651 rank-three intervals |
| Extended local scan | One colour through mass 30; two colours through total mass 20 | Additional 35,320,310 rank-two and 89,181,162 rank-three intervals |
| Reduced rank-three census | All feasible signatures and spectator configurations | Exactly 1,421 types |
| Supplied catalogue witnesses | All 1,421 representatives | Direct reconstruction and isomorphism comparison agree |
| P4/P5 full coefficient/rank computation | All 271 shapes of mass at most 12 | 25 integral splittings; six symmetric rank vectors |
| Independent P4 cross-check | Direct merge enumeration of every shape through mass 9 | Every rank and every Whitney coefficient agrees |

The polynomial computation used **2,033,954 orbits under relabelling simple colours**, representing **19,042,288 actual elements**. Orbit weights count labelled simple-colour assignments exactly. The lower-ideal Möbius recurrence deduplicates refinements; it does not assume arbitrary lower intervals are products. Product decompositions are used only for components with disjoint colour support. The direct merge calculation through mass nine independently checks this reduction.

Across mass at most ten, combining the direct checks with the squarefree proof reproduces every summary count in ANS-202:

| Property | Positive shapes |
|---|---:|
| Lattice | 15 |
| Global upper diamond | 138 |
| Global lower diamond | 20 |
| Total upper diamond | 37 |
| Total lower diamond | 12 |
| Atomistic | 12 |
| Coatomistic | 26 |
| Complemented | 35 |
| Integral splitting | 21 |
| Rank-symmetric/self-dual | 6 |

The principal verification artifacts are:

| Purpose | Artifact |
|---|---|
| P1/P2 enumeration | [refinement_checks.py](../codex/REQ-203/p1p2/refinement_checks.py) |
| Exact obstruction checks | [check_report_certificates.py](../codex/REQ-203/p1p2/check_report_certificates.py) |
| Independent finite rank-three census | [census.py](../codex/REQ-203/rank3/census.py) |
| Independent catalogue | [independent-catalog.json](../codex/REQ-203/rank3/independent-catalog.json) |
| Invariant multiset | [invariant-multiset.json](../codex/REQ-203/rank3/invariant-multiset.json) |
| Catalogue comparison and witness verification | [comparison.json](../codex/REQ-203/rank3/comparison.json) |
| Direct bounded interval scan | [local_scan.cpp](../codex/REQ-203/rank3/local_scan.cpp) |
| Explicit local and CM witness checks | [witnesses.py](../codex/REQ-203/p3proof/witnesses.py) |
| Polynomial calculator and verifier | [packed.cc](../codex/REQ-203/p4p5/packed.cc), [audit.py](../codex/REQ-203/p4p5/audit.py) |
| All 271 polynomial/rank records | [audit.json](../codex/REQ-203/p4p5/audit.json) |
| Final artifact reconciliation | [verification-manifest.json](../codex/REQ-203/verification-manifest.json) |

The final reconciliation passed all assertions. No stated classification or catalogue count was refuted. The two required textual repairs are the uniform-translation explanation for the \((2,2,2)\) signature family and the distinction between labelled groupings and pair-type groupings.

All work was confined to the designated working folder. No Lean process, `pgrep`, outward write, MathOverflow access, or Stack Exchange access was used. Priority adjustment with `nice` was refused; the expressly authorized ordinary-execution fallback was used. This report makes no novelty claim and does not certify the historical completeness of ANS-202’s literature search.