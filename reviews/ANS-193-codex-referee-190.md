| Claim audited | Verdict | Finding |
|---|---|---|
| Lemma 1: coordinatewise containment gives a lower interval | **ESTABLISHED** | Singleton cancellation proves order reflection, including repeated colours. |
| Lemma 2: adjoining a simple colour preserves CM and homotopy-CM | **ESTABLISHED** | The detachment map works on arbitrary intervals; the rank induction is valid. |
| Formula (10) on the five requested shapes | **ESTABLISHED — exact computation** | All 2,949 strict intervals examined; all 1,561 applicable suspension identities agree integrally. |
| Five obstruction intervals | **ESTABLISHED — exact computation** | All five claimed homology groups reproduced using independently constructed, unreduced boundary matrices. |
| Three positive maxima | **ESTABLISHED — exact computation** | All 41,196 strict intervals pass integral homology checks. Simple-connectivity certificates for all 12,321 intervals of dimension at least two were saved and replayed. |
| Integral, characteristic-two, and homotopy-CM classification; minimality | **ESTABLISHED** | The general lemmas and independently verified finite inputs prove the stated classification. |
| Requested rational/odd-characteristic spot checks | **ESTABLISHED** | All intervals of \(V_{(4,4)}\), the two-hexagon witness, and the whole proper parts for \((5,4)\) and \((4,3,2)\) agree with ANS-190. |
| Compatibility with the published \(n\ge19\) result | **ESTABLISHED** | No contradiction was found. The inspected sources do not assert CM through \(18\) or sharpness at \(19\). |
| Exact wording of Ziegler’s original article | **GAP — retrieval limitation** | Its abstract and later accounts were inspected, but the original full text could not be retrieved. |

I am an AI system. No human has checked this report.

References such as “lines 154–173” refer to `ANS-190-codex-cohen-macaulay-classification.md`, unless another document is named. Mathematical arguments below are **PROVED**; finite calculations are identified as **exact computer-assisted results**, with their ranges stated. No conjectural extrapolation is used in accepting the main classification.

**Scope and independence.** I did not read or reuse programs from REQ-190. The new order construction refines each target-block occurrence independently and takes multiset unions, rather than constructing the order by binary-merge reachability. The homology implementations were written independently in this task. An independently scoped proof audit derived the structural arguments before consulting their justifications; the main review itself was not wholly blind.

The accepted theorem is
\[
\boxed{
V_\lambda\text{ is CM over }\mathbb Z
\iff V_\lambda\text{ is CM over }\mathbb F_2
\iff V_\lambda\text{ is homotopy-CM}
}
\]
with these conditions holding exactly when the core obtained by deleting parts equal to \(1\) is empty or is contained coordinatewise in
\[
(14),\qquad (7,3),\qquad (3,3,3).
\]

Here coordinatewise containment is understood after sorting and padding with zeros; it is not dominance order.

**1. Lemma 1 — ESTABLISHED; lines 154–173.**

Write vector partitions as multisets of nonzero vectors. A relation \(p\le q\) means that the occurrences of the blocks of \(p\) can be grouped to produce the block multiset \(q\).

Align the coordinates of \(\mu\le\lambda\). Let \(E\) contain \(\lambda_i-\mu_i\) copies of the singleton \(e_i\), and put
\[
t=\{\mu\}\uplus E.
\]
The proposed map is
\[
F:V_\mu\longrightarrow[\hat0,t],
\qquad F(p)=p\uplus E.
\]

It is order preserving. For surjectivity, choose a grouping realizing \(z\le t\). Each designated target singleton in \(E\) must be produced by exactly one identical source singleton: a nonempty sum of nonzero nonnegative integer vectors can equal \(e_i\) only in that way. Removing those occurrences leaves a vector partition of \(\mu\).

The same observation proves the crucial order reflection. In a grouping
\[
p\uplus E\le q\uplus E,
\]
designate the appended target occurrences of \(E\). Their preimages are identical singleton occurrences. Relabel equal source occurrences so these are precisely the appended copies, and cancel those source–target pairs. The remaining grouping witnesses \(p\le q\).

Thus the sentence at line 171, “Cancel the reserved source–target singleton pairs,” is correct. Repeated singleton values do not obstruct cancellation.

Consequently, CM and homotopy-CM pass downward under coordinatewise containment. If the empty shape is admitted, interpret \(V_\varnothing\) as the one-element poset and omit the zero block from \(t\).

**2. Lemma 2 — ESTABLISHED; lines 177–239.**

The pointed arguments in ANS-183, lines 299–324, and ANS-184, lines 204–258, also withstand the requested scrutiny.

Let \(x\) be globally simple. In \([u,v]\), denote the unique block containing \(x\) by \(B_z\), and set \(w=B_u\).

For \(u\le z\), a grouping witnessing this relation has a marked group containing the occurrence \(w\). Its remaining occurrences sum to \(B_z-w\). Separating \(w\) from that group therefore proves
\[
u\le d(z).
\]
Merging \(w\) back with its nonzero residual proves
\[
d(z)\le z\le v.
\]
Thus \(d(z)\) really belongs to the interval in the vector-grouping order. This verifies lines 207–210 without choosing a canonical grouping.

For monotonicity, take any witness of \(z\le z'\). Its marked group consists of
\[
B_z,C_1,\ldots,C_s.
\]
After detachment, leave \(w\) separate and form the residual group
\[
(B_z-w),C_1,\ldots,C_s,
\]
omitting a zero residual or an empty group. Its sum is \(B_{z'}-w\). Keep all other groups unchanged. This witnesses
\[
d(z)\le d(z').
\]
Equal residual and existing block values cause no problem: the grouping acts on occurrences. The marked block of \(d(z)\) is \(w\), so \(d^2=d\).

For \(z>u\), if \(d(z)=u\), detachment is nontrivial and increases the block count by exactly one. Hence \(z\) is a rank-one coarsening of \(u\), obtained by merging \(w\) with one other block. Conversely, each such eligible atom detaches to \(u\). Therefore
\[
d(z)=u\quad\Longleftrightarrow\quad z\in A.
\]

Suppose \(r=|u|-|v|\ge2\) and \(B_u\ne B_v\). Put
\[
D=(u,v)\setminus A,\qquad q=d(v).
\]
Then
\[
|q|=|v|+1,\qquad \operatorname{rank}_{[u,v]}q=r-1,
\]
so \(u<q<v\). Its marked block is \(w\), excluding membership in \(A\). The preceding characterization gives \(d(D)\subseteq D\), and monotonicity gives \(d(z)\le q\). Thus
\[
\operatorname{id}_D\ge d\le\operatorname{const}_q
\]
contracts \(\Delta(D)\).

The statement at line 227,
> “Every remaining simplex outside \(D\) contains exactly one atom”

is correct when “outside \(D\)” means “not a simplex of \(\Delta(D)\).” Such a chain contains an element of \(A\), and distinct atoms are incomparable. Every cone base \(\Delta(a,v)\) lies in \(\Delta(D)\). Collapsing the nonempty contractible CW subcomplex \(\Delta(D)\) consequently yields
\[
\Delta(u,v)\simeq
\bigvee_{a\in A}\Sigma\Delta(a,v).
\]
This is a homotopy-equivalent quotient, not an assertion of an elementary simplicial collapse. Empty cone bases contribute \(S^0\), as required in rank two.

If \(B_u=B_v=B\), coordinatewise monotonicity forces \(B_z=B\) throughout the interval. In any grouping between intermediate elements, the marked block cannot absorb another nonzero block while retaining vector \(B\). Deleting it therefore preserves and reflects order. Its image is exactly the corresponding interval in \(V_\nu\), where
\[
\nu=(\mu,1)-B
\]
with the marked coordinate removed, so \(\nu\preceq\mu\). Rank is preserved.

The induction at line 237 is valid as **strong induction over all intervals of the pointed ambient poset**, ordered by interval rank. Fixed-block intervals use the premise on \(V_\mu\) and Lemma 1. Growing-block intervals use the already established assertion for every smaller branch \([a,v]\); those branches need not themselves be \(V\)-posets.

Suspension raises the homology degree and the required connectivity by one. Rank-one and rank-two intervals supply the empty-complex and discrete-space base cases. This proves both CM preservation and homotopy-CM preservation. The converse follows from Lemma 1.

For completeness, checking all open intervals suffices: links of chains in the proper-part order complex are joins of the consecutive open-interval complexes.

**Exact tests of formula (10).** The following counts exhaust every strict interval of the five requested posets.

| Shape | Elements | Strict intervals | Fixed marked block | Growing block, rank one | Formula (10), rank \(\ge2\) | Mismatches |
|---|---:|---:|---:|---:|---:|---:|
| \((2,2,1)\) | 26 | 127 | 35 | 40 | 52 | 0 |
| \((3,2,1)\) | 52 | 425 | 120 | 94 | 211 | 0 |
| \((4,1)\) | 12 | 44 | 13 | 14 | 17 | 0 |
| \((3,3,1)\) | 109 | 1,481 | 418 | 226 | 837 | 0 |
| \((2,2,1,1)\) | 92 | 872 | 241 | 187 | 444 | 0 |
| **Total** | | **2,949** | **827** | **561** | **1,561** | **0** |

For every applicable interval, the calculation compared
\[
\widetilde\beta_t(u,v)
\quad\text{with}\quad
\sum_{a\in A}\widetilde\beta_{t-1}(a,v),
\]
including degree \(-1\), and compared the integral torsion summands as well. All agreed. Interval membership, idempotence and monotonicity of detachment were also tested. All 827 fixed-block deletion maps were separately checked as order isomorphisms.

As examples, both sides for the whole proper parts have the following sole nonzero reduced Betti number:

| Shape | Degree | Left side | Right side |
|---|---:|---:|---:|
| \((2,2,1)\) | 2 | 6 | 6 |
| \((3,2,1)\) | 3 | 10 | 10 |
| \((4,1)\) | 2 | 1 | 1 |
| \((3,3,1)\) | 4 | 20 | 20 |
| \((2,2,1,1)\) | 3 | 30 | 30 |

The complete per-interval left and right records are retained in `pointed_records.jsonl`.

**3. Five obstruction intervals — ESTABLISHED; lines 266–293.**

All five intervals were reconstructed from the definition. Their homology was calculated on the **unreduced order complexes**, without vertex deletions, using independent integer boundary matrices.

| Shape | \(u\) | \(v\) | Closed interval size | \(\mu(u,v)=\widetilde\chi\) | \(\widetilde H_3(-;\mathbb Z)\) | \(\widetilde H_4(-;\mathbb Z)\) |
|---|---|---|---:|---:|---|---|
| \((4,4)\) | \(\hat0\) | \(a^2b^2\mid a^2b^2\) | 43 | 0 | \(\mathbb Z/2\) | \(0\) |
| \((4,2,2)\) | \(\hat0\) | \(a^2bc\mid a^2bc\) | 64 | 4 | \((\mathbb Z/2)^2\) | \(\mathbb Z^4\) |
| \((2,2,2,2)\) | \(\hat0\) | \(abcd\mid abcd\) | 117 | 15 | \((\mathbb Z/2)^6\) | \(\mathbb Z^{15}\) |
| \((8,2)\) | \(a\mid a\mid a\mid a\mid a^2\mid a^2\mid b\mid b\) | \(a^4b\mid a^4b\) | 57 | 6 | \(\mathbb Z/2\) | \(\mathbb Z^6\) |
| \((15)\) | \(1\mid1\mid1\mid2\mid2\mid2\mid3\mid3\) | \(7\mid8\) | 77 | 22 | \(\mathbb Z\) | \(\mathbb Z^{23}\) |

Every interval has rank six and top dimension four. All unlisted reduced homology groups vanish.

Here are the **unreduced** face counts and boundary ranks. Boundary ranks are over \(\mathbb Q\), and include the augmentation \(\partial_0\).

| Shape | \(f_0,f_1,f_2,f_3,f_4\) | \(\operatorname{rank}\partial_0,\ldots,\operatorname{rank}\partial_4\) | Nonunit Smith factors |
|---|---|---|---|
| \((4,4)\) | \(41,307,841,953,379\) | \(1,40,267,574,379\) | One \(2\) in \(\partial_4\) |
| \((4,2,2)\) | \(62,578,1827,2301,995\) | \(1,61,517,1310,991\) | Two \(2\)'s in \(\partial_4\) |
| \((2,2,2,2)\) | \(115,1325,4682,6312,2856\) | \(1,114,1211,3471,2841\) | Six \(2\)'s in \(\partial_4\) |
| \((8,2)\) | \(55,513,1645,2112,932\) | \(1,54,459,1186,926\) | One \(2\) in \(\partial_4\) |
| \((15)\) | \(75,924,3522,5056,2406\) | \(1,74,850,2672,2383\) | None |

In each row, the alternating face sum minus one equals the independently calculated Möbius value.

Separate homotopy-preserving vertex reductions also reproduced exactly the two reduced certificates in ANS-190, lines 282–285:
\[
\begin{array}{c|c|c}
 &f&\text{augmented boundary ranks}\\ \hline
(8,2)&(45,414,1347,1755,784)&(1,44,370,977,778)\\
(15)&(68,826,3179,4622,2224)&(1,67,759,2420,2201).
\end{array}
\]

The universal coefficient theorem gives nonzero below-top homology over \(\mathbb F_2\) in every case. Thus these are genuine integral, characteristic-two, and homotopy-CM obstructions.

**4. The \(n=15\) interval explicitly.**

The following is the complete element list, ranked relative to
\[
u=(1,1,1,2,2,2,3,3).
\]
Each parenthesized tuple denotes the multiset of block sizes, not a separate ambient shape.

```text
Rank 0 — 1 element
(1,1,1,2,2,2,3,3)

Rank 1 — 6 elements
(1,1,1,2,2,2,6); (1,1,1,2,2,3,5); (1,1,1,2,3,3,4)
(1,1,2,2,2,3,4); (1,1,2,2,3,3,3); (1,2,2,2,2,3,3)

Rank 2 — 19 elements
(1,1,1,2,2,8); (1,1,1,2,3,7); (1,1,1,2,4,6)
(1,1,1,2,5,5); (1,1,1,3,3,6); (1,1,1,3,4,5)
(1,1,2,2,2,7); (1,1,2,2,3,6); (1,1,2,2,4,5)
(1,1,2,3,3,5); (1,1,2,3,4,4); (1,1,3,3,3,4)
(1,2,2,2,2,6); (1,2,2,2,3,5); (1,2,2,2,4,4)
(1,2,2,3,3,4); (1,2,3,3,3,3); (2,2,2,2,3,4)
(2,2,2,3,3,3)

Rank 3 — 25 elements
(1,1,1,4,8); (1,1,1,5,7); (1,1,1,6,6)
(1,1,2,3,8); (1,1,2,4,7); (1,1,2,5,6)
(1,1,3,3,7); (1,1,3,4,6); (1,1,3,5,5)
(1,1,4,4,5); (1,2,2,2,8); (1,2,2,3,7)
(1,2,2,4,6); (1,2,2,5,5); (1,2,3,3,6)
(1,2,3,4,5); (1,2,4,4,4); (1,3,3,3,5)
(1,3,3,4,4); (2,2,2,2,7); (2,2,2,3,6)
(2,2,2,4,5); (2,2,3,3,5); (2,2,3,4,4)
(2,3,3,3,4)

Rank 4 — 18 elements
(1,1,5,8); (1,1,6,7); (1,2,4,8)
(1,2,5,7); (1,2,6,6); (1,3,3,8)
(1,3,4,7); (1,3,5,6); (1,4,4,6)
(2,2,3,8); (2,2,4,7); (2,2,5,6)
(2,3,3,7); (2,3,4,6); (2,3,5,5)
(2,4,4,5); (3,3,4,5); (3,4,4,4)

Rank 5 — 7 elements
(1,6,8); (1,7,7); (2,5,8); (2,6,7)
(3,4,8); (3,5,7); (4,4,7)

Rank 6 — 1 element
(7,8)
```

The unreduced certificate gives
\[
\begin{aligned}
\widetilde\beta_3&=5056-2672-2383=1,\\
\widetilde\beta_4&=2406-2383=23,\\
\widetilde\chi&=-1+75-924+3522-5056+2406=22.
\end{aligned}
\]
Every nonzero Smith factor is a unit. Hence
\[
\boxed{\widetilde H_3=\mathbb Z,\qquad
\widetilde H_4=\mathbb Z^{23}.}
\]
This obstruction survives over every field. Any assertion that the refinement posets are CM for all \(n\le18\) would therefore be false.

**5. Positive maxima — ESTABLISHED; lines 245–264.**

Every strict interval was visited. Identical reduced complexes could reuse a homology calculation; no interval was omitted or inferred from a colour-symmetry orbit.

| Shape | Elements | Strict intervals | Bad integral intervals | Intervals of dimension \(\ge2\) | Failed simple-connectivity certificates |
|---|---:|---:|---:|---:|---:|
| \((14)\) | 135 | 5,173 | 0 | 2,655 | 0 |
| \((7,3)\) | 257 | 8,805 | 0 | 2,871 | 0 |
| \((3,3,3)\) | 686 | 27,218 | 0 | 6,795 | 0 |
| **Total** | | **41,196** | **0** | **12,321** | **0** |

The expected dimension was always computed from the original rank
\[
r(u,v)=|u|-|v|,
\qquad d=r(u,v)-2,
\]
not from the dimension after reduction. Euler characteristics were checked against the interval Möbius values for every interval.

The homotopy-preserving reduction deletes a vertex \(x\) when its closed neighbourhood in the comparability graph is contained in that of a different vertex \(y\). Since an order complex is flag, sending \(x\) to \(y\) defines a simplicial retraction contiguous to the identity.

For each reduced complex requiring a simple-connectivity check:

1. Select and collapse a spanning tree of the one-skeleton.
2. Treat the remaining edges as fundamental-group generators.
3. Whenever a triangle contains exactly one remaining generator, its relation kills that generator.
4. Continue until every generator is killed.

Every required check succeeded. The retained certificates contain the vertex-deletion witnesses, spanning-tree edges, and triangle-elimination sequences. A separate replay verified every step and coverage of precisely all **12,321** required intervals.

Together with integral homology concentrated in degree \(d\), simple connectivity gives a wedge of \(d\)-spheres by Hurewicz and the simply connected homological Whitehead theorem. Connected graphs and the augmented low-dimensional conventions handle the remaining cases. **No downgrade from homotopy-CM is necessary.**

**6. Exhaustiveness and minimality — ESTABLISHED; lines 295–305.**

After deleting all parts equal to \(1\), let \(k\) be the number of remaining parts. Every such part is at least two.

| Case | Exhaustive alternatives |
|---|---|
| \(k\ge4\) | Contains \((2,2,2,2)\). |
| \(k=3\) | Largest part at least four: contains \((4,2,2)\). Otherwise contained in \((3,3,3)\). |
| \(k=2\), parts \(a\ge b\) | If \(b\ge4\), contains \((4,4)\). Otherwise \(b=2\) or \(3\): \(a\ge8\) contains \((8,2)\), while \(a\le7\) lies below \((7,3)\). |
| \(k=1\) | At most fourteen, or contains \((15)\). |
| \(k=0\) | All colours are simple; this is an ordinary partition lattice. |

This proves exhaustiveness.

Minimality follows by examining the maximal proper predecessors, with newly created parts equal to \(1\) deleted:

| Obstruction | Maximal proper predecessor cores |
|---|---|
| \((15)\) | \((14)\) |
| \((8,2)\) | \((7,2)\), \((8)\) |
| \((4,4)\) | \((4,3)\) |
| \((4,2,2)\) | \((3,2,2)\), \((4,2)\) |
| \((2,2,2,2)\) | \((2,2,2)\) |

Every listed predecessor lies below one of the independently verified positive maxima. Lemmas 1 and 2 therefore establish minimality, including predecessors retaining simple colours.

In particular, \(V_{(7,2)}\) is CM and homotopy-CM because \((7,2)\preceq(7,3)\). The shapes \((9),\ldots,(13)\) lie below \((14)\), and \((6,3),(5,3),(6,2)\) lie below \((7,3)\). None is missed.

The equivalence between integral and characteristic-two CM here follows from this classification and its witnesses; it is not being asserted as a general equivalence for arbitrary posets.

**7. Rational and odd-characteristic spot checks — ESTABLISHED within the requested scope.**

For \(V_{(4,4)}\), all **1,808** strict intervals were recomputed integrally. Exactly two fail integral CM:

| Interval | Nonzero reduced integral homology |
|---|---|
| \((\hat0,a^2b^2\mid a^2b^2)\) | \(H_3=\mathbb Z/2\) |
| Whole proper part | \(H_4=\mathbb Z/2,\ H_5=\mathbb Z^8\) |

Every other interval has torsion-free homology concentrated in its prescribed top degree. Consequently \(V_{(4,4)}\) is CM over \(\mathbb Q\) and every field of odd characteristic, confirming lines 323–328. Both the tensor and Tor contributions of the displayed \(2\)-torsion vanish over those fields.

For the \((9,2)\) witness at lines 371–389, take
\[
u=a\mid a^2\mid a^2\mid a^3\mid b\mid ab,
\qquad
v=a^4\mid a^2b\mid a^3b.
\]
The \(b\)-free target \(a^4\) must use either \(a+a^3\) or \(a^2+a^2\). The remaining targets must each receive one of \(b,ab\), forcing exactly the two displayed groupings:
\[
\begin{array}{lll}
a^4=a+a^3,&a^2b=a^2+b,&a^3b=a^2+ab,\\
a^4=a^2+a^2,&a^2b=a+ab,&a^3b=a^3+b.
\end{array}
\]

To check injectivity and disjointness of their proper Boolean images explicitly, the following rows give the two cycles in cyclic order:

| Step | First cycle | Second cycle |
|---|---|---|
| 1 | \(a^4\mid a^2\mid a^2\mid b\mid ab\) | \(a\mid a^3\mid a^4\mid b\mid ab\) |
| 2 | \(a^4\mid a^2b\mid a^2\mid ab\) | \(a^4\mid a^3\mid b\mid a^2b\) |
| 3 | \(a\mid a^2\mid a^3\mid a^2b\mid ab\) | \(a^2\mid a^2\mid a^3\mid b\mid a^2b\) |
| 4 | \(a\mid a^3\mid a^2b\mid a^3b\) | \(a^2\mid a^2\mid a^2b\mid a^3b\) |
| 5 | \(a\mid a^2\mid a^3\mid b\mid a^3b\) | \(a\mid a^2\mid a^2\mid ab\mid a^3b\) |
| 6 | \(a^4\mid a^3b\mid a^2\mid b\) | \(a^4\mid a\mid ab\mid a^3b\) |

All twelve vertices are distinct. Composing grouping witnesses for any interval chain produces one of the two total assignments, so there are no additional vertices or crossing edges.

The independent calculation gives closed interval size \(14\),
\[
f=(12,12),\qquad
(\operatorname{rank}\partial_0,\operatorname{rank}\partial_1)=(1,10),
\qquad \mu(u,v)=-1,
\]
and
\[
\widetilde H_0=\mathbb Z,\qquad
\widetilde H_1=\mathbb Z^2.
\]
Thus the complex is exactly two disjoint hexagons.

The requested whole-proper-part checks also agree:

| Shape | Poset elements | Top dimension | Nonzero reduced integral homology | Möbius value |
|---|---:|---:|---|---:|
| \((5,4)\) | 189 | 6 | \(H_5=\mathbb Z,\ H_6=\mathbb Z^{14}\) | 13 |
| \((4,3,2)\) | 606 | 6 | \(H_5=\mathbb Z,\ H_6=\mathbb Z^{143}\) | 142 |

No torsion was found in either complex. These confirm lines 364 and 366.

The propagation and case distinction in lines 339–356 are mathematically valid given their finite inputs. This referee run did **not** repeat every ancillary rational-positive maximum or the complete 2,165,827-interval audit in §6. The requested spot checks above were reproduced. The family \((2^m,1^k)\), \(m\ge6\), remains conjectural over rational and odd-characteristic coefficients, as ANS-190 explicitly states.

**8. Literature and the threshold.**

**Search date: 2026-12-14 JST.** Searches covered the exact Ziegler title and DOI, the named authors and surveys, and combinations of integer partitions, refinement, Cohen–Macaulayness, and the candidate thresholds \(14,15,18,19\). No MathOverflow or Stack Exchange page was fetched. No priority claim is made.

The accessible evidence supports the following account:

| Source inspected | Relevant statement and limitation |
|---|---|
| Ziegler, *On the poset of partitions of an integer*, JCTA **42** (1986), 215–222 | The publisher abstract says the paper disproves the conjecture of universal Cohen–Macaulayness and exhibits failure of Möbius-sign alternation. The full original text was unavailable. [Publisher record](https://www.sciencedirect.com/science/article/pii/0097316586900920) |
| Hibi, *Union and glueing of a family of Cohen–Macaulay partially ordered sets*, Nagoya Math. J. **107** (1987), §4.5, pp. 116–117 | Proves the \(n=9\) case and reports, citing Björner’s letter of May 8, 1986, that Ziegler established shellability for \(n=9,10\) and non-CM for \(n\ge19\). It does not report CM through \(18\). [Hibi, p. 117](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00401028243C378736D3239A4D1F3C8C/S0027763000002567a.pdf/union_and_glueing_of_a_family_of_cohenmacaulay_partially_ordered_sets.pdf#page=27) |
| Joswig’s 2023 account of Ziegler’s work, p. 1 | Independently corroborates the known positive cases through \(8\), Ziegler’s positive cases \(9,10\), and his negative range \(n\ge19\). [Account](https://mathplus.de/wp-content/uploads/2023/05/2-Michael-Joswig_On-GMZiegler-60thBirthday_20230519-1.pdf#page=1) |
| Babson–Hersh, *Discrete Morse functions from lexicographic orders*, §5, p. 522, Example 5.1 | Cites Ziegler p. 218 for non-CM when \(n\ge19\), using a disconnected rank-three interval. The hook theorem concerns the whole proper-part homotopy type, not all intervals. No exact CM threshold was located. [§5](https://arxiv.org/html/math/0311265#S5) |
| Hersh–Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, §2, Example 2.1 | Repeats the \(n\ge19\) result and the interval from \(1\mid2\mid2\mid3\mid5\mid6\) to \(4\mid7\mid8\). No sharpness assertion was located. [Preprint](https://plhersh.math.ncsu.edu/muquestions.pdf#page=5) |
| Kozlov, *Combinatorial Algebraic Topology*, Theorem 11.19, p. 198 | Gives collapsibility of \(\Delta(\overline{\Pi}_n)/S_n\), following his 2000 paper. This quotient complex is different from \(\Delta(\overline{\Pi}_n/S_n)\), the order complex relevant here. It supplies no refinement-poset CM threshold. [Book](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kozlov.pdf#page=210) |
| Wachs and Björner surveys | Searches of Wachs’s *Poset Topology: Tools and Applications* and Björner’s *Topological Methods* located no exact cutoff. The related Björner–Wachs theorem on integer partitions under dominance concerns a different order. [Wachs](https://arxiv.org/pdf/math/0602226), [Björner](https://publish.illinois.edu/ymb/files/2020/03/Bjorner_TopMeth.pdf), [Björner–Wachs](https://www.math.miami.edu/~wachs/papers/nonpure2.pdf) |

Thus the available literature supports **a sufficient negative bound \(n\ge19\)**, not an asserted sharp threshold. I found no statement in the inspected sources that all cases through \(18\) are CM, and no statement giving the exact cutoff at \(15\). These searches do not prove that no such statement exists elsewhere.

The independently verified \(n=15\) interval and the all-interval verification at \(n=14\) establish the claimed threshold without relying on that historical question. The unresolved bibliographic point is narrowly the exact wording and complete scope of Ziegler’s original article.

**9. Computational evidence and retained artifacts.**

The independent order construction uses the identity
\[
[\hat0,v]
=
\left\{
\biguplus_j p_j:\ 
p_j\text{ is a vector partition of the }j\text{th block occurrence of }v
\right\}.
\]
Sorting and deduplication identify equal vector multisets. Every grouping witness gives such a tuple, and every such tuple gives a refinement.

Two independently written integral routines were used here:

- An ordinary-boundary routine applies integer unit-pivot eliminations and computes residual Smith forms.
- A streaming routine reduces columns with unit pivots and clears corresponding columns in the next boundary. The triangular unit-pivot basis change is unimodular, and \(\partial^2=0\) justifies clearing.

For each boundary, its cokernel has the same torsion as the preceding homology group, because the quotient by that homology is a free boundary-image group. Thus the calculations determine integral torsion, not merely Betti numbers at selected primes.

Verification included 300 random integer matrices against full SymPy Smith forms, 100 random simplicial complexes comparing the two routines, and 2,759 direct occurrence-grouping comparisons against the new order construction.

| Artifacts in the designated work folder | Contents |
|---|---|
| `engine.py`, `engine_plain.py`, `run_audit.py` | Independent order construction, integral homology routines, homotopy checks and resource guard |
| `positive14.json`, `positive73.json`, `positive333.json` | Complete positive-maxima audit summaries |
| `connectivity_*.jsonl.gz`, `replay_connectivity.py`, `connectivity_replay.json` | Replayable certificates and complete verification for all 12,321 required intervals |
| `witnesses.json`, `raw_witnesses.json`, `raw_witnesses.py` | Five obstruction intervals, element lists and unreduced boundary certificates |
| `pointed.py`, `pointed_records.py`, `pointed_records.jsonl` | Detachment tests, fixed-block isomorphisms and both sides of the suspension identities |
| `rational44.json`, `additional.json` | Requested coefficient spot checks |
| `verify_engine.py`, `verify_stream.py`, `final_verify.py`, `artifact_hashes.json` | Implementation cross-checks, final consistency checks and artifact hashes |
| `literature/source-audit.md` | Detailed literature findings and retrieval limitations |

The final verification returned **PASS** at **2026-12-14 10:17:20 JST**, read using the prescribed date command. The longest completed positive-maxima audit took approximately **93.54 seconds**; their largest recorded peak RSS was **2,782,707,712 bytes**. Earlier slower exploratory runs were interrupted and supply no completion claims; their peak RSS was not retained. No Lean or outward writes were used.

Publisher browser access was blocked with the message **“MCP tool call requires approval, but approval policy is never.”** I did not bypass that restriction. The original-article retrieval gap stated above remains.