| Question | Result | Status |
|---|---|---|
| Conjecture CM in the request | **False.** It misses the minimal obstructions \((8,2)\) and \((15)\). | **COMPUTER-ASSISTED counterexamples**, independently reproduced |
| Integral CM classification | After deleting all parts equal to \(1\), the shape must be contained coordinatewise in one of \((14),(7,3),(3,3,3)\). | **PROVED with finite COMPUTER-ASSISTED verification** |
| Homotopy-CM and CM over \(\mathbb F_2\) | Both have exactly the same classification as integral CM. | **PROVED with the same verification** |
| Adding simple colours | Adding or deleting parts equal to \(1\) preserves CM over any fixed coefficient ring considered here, and preserves homotopy-CM. | **PROVED** |
| Rational CM and odd-characteristic CM | Completely determined except for \((2^m,1^k)\), \(m\ge6\). Explicit positive and negative lists appear below. | **PARTIAL CLASSIFICATION** |
| Verification through \(n=10\) | All intervals are covered using singleton reduction and exact computations of **2,165,827 intervals** in the 41 shapes without parts equal to \(1\). | **COMPUTER-ASSISTED**, with disclosed inherited inputs |
| Proposed interval decompositions | General lower intervals are not products; upper intervals are not determined by block multiplicities. | **WRONG as stated**; corrected below |

I am an AI system. No human has checked this answer.

The integral, characteristic-two, and homotopy-CM classifications below are complete computer-assisted results. **The unrestricted rational and odd-characteristic classifications remain unresolved for the single family \((2^m,1^k)\), \(m\ge6\).** Thus Task 4 is not completely settled.

**1. Classification theorem**

Write \(\mu\preceq\lambda\) for coordinatewise containment after sorting and padding with zeros. This is not the usual partial-sum dominance order on partitions. Let
\[
c(\lambda)
\]
denote the shape obtained by deleting all parts equal to \(1\).

All homology below is reduced. For a strict interval \([u,v]\), put
\[
r(u,v)=\#\operatorname{blocks}(u)-\#\operatorname{blocks}(v).
\]
Its proper-part order complex has dimension \(r(u,v)-2\). Empty intervals use augmented homology conventions; the one-element poset is treated as CM.

**Theorem — PROVED with COMPUTER-ASSISTED finite inputs.**  
For every nonempty shape \(\lambda\), the following are equivalent:

1. \(V_\lambda\) is Cohen–Macaulay over \(\mathbb Z\).
2. \(V_\lambda\) is Cohen–Macaulay over \(\mathbb F_2\).
3. \(V_\lambda\) is homotopy-Cohen–Macaulay.
4. \(c(\lambda)\) is empty or is contained coordinatewise in one of
   \[
   \boxed{(14),\qquad(7,3),\qquad(3,3,3).}
   \]
5. \(\lambda\) contains none of
   \[
   \boxed{(15),\qquad(8,2),\qquad(4,4),\qquad(4,2,2),\qquad(2,2,2,2).}
   \]

Equivalently, the exact positive list is
\[
\boxed{
\begin{array}{ll}
(1^k),&k\ge1,\\
(a,1^k),&2\le a\le14,\quad k\ge0,\\
(a,b,1^k),&2\le b\le3,\quad b\le a\le7,\quad k\ge0,\\
(a,b,c,1^k),&2\le c\le b\le a\le3,\quad k\ge0.
\end{array}}
\]

The five shapes in condition 5 are precisely the containment-minimal non-CM shapes over \(\mathbb Z\) and \(\mathbb F_2\).

The proof consists of two general lemmas, exact verification of the three positive maxima, and five explicit obstructing intervals. It does not assume conjecture \(K'\).

**2. Correcting the interval description**

The structural assertions in request lines 30–32 cannot be used.

| Requested assertion | Verdict | Counterexample |
|---|---|---|
| “lower intervals … are products of smaller \(V\)'s” | **WRONG** | In \(V_{(4)}\), the interval below \(2\mid2\) has three elements, whereas \(V_{(2)}\times V_{(2)}\) has four. |
| Upper intervals “are \(V\) of the ‘block-type’ shape” | **WRONG** | Above \(a\mid b\mid ab\mid x\) in \(V_{(2,2,1)}\), there are 14 elements. Its four distinct block types would predict \(\Pi_4\), which has 15. |
| General intervals are products of such factors | **WRONG** | The first two failures already invalidate this construction. |

These failures were already identified in ANS-183, lines 255–295. The lower-product warning also appears in Hersh–Kleinberg, §2. [Hersh–Kleinberg](https://plhersh.math.ncsu.edu/muquestions.pdf)

For the upper-interval counterexample, the same coarsening
\[
ab\mid abx
\]
arises either by retaining the original \(ab\) block or by merging the original \(a,b\) blocks. The vectors carried by the blocks matter, including their additive relations.

Here is an exact replacement.

Let
\[
W=\{w_1^{m_1},\ldots,w_s^{m_s}\}
\]
be a multiset of distinct nonzero vectors, with the indicated multiplicities. Define \(\mathcal U(W)\) to be its vector-coarsening poset. Then
\[
\boxed{[u,\hat1]\cong\mathcal U(\operatorname{blocks}(u)).}
\tag{1}
\]

For a general interval \([u,v]\), write the blocks of \(v\), temporarily indexed, as \(v_1,\ldots,v_t\). Consider every nonnegative integer matrix \(A=(a_{ij})\) satisfying
\[
\sum_{j=1}^{t}a_{ij}=m_i,
\qquad
\sum_{i=1}^{s}a_{ij}w_i=v_j.
\tag{2}
\]
Let \(W_j(A)\) contain \(a_{ij}\) copies of \(w_i\). Multiset union gives a surjective description
\[
\boxed{
[u,v]
=
\bigcup_A
\operatorname{image}\!\left(
\prod_{j=1}^{t}\mathcal U(W_j(A))
\xrightarrow{\;\uplus\;}
V_\lambda
\right).
}
\tag{3}
\]

**Proof.** Every tuple on the right coarsens \(u\) and refines \(v\). Conversely, choose groupings witnessing \(u\le z\le v\). Composing those groupings assigns each occurrence of a block of \(u\) to a block of \(v\), producing a matrix satisfying (2), and expresses \(z\) in the corresponding image. Order between resulting elements is the actual vector-grouping order. \(\square\)

The maps in (3) need not be injective, and images for different assignments can overlap.

For a lower interval, (3) specializes to a surjective map
\[
\prod_j V_{\operatorname{shape}(v_j)}
\longrightarrow [\hat0,v],
\]
not generally an isomorphism.

Consequently, the valid all-interval family is
\[
\mathfrak I(\lambda)=
\left\{
\{z\in\mathcal U(W):z\le v\}:
W\le v\text{ in }V_\lambda
\right\}.
\tag{4}
\]
CM means that every member has clean proper part. Replacing these vector configurations by their block-multiplicity shapes loses essential information.

Two examples make that loss particularly explicit:

- \(V_{(12)}\) is CM by the theorem, although the partition
  \[
  1\mid1\mid1\mid1\mid2\mid2\mid2\mid2
  \]
  has block-type shape \((4,4)\).
- In \(V_{(15)}\), the partition
  \[
  W=1\mid1\mid1\mid2\mid2\mid2\mid3\mid3
  \]
  has block-type shape \((3,3,2)\), which is CM. Nevertheless,
  \[
  \widetilde H_4\bigl(\Delta(W,\hat1);\mathbb Z\bigr)=\mathbb Z,
  \]
  below its top dimension \(5\), by exact computation.

Thus block-type containment does not supply the proposed reduction. Coordinatewise shape containment does supply a valid hereditary relation, as follows.

**3. Two general lemmas**

**Lemma 1: coordinatewise containment gives genuine intervals — PROVED.**

If \(\mu\preceq\lambda\), then \(V_\mu\) is isomorphic to a lower interval of \(V_\lambda\).

After aligning coordinates, let \(E\) consist of \(\lambda_i-\mu_i\) singleton blocks of colour \(i\), and set
\[
t=\{\mu\}\uplus E,
\]
where \(\{\mu\}\) denotes one block with content \(\mu\). Then
\[
\boxed{
V_\mu\xrightarrow{\sim}[\hat0,t],
\qquad p\longmapsto p\uplus E.
}
\tag{5}
\]

Every refinement of \(t\) contains the required singleton blocks. Deleting them is inverse to this map. To check order reflection, a target singleton can only be produced by an identical source singleton. Cancel the reserved source–target singleton pairs from a grouping.

Therefore CM over any fixed coefficient ring, and homotopy-CM, pass downward under \(\preceq\). Non-CM passes upward.

This proves the negative implication requested in Task 2 for every shape containing one of the original three obstructions. It also propagates the two additional obstructions found here.

**Lemma 2: adding a simple colour preserves CM — PROVED.**

For every shape \(\mu\),
\[
\boxed{
V_{(\mu,1)}\text{ is CM over }R
\iff V_\mu\text{ is CM over }R,
}
\tag{6}
\]
where \(R=\mathbb Z\) or any field. The same equivalence holds for homotopy-CM.

Here is a proof using the pointed interval construction of ANS-183.

Let \(x\) be the simple colour and \(B_z\) the unique block containing \(x\) in a partition \(z\). Consider \([u,v]\).

If \(B_u=B_v=B\), that block remains fixed throughout the interval. Deleting it gives an interval in \(V_\nu\), where \(\nu\preceq\mu\). Lemma 1 handles this case.

Suppose \(B_u\ne B_v\), and write \(w=B_u\). Define
\[
d(z)=
(z\setminus\{B_z\})
\uplus\{w\}
\uplus
\begin{cases}
\{B_z-w\},&B_z\ne w,\\
\varnothing,&B_z=w.
\end{cases}
\tag{7}
\]
The residual vector is a sum of unmarked blocks of \(u\), so this is a valid element of \([u,v]\). Grouping witnesses show
\[
u\le d(z)\le z,\qquad d^2=d,\qquad
z\le z'\Longrightarrow d(z)\le d(z').
\tag{8}
\]

Let \(A\) be the atoms of \([u,v]\) obtained by merging \(w\) with another block of \(u\). For \(z>u\),
\[
d(z)=u\iff z\in A.
\tag{9}
\]
Indeed, detachment increases the number of blocks by at most one.

For \(r(u,v)\ge2\), deleting \(A\) from \((u,v)\) leaves a subposet \(D\) on which \(d\) is a descending closure operator. Its image has maximum \(d(v)\), with
\[
u<d(v)<v.
\]
Hence \(\Delta(D)\) is contractible.

Every remaining simplex outside \(D\) contains exactly one atom \(a\in A\). Attaching its cone and collapsing the contractible subcomplex gives
\[
\boxed{
\Delta(u,v)\simeq
\bigvee_{a\in A}\Sigma\Delta(a,v).
}
\tag{10}
\]
For rank two, this is interpreted as the corresponding wedge of zero-spheres; rank-one intervals are handled directly.

Each branch reduces rank by one. Induction on interval rank, using the fixed-block case when it occurs, proves CM of \(V_{(\mu,1)}\) from CM of \(V_\mu\). Suspensions shift homology into exactly the required dimension. The same argument preserves the required homotopy connectivity.

The reverse implication follows from Lemma 1. \(\square\)

Thus simple colours preserve the local CM status, even though they force the whole proper part to have the top-sphere homotopy type established in ANS-183.

**4. Positive certificates and the five minimal obstructions**

The following three bounded posets were checked on **every strict interval**.

| Shape | Poset elements | Strict intervals | Bad integral intervals | Unresolved simple-connectivity checks |
|---|---:|---:|---:|---:|
| \((14)\) | 135 | 5,173 | 0 | 0 |
| \((7,3)\) | 257 | 8,805 | 0 | 0 |
| \((3,3,3)\) | 686 | 27,218 | 0 | 0 |
| **Total** |  | **41,196** | **0** | **0** |

**COMPUTER-ASSISTED conclusion.** Every interval in these posets is homotopy equivalent to a wedge of spheres in its prescribed top dimension, allowing a contractible complex.

For intervals of dimension at least two, the computation additionally proves simple connectivity: after collapsing a spanning tree, triangle relations eliminate every remaining edge generator. Integral homology concentration then implies the wedge conclusion by successive Hurewicz applications and the simply connected homological Whitehead theorem. Connected graphs handle dimension one.

These conclusions were replayed with:

- independent vector-partition enumeration and a packing-based order test;
- the separate REQ-185 integer chain-complex engine;
- the same explicit spanning-tree/triangle criterion for simple connectivity.

Both integer engines agree on the absence of bad intervals in all three maxima.

Here are witnesses for every negative base. All five intervals have rank \(6\), so their proper parts have dimension \(4\).

| Ambient shape | Lower endpoint \(u\) | Upper endpoint \(v\) | \(\widetilde H_3(\Delta(u,v);\mathbb Z)\) | \(\widetilde H_4\) |
|---|---|---|---|---|
| \((4,4)\) | \(\hat0\) | \(a^2b^2\mid a^2b^2\) | \(\mathbb Z/2\) | \(0\) |
| \((4,2,2)\) | \(\hat0\) | \(a^2bc\mid a^2bc\) | \((\mathbb Z/2)^2\) | \(\mathbb Z^4\) |
| \((2,2,2,2)\) | \(\hat0\) | \(abcd\mid abcd\) | \((\mathbb Z/2)^6\) | \(\mathbb Z^{15}\) |
| \((8,2)\) | \(a\mid a\mid a\mid a\mid a^2\mid a^2\mid b\mid b\) | \(a^4b\mid a^4b\) | \(\mathbb Z/2\) | \(\mathbb Z^6\) |
| \((15)\) | \(1\mid1\mid1\mid2\mid2\mid2\mid3\mid3\) | \(7\mid8\) | \(\mathbb Z\) | \(\mathbb Z^{23}\) |

In the last row, integers denote block sizes in the one-colour multiset. All unlisted reduced groups vanish.

**COMPUTER-ASSISTED:** All five rows were independently reproduced using packing-defined intervals and ordinary integral simplicial boundary matrices after verified beat-point deletions.

For the two additional obstructions, the matrix certificates are particularly small:

| Shape | Face numbers after beat deletions, dimensions \(0,\ldots,4\) | Ranks of augmented boundaries \(\partial_0,\ldots,\partial_4\) | Nonunit Smith factors |
|---|---|---|---|
| \((8,2)\) | \(45,414,1347,1755,784\) | \(1,44,370,977,778\) | One factor \(2\) in \(\partial_4\) |
| \((15)\) | \(68,826,3179,4622,2224\) | \(1,67,759,2420,2201\) | None |

For example, in the second row,
\[
\beta_3=4622-2420-2201=1,\qquad
\beta_4=2224-2201=23.
\]

Every witness is bad over \(\mathbb F_2\) as well as over \(\mathbb Z\). Every witness also prevents homotopy-CM.

**Completion of the classification proof — PROVED from these finite inputs.**

Delete all simple colours using Lemma 2 and consider the number of remaining parts.

- At least four parts force containment of \((2,2,2,2)\).
- Three parts with largest part at least four force containment of \((4,2,2)\); otherwise the shape is contained in \((3,3,3)\).
- Two parts with second part at least four contain \((4,4)\). If the second part is two or three, a first part at least eight gives \((8,2)\); otherwise the shape is contained in \((7,3)\).
- One part is either at most fourteen or contains \((15)\).
- No remaining parts gives an ordinary set-partition lattice.

The positive cases follow from the three verified maxima, Lemma 1, and Lemma 2. The negative cases follow from the five witnesses and Lemma 1. This proves every equivalence in the theorem.

In particular, **the first counterexample to the request’s proposed integral classification occurs at total size \(10\), namely \((8,2)\)**. Its whole proper part is clean, but its displayed interval is not.

No EL- or CL-labelling for the entire positive list is supplied here. For the all-simple subfamily, the usual partition-lattice EL-labelling applies: label a merge of blocks \(B,C\) by \(\max(\min B,\min C)\). The finite certificates above establish homotopy-CM without asserting shellability. Babson–Hersh’s hook theorem establishes a global homotopy type, not CM or shellability for every hook.

**5. Rational and odd-characteristic results**

There is a genuine coefficient distinction.

**COMPUTER-ASSISTED, with PROVED propagation:** Each of
\[
(4,4),\quad(4,2,2),\quad(2,2,2,2),\quad(8,2),\quad(8,3),\quad(2,2,2,2,2)
\]
is CM over \(\mathbb Q\) and over every field of odd characteristic, but not over \(\mathbb Z\).

These assertions concern **all intervals**. In the relevant computations, every non-top integral group is a direct sum of copies of \(\mathbb Z/2\). The universal coefficient theorem therefore removes every obstruction over fields of odd characteristic.

In particular, the answer to “Is there a shape CM over \(\mathbb Q\) but not over \(\mathbb Z\)?” is **yes**, already \((4,4)\). Its whole proper part has
\[
\widetilde H_4=\mathbb Z/2,\qquad
\widetilde H_5=\mathbb Z^8,
\]
and all its 1,808 strict intervals were checked.

Here is the precise extent of the coefficient classification obtained.

Define
\[
\mathcal B_{\mathrm{free}}=
\{(15),(9,2),(5,4),(5,2,2),(4,3,2),(3,2,2,2)\}.
\tag{11}
\]

**PROVED with COMPUTER-ASSISTED inputs.**

- Every shape containing a member of \(\mathcal B_{\mathrm{free}}\) is non-CM over **every field**.
- Every shape whose core is empty or contained in one of
  \[
  \boxed{
  (14),\ (8,3),\ (3,3,3),\ (4,4),\ (4,2,2),\ (2,2,2,2,2)
  }
  \tag{12}
  \]
  is CM over \(\mathbb Q\) and every odd-characteristic field.
- Every shape outside these two classes has the form
  \[
  \boxed{(2^m,1^k),\qquad m\ge6,\ k\ge0.}
  \tag{13}
  \]

The exhaustive assertion follows by the same case distinction on the number of repeated colours. For three repeated colours, the additional alternatives are \((4,2,2)\), containment of \((5,2,2)\), or containment of \((4,3,2)\). With at least four repeated colours, any part at least three gives \((3,2,2,2)\).

For completeness, the free-homology witnesses used in (11) are:

| Shape | Witness | Nonzero group below top |
|---|---|---|
| \((15)\) | Rank-six interval displayed above | \(H_3=\mathbb Z\), top dimension \(4\) |
| \((9,2)\) | Rank-three interval described below | \(\widetilde H_0=\mathbb Z\), top dimension \(1\) |
| \((5,4)\) | Whole proper part | \(H_5=\mathbb Z\), top dimension \(6\) |
| \((5,2,2)\) | Whole proper part | \(H_5=\mathbb Z^6\), top dimension \(6\) |
| \((4,3,2)\) | Whole proper part | \(H_5=\mathbb Z\), top dimension \(6\) |
| \((3,2,2,2)\) | Whole proper part | \(H_5=\mathbb Z^9\), top dimension \(6\) |

The four whole-poset rows were recomputed integrally in the all-interval audit.

The \((9,2)\) witness has a direct proof. Take
\[
u=a\mid a^2\mid a^2\mid a^3\mid b\mid ab,
\qquad
v=a^4\mid a^2b\mid a^3b.
\]
There are precisely two groupings into the three target blocks:
\[
\begin{array}{lll}
a^4=a+a^3,&a^2b=a^2+b,&a^3b=a^2+ab,\\
a^4=a^2+a^2,&a^2b=a+ab,&a^3b=a^3+b.
\end{array}
\]
Their proper Boolean intervals are disjoint hexagons. Consequently,
\[
\Delta(u,v)\cong S^1\sqcup S^1.
\tag{14}
\]
This is an obstruction over every coefficient field.

**CONJECTURE, not proved here.** Every \(V_{(2^m)}\) is CM over \(\mathbb Q\) and over every odd-characteristic field. If true, avoidance of the six shapes in (11) would be the complete rational and odd-characteristic classification.

The all-interval computation proves this conjecture for \(m\le5\). The case \(m\ge6\), including possible differences between rational CM and odd-characteristic CM, remains unresolved in this answer. All these remaining shapes already fail integral CM and characteristic-two CM by containing \((2,2,2,2)\).

**6. Exact verification through total size ten**

**COMPUTER-ASSISTED.** Every strict interval in every shape without simple colours and total size at most ten was covered. For larger symmetric examples, colour permutations were used to compute one representative per interval orbit; orbit sizes were checked against the independently counted total number of comparable pairs.

| \(n\) | Shapes without \(1\) | Their strict intervals | All shapes of \(n\) | CM over \(\mathbb Z\), \(\mathbb F_2\), and homotopy-CM | CM over \(\mathbb Q\) and every odd field |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 1 | 1 | 1 |
| 2 | 1 | 1 | 2 | 2 | 2 |
| 3 | 1 | 3 | 3 | 3 | 3 |
| 4 | 2 | 31 | 5 | 5 | 5 |
| 5 | 2 | 85 | 7 | 7 | 7 |
| 6 | 4 | 1,003 | 11 | 11 | 11 |
| 7 | 4 | 3,081 | 15 | 15 | 15 |
| 8 | 7 | 37,972 | 22 | 19 | 22 |
| 9 | 8 | 158,142 | 30 | 23 | 26 |
| 10 | 12 | 1,965,509 | 42 | 25 | 30 |
| **Total** | **41** | **2,165,827** | **138** | **111** | **125** |

For shapes containing parts equal to \(1\), coverage uses Lemma 2 and its proof for arbitrary intervals. Those pointed intervals were not individually materialized. Thus this is a **theorem-assisted all-interval verification**, rather than a separate boundary-matrix computation for every interval of all 138 posets.

The method was:

1. Enumerate vector partitions by binary merges and construct the refinement order.
2. Visit every strict interval, or every orbit representative with verified multiplicity.
3. Perform homotopy-preserving beat-point deletions.
4. Compute reduced integral homology by ordinary simplicial boundaries or filtered integer chain reduction.
5. Use exact unit cancellations and residual Smith normal forms.
6. Compare Euler characteristics with independently computed interval Möbius values where nonzero homology remains.
7. For the positive maxima, certify simple connectivity in dimensions at least two.

All dimension comparisons use the **original interval rank**, not the dimension after beat deletions.

For the positive maxima and the two additional obstruction shapes, independent vector-partition enumeration and packing tests performed **310,021 order comparisons**, all agreeing with the merge construction.

There are six inherited computational inputs in the \(n=10\) audit: the previously established complete integral homology of the **whole proper part** for
\[
(5,3,2),\ (4,4,2),\ (4,3,3),\
(4,2,2,2),\ (3,3,2,2),\ (2,2,2,2,2).
\]
These were read from the exact REQ-185 records. Their other intervals were computed in this run. The integral classification theorem itself uses freshly computed and separately replayed positive maxima and freshly reproduced obstruction intervals.

At \((2^5)\), the audit covered **1,038,612 intervals through 14,648 symmetry representatives**. Exactly 52 intervals are integrally bad; none is rationally bad, and every torsion invariant found is \(2\).

**7. Literature check**

**Search date: 2026-12-14 JST.** I did not find the CM classification stated here in the sources searched. No broader novelty claim is made.

| Source inspected | Relevant result and limitation |
|---|---|
| Ziegler, *On the poset of partitions of an integer*, JCTA 42 (1986), 215–222 | Establishes non-CM integer-partition posets. I inspected the journal abstract and the explicit \(n=19\) interval reproduced in Hersh–Kleinberg. This does not supply the positive classification proved computationally here. [Journal record](https://doi.org/10.1016/0097-3165(86)90092-0) |
| Babson–Hersh, *Discrete Morse functions from lexicographic orders*, Trans. AMS 357 (2005), 509–534, §5 | Gives the top-sphere homotopy result for hooks. It explicitly distinguishes this from CM and discusses Ziegler’s obstruction. It does not establish CM for arbitrary hooks. [arXiv text](https://arxiv.org/html/math/0311265) |
| Hersh–Kleinberg, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset*, Contemp. Math. 479 (2009), 113–119 | Section 2 warns that lower intervals need not be products and reproduces Ziegler’s example. The multiplicative deformation is not ordinary interval topology. [Paper](https://plhersh.math.ncsu.edu/muquestions.pdf) |
| Hersh’s quotient-complex work | Concerns shellings and topology of quotient complexes such as \(\Delta(\Pi_n)/G\). These cannot automatically be transferred to \(\Delta(\Pi_n/G)\). [Author’s publication descriptions](https://pages.uoregon.edu/plhersh/papers.html) |
| Kozlov, *Collapsibility of \(\Delta(\Pi_n)/S_n\) and some related CW complexes*, Proc. AMS 128 (2000), 2253–2259 | Concerns the quotient complex. I inspected bibliographic and abstract information; direct AMS retrieval failed. This is a different object from the orbit-poset order complex. [DOI](https://doi.org/10.1090/S0002-9939-99-05301-0) |
| Krstic, *The poset of partitions of a multiset is not always a wedge of top-dimensional spheres* (2026) | The supplied TeX gives certified global obstructions at \((4,4)\) and \((5,4)\), and finite homology data. It does not state a CM classification. I used the supplied manuscript and data; direct retrieval of the [Zenodo record](https://doi.org/10.5281/zenodo.24662811) failed. |
| Mirzavaziri–Yaqubi, *The Möbius function of factorizations with a simple prime factor* (2026) | Gives upper-interval Möbius formulas in the simple-prime setting, not an all-interval CM classification. [arXiv abstract](https://arxiv.org/abs/2611.18194) |

Searches included the exact paper titles and combinations of:

- `"multiset partition poset" rational`;
- `"multiset partitions" "Cohen-Macaulay"`;
- `"poset of partitions" "Cohen-Macaulay" classification`;
- `"integer partitions" "Cohen-Macaulay" "15"` and `"18"`;
- `"Cohen-Macaulay" "factorization poset"`;
- Kozlov, multiset partitions, and shellability;
- Krstic and multiset homology.

I also searched OEIS and repository-specific results for `the-omega-institute/trureturing` and Left to Solve. The retrieved [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640) concerns the Möbius-sign conjecture. Direct retrieval of Left to Solve PR 261566 failed. These searches were not exhaustive. No MathOverflow or Stack Exchange page was fetched.

**8. Artifacts, verification, and remaining limitation**

The retained programs and evidence are in the designated work folder.

| Artifacts | Purpose |
|---|---|
| `audit.py`, `audit_*.json` | Exact interval homology, positive homotopy checks, and obstruction records |
| `small.py`, `small.log` | Complete core-shape audit through \(n=9\) |
| `ten.py`, `ten.log`, `fivepairs.log` | Size-ten interval orbits and disclosed inherited global inputs |
| `independent.py`, `independent_order.json`, `plain_*.json` | Independent packing order and plain boundary-matrix certificates for all five negative bases |
| `replay_positive.py`, `positive_replay.json` | Separate integer-engine replay of all 41,196 intervals in the positive maxima |
| `rank3.py`, `rank3.jsonl` | Definition-based search for disconnected rank-three intervals |
| `structural.py`, `shape_counts.json` | Structural counterexamples and finite checks of the equivalent shape descriptions |
| `consolidate.py`, `verification.json` | Coverage checks, classification comparisons, coefficient checks, and artifact hashes |

The final consolidation returned **PASS**: all 41 core shapes through size ten were present, all classification comparisons agreed, and all recorded torsion orders in these audits were \(2\). The verification timestamp read from the required command was **2026-12-14 09:53:44 JST**.

The largest completed individual audit took about **100.15 seconds**; the largest recorded peak resident memory among completed audits was **248,643,584 bytes**. Exploratory runs at larger one-colour shapes and some redundant full-complex calculations were interrupted and contribute no results; peak memory was not retained for those interrupted runs. `nice` reported that priority adjustment was denied, and execution continued at ordinary priority as permitted. An optional `ps` inspection was denied and was not pursued. No Lean or outward writes were used.

The remaining mathematical limitation is precise: **CM over \(\mathbb Q\) and over odd-characteristic fields for \(V_{(2^m)}\), \(m\ge6\), has not been proved or disproved here.** The integral, characteristic-two, and homotopy-CM theorem above is independent of that unresolved family.