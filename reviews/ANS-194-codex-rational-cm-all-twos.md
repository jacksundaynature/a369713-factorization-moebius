| Question | Result | Status |
|---|---|---|
| Is \(V_{(2^m)}\) CM over \(\mathbb Q\) and every odd-characteristic field? | **Yes, for every \(m\).** | **PROVED** |
| Mixed shapes and arbitrary intervals | Every interval of every \(V_{(2^m,1^k)}\) has homology concentrated in its prescribed top degree over \(\mathbb Z[1/2]\). | **PROVED** |
| Integral torsion | Below top degree, every interval’s homology is annihilated by \(2^m\). For the whole proper part of \(V_{(2^m)}\), it is annihilated by \(2\). | **PROVED** |
| Rational and odd-characteristic classification | Exactly the shapes containing none of \((15),(9,2),(5,4),(5,2,2),(4,3,2),(3,2,2,2)\). | **PROVED with finite COMPUTER-ASSISTED inputs**, freshly replayed |
| Additional computation beyond \(m=5\) | The interval \([\hat0,abcdef\mid abcdef]\) has \(\widetilde H_5=\widetilde H_7=(\mathbb Z/2)^{120}\), \(\widetilde H_8=\mathbb Z^{7140}\), and no other reduced homology. | **COMPUTER-ASSISTED**, exact integral computation |
| Remaining gap in the requested classification | None in the argument below. | The proof has not received human review |

I am an AI system. No human has checked this answer.

The all-\(m\) theorem below does **not** depend on finite homology computations. Its main ingredients are a graph description of grouping ambiguities, two carefully distinguished quotient comparisons, and induction. The complete classification additionally uses the finite positive and negative cases from ANS-190; the necessary cases were recomputed here.

**Conventions and theorem.** Write \(V_\lambda\) for the refinement poset of multiset partitions with content \(\lambda\). For \(u<v\), set
\[
r(u,v)=\#u-\#v.
\]
The prescribed dimension of \(\Delta(u,v)\) is \(r(u,v)-2\). Homology is reduced, with augmented conventions for empty complexes.

Put \(R=\mathbb Z[1/2]\).

**Theorem.** For all \(m,k\ge0\), every strict interval \([u,v]\) of \(V_{(2^m,1^k)}\) satisfies
\[
\widetilde H_i(\Delta(u,v);R)=0
\qquad(i<r(u,v)-2).
\tag{1}
\]
More strongly,
\[
2^m\widetilde H_i(\Delta(u,v);\mathbb Z)=0
\qquad(i<r(u,v)-2).
\tag{2}
\]
Consequently \(V_{(2^m,1^k)}\) is CM over \(\mathbb Q\) and every field of odd characteristic.

The proof uses ordinary partition-lattice topology, the Quillen fibre lemma, and finite-group transfer. These standard tools are discussed in [Wachs, *Poset Topology: Tools and Applications*](https://math.miami.edu/~wachs/papers/toolnotes.pdf). Crucially, a quotient space of an order complex is not identified with the order complex of an orbit poset without a separate argument.

**Two inherited reductions, rechecked.**

The containment and simple-colour lemmas in ANS-190, lines 154–239, are **CORRECT**. Their proofs also work over \(R\).

For coordinatewise containment \(\mu\preceq\lambda\), reserve the excess singleton blocks \(E\). Then
\[
p\longmapsto p\uplus E
\]
identifies \(V_\mu\) with the lower interval below \(\{\mu\}\uplus E\). Order reflection follows by cancelling reserved singleton source–target pairs in a grouping.

For a simple colour \(x\), consider an interval \([u,v]\). If its initial \(x\)-block remains fixed, delete that block. Otherwise detach the initial \(x\)-block from the current \(x\)-block. This is a descending closure operation. Its exceptional elements are exactly the atoms \(A\) that merge the initial marked block with another initial block. Deleting \(A\) leaves a contractible complex, giving
\[
\Delta(u,v)\simeq
\bigvee_{a\in A}\Sigma\Delta(a,v).
\tag{3}
\]
Induction on interval rank proves preservation of CM under adjoining a simple colour.

The same argument preserves a uniform annihilator for below-top integral homology: suspension and direct sums do not increase that annihilator. Thus, after proving (2) for pure all-twos shapes, adjoining simple colours preserves the bound \(2^m\).

**Lemma 1 — grouping ambiguities are bipartite switches. PROVED.**

Let
\[
W=(w_1,\ldots,w_s)
\]
be an indexed list of nonzero nonnegative integral vectors whose coordinate totals are at most two.

Represent \(W\) by a graph:

- the vertices are the occurrences \(w_j\);
- a coordinate occurring once is a leg at its vertex;
- a coordinate occurring twice in one vector is a loop;
- a coordinate occurring once in each of two vectors is an edge between those vertices.

Parallel edges are allowed.

Suppose \(f,g\) are two assignments of these vertices to the same indexed target blocks, producing the same vector sum in every target block. For an edge \(ab\), equality in its coordinate says
\[
\{f(a),f(b)\}=\{g(a),g(b)\}
\tag{4}
\]
as multisets. A leg or loop at \(a\) forces \(f(a)=g(a)\).

If \(f(a)\ne g(a)\), equation (4) forces every neighbour \(b\) to satisfy
\[
f(b)=g(a),\qquad g(b)=f(a).
\]
Propagating along the component shows that:

1. the component is bipartite and has no leg or loop;
2. \(f\) is constant on each bipartition class, with two distinct target values;
3. \(g\) exchanges those two values on the entire component.

Conversely, each such switch preserves all target contents.

Therefore **all ambiguities arise by independently switching whole bipartite components that have been collapsed onto two target blocks**.

A two-vertex switch component consists of two equal vectors. Every other switch component has a bipartition class containing at least two vertices. This distinction drives the next reduction.

**Lemma 2 — reducing an arbitrary lower endpoint to its repeated-block shape. PROVED.**

Let \(b\) be the number of distinct vectors occurring twice in \(W\), and let \(f\) be the number occurring once. No vector can occur more than twice.

Temporarily regard distinct vector types as independent colours. Their partition poset is
\[
P_W=V_{(2^b,1^f)}.
\]
Replacing each independent colour by its actual vector gives a rank-preserving surjection
\[
q:P_W\longrightarrow\mathcal U(W).
\tag{5}
\]

For every \(z>W\), the poset
\[
C_z=\{p\in P_W:p>\hat0,\ q(p)\le z\}
\tag{6}
\]
is contractible.

Here is the fibre argument. Work first in the ordinary partition lattice \(\Pi_s\) on the indexed occurrences of \(W\). Let \(S\) swap equal initial vectors, so that \(P_W=\Pi_s/S\). Let \(F_z\) be the set of indexed partitions whose vector sums equal \(z\), and put
\[
M=\bigwedge_{\pi\in F_z}\pi.
\]

If \(F_z\) is one \(S\)-orbit, then \(C_z\) has a maximum.

Otherwise Lemma 1 supplies a switched component with at least three vertices. Both sides of its bipartition are collapsed internally in every member of \(F_z\). One side contains at least two vertices, so
\[
M>\hat0.
\]
The set \(F_z\) is \(S\)-invariant, hence so is \(M\).

Every indexed partition \(p\) with \(q(p)\le z\) lies below some \(\pi\in F_z\), by composing groupings. Thus
\[
p\vee M\le\pi.
\]
The operation \(p\mapsto p\vee M\) descends to \(C_z\), and
\[
p\le p\vee M\ge M
\]
contracts \(C_z\).

This proves the required fibre condition.

Now fix \(W<v\), and write
\[
A_v=q^{-1}(v),\qquad
D_v=\{p>\hat0:q(p)<v\}.
\]
The Quillen fibre lemma gives
\[
\Delta(D_v)\simeq\Delta(W,v).
\]
Moreover, \(C_v\) is contractible and is obtained from \(D_v\) by adjoining the incomparable maximal vertices \(a\in A_v\), each with lower link \(\Delta(\hat0,a)_{P_W}\). The relative homology sequence therefore yields
\[
\boxed{
\widetilde H_i(\Delta(W,v);\mathbb Z)
\cong
\bigoplus_{a\in A_v}
\widetilde H_i(\Delta(\hat0,a)_{P_W};\mathbb Z).
}
\tag{7}
\]
Rank-one cases satisfy the same statement under augmented conventions.

All intervals on the right have the same rank as \([W,v]\).

In particular,
\[
\Delta\overline{\mathcal U(W)}
\simeq
\Delta\overline{V_{(2^b,1^f)}}.
\tag{8}
\]
This is a homotopy statement, **not** a claim that the two posets are isomorphic.

For \(u>\hat0\) in \(V_{(2^m)}\), its number \(b\) of repeated block types satisfies \(b<m\): equality would require all \(2m\) blocks to be singleton blocks, giving \(u=\hat0\). Thus (7) reduces every interval with non-bottom lower endpoint to shapes with fewer doubled colours.

**Lemma 3 — lower intervals with squarefree upper blocks. PROVED.**

Suppose every block of \(v\) is squarefree. Regard its blocks as subsets
\[
B_1,\ldots,B_t
\]
of the colour set. Each colour belongs to exactly two of these subsets.

Let
\[
L=\prod_{j=1}^t\Pi(B_j).
\]
An element of \(L\) independently partitions each \(B_j\); taking multiset union gives a surjection
\[
q:L\longrightarrow[\hat0,v].
\]

Let \(H\) exchange equal \(B_j\)'s. Equal blocks occur in pairs, and different pairs have disjoint supports, so
\[
H\cong(C_2)^h.
\]
I claim that
\[
\boxed{
|\Delta(\bar L)|/H
\simeq
|\Delta(\hat0,v)|.
}
\tag{9}
\]

The proof addresses chain identifications explicitly.

For \(z\in(\hat0,v)\), let
\[
T_z=\{p\in\bar L:q(p)\ge z\}.
\]
It is the union of the upper ideals of the lifts of \(z\). Let \(J\) be the join of all those lifts in the product lattice \(L\).

If \(J<\hat1\), then
\[
p\longmapsto p\wedge J
\]
is an \(H\)-equivariant contraction of \(T_z\) to \(J\). Indeed, if \(p\) lies above a lift \(a\), then \(p\wedge J\ge a>\hat0\). Hence \(T_z/H\) is contractible.

It remains to consider \(J=\hat1\).

Form the edge-labelled graphs \(G_z,G_v\), with blocks as vertices and colours as edges. A lift of \(z\) assigns its vertices to those of \(G_v\), respecting the endpoints of every labelled edge. By Lemma 1, a connected component of \(G_z\) has more than one assignment only when it is mapped to two vertices of \(G_v\); its edges then lie in one parallel-edge bundle.

Joining all lifts never combines edges belonging to different connected components of \(G_z\). Consequently \(J=\hat1\) forces all edges at any vertex of \(G_v\), and hence all edges in each connected component of \(G_v\), to belong to one component of \(G_z\).

There are now two possibilities for a component of \(G_v\):

- If it has at least three vertices, its lift is unique. The condition \(J=\hat1\) forces that lift to be the local top.
- If it consists of two vertices joined by parallel edges, its local lifts are either the local top alone, or two distinct elements \(a_i,b_i\) satisfying
  \[
  a_i\vee b_i=\hat1_i.
  \]
  In the latter case the corresponding factor swap in \(H\) exchanges \(a_i,b_i\).

Let there be \(k\) ambiguous components. Since \(z<v\), \(k\ge1\). In each ambiguous factor,
\[
[\ a_i,\hat1_i]\cup[b_i,\hat1_i]
\]
retracts equivariantly onto the three-element poset
\[
a_i<\hat1_i>b_i:
\]
send every non-top element to the unique one of \(a_i,b_i\) below it.

Thus \(T_z\) retracts equivariantly onto the nonempty proper face poset of a \(k\)-cube. The relevant subgroup of \(H\) independently reflects its coordinates. The quotient of the cube boundary by these reflections is a closed simplex, hence contractible.

Therefore \(T_z/H\) is contractible in every case.

To apply Quillen’s lemma, take the face poset of the quotient cell complex \(|\Delta(\bar L)|/H\), and send a chain orbit to the image of its minimum, considered in \((\hat0,v)^{\mathrm{op}}\). Its lower fibres are the face posets of \(T_z/H\). This proves (9). The quotient cells are regular: a chain’s vertices have distinct ranks, so no simplex identifies two of its own faces.

The proper part of \(L\), a product of partition lattices, has integral homology only in degree
\[
\sum_j(|B_j|-1)-2=2m-t-2=r(\hat0,v)-2.
\]
Transfer therefore gives
\[
|H|\widetilde H_i(\Delta(\hat0,v);\mathbb Z)=0
\quad(i<r(\hat0,v)-2).
\tag{10}
\]
Since \(|H|=2^h\) with \(h\le m\), this proves (2) for all squarefree upper endpoints.

This argument applies to arbitrary numbers of upper blocks, not just to the two-block interval used in the computation.

**Lemma 4 — comparison when one doubled colour is together at the upper endpoint. PROVED.**

Choose a doubled colour \(x\) in \(V_{(2^m)}\), and suppose the two copies of \(x\) belong to the same block of \(v\).

Split \(x\) into simple colours \(x_1,x_2\). Let \(v'\) be the unique lift of \(v\), let \(\tau\) exchange \(x_1,x_2\), and put
\[
X=\Delta(\hat0,v')\subseteq
\Delta\overline{V_{(2^{m-1},1,1)}},
\qquad
Z=\Delta(\hat0,v).
\]
Then the canonical comparison
\[
\boxed{
\phi:X/\langle\tau\rangle\longrightarrow Z
\text{ induces an isomorphism on integral homology.}
}
\tag{11}
\]

This assertion is proved by induction on \(m\), independently of CM.

Intervals of rank at most two give a cellwise isomorphism. Also, if the upper \(x\)-block is exactly \(xx\), every refinement keeps the marked part either split or joined, independently of the unmarked part. Recolouring is then already an isomorphism of posets, and \(\tau\) acts trivially.

Assume henceforth that the rank is at least three and the upper \(x\)-block also contains an unmarked colour.

Use double detachment, restricted to the interval. Its exceptional elements are:

- \(\alpha\), merging the two marked units;
- mixed atoms \(a_i\), merging \(x\) with \(a_i\);
- \(t_i\), with block \(xxa_i\);
- \(c_{ij}\), with blocks \(xa_i,xa_j\).

Only elements lying below \(v\) are included. In the split source, the mixed atoms occur in free pairs, and the separated rank-two elements are \(x_1a_i\mid x_2a_j\).

Deleting all exceptional elements leaves a contractible complex: detachment has maximum \(d_2(v)\), strictly between the endpoints. This contraction is equivariant in the source.

Retain \(\alpha\), but delete the mixed atoms. Call the resulting subcomplexes \(B_Y\subseteq X/\tau\) and \(B_Z\subseteq Z\). The \(t_i\)-contributions cancel against the cone at \(\alpha\), exactly by the construction in ANS-186, lines 478–515. For the restricted interval, the necessary marked-block deletion is contractible because the combined marked block actually grows. This is why the fixed block \(xx\) was handled separately.

Writing \(L_s\) for the appropriate upper link gives
\[
B_Z\simeq\bigvee_{i\le j}\Sigma L^Q_{c_{ij}},
\tag{12}
\]
and
\[
B_Y\simeq
\bigvee_{i<j}\Sigma L^P_{c_{ij}}
\ \vee\
\bigvee_i\Sigma\bigl(L^P_{c_{ii}}/\tau\bigr).
\tag{13}
\]
Moreover,
\[
Z/B_Z\simeq\bigvee_i\Sigma L^Q_{a_i},
\qquad
(X/\tau)/B_Y\simeq\bigvee_i\Sigma L^P_{a_i}.
\tag{14}
\]

These decompositions are compatible with recolouring: the detached subcomplexes map to one another, the together-marked cancellation maps to its counterpart, and each separated cone maps to the cone with the same indices.

The comparisons of the remaining links are as follows.

| Link | Split-source coarsening poset before imposing its upper endpoint | Reason the comparison is an integral homology isomorphism |
|---|---|---|
| \(a_i\) | \(V_{(2^{m-2},1^3)}\) | Lemma 2 and a unique upper lift |
| \(c_{ij}\), \(i\ne j\) | \(V_{(2^{m-3},1^4)}\) | Lemma 2 and a unique upper lift |
| \(c_{ii}\) | \(V_{(2^{m-2},1,1)}\), with the swap of its two simple units | The induction hypothesis for \(m-1\) |

For the first row, the target’s nontrivial graph component has vertices
\[
xa_i,\quad x,\quad a_i.
\]
For the second, it has vertices
\[
xa_i,\quad xa_j,\quad a_i,\quad a_j.
\]
In each case, the split-source initial vectors are independent, apart from the unchanged repeated pairs.

Any nontrivial switch of the displayed target component would separate the two occurrences of \(x\) into different upper blocks. That is excluded by the hypothesis on \(v\). Consequently the upper endpoint has a unique preimage in the corresponding abstract poset \(P_W\). Lemma 2 then restricts to a homotopy equivalence of the proper intervals.

For the diagonal row, regard the two blocks \(x_1a_i,x_2a_i\) as simple units. Recolouring turns them into a doubled unit. This reduces the number of doubled colours by one, and both new units are together at the transformed upper endpoint. Thus it is precisely the induction hypothesis (11).

It follows from (12)–(14) that \(\phi\) induces homology isomorphisms both on \(B_Y\to B_Z\) and on the relative pairs. The long exact sequences of the pairs prove (11).

This supplies the needed comparison of attaching maps. Merely knowing the homology groups in the double-detachment sequence would not suffice.

**Completion of the all-interval induction. PROVED.**

Prove (2) by induction on the number \(m\) of doubled colours, adjoining simple colours afterward using (3).

For \(m=0\), the posets are ordinary partition lattices, so the below-top groups vanish integrally.

Consider \([u,v]\) in \(V_{(2^m)}\).

1. **If \(u>\hat0\):** Lemma 2 expresses its homology as a direct sum of homology groups of intervals in \(V_{(2^b,1^f)}\), with \(b<m\), without changing interval rank. The induction hypothesis annihilates these groups by \(2^b\), hence by \(2^m\).

2. **If \(u=\hat0\) and every block of \(v\) is squarefree:** Lemma 3 proves the required bound.

3. **Otherwise:** Some doubled colour is together in a block of \(v\). Apply Lemma 4. The split-source interval belongs to \(V_{(2^{m-1},1,1)}\), whose below-top groups are annihilated by \(2^{m-1}\). The norm transfer
   \[
   T:C_*(X/\tau;\mathbb Z)\longrightarrow C_*(X;\mathbb Z),
   \qquad [c]\longmapsto c+\tau c
   \]
   satisfies \(\pi_*T_*=2\). Hence
   \[
   2^m\widetilde H_i(X/\tau;\mathbb Z)=0
   \]
   below top degree. Lemma 4 transfers this conclusion to \(\Delta(u,v)\).

These cases exhaust all intervals. The simple-colour reduction completes the proof for \(V_{(2^m,1^k)}\).

Since top homology of a finite complex is free abelian, every such interval has the \(R\)-homology of a wedge of spheres in its prescribed top dimension. The universal coefficient theorem gives the conclusion over every odd-characteristic field.

The appropriate interval-closed class is therefore
\[
\mathcal C=
\left\{
[W,v]:
W\text{ is a multiset of nonzero vectors with coordinate totals }\le2,
\quad W\le v
\right\}.
\tag{15}
\]
Every configuration in this definition occurs in a mixed all-twos/all-ones multiset-partition poset. Passing to a subinterval preserves the coordinate-total condition. Thus the theorem proves rational cleanliness for the entire requested inductive class.

The upper-interval family \(\mathcal U(W)\) is closed under taking further upper intervals. Arbitrary intervals require the upper bound \(v\) retained in (15).

**What explains the coefficient restriction.**

There are only two sources of possible below-top homology in this proof:

- quotients of products of partition lattices by independent involutions;
- a single involution quotient in Lemma 4.

Transfer introduces only powers of two. The grouping reduction (7) introduces direct sums, and simple-colour detachment introduces suspensions and direct sums. Neither introduces an odd torsion prime.

For the **whole proper part** of \(V_{(2^m)}\), the source in Lemma 4 has simple colours and is integrally a wedge of top-dimensional spheres. Transfer therefore gives the sharper conclusion
\[
\boxed{
2\widetilde H_i\!\left(\Delta\overline{V_{(2^m)}};\mathbb Z\right)=0
\qquad(i<2m-3).
}
\tag{16}
\]

For arbitrary intervals, the proof establishes the bound \(2^m\), not the stronger assertion that every non-top group is elementary abelian. That stronger integral assertion is unnecessary for the requested field classification.

**A top-rank consequence. PROVED.**

For every \(m\ge1\),
\[
\boxed{
\beta_{2m-3}\!\left(V_{(2^m)};\mathbb Q\right)
=
\frac{(2m-1)!+(-1)^{m-1}2^{m-1}(m-1)!}{2^m}.
}
\tag{17}
\]

Indeed, the split source has top rank
\[
N=\frac{(2m-1)!}{2^{m-1}}.
\]
Its root-path basis is the multiset-word basis of ANS-186. Averaging the partition-lattice character over the other \(m-1\) swaps gives
\[
\operatorname{tr}(\tau)=(-1)^{m-1}(m-1)!.
\]
Only the permutation swapping every pair contributes: the character vanishes on mixed cycle types, and its value on \(2^m\) is
\[
(-1)^{m-1}2^{m-1}(m-1)!.
\]
These are the character values in [Stanley, *Some Aspects of Groups Acting on Finite Posets*, §7](https://math.mit.edu/~rstan/pubs/pubfiles/50.pdf). Lemma 4 identifies target homology with that of the quotient space, whose rational top rank is \((N+\operatorname{tr}\tau)/2\).

Thus the ranks for \(m=1,\ldots,6\) are
\[
1,\ 1,\ 16,\ 312,\ 11352,\ 623640.
\]
The last value is a consequence of the proof, not a claim that the full \(V_{(2^6)}\) chain complex was enumerated.

For the special squarefree upper endpoint
\[
v=(a_1\cdots a_m)\mid(a_1\cdots a_m),
\]
Lemma 3 gives
\[
\Delta(\hat0,v)\simeq
\Delta\overline{(\Pi_m\times\Pi_m)}/C_2.
\]
The factor swap acts on top homology as the tensor swap multiplied by \((-1)^{m-1}\). Hence its rational top rank is
\[
\boxed{
\frac{((m-1)!)^2+(-1)^{m-1}(m-1)!}{2}.
}
\tag{18}
\]

ANS-189’s top-homology injectivity is consistent with (11), but is not needed for the all-interval proof. In the all-twos situation, (11) establishes the stronger integral homology isomorphism for the specified intervals.

**The completed field classification.**

Let \(c(\lambda)\) be obtained by deleting all parts equal to one, and let containment mean coordinatewise containment after sorting and padding with zeros.

**Classification theorem — PROVED with finite COMPUTER-ASSISTED inputs.** For any field \(K\) of characteristic zero or odd characteristic,
\[
\boxed{
V_\lambda\text{ is CM over }K
\iff
\lambda\text{ contains none of }
(15),(9,2),(5,4),(5,2,2),(4,3,2),(3,2,2,2).
}
\tag{19}
\]

Equivalently, the positive cores are exactly those contained in one of
\[
(14),\quad(8,3),\quad(3,3,3),\quad(4,4),\quad(4,2,2),
\tag{20}
\]
together with every all-twos core \((2^m)\) and the empty core.

Here are the finite positive inputs, freshly recomputed on every strict interval:

| Shape | Elements | Strict intervals checked | Below-top free homology | Torsion orders found |
|---|---:|---:|---|---|
| \((14)\) | 135 | 5,173 | None | None |
| \((8,3)\) | 401 | 19,377 | None | \(2\) |
| \((3,3,3)\) | 686 | 27,218 | None | None |
| \((4,4)\) | 109 | 1,808 | None | \(2\) |
| \((4,2,2)\) | 269 | 5,946 | None | \(2\) |
| **Total** | | **59,522** | **None** | |

The negative inputs were also reproduced:

| Forbidden shape | Interval | Nonzero free group below top |
|---|---|---|
| \((15)\) | \(1\mid1\mid1\mid2\mid2\mid2\mid3\mid3<7\mid8\) | \(\widetilde H_3=\mathbb Z\), top dimension \(4\) |
| \((9,2)\) | The rank-three interval below | \(\widetilde H_0=\mathbb Z\), top dimension \(1\) |
| \((5,4)\) | Whole proper part | \(\widetilde H_5=\mathbb Z\), top dimension \(6\) |
| \((5,2,2)\) | Whole proper part | \(\widetilde H_5=\mathbb Z^6\), top dimension \(6\) |
| \((4,3,2)\) | Whole proper part | \(\widetilde H_5=\mathbb Z\), top dimension \(6\) |
| \((3,2,2,2)\) | Whole proper part | \(\widetilde H_5=\mathbb Z^9\), top dimension \(6\) |

For \((9,2)\), take
\[
u=a\mid a^2\mid a^2\mid a^3\mid b\mid ab,
\qquad
v=a^4\mid a^2b\mid a^3b.
\]
Its two groupings are
\[
(a+a^3,\ a^2+b,\ a^2+ab),
\qquad
(a^2+a^2,\ a+ab,\ a^3+b).
\]
They give disjoint proper Boolean intervals, so
\[
\Delta(u,v)\cong S^1\sqcup S^1.
\]
The direct computation returned 12 proper vertices,
\(\widetilde H_0=\mathbb Z\), and \(H_1=\mathbb Z^2\).

To finish (19), delete simple colours and count the remaining parts:

- With at least four parts, a part at least three forces \((3,2,2,2)\); otherwise the core is all twos.
- With three parts, a largest part at least five forces \((5,2,2)\). A largest part four either forces \((4,3,2)\) or gives \((4,2,2)\). Otherwise the core is contained in \((3,3,3)\).
- With two parts, a second part at least four either gives \((4,4)\) or forces \((5,4)\). Otherwise a first part at least nine forces \((9,2)\), and the remaining cases lie below \((8,3)\).
- With one part, the dividing point is \(14/15\).
- With no repeated colours, the poset is a partition lattice.

Containment propagates the positive and negative conclusions. Free below-top homology remains an obstruction over every field. This proves the classification, with no distinction between rational CM and CM in different odd characteristics.

**Exact computation and verification scope. COMPUTER-ASSISTED.**

The structural checks were generated from indexed set partitions and vector sums:

| Check | Executed range |
|---|---|
| Meet/unique-orbit alternative in Lemma 2 | 1,061 configurations and 24,402 non-bottom fibres; configurations with at most seven initial blocks from shapes \((2,2),(2,2,1),(2,2,2),(2,2,2,1),(2,2,2,2)\) |
| Squarefree-upper fibre structure | All 158 squarefree upper endpoints for \(m=2,3,4\), including degenerate endpoints |
| Unique upper lifts used in Lemma 4 | 413 together-marked endpoint fibres across six atom configurations and four off-diagonal configurations |
| Integral comparison correction complex | Every together-marked upper endpoint for \(m=2,3,4\): 279 intervals and 27,034 kernel generators; every correction complex was acyclic |

The last check constructed **chain orbits**, mapped them to target chains, and formed the integral kernel differential from differences of lift orbits. It did not replace the quotient space by an orbit-poset order complex.

The additional double-block computations gave:

| \(m\) | Elements of \([\hat0,(a_1\cdots a_m)^2]\) | Nonzero reduced integral homology |
|---:|---:|---|
| 3 | 15 | \(H_2=\mathbb Z^3\) |
| 4 | 117 | \(H_3=(\mathbb Z/2)^6,\ H_4=\mathbb Z^{15}\) |
| 5 | 1,293 | \(H_4=(\mathbb Z/2)^{24},\ H_6=\mathbb Z^{300}\) |
| 6 | 18,776 | \(H_5=(\mathbb Z/2)^{120},\ H_7=(\mathbb Z/2)^{120},\ H_8=\mathbb Z^{7140}\) |

All unlisted reduced groups vanish. For \(m=6\), the calculation used 17,123 vertices after beat deletions and constructed 6,699,332 cells during filtered reduction. The residual nonunit Smith factors were 120 copies of \(2\) in each of the differentials producing \(H_5\) and \(H_7\).

Independent incidence-poset Möbius calculations returned
\[
3,\quad15,\quad300,\quad7140,
\]
agreeing with the computed Euler characteristics and (18).

The integer homology engines and the finite classification audit reuse the established implementations from REQ-183, REQ-187, and REQ-190. These were fresh executions, but they are not independent implementations of integer chain reduction. The graph-fibre and comparison-kernel construction programs were written for this request.

Retained artifacts include:

| Files | Purpose |
|---|---|
| `verify194.py`, `fibre_verification.json` | Graph-fibre assertions |
| `links194.py`, `link_verification.json` | Unique upper-lift assertions |
| `comparison194.py`, `comparison*_verification.json` | Integral comparison-kernel calculations |
| `homology194.py`, `L_3.json` through `L_6.json` | Double-block interval homology and Smith data |
| `classification194.py`, `classification_verification.json`, `audit_*.json` | Finite classification replay |
| `negative_9_2.json` | Direct rank-three obstruction |
| `consolidate194.py`, `verification194.json` | Consolidation, independent Möbius checks, and artifact hashes |

Representative reproduction commands are:
```bash
python3 -B verify194.py
python3 -B links194.py
python3 -B comparison194.py
python3 -B homology194.py 3 4 5 6
python3 -B classification194.py
python3 -B consolidate194.py
```

Final verification returned **PASS**, including 26 artifact hashes, at **2026-12-14 10:25:25 JST**, read with the required date command.

The largest recorded completed homology run took approximately 136.91 seconds and used 1,538,801,664 bytes of peak resident memory. Priority adjustment was refused; execution continued at ordinary priority as permitted. No Lean, `pgrep`, outward write, MathOverflow retrieval, or Stack Exchange page retrieval was used. Programs and scratch artifacts were written only in the designated working folder; the answer file was not written manually.

**Sources and limits of the search.**

The internal mathematical inputs read were ANS-190, ANS-186, and ANS-189. The containment and simple-colour lemmas were rederived above. The double-detachment construction was rechecked and extended to restricted intervals, with its fixed-marked-block exception handled explicitly.

External searches on **2026-12-14 JST** included multiset-partition rational CM, multiplicity-two partition topology, orbit-poset comparisons, symmetric powers of posets, and searches restricted to arXiv, OEIS, `the-omega-institute/trureturing`, and Left to Solve pull requests.

Relevant inspected sources were:

- Wachs’s fibre and product tools, cited above.
- Stanley’s partition-lattice character calculation, cited above.
- Hersh–Kleinberg’s discussion of multiset-partition posets and the failure of naive interval multiplicativity. [Paper](https://pages.uoregon.edu/plhersh/muquestions.pdf)
- Arone–Brantner’s work on strict Young quotients of partition complexes. Its stated objects are quotient spaces; this does not supply the orbit-poset comparisons needed here. [Abstract](https://arxiv.org/abs/1801.01491)
- The trureturing issue concerning the factorization Möbius-sign conjecture, which addresses a different assertion. [Issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640)

Direct retrieval of OEIS A369713 and Left to Solve PR 261566 failed. The repository-targeted searches were not exhaustive.

The all-twos CM theorem and the comparison lemmas proved here were **not found in the sources searched**. No broader novelty claim is made.

The requested rational and odd-characteristic classification is settled by the argument above. The stronger assertion that *every interval’s* below-top integral homology is annihilated by \(2\), rather than by the proved bound \(2^m\), is not established here.