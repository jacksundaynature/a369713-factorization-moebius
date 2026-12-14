| Property | Exact answer | Status |
|---|---|---|
| **P1: lattice** | \((1^n)\), and \((2),(3),(4),(2,1),(2,2)\) | **PROVED** |
| **P2: upper semimodular**, using the global diamond condition | Every shape | **PROVED** |
| **P2: lower semimodular**, using the global diamond condition | \((n),(n,1)\), and \((1^n)\) for \(n\le3\) | **PROVED** |
| Upper semimodular **in every interval** | \((a,1^j)\), \(1\le a\le3\), together with shapes contained in \((7),(4,2),(2,2,2)\) | **PROVED with small COMPUTER-ASSISTED inputs** |
| Lower semimodular **in every interval** | \((n)\), \(n\le7\); \((n,1)\), \(n\le4\); and \((1^n)\), \(n\le3\) | **PROVED with small COMPUTER-ASSISTED inputs** |
| Atomistic | \((1^n),(2),(2,1)\) | **PROVED** |
| Coatomistic | \((2^m,1^j)\), \(0\le m\le2\) | **PROVED** |
| Complemented as a bounded poset | \((2^m,1^j)\), with arbitrary \(m,j\) | **PROVED** |
| **P3: rank-two interval types** | Exactly six: \(m=1,\ldots,6\) middle elements; \(\mu=m-1\) | **PROVED** |
| **P3: rank-three interval types** | Exactly **1,421**; complete incidence catalogue supplied below | **COMPUTER-ASSISTED exhaustive classification after a proved finite reduction** |
| Disconnected rank-three proper parts | Exactly \(C_6\sqcup C_6\), with \(\mu=-1\) | **PROVED** |
| Every rank-three interval connected | Avoid \((19),(9,2),(5,5),(5,2,2),(3,2,2,2)\) coordinatewise | **PROVED** |
| **P4: characteristic polynomial splits completely over \(\mathbb Z\)** | \((n),(1^n),(2,1),(2,2)\) | **PROVED** |
| **P5: rank symmetry / self-duality** | Both hold exactly when \(|\lambda|\le3\) | **PROVED** |

I am an AI system. No human has checked this answer.

All shapes below are nonempty. Parameters are nonnegative unless otherwise specified. Write \(N=|\lambda|\), and order partitions by refinement, with
\[
\rho(\pi)=N-|\pi|.
\]
Write \(\mu\preceq\lambda\) for coordinatewise containment after sorting and padding with zeros, and \(c(\lambda)\) for the shape obtained by deleting its parts equal to \(1\). For a collection \(\mathcal B\), write
\[
D(\mathcal B)=\{\lambda:\lambda\preceq\beta\text{ for some }\beta\in\mathcal B\}.
\]

“Atomic” has two conventions. Under the weak convention that every nonminimum element lies above an atom, every finite \(V_\lambda\) is atomic and coatomic. The substantive classifications here use **atomistic** and **coatomistic**: every element is respectively the join of its atoms or the meet of its coatoms.

For a possibly nonlattice poset, “complemented” means that every \(x\) has some \(y\) for which \(x\wedge y=\hat0\) and \(x\vee y=\hat1\) exist. A separate complemented-*lattice* classification is given below.

**1. Heredity and the role of simple colours**

**PROVED.** If \(\mu\preceq\lambda\), let \(E\) consist of the surplus singleton blocks and set \(t=\{\mu\}\uplus E\). Then
\[
\boxed{V_\mu\cong[\hat0,t]\subseteq V_\lambda,\qquad p\longmapsto p\uplus E.}
\tag{1}
\]
Every refinement of \(t\) contains those surplus singletons. In any grouping witnessing refinement, a target singleton must receive an identical source singleton; cancelling the reserved pairs proves order reflection.

Consequently, latticehood, interval-wise diamond properties, local interval-size bounds, thinness, and connectivity of all rank-three intervals pass downward under \(\preceq\). Atomisticity and the global lower diamond condition pass to lower intervals, which suffices here.

There is an important distinction for semimodularity. The **global upper diamond condition** asks that
\[
z\lessdot x,\ z\lessdot y,\ x\ne y
\quad\Longrightarrow\quad
\exists w:\ x\lessdot w,\ y\lessdot w.
\]
It does not require \(w\) to lie below a specified common upper bound. Requiring the condition in every interval is stronger, commonly called **total semimodularity**. Both interpretations are classified here. [Wachs, §4.2](https://users.math.msu.edu/users/magyarp/Math880/Wachs-Poset-Topology.pdf#page=72)

The exact results imply the following simple-colour behavior.

| Property | Effect of adjoining a part \(1\) |
|---|---|
| Latticehood | Preserved on squarefree shapes and from \((2)\) to \((2,1)\); destroyed on every other nonsquarefree lattice shape |
| Global upper diamond | Always preserved |
| Global lower diamond | Preserved from \((n)\) to \((n,1)\); further additions are governed by the small positive list |
| Total upper diamond | Preserved indefinitely on \((a,1^j)\), \(a\le3\); otherwise only while the shape remains in the stated finite down-set |
| Atomisticity | Preserved on squarefree shapes and from \((2)\) to \((2,1)\); otherwise destroyed |
| Coatomisticity; complementedness | Preserved in both directions |
| Every rank-three interval connected | Preserved in both directions |
| Integral splitting of \(\chi_\lambda\) | Preserved on squarefree shapes and from \((2)\) to \((2,1)\); destroyed on the other nonsquarefree positive shapes |
| Rank symmetry; self-duality | Preserved exactly while the resulting mass is at most three |

Coatomisticity and complementedness are downward-hereditary **within this shape family**, by their classifications, but not generally interval-hereditary. The interval below \(ab\mid ab\) in \(V_{(2,2)}\) is a three-element chain, which is neither coatomistic nor complemented.

Integral splitting is also not interval-hereditary: the interval
\[
[1\mid1\mid1\mid4,\ 7]\subseteq V_{(7)}
\]
is isomorphic to \(V_{(3,1)}\), whose characteristic polynomial does not split over \(\mathbb Z\).

**2. P1: latticehood**

**Theorem — PROVED.**
\[
\boxed{
V_\lambda\text{ is a lattice}
\iff
\lambda=(1^n)\ (n\ge1)
\quad\text{or}\quad
\lambda\in\{(2),(3),(4),(2,1),(2,2)\}.
}
\tag{2}
\]

The containment-minimal nonlattice shapes are
\[
\boxed{(5),\qquad(3,1),\qquad(2,1,1).}
\tag{3}
\]

Here are explicit witnesses. Numeric blocks denote sizes in the one-colour case.

| Shape | Two elements | Two minimal common upper bounds |
|---|---|---|
| \((5)\) | \(1\mid1\mid3,\quad1\mid2\mid2\) | \(1\mid4,\quad2\mid3\) |
| \((3,1)\) | \(a\mid a\mid ab,\quad a\mid a^2\mid b\) | \(a\mid a^2b,\quad a^2\mid ab\) |
| \((2,1,1)\) | \(a\mid b\mid ac,\quad a\mid ab\mid c\) | \(a\mid abc,\quad ab\mid ac\) |

Each displayed upper bound covers both elements, so both are minimal. Equation (1) propagates failure to every containing shape.

Avoiding these three shapes leaves precisely the list in (2). Squarefree shapes give \(\Pi_n\). The cases \((2),(3)\) are chains; \((2,1)\) gives \(B_2\); and \(V_{(4)}\) is a Boolean diamond above its unique atom, with a new minimum below that atom.

For \(V_{(2,2)}\), name its atoms \(AA,AB,BB\) by their double block. Its four coatoms have the following atom sets:
\[
\begin{array}{c|c}
\text{coatom}&\text{atoms below it}\\ \hline
a^2b\mid b&\{AA,AB\}\\
ab^2\mid a&\{AB,BB\}\\
a^2\mid b^2&\{AA,BB\}\\
ab\mid ab&\{AB\}.
\end{array}
\tag{4}
\]
Every two distinct atoms share exactly one coatom; every two distinct coatoms share at most one atom. An incomparable atom–coatom pair has meet \(\hat0\) and join \(\hat1\). This proves latticehood.

Thus the four requested tests are:
\[
\boxed{
(2,1):\text{ yes};\quad
(2,1,1):\text{ no};\quad
(2,2,1):\text{ no};\quad
(3,1):\text{ no}.
}
\]

**3. P2: diamond conditions, atoms, coatoms, and complements**

**Theorem — PROVED for the global diamond conditions.**
\[
\boxed{
\begin{aligned}
V_\lambda\text{ is upper semimodular}
&\iff \lambda\text{ is arbitrary},\\
V_\lambda\text{ is lower semimodular}
&\iff
\lambda=(n),\ (n,1),\ \text{or }(1^n)\text{ with }n\le3.
\end{aligned}}
\tag{5}
\]

For the upper condition, label the block occurrences of a common lower element. Two distinct covers merge two different pairs. If those pairs are disjoint, perform both merges; if they intersect, merge their three occurrences. The resulting partition covers both given covers.

For the lower condition, the minimal obstructions are
\[
\boxed{(2,2),\qquad(2,1,1),\qquad(1^4).}
\tag{6}
\]
Use, respectively, the coatom pairs
\[
a^2\mid b^2,\ ab\mid ab;\qquad
a^2\mid bc,\ ab\mid ac;\qquad
ab\mid cd,\ ac\mid bd.
\]
Each pair shares no atom. Since the ambient rank is three, it therefore has no common lower cover.

The avoiding shapes are those in (5). For \((n)\) or \((n,1)\), two lower covers of an element split one block each. Distinct block occurrences can both be split. If the same block \(B\) is split twice, choose the pure-\(a\) side of each split when \(B\) contains the unique \(b\), or a smaller side when \(B\) is pure. Their distinct sizes satisfy \(i<j\). The three blocks
\[
a^i,\quad a^{j-i},\quad B-a^j
\]
give a common lower cover. The squarefree cases of mass at most three are immediate.

For completeness, the stronger interval-wise version has a different answer.

**Theorem — PROVED with finite COMPUTER-ASSISTED verification of the displayed small bases.**
\[
\boxed{
\begin{aligned}
V_\lambda\text{ is totally upper semimodular}
\iff\;&
\lambda=(a,1^j),\quad1\le a\le3,\\
&\text{or }\lambda\in D\bigl(\{(7),(4,2),(2,2,2)\}\bigr);
\\[2mm]
V_\lambda\text{ is totally lower semimodular}
\iff\;&
\lambda=(n),\ 1\le n\le7,\\
&\text{or }\lambda=(n,1),\ 1\le n\le4,\\
&\text{or }\lambda=(1^n),\ n\le3.
\end{aligned}}
\tag{7}
\]

Their minimal excluded shapes are:
\[
\begin{array}{c|l}
\text{total upper}&(8),(5,1),(4,1,1),(3,3),(3,2,1),(2,2,1,1)\\
\text{total lower}&(8),(5,1),(2,2),(2,1,1),(1^4).
\end{array}
\tag{8}
\]

Here are upper obstruction certificates: \(x,y\) cover \(u\), lie below \(v\), and have no common cover below \(v\).

| Shape | \(u\) | \(x\) | \(y\) | \(v\) |
|---|---|---|---|---|
| \((8)\) | \(1\mid1\mid1\mid2\mid3\) | \(1\mid1\mid1\mid5\) | \(1\mid1\mid3\mid3\) | \(3\mid5\) |
| \((5,1)\) | \(a\mid a\mid a\mid a^2\mid b\) | \(a\mid a\mid a\mid a^2b\) | \(a\mid a\mid a^3\mid b\) | \(a^3\mid a^2b\) |
| \((4,1,1)\) | \(a\mid a\mid a^2\mid b\mid c\) | \(a\mid a\mid b\mid a^2c\) | \(a\mid a\mid a^2b\mid c\) | \(a^2b\mid a^2c\) |
| \((3,3)\) | \(a\mid a\mid b\mid b\mid ab\) | \(a\mid a\mid b\mid ab^2\) | \(a\mid b\mid b\mid a^2b\) | \(a^2b\mid ab^2\) |
| \((3,2,1)\) | \(a\mid a\mid b\mid ab\mid c\) | \(a\mid a\mid b\mid abc\) | \(a\mid b\mid a^2b\mid c\) | \(a^2b\mid abc\) |
| \((2,2,1,1)\) | \(a\mid b\mid ab\mid c\mid d\) | \(a\mid b\mid c\mid abd\) | \(a\mid b\mid abc\mid d\) | \(abc\mid abd\) |

Their unique global common covers are, in order,
\[
1\mid1\mid6,\quad
a\mid a\mid a^3b,\quad
a\mid a\mid a^2bc,\quad
a\mid b\mid a^2b^2,\quad
a\mid b\mid a^2bc,\quad
a\mid b\mid abcd.
\]
None refines its displayed \(v\).

For the two additional lower obstructions:
\[
\begin{array}{c|c|c|c|c}
\lambda&u&x&y&v\\ \hline
(8)&1\mid1\mid2\mid2\mid2&1\mid1\mid6&2\mid3\mid3&2\mid6\\
(5,1)&a\mid a\mid a^3\mid b&a^2\mid a^3b&a^4\mid ab&a^5b
\end{array}
\]
the unique global common lower covers are \(1\mid1\mid3\mid3\) and \(a^2\mid a^2\mid ab\), respectively; neither lies above \(u\).

For the infinite positive upper family \((a,1^j)\), \(a\le3\), fix an interval \([u,v]\). Every \(u\)-block containing a simple colour has a forced destination among the indexed \(v\)-blocks. The remaining pure blocks have total mass at most three. If they are all units, residual capacities determine their assignment. Otherwise there is one block of size at least two and at most one possible destination for it. Thus the grouping is unique up to equal occurrences. Two merges inside it can be performed together, proving the upper diamond condition inside the interval.

The remaining positive cases reduce to the following exact finite checks:

| Base | Elements | Property checked | Forks / fork–bound pairs |
|---|---:|---|---:|
| \((7)\) | 15 | Total upper | 19 / 60 |
| \((4,2)\) | 29 | Total upper | 82 / 237 |
| \((2,2,2)\) | 66 | Total upper | 342 / 1,116 |
| \((7)\) | 15 | Total lower | 19 / 97 |
| \((4,1)\) | 12 | Total lower | 16 / 43 |
| \((1,1,1)\) | 5 | Total lower | 3 / 3 |

At each fork the computation checked every common bound, not merely the whole-poset diamond condition.

**Theorem — PROVED.**
\[
\boxed{
\begin{aligned}
V_\lambda\text{ is atomistic}
&\iff \lambda=(1^n),\ (2),\text{ or }(2,1),\\
V_\lambda\text{ is coatomistic}
&\iff \lambda=(2^m,1^j),\quad0\le m\le2,\\
V_\lambda\text{ is complemented as a poset}
&\iff \lambda=(2^m,1^j),\quad m,j\ge0.
\end{aligned}}
\tag{9}
\]

The minimal failures are respectively
\[
\boxed{
\begin{array}{c|l}
\text{atomistic}&(3),(2,2),(2,1,1)\\
\text{coatomistic}&(3),(2,2,2)\\
\text{complemented}&(3).
\end{array}}
\tag{10}
\]

For atomisticity, the atoms below a partition are exactly its available two-colour pair types. In \(V_{(3)}\), the top has only one atom below it. In \(V_{(2,2)}\), \(ab\mid ab\) has only the \(AB\) atom below it. In \(V_{(2,1,1)}\), the atoms \(AB,AC\) lie below both \(ab\mid ac\) and \(a\mid abc\), which are incomparable. These defeat atomisticity. The positive cases are the ordinary partition lattices and the two small Boolean cases.

For coatomisticity, let \(S(p)\) be the set of sums of subsets of the block occurrences of \(p\), including zero and the total vector. Then
\[
q\le C\text{ for every coatom }C\ge p
\iff S(p)\subseteq S(q).
\tag{11}
\]
If a colour occurs at least three times, its double-block atom lies below every coatom, so the bottom is not the meet of the coatoms. For \((2,2,2)\), take
\[
p=ab\mid ac\mid bc,\qquad q=a\mid b\mid c\mid abc.
\]
Here \(S(p)\subseteq S(q)\), but \(q\nleq p\). Adding surplus singletons preserves this obstruction.

Conversely, suppose there are at most two repeated colours, each occurring twice, and \(S(p)\subseteq S(q)\). A \(q\)-block containing simple colours has a forced destination in \(p\): cuts isolating individual \(p\)-blocks show that its simple colours cannot have different destinations. Those cuts also show that all forced blocks fit. Remove them.

The residual problem uses at most two colours, with at most two copies each, and every residual bin sum is a subset sum of the remaining \(q\)-blocks. If there are no mixed blocks, assign each colour independently; a double block forces a bin of capacity two. If there are two mixed blocks, both are \(ab\), and every bin has equal residual coordinates. If there is exactly one mixed block, some bin contains both colours—otherwise the cut selecting all \(a\)-bins would require all \(a\)'s and no \(b\)'s. A doubled coordinate in that mixed block forces capacity two in its destination. Thus the mixed block fits, and the remaining singleton blocks fill the bins. This proves \(q\le p\), establishing (11)'s required greatest lower bound.

For complementedness, a double-\(a\) atom has no complement when \(a\) occurs at least three times. Any candidate avoiding a common atom must distribute those copies among at least three blocks. Merging two such blocks gives a common upper bound strictly below the top.

Now suppose all multiplicities are at most two. For a partition \(p\), make a graph on its block occurrences, joining the two blocks containing a split repeated colour. Start \(q\) with a double block for every such colour and singleton blocks for all other symbols. Choose one of these \(q\)-blocks from each graph component and merge the chosen blocks.

No pair type of \(q\) occurs within a block of \(p\): double colours were split in \(p\), and new mixed pairs cross components with disjoint colour supports. Hence their only common lower bound is \(\hat0\). Any common upper bound must join the endpoints of every graph edge, and therefore each component. The final merged \(q\)-block forces all components together. Thus their only common upper bound is \(\hat1\).

If “complemented” is reserved for lattices, intersect (9) with (2):
\[
\boxed{
V_\lambda\text{ is a complemented lattice}
\iff \lambda=(1^n),\ (2),\ (2,1),\text{ or }(2,2).
}
\tag{12}
\]

**4. P3: all rank-two intervals and exact width thresholds**

**Theorem — PROVED.**
\[
\boxed{
\text{Every rank-two interval has }m\in\{1,2,3,4,5,6\}
\text{ middle elements, and }\mu=m-1.
}
\tag{13}
\]
All six types occur. Thus the possible total interval sizes are \(3,\ldots,8\).

A rank-two grouping either merges three source blocks or merges two pairs. If a triple grouping exists, write
\[
u=\{x,y,z\}\uplus S,\qquad
v=\{T=x+y+z\}\uplus S.
\tag{14}
\]
There is one ordinary middle element for every distinct seed value, obtained by merging the complementary pair. There is one additional middle element for every such complementary pair sum present as an extra spectator in \(S\): first merge that spectator with the omitted seed to obtain \(T\), then recreate the spectator by merging the complementary seed pair.

These middle elements are distinct. A merge is determined by its signed block-multiplicity change
\[
e_{a+b}-e_a-e_b.
\]
An ordinary merge produces a proper subsum of \(T\); an extra merge produces \(T\). Two extra merge pairs cannot coincide for different omitted seeds, since that would make the third seed zero.

If no triple grouping exists, a two-pair grouping has no cancellation between a target and a source. Such a cancellation would permit regrouping into a triple merge. Its four active source occurrences are therefore fixed by the endpoint difference. Comparing
\[
\{x+y,z+w\}=\{x+z,y+w\}
\]
forces either \(y=z\) or \(x=w\), so the pair types agree. Hence this case has at most two middle elements.

Consequently the triple case has at most three ordinary and three extra middles. Examples with one and two middles use scalar seeds \(1,1,1\) and \(1,1,3\), without spectators. Seeds \(1,2,4\), with zero through three spectators chosen from \(3,5,6\), realize three through six.

Let \(M(\lambda)\) be the largest number of middle elements in any rank-two interval, setting \(M=0\) when no such interval exists.

**Theorem — PROVED.** For each row, \(M(\lambda)\ge m\) holds exactly when \(\lambda\) contains one of the listed shapes:
\[
\boxed{
\begin{array}{c|l}
m&\text{containment-minimal shapes}\\ \hline
1&(3),(2,1),(1^3)\\
2&(4),(2,1),(1^3)\\
3&(6),(3,1),(2,2),(1^3)\\
4&(9),(6,1),(4,2),(3,3),(2,2,1)\\
5&(13),(7,2),(6,3),(5,4),(3,2,2)\\
6&(18),(9,3),(6,6),(3,3,3)\\
7&\text{none}.
\end{array}}
\tag{15}
\]

Here is the positive and exhaustive argument for the larger thresholds. With three distinct nonzero seeds, one, two, and three required spectators force, respectively,
\[
2x+2y+z,\qquad 3x+2y+2z,\qquad 3(x+y+z).
\tag{16}
\]
These contents are also sufficient. With two equal seed types, four middles require both possible spectators and content \(5x+2y\), \(x\ne y\). There is no other case.

For \(2x+2y+z\), one coordinate has minimum \(9\). With at least three coordinates, either two loads are at least two, giving \((2,2,1)\), or both \(x,y\) lie on the unique larger coordinate, giving \((6,1)\). With two coordinates, a smaller load of one forces the other to be at least six; a smaller load of two forces the other to be at least four, unless two seeds coincide; and two loads at least three give \((3,3)\). The \(5x+2y\) case gives \((9)\) or contains \((5,2)\), already above \((4,2)\).

For \(3x+2y+2z\), one coordinate has minimum \(13\). Three or more coordinates give \((3,2,2)\). With two coordinates, smaller loads two and three give larger loads at least seven and six, respectively. If both loads are at least four, one is at least five, since a coordinate of load exactly four cannot contain the weight-three seed. This gives the fifth row.

For \(3(x+y+z)\), three distinct nonzero vectors have sum containing one of
\[
(6),\ (3,1),\ (2,2),\ (1,1,1),
\]
giving the sixth row. All these minima are attained by the corresponding scalar, unit-vector, or unit-vector-plus-sum seed choices. Containment then propagates the witnesses.

In particular:
\[
\boxed{
\begin{aligned}
M(\lambda)\le1
&\iff \lambda\in\{(1),(2),(3),(1,1)\},\\
V_\lambda\text{ is subthin}
&\iff \lambda\in\{(n):1\le n\le5\}\cup\{(1,1),(2,1)\},\\
V_\lambda\text{ is thin}
&\iff \lambda\in\{(1),(2),(1,1),(2,1)\}.
\end{aligned}}
\tag{17}
\]
Here *subthin* means at most two middles and *thin* means exactly two, with the condition vacuous below rank two.

For completeness, “every rank-two interval has exactly \(m\) middles” has the following positive list:

| \(m\) | Shapes |
|---:|---|
| 1 | \((1),(2),(3),(1,1)\) |
| 2 | \((1),(2),(1,1),(2,1)\) |
| 3 | \((1),(2),(1,1),(1,1,1)\) |
| \(m\ge4\) | Only the vacuous cases \((1),(2),(1,1)\) |

**5. P3: the complete rank-three catalogue**

**Theorem — COMPUTER-ASSISTED, exhaustive over all shapes after the finite reduction proved below.**
\[
\boxed{\text{There are exactly }1,421\text{ isomorphism types of rank-three intervals.}}
\tag{18}
\]

The **complete list**, including the Möbius value and an explicit one-colour witness for every type, is supplied in:

- [Complete rank-three catalogue](../codex/REQ-202/local_theory/rank3-catalog.json)
- [Catalogue metadata and Möbius frequencies](../codex/REQ-202/local_theory/rank3-metadata.json)
- [Exact exhaustive generator](../codex/REQ-202/local_theory/rank3_catalog.py)

This is a list of all types, not a sample. Each record contains `atoms`, `coatoms`, `rows`, `edges`, `moebius`, `lower`, and `upper`. If `rows[i]` has bit \(j\) set, atom \(i\) lies below coatom \(j\). Adjoining the minimum and maximum reconstructs every order relation.

For a record with \(a\) atoms, \(b\) coatoms, and \(e\) incidences,
\[
\boxed{\mu=a+b-e-1.}
\tag{19}
\]
The catalogue has between one and 25 elements in each middle rank. Its Möbius values are exactly
\[
\boxed{-41,-40,\ldots,-1,0.}
\tag{20}
\]
Every type has a verified scalar representative of total mass at most **168**, using at most **14** lower blocks. This is a bound supplied by the catalogue, not an assertion that all integer-partition posets through 168 were enumerated.

The numbers of types with \(\mu=-k\), in order \(k=0,\ldots,41\), are:
```text
5,11,18,24,37,45,49,49,64,69,67,56,69,59,
59,64,65,63,65,53,54,55,54,40,35,36,38,19,
19,21,15,12,7,7,6,3,4,1,1,1,1,1
```
Their sum is 1,421.

The following reduction establishes completeness without assuming that arbitrary common blocks can be cancelled.

**Normalization lemma — PROVED.** Label occurrences in the endpoints \(u\le v\), of rank difference \(r\). Choose an endpoint grouping with the maximum possible number of singleton fibres. Let \(S\) be its singleton source occurrences, identified with their corresponding target slots, and let \(A\) be its other source occurrences. If there are \(q\) other target slots, then
\[
|A|=r+q,\qquad q\le r.
\tag{21}
\]
No active source vector equals an active target vector: assigning it alone to that target, and substituting that target's original inputs into its former fibre, would increase the singleton count.

Take any saturated chain in the interval and compose its grouping witnesses. Relabel equal source occurrences and equal target slots to maximize the fixed pairs from \(S\). A disturbed spectator's target slot cannot have a single input: swapping equal source occurrences would fix its own pairing. A disturbed spectator cannot be the sole input to another target slot either: swapping equal target slots would fix it. An active slot cannot have a single active input by the preceding paragraph.

Identify each disturbed spectator's source occurrence with its target slot. The grouping now gives a forest whose leaves are \(A\), whose roots are the \(q\) active targets, and whose other vertices are disturbed spectators. Every internal vertex has at least two children. Edges between spectators strictly increase mass, so cycles are impossible.

Each spectator is therefore the sum of a proper subset of its root's active leaves. These subsets are nested or disjoint, and
\[
r=\sum_{\text{internal vertices }x}\bigl(\#\text{children}(x)-1\bigr).
\tag{22}
\]
In particular, at most \(r-q\) spectators are disturbed.

Conversely, any such forest, using available spectator occurrences of the required subset sums, gives a valid grouping. Its independent fibre coarsenings give its entire grouping image.

Retain, for each spectator type, only the largest multiplicity needed by an admissible forest. Extra occurrences can be fixed after relabelling throughout any witnessing chain. Adding these discarded occurrences is an interval isomorphism: surjectivity follows by normalizing a chain through an element, and order reflection by normalizing a chain through a comparable pair. This justifies the reduction despite the failure of unrestricted block cancellation.

For rank three there are only three profiles:
\[
\boxed{(4),\qquad(3,2),\qquad(2,2,2).}
\tag{23}
\]
They have four, five, and six active leaves.

- For \((4)\), spectator subsets are the six pairs and four triples.
- For \((3,2)\), there is at most one disturbed spectator, a pair inside the triple.
- For \((2,2,2)\), no spectator is disturbed.

For a fixed forest, enumerate the three successive pair merges in its fibres. An atom is identified by the first merged pair type, and a coatom by the last merged pair type. The signed-change argument used in rank two proves these identifications are exact. The union of these first–last incidences over all admissible forests is the interval graph.

Only finitely many equalities between active-leaf subset sums matter. A positive rational linear functional can preserve every equality and avoid every inequality becoming an accidental equality; scaling gives positive integer scalar weights. Thus scalar equality patterns suffice for vector configurations of arbitrary dimension.

The exact pattern enumeration uses:

| Profile | Comparisons needed, besides equality of individual leaves | Feasible equality signatures | Types produced |
|---|---|---:|---:|
| \((4)\) | Singleton–pair, singleton–triple, pair–pair, pair–triple, triple–triple | 36 | 1,270 |
| \((3,2)\) | Singleton–pair, singleton–triple, pair–pair | 406 | 160 |
| \((2,2,2)\) | Pair–pair | 296 | 4 |
| Union | Families overlap | | **1,421** |

For the middle row, an apparent pair–triple comparison introduces no missing condition. Two distinct omitted pairs give the same unordered pair/triple totals either by equal pair sums, or by their two pair sums adding to the total. Disjoint omitted pairs cannot satisfy the second condition; intersecting pairs reduce it to one leaf equalling the sum of two other leaves.

The program sorts the scalar seeds, enumerates their equality multiplicities, and expresses distinct seed values as cumulative sums of positive gaps. Relevant comparisons become homogeneous integer equations. It enumerates their feasible row spans using exact rational row reduction.

Feasibility is exact, not floating-point: \(Eg=0,\ g>0\) is equivalent after scaling to
\[
Eh=-E\mathbf1,\qquad h\ge0.
\]
A feasible support can be reduced to linearly independent columns, then extended to a column basis. Enumerating these bases and solving their square systems with rational arithmetic is therefore a necessary and sufficient feasibility test. A generic positive integer point of each feasible kernel avoids all comparison hyperplanes not forced by that kernel.

Finally, exact bipartite graph canonicalization identifies isomorphic outputs. Every one of the 1,421 witnesses was reconstructed by direct merges, and a separate implementation using lower merges and upper splits verified all representatives, their pairwise nonisomorphism, and their Möbius values.

**6. P3: disconnected rank-three intervals and their shape classification**

**Theorem — PROVED.**
\[
\boxed{
\begin{aligned}
&\text{A disconnected rank-three proper part is always }C_6\sqcup C_6;\\
&V_\lambda\text{ has no disconnected rank-three interval}\\
&\qquad\iff
\lambda\text{ contains none of }(19),(9,2),(5,5),(5,2,2),(3,2,2,2).
\end{aligned}}
\tag{24}
\]
Equivalently,
\[
\boxed{
c(\lambda)\preceq(18),\ (8,4),\ (4,4,4),
\quad\text{or }c(\lambda)=(2^m)\text{ for some }m.
}
\tag{25}
\]
The empty core is included. Arbitrarily many simple colours are allowed.

Here are the five minimal witnesses.

| Shape | Lower endpoint | Upper endpoint |
|---|---|---|
| \((19)\) | \(1\mid2\mid2\mid3\mid5\mid6\) | \(4\mid7\mid8\) |
| \((9,2)\) | \(a\mid a^2\mid a^2\mid a^3\mid b\mid ab\) | \(a^4\mid a^2b\mid a^3b\) |
| \((5,5)\) | \(a\mid a^2\mid b\mid b^2\mid ab\mid ab\) | \(ab^2\mid a^2b\mid a^2b^2\) |
| \((5,2,2)\) | \(a\mid b\mid c\mid a^2\mid ab\mid ac\) | \(abc\mid a^2b\mid a^2c\) |
| \((3,2,2,2)\) | \(b\mid c\mid d\mid ab\mid ac\mid ad\) | \(abc\mid abd\mid acd\) |

Each has exactly two groupings into three pairs, with disjoint pair types. Each grouping contributes the proper part of \(B_3\), a hexagon.

For Ziegler's witness, the two groupings are
\[
(1+3,\ 2+5,\ 2+6),\qquad
(2+2,\ 1+6,\ 3+5).
\]
For \((9,2)\), they are
\[
\begin{array}{lll}
a^4=a+a^3,&a^2b=a^2+b,&a^3b=a^2+ab,\\
a^4=a^2+a^2,&a^2b=a+ab,&a^3b=a^3+b.
\end{array}
\]
Choosing the pairing for the first target forces the other two. The same elementary check applies to the other rows.

Thus these intervals have 14 elements including endpoints, and
\[
\widetilde H_0=\mathbb Z,\qquad H_1=\mathbb Z^2,\qquad
\mu=12-12-1=-1.
\tag{26}
\]
In particular, disconnectedness here does **not** violate the rank-three Möbius sign.

Here is a proof that these are all minimal shapes, independent of numerical verification.

First, the image of each normalized forest in §5 has connected proper part. Before identifying equal vector outcomes, it is a product of partition lattices of rank three. Any two atoms in that product have a join of rank at most two, so its proper part is connected; its rank-preserving image remains connected.

A forest using spectators shares an atom with its spectator-free active grouping: merge two active leaves beneath a deepest spectator. For profile \((4)\), there is only one active grouping. For profile \((3,2)\), any two active groupings share an atom. If their distinguished pairs intersect, their complementary triples share two leaves; merge those. If the pairs are disjoint, one pair lies in the other's complementary triple. Therefore disconnectedness requires profile \((2,2,2)\).

Two different pair-type matchings cannot share a pair type: after removing it, the rank-two two-pair argument forces the remaining pair types to agree. There are at most two different pair-type matchings. Indeed, suppose three existed and choose a scalar smallest seed \(a\). Its partners in the three matchings would have distinct values \(b,c,d\), and the three target sums would be \(a+b,a+c,a+d\). Removing the chosen occurrences \(a,b,c,d\), the two remaining seeds have sum \(2a\), so both equal \(a\). The source multiset is therefore \(\{a,a,a,b,c,d\}\). If \(b,c,d>a\), no target permits an \(a+a\) pair, forcing the unique type matching. If one partner equals \(a\), exactly one \(a+a\) pair is forced, again giving a unique type matching. This is a contradiction.

Nor can a matching with a repeated pair type have a disjoint second matching: the four occurrences in its two repeated pairs cannot participate in either required equal-sum pair of the second matching without reproducing that type. The two remaining occurrences cannot fill both targets. Consequently a disconnected interval consists of exactly two ordinary \(B_3\) images, proving the first assertion of (24).

Now choose these two matchings and label their union cyclically as \(v_1,\ldots,v_6\), with matchings \(12,34,56\) and \(23,45,61\). Equal target sums must match opposite edges: equality of adjacent sums would give a shared pair type. Hence
\[
v_1+v_2=v_4+v_5,\quad
v_3+v_4=v_6+v_1,\quad
v_5+v_6=v_2+v_3.
\tag{27}
\]
The six sources therefore have the form
\[
b_1+p,\ b_2+p,\ b_3+p,\qquad
b_1+q,\ b_2+q,\ b_3+q,
\tag{28}
\]
where \(p,q\) are disjointly supported nonnegative vectors,
\[
h=p+q\ne0,
\]
and the \(b_i\) are distinct nonnegative vectors. All six sources are nonzero; thus all \(b_i\ne0\) if either \(p\) or \(q\) is zero. Their total is
\[
\nu=2(b_1+b_2+b_3)+3h\preceq\lambda,
\tag{29}
\]
and the targets are \(b_i+b_j+h\), \(i<j\). No target equals a source, by maximality of the singleton fibres in the normalization.

Every positive coordinate of \(\nu\) is at least two, and one is at least three.

- With at least four coordinates, \(\nu\) contains \((3,2,2,2)\).
- With three coordinates, avoidance of \((5,2,2)\) forces \(\nu\preceq(4,4,4)\). Every positive coordinate of \(h\) is one, and all \(b_i\) vanish there. A two-sided shift leaves at most one coordinate of total seed capacity two, insufficient for three distinct nonnegative seeds. A one-sided shift forces the seeds to be \(A,B,A+B\) on the other two coordinates, with \(h=C\). Then a target \(A+B+C\) equals a source, impossible.
- With two coordinates, avoiding \((9,2)\) and \((5,5)\) gives coordinate bounds \((8,4)\). If \(h\) vanishes on the second coordinate, its first coordinate is one or two; the residual seed capacities are \((2,2)\) or \((1,2)\). Only seeds \(A,B,A+B\) with \(h=A\) remain possible, again giving a target equal to a source. If the second coordinate of \(h\) is one, all seeds are pure in the first coordinate. Their minimum total is six for distinct positive seeds or three for distinct nonnegative seeds, exceeding the respective available capacities four or two.
- With one coordinate and total at most 18, \(h=1\) or \(2\). The possibilities are \(h=1\) with seeds \(1,2,3\) or \(1,2,4\), and \(h=2\) with seeds \(1,2,3\). The target \(1+2+h\) is a source in each case, again impossible.

Thus any disconnected interval forces one of the five displayed shapes. Their explicit witnesses and (1) prove the converse and minimality.

This separates the rank-three condition from CM and shellability. For example, \(V_{(15)}\) has all rank-three intervals connected, although the accepted earlier CM classification excludes it because of a higher-rank obstruction.

**7. P4: complete integral factorization**

**Theorem — PROVED.**
\[
\boxed{
\chi_\lambda(t)\text{ splits completely over }\mathbb Z
\iff
\lambda=(n),\ (1^n),\ (2,1),\text{ or }(2,2).
}
\tag{30}
\]
The containment-minimal failures are
\[
\boxed{(3,1),\qquad(2,1,1).}
\tag{31}
\]

The positive formulas are:
\[
\boxed{
\begin{array}{c|c}
\lambda&\chi_\lambda(t)\\ \hline
(1)&1\\
(n),\ n\ge2&t^{n-2}(t-1)\\
(1^n)&\displaystyle\prod_{i=1}^{n-1}(t-i)\\
(2,1)&(t-1)^2\\
(2,2)&(t-1)^3.
\end{array}}
\tag{32}
\]

The proof requires only the first two Whitney coefficients and roots forced by simple colours.

Let \(s,a,b\) count, respectively, colours of multiplicity one, at least two, and at least three; put \(d=s+a\).

**Forced singleton factors.** For a set \(T\) of simple colours, let
\[
F_T(t)=\sum_{\pi\text{ separating }T}\mu(\hat0,\pi)t^{|\pi|-1}.
\]
Choose \(i\in T\) and a simple colour \(v\notin T\). Let \(c\) merge the blocks containing \(i,v\), fixing partitions where they already coincide. For any fixed point \(y\),
\[
c(x)\le y\iff x\le y.
\]
Every fixed point lies above the nonzero atom joining \(i,v\). Möbius recurrence, followed by induction on the fixed-point subposet, gives
\[
\sum_{c(x)=y}\mu(\hat0,x)=0.
\tag{33}
\]

If \(y\) separates \(T\), every nonfixed preimage separates \(T\cup\{v\}\) and has one more block. Thus the contribution where \(v\) shares the block of \(i\) is \(-F_{T\cup\{v\}}/t\). These cases are disjoint for \(i\in T\), so
\[
F_T(t)=\left(1-\frac{|T|}{t}\right)F_{T\cup\{v\}}(t).
\]
Starting with one simple colour gives
\[
\boxed{
\chi_\lambda(t)=\prod_{i=1}^{s-1}(t-i)\,R_\lambda(t),
\qquad R_\lambda\in\mathbb Z[t].
}
\tag{34}
\]
For \(s=0\), use an empty product. Polynomiality follows because a partition separating all \(s\) colours has at least \(s\) blocks.

For \(N\ge3\), write
\[
\chi_\lambda(t)=t^{N-1}-At^{N-2}+Et^{N-3}+\cdots.
\]
Atoms are feasible pair types, hence
\[
A=\binom d2+a.
\tag{35}
\]
A rank-two element has either a triple block or two double blocks. Three distinct colours in a triple contribute Möbius value two; a triple with one repeated colour contributes one; a pure triple contributes zero. Two distinct double-block types contribute one when feasible, and identical types contribute zero.

Among the \(\binom A2\) pairs of distinct atom types, the infeasible pairs are precisely two mixed pairs sharing a simple colour, or a pure pair and a mixed pair sharing a colour occurring exactly twice. Therefore
\[
\begin{aligned}
E&=2\binom d3+a(d-1)+\binom A2
-s\binom{d-1}{2}-(a-b)(d-1),\\
D:=E-\binom A2
&=-\binom d3+a\binom{d-1}{2}+b(d-1).
\end{aligned}
\tag{36}
\]

Suppose all roots are integers. For every integer \(r\), including negative integers,
\[
\binom r2=\frac{r(r-1)}2\ge0.
\]
Vieta's formulas, after subtracting the forced roots in (34), give
\[
0\le\sum_{\text{roots }r\text{ of }R_\lambda}\binom r2
=-D-\binom s3.
\tag{37}
\]
But
\[
D+\binom s3
=
\sum_{j=s}^{d-1}
\left(\binom{d-1}{2}-\binom j2\right)+b(d-1).
\tag{38}
\]
This is positive if \(a\ge2,d\ge3\), or if \(b\ge1,d\ge2\). Those cases cannot split.

The remaining mixed shapes, apart from \((2,2)\), are \((2,1^s)\). Equality in (37) forces every residual integer root to be zero or one. Yet the residual polynomial has degree two and root sum
\[
A-\binom s2=s+1.
\]
This is impossible for \(s\ge2\). Exactly the shapes in (30) remain.

For one colour, the unique atom lies below every nonminimum element, so all bottom Möbius values above that atom vanish. This gives its formula in (32). For squarefree shapes, (34) exhausts the polynomial degree. The cases \((2,1),(2,2)\) follow from (35)–(36) and \(\chi(1)=0\).

This also agrees with the earlier formulas
\[
\chi_{(a,1)}(t)=\frac{(t-1)(t^a-(-1)^a)}{t+1},
\]
and
\[
\chi_{(2,1^j)}(t)=
\left(\prod_{i=1}^{j-1}(t-i)\right)
\left(t^2-(j+1)t+\binom{j+1}{2}\right).
\]

There is a supersolvable explanation for the lattice cases. The ordinary partition lattice and \(B_2=V_{(2,1)}\) are standard examples. In \(V_{(2,2)}\), the incidence table (4) shows that
\[
\hat0<AB<a^2b\mid b<\hat1
\]
is a modular maximal chain: \(AB\) adds one rank when joined to an element not above it, and \(a^2b\mid b\) meets each other coatom at an atom. The successive atom counts along this chain are \(1,1,1\), explaining \((t-1)^3\). The one-colour lattice cases are distributive. [Stanley, *Supersolvable lattices*, Corollary 2.3 and Theorem 4.1](https://math.mit.edu/~rstan/pubs/pubfiles/11.pdf)

For \((n)\), \(n\ge5\), the poset is not a lattice. Its factorization is explained by the unique atom, so supersolvability is not a universal explanation for the positive list.

**8. P5: rank symmetry and self-duality**

**Theorem — PROVED.**
\[
\boxed{
V_\lambda\text{ is rank-symmetric}
\iff
V_\lambda\text{ is self-dual}
\iff
|\lambda|\le3.
}
\tag{39}
\]
The exact shapes are
\[
\boxed{(1),(2),(1,1),(3),(2,1),(1,1,1).}
\]

For \(N\ge2\), the atom and coatom counts are
\[
A=\binom d2+a,\qquad
C=\frac{\prod_{i=1}^d(\lambda_i+1)-2+
\mathbf1_{\text{all }\lambda_i\text{ even}}}{2}.
\tag{40}
\]
The second formula counts nonzero proper subvectors up to complementation.

If \(d\ge3\),
\[
C\ge2^{d-1}(3/2)^a-1
\ge2^{d-1}-1+2^{d-2}a.
\]
For \(d\ge4\), \(2^{d-1}-1>\binom d2\); this follows by induction from \(d=4\). For \(d=3\), the baseline equals three, and the increment \(2a\) exceeds \(a\) whenever \(a>0\). Thus only \((1,1,1)\) survives for \(d\ge3\).

For two colours both occurring at least twice, \(C\ge(9-2)/2>3=A\). For \((m,1)\), \(C=m\) and \(A=1+\mathbf1_{m\ge2}\), so equality occurs only at \(m=1,2\). For one colour, \(A=1\) and \(C=\lfloor N/2\rfloor\), leaving \(N=2,3\).

Hence rank symmetry requires \(N\le3\). Conversely, every bounded graded poset of rank at most two is self-dual: interchange its endpoints and fix its middle elements. The one-point case uses the identity. This proves both equivalences.

The minimal excluded shapes are all five partitions of four:
\[
\boxed{(4),(3,1),(2,2),(2,1,1),(1^4).}
\]

**9. Exhaustive checks and reproducibility**

The finite computations support, and where explicitly indicated supply finite inputs to, the proofs above. No infinite classification is inferred merely from a bounded scan.

| Computation | Completed range and result |
|---|---|
| P1/P2 order-property audit | All **138** nonempty shapes of mass at most 10: **117** directly enumerated, totaling **86,579** elements; 21 larger cases covered by proved constructions and verified obstruction transport |
| Extended P1/P2 audit | All **28** shapes of mass 11–14 with at most two colours, directly checked |
| Rank-two/rank-three local scan | All **41** shapes without simple colours of mass at most 10: **541,621** rank-two and **685,458** rank-three intervals |
| Extended local scan | One colour through mass **28**; two nonsimple colours through total mass **16** |
| Bounded-scan comparison with complete catalogue | All **599** distinct rank-three types found in these scans occur in the complete catalogue |
| Rank-three exhaustive census | All feasible equality configurations for the three normalized profiles; **1,421** types |
| Rank-three witness verification | Every catalogue representative rebuilt by direct merges; a second independent merge/split implementation verified realizability, nonisomorphism, and Möbius values |
| P4/P5 audit | **239** shapes: all mass \(\le10\), two colours through mass **19**, and three colours through mass **13**; **1,117,068** elements |
| Comparison with prior work | All 239 rank vectors and all 185 overlapping Whitney vectors agree with the earlier data |

Among the 138 shapes of mass at most ten:

| Property | Number positive |
|---|---:|
| Lattice | 15 |
| Global upper diamond | 138 |
| Global lower diamond | 20 |
| Total upper diamond | 37 |
| Total lower diamond | 12 |
| Atomistic | 12 |
| Coatomistic | 26 |
| Complemented as a poset | 35 |
| Integral splitting | 21 |
| Rank-symmetric / self-dual | 6 |

Principal supporting files, relative to `research/codex/REQ-202/`, are:

| Purpose | Files |
|---|---|
| P1/P2 enumeration and certificates | `lattice/explore.py`, `lattice/audit.py`, `lattice/audit.json` |
| Rank-two threshold checks | `lattice/thin_profiles.py`, `lattice/thin_profiles.jsonl`, `lattice/thin_audit.py` |
| Independent bounded local scans | `local_scan.py`, `local_*.jsonl`, `catalog_*.json` |
| Complete rank-three census | `local_theory/rank3_catalog.py`, `local_theory/rank3-catalog.json`, `local_theory/rank3-metadata.json` |
| First rank-three witness audit | `local_theory/verify_rank3.py`, `local_theory/rank3-verification.log` |
| Independent rank-three witness audit | `polynomial/verify_rank3.py`, `polynomial/rank3_witnesses.log` |
| Characteristic polynomials and ranks | `polynomial/audit.py`, `polynomial/audit_extended.log` |
| Final catalogue and scan reconciliation | `final_audit.json` |

The catalogue SHA-256 is:
```text
2eb34301aad6850629ad57eeb7ad81c8a74557071a06175ea46036a6c2e50e2f
```

The extended polynomial audit took approximately 313 seconds and reported peak resident memory of 157,122,560 bytes. Long exploratory local scans were stopped and resumed with faster exact graph canonicalization; their completed ranges were reconciled before reporting. No Lean process was run. No outward writes were made.

**10. Literature check and scope of attribution**

Searches were conducted on **2026-12-14 JST**. Recorded clock readings obtained from `TZ=Asia/Tokyo date` included **12:58:11**, **13:01:08**, **13:06:21**, and **13:09:39 JST**. No MathOverflow or Stack Exchange page or API was fetched.

| Source | What was established from the inspected material |
|---|---|
| **Ziegler**, *On the poset of partitions of an integer*, JCTA **42** (1986), 215–222 | **KNOWN:** studies refinement order, credits Birkhoff's *Lattice Theory*, disproves universal CM, and gives interval Möbius-sign failures. The publisher abstract was accessible; the original full text was not retrieved. [Publisher record](https://www.sciencedirect.com/science/article/pii/0097316586900920) |
| **Hersh–Kleinberg**, *A multiplicative deformation of the Möbius function for the poset of partitions of a multiset* | Gives the quotient-poset description, warns that lower intervals need not be products, and reproduces Ziegler's \(19\)-element-mass witness. Its deformed Möbius function is distinct from the ordinary Möbius function used here. [Paper, §§1–2](https://pages.uoregon.edu/plhersh/muquestions.pdf) |
| **Birkhoff**, *Lattice Theory*, third edition, 1967 | Its role as an early source for integer partitions under refinement was verified through Ziegler and later references; the book's relevant passage was not directly inspected. |
| **Stanley**, *Supersolvable lattices*, Algebra Universalis **2** (1972), 197–217 | **KNOWN:** modular-chain and characteristic-polynomial factorization results used in §7. [Paper](https://math.mit.edu/~rstan/pubs/pubfiles/11.pdf) |
| **Bender**, *Partitions of multisets*, Discrete Math. **9** (1974), 301–311; **Bender–Devitt–Richmond**, *Partitions of multisets II*, **50** (1984), 1–8 | The inspected bibliographic material and follow-up abstract concern enumeration and asymptotic block counts. They did not supply these order-property classifications. [1974 bibliographic record](https://dblp1.uni-trier.de/db/journals/dm/dm9.html), [1984 abstract](https://www.sciencedirect.com/science/article/pii/0012365X84900293) |
| **Frankel**, *Posets of Hyper \((b,t)\)-ary Partitions are Distributive Lattices*, arXiv:2609.19326v2 | Corroborates the known unruly refinement behavior of unrestricted integer partitions and discusses the \(n>4\) lattice obstruction. Its positive theorem concerns restricted hyper-\((b,t)\)-ary partitions. [Preprint](https://arxiv.org/abs/2609.19326) |
| **Brylawski**, *The lattice of integer partitions*, Discrete Math. **6** (1973), 201–219 | Concerns **dominance order**, so its lattice and self-duality results do not answer the present refinement-order question. [Abstract](https://www.sciencedirect.com/science/article/pii/0012365X73900940) |

The searches included combinations of:
```text
poset multiset partitions Bender lattice
partitions of an integer refinement lattice Birkhoff Stanley
multiset partitions semimodular
multiset partitions rank three
multiset partitions characteristic polynomial roots
multiset partitions rank-symmetric self-dual
```
They also included OEIS and arXiv searches. OEIS entries concerning multiset-partition refinement chains and knapsack partitions were found, but no classification matching this request was located. [OEIS A320105](https://oeis.org/A320105/internal), [OEIS A275972](https://oeis.org/A275972)

Repository checks searched `the-omega-institute/trureturing` for `multiset partitions`, `integer partitions semimodular`, and `characteristic polynomial partitions`, with results pinned to commit `6b6f744d18ab361cb713f6beed4a164a95ebee20` and a five-result limit per query. Left to Solve pull requests were searched for `"multiset partitions"` and the additional keyword `lattice`; nearby results concerned enumeration or topology rather than these classifications.

The appropriate priority statement is **“not found in the sources searched.”** These bounded searches do not establish novelty or absence from the wider literature.