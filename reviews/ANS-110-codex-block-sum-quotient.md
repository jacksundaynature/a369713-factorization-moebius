PROVED: The block-sum quotient admits an exact lower-fibre/link correction formula, and its fibres have subexponential cardinality in the total mass. These facts do not yet prove \(T_0(n)\le D^n\).

## Executive summary

- **PROVED:** For the block-sum map \(f:V_{a,b}\to P_{(2^a,3^b)}\), put
  \[
  X_q=\{v>\hat0:f(v)\le q\},\qquad e_q=\widetilde\chi(\Delta X_q).
  \]
  Then
  \[
  \mu_P(\hat0,\hat1)=\mu_V(\hat0,\hat1)
  +\sum_{\hat0<q<\hat1}e_q\,\mu_P(q,\hat1).
  \]
  The upper-link factors cannot simply be omitted.
- **PROVED:** Point fibres are antichains; lower fibres are unions of cones. A singleton point fibre gives a contractible lower fibre. These are different notions of fibre.
- **PROVED:** With \(L=a+b\), \(|V_{a,b}|\le \exp(4L^{2/3})\). More generally, the number of vector-partition lifts is subexponential in mass, uniformly over all scalar starting partitions.
- **NUMERICAL, exact:** All 120 positive pairs with \(2a+3b\le40\) were enumerated. The first nonzero lower-fibre Euler defects occur at \((a,b)=(8,5)\), mass \(31\).
- **NUMERICAL, exact:** There, the only defects are \(e_{(7,11,13)}=-1\) and \(e_{(15,16)}=1\), giving \(50-2-1=47\). Certified collapses identify these lower fibres with \(S^7\) and \(S^8\), respectively.
- **NUMERICAL, exact:** For \((2^4,3^4)\), the minimum number of **reduced** critical cells is \(10>|\mu|=8\):
  \[
  \widetilde H_4=\mathbb Z/2,\qquad \widetilde H_5=\mathbb Z^8.
  \]
  The same homology occurs in \(V_{4,4}\), before arithmetic identifications.
- **NUMERICAL, exact:** For \((2^5,3^4)\), the reduced minimum is \(15>|\mu|=13\):
  \[
  \widetilde H_5=\mathbb Z,\qquad \widetilde H_6=\mathbb Z^{14}.
  \]
  Thus even rational homology need not be concentrated in the top dimension.
- **PROVED:** A transfer-free matching-tree construction gives a nonnegative polynomial \(\Phi_z(t)\) with \(\mu(z,(n))=-\Phi_z(-1)\). Bounding \(\Phi_z(1)\) exponentially would suffice.
- **REMAINING GAP:** Neither a uniform exponential bound for these critical-cell counts nor control of the source homology and fibre/link products is established. The balanced two-size bound and the full \(T_0\) bound remain open.

## 1. The quotient and the correct fibres

Let
\[
z=(s_1^{m_1},\ldots,s_d^{m_d}),
\qquad s_1<\cdots<s_d,
\qquad n=\sum_i s_im_i.
\]
Write \(P_z=[z,(n)]\), ordered by merging parts.

Let \(V_{\mathbf m}\) be the poset of multisets of nonzero vectors in \(\mathbb N^d\) summing to \(\mathbf m\), also ordered by merging. Its bottom consists of \(m_i\) copies of the \(i\)-th coordinate vector.

Define
\[
f:V_{\mathbf m}\longrightarrow P_z,\qquad
f(\{v_1,\ldots,v_k\})
=\{\mathbf s\cdot v_1,\ldots,\mathbf s\cdot v_k\}.
\]

**Proposition 1 — PROVED.** The map \(f\) is a surjective order map with singleton bottom and top fibres. It has the following lifting property:
\[
f(v)\le q
\quad\Longrightarrow\quad
\text{there exists }u\ge v\text{ with }f(u)=q.
\tag{1}
\]

**Proof.** A coarsening of \(z\) specifies groups of its original parts. Recording the number of parts of each size in each group gives a vector-partition lift. This proves surjectivity.

Merging vector blocks merges their scalar sums, so \(f\) preserves order. Conversely, any grouping of the scalar blocks of \(f(v)\) into \(q\) can be applied to the corresponding vector blocks of \(v\), proving (1).

The map preserves the number of blocks. The bottom is the unique vector partition with \(\sum_i m_i\) blocks, and the top is the unique one-block vector partition. ∎

The identification
\[
V_{\mathbf m}\cong \Pi_{\sum_i m_i}/\prod_i S_{m_i}
\]
is an identification of **orbit posets**: the colour counts of the blocks determine the orbit of a labelled set partition. It does not identify the order complex of the orbit poset with the quotient of the labelled order complex.

For two sizes \(2,3\), equal scalar block sums satisfy
\[
(i',j')-(i,j)=t(3,-2).
\]
For a whole vector partition, the shifts must preserve nonnegativity and total vector sum. Thus the notation “quotient by \((3,-2)\)” describes an equivalence relation on feasible block multisets, not an unrestricted lattice action.

There are two distinct fibres:
\[
F_q=f^{-1}(q),
\qquad
X_q=f^{-1}(P_{\le q})\setminus\{\hat0\}.
\tag{2}
\]

**Proposition 2 — PROVED.**

1. \(F_q\) is an antichain.
2. For \(q>\hat0\),
   \[
   X_q=\bigcup_{u\in F_q}(\hat0,u].
   \tag{3}
   \]
3. If \(F_q\) is a singleton, \(\Delta X_q\) is contractible.

**Proof.** Distinct comparable vector partitions have different numbers of blocks, whereas every member of \(F_q\) has \(\ell(q)\) blocks. This proves the first assertion. Equation (3) follows from (1). Each \((\hat0,u]\) has maximum \(u\), hence its order complex is a cone. A singleton fibre therefore gives one cone. ∎

For multiple lifts, intersections of these cones need not be contractible. This is the obstruction to applying Quillen’s fibre lemma automatically.

## 2. Exact Euler and homology formulas

For a finite poset \(R\), write
\[
\widetilde\chi(R)=\widetilde\chi(\Delta R),
\]
with \(\widetilde\chi(\varnothing)=-1\).

Hall’s formula gives
\[
\mu_R(x,y)=\widetilde\chi((x,y)).
\tag{4}
\]
Indeed, expanding the inverse of the zeta matrix as a finite geometric series counts strict chains with alternating signs, including the empty chain.

**Theorem 3 — PROVED.** Suppose \(f:V\to P\) is a map as above, with distinct endpoints. Set
\[
\nu=\mu_V(\hat0,\hat1),\qquad
e_q=\widetilde\chi(X_q).
\]
Then
\[
\boxed{\displaystyle
\mu_P(\hat0,\hat1)
=\nu+\sum_{\hat0<q<\hat1}e_q\,\mu_P(q,\hat1).
}
\tag{5}
\]

**Proof.** Define
\[
g(q)=\sum_{f(v)=q}\mu_V(\hat0,v),
\qquad
c(q)=\sum_{r\le q}g(r).
\]
The set
\[
I_q=\{v:f(v)\le q\}
\]
is an order ideal containing \(\hat0\). Adjoin a new maximum to \(I_q\). The defining Möbius recurrence and (4) give, for \(q>\hat0\),
\[
e_q=-\sum_{v\in I_q}\mu_V(\hat0,v)=-c(q).
\tag{6}
\]
Also \(c(\hat0)=1\), \(c(\hat1)=0\), and \(g(\hat1)=\nu\).

Möbius inversion in \(P\) yields
\[
\nu=g(\hat1)=\sum_{q\le\hat1}c(q)\mu_P(q,\hat1).
\]
Substituting these three identities proves (5). ∎

There is a corresponding homological estimate. Fix a field \(K\), and let
\[
B_K(Y)=\sum_i\dim_K\widetilde H_i(\Delta Y;K),
\]
including degree \(-1\) when \(Y=\varnothing\).

**Theorem 4 — PROVED.**
\[
\boxed{\displaystyle
B_K(\overline P)
\le B_K(\overline V)
+\sum_{q\in\overline P}B_K(X_q)\,B_K((q,\hat1)).
}
\tag{7}
\]
Here bars mean deletion of both endpoints.

**Proof.** Form the poset mapping cylinder
\[
M=\overline V\sqcup\overline P,
\]
retaining both orders and adding \(v\le q\) precisely when \(f(v)\le q\).

The retraction \(M\to\overline P\), given by \(v\mapsto f(v)\), is pointwise above the identity after inclusion. The usual order homotopy therefore gives
\[
\Delta M\simeq\Delta\overline P.
\]

Construct \(M\) from \(\overline V\) by adding elements of \(\overline P\) in reverse linear-extension order. When \(q\) is added, its link is
\[
\Delta X_q * \Delta(q,\hat1).
\]
Adding \(q\) attaches a cone on this link. The long exact sequence of the attachment bounds the increase in total reduced Betti number by the total reduced Betti number of the link. Over a field, the join formula gives
\[
B_K(A*B)=B_K(A)B_K(B).
\]
Summing over the attachments proves (7). ∎

This identifies the missing factor in the original task request, lines 24–25. The justified absolute-value estimate is
\[
|\mu_P(\hat0,\hat1)|
\le |\nu|+\sum_q |e_q|\,|\mu_P(q,\hat1)|.
\tag{8}
\]
A count of fibres and their Euler characteristics alone does not remove the source term or the upper-link factors.

For example, in general finite posets, even singleton point fibres give no such estimate: take the identity map on a bounded poset whose proper part consists of four successive three-element antichains, with all relations between successive levels. It has 14 elements, singleton fibres, and Möbius number of absolute value \(2^4=16\).

## 3. Fibre cardinalities really are small

**Theorem 5 — PROVED.** For \(L=a+b\ge1\),
\[
|V_{a,b}|\le \exp(4L^{2/3}).
\tag{9}
\]

**Proof.** Summing over all coordinate totals of size \(L\), the relevant generating function is
\[
G(t)=\prod_{k\ge1}(1-t^k)^{-(k+1)},
\]
because there are \(k+1\) nonnegative pairs of coordinate sum \(k\).

For \(u>0\),
\[
\begin{aligned}
\log G(e^{-u})
&=\sum_{h\ge1}\frac1h\sum_{k\ge1}(k+1)e^{-uhk}\\
&\le \frac{\zeta(3)}{u^2}+\frac{\zeta(2)}u.
\end{aligned}
\]
Here
\[
\sum_{k\ge1}ke^{-xk}\le x^{-2},
\qquad
\sum_{k\ge1}e^{-xk}\le x^{-1}.
\]
Consequently,
\[
|V_{a,b}|
\le \exp\!\left(uL+\frac{\zeta(3)}{u^2}+\frac{\zeta(2)}u\right).
\]
Take \(u=L^{-1/3}\). Since \(\zeta(3)<5/4\), \(\zeta(2)<7/4\), and \(L^{1/3}\le L^{2/3}\), this gives (9). ∎

There is also a uniform statement for arbitrary starting partitions.

**Theorem 6 — PROVED.** There exists a sequence \(Q(n)=\exp(o(n))\) such that
\[
|V_{\mathbf m}|\le Q(n)
\tag{10}
\]
for every no-ones scalar partition \(z\) of mass \(n\).

**Proof.** Encode a vector block by the integer partition consisting of its original scalar parts. Distinct original sizes make this encoding injective. A vector partition becomes a multiset of integer partitions, all with parts at least two.

If \(p_{\ge2}(k)\) counts partitions of \(k\) without ones, a generating function counting all such multisets is
\[
F(t)=\prod_{k\ge2}(1-t^k)^{-p_{\ge2}(k)}.
\]
For every \(0<r<1\),
\[
\log F(r)
\le \frac1{1-r^2}\sum_{k\ge2}p_{\ge2}(k)r^k<\infty.
\]
Thus its coefficient \(Q(n)\) satisfies
\[
Q(n)\le F(r)r^{-n}.
\]
Letting \(r\uparrow1\) proves \(\log Q(n)=o(n)\). ∎

These bounds control vertices, including all point and lower fibres. They do not control the homology of the complexes formed from their chains.

Also, \(\nu(a,b)\) is the **individual** Möbius value at the prime factorization in the factorization poset of \(p^aq^b\). It is not the sum \(a(p^aq^b)\) defining A369713. A balanced exponential bound for this source value cannot be assumed as an already solved input.

## 4. Exact fibre computations and first obstructions

All computations in this section are **NUMERICAL, exact integer computations**.

The program `topology_probe.py` generates both posets from binary merges, deduplicates elements and comparable endpoints, computes both Möbius recurrences, and evaluates (6) for every internal \(q\).

The exhaustive range was
\[
a,b\ge1,\qquad 2a+3b\le40.
\]

It contains:

- 120 parameter pairs;
- 177,264 source-poset elements, summed over the cases;
- 120,104 internal target elements;
- 18 cases with nonzero Euler defects, containing 156 defective target elements.

Equation (5) held in every case.

| \((a,b)\) | Mass | \(|V|\) | \(|P|\) | \(\nu(a,b)\) | \(m(a,b)\) | Nonzero defects |
|---|---:|---:|---:|---:|---:|---:|
| \((4,4)\) | 20 | 109 | 99 | −8 | −8 | 0 |
| \((5,4)\) | 22 | 189 | 163 | 13 | 13 | 0 |
| \((5,5)\) | 25 | 339 | 281 | −18 | −18 | 0 |
| \((6,6)\) | 30 | 1,043 | 774 | −4 | −4 | 0 |
| \((8,5)\) | 31 | 1,576 | 1,064 | 50 | 47 | 2 |
| \((9,5)\) | 33 | 2,472 | 1,571 | −75 | −63 | 4 |
| \((8,6)\) | 34 | 2,876 | 1,811 | 173 | 181 | 2 |
| \((7,7)\) | 35 | 2,998 | 1,955 | 344 | 343 | 1 |
| \((8,8)\) | 40 | 8,406 | 4,763 | 3,250 | 3,193 | 19 |

### First point-fibre collision

**PROVED:** The first non-singleton point fibre in this two-size family occurs at mass \(14\):
\[
(a,b)=(4,2),\qquad q=(6,8).
\]
Its two lifts are
\[
\{(0,2),(4,0)\},
\qquad
\{(3,0),(1,2)\}.
\tag{11}
\]

To see minimality, different lifts require at least two blocks with ambiguous decompositions. Such a block has weight at least \(6\). Below mass \(14\), the only possibilities requiring consideration are \((6,6)\) and \((6,7)\). For \((6,6)\), the total vector determines the multiset of the two decompositions; \(7\) itself has only one decomposition into twos and threes. Neither produces distinct lifts.

This first collision is harmless topologically: the two cone ideals in (3) intersect in the cone with maximum
\[
\{(0,2),(3,0),(1,0)\}.
\]
Their union is contractible.

### First nonzero Euler defects

For every positive pair of mass at most \(30\), all lower-fibre Euler defects vanish: 65 cases and 13,073 internal target elements.

At mass \(31\), for \((a,b)=(8,5)\), exactly two defects occur:
\[
\begin{array}{c|r|r|r}
q&e_q&\mu_P(q,\hat1)&e_q\mu_P(q,\hat1)\\ \hline
(7,11,13)&-1&2&-2\\
(15,16)&1&-1&-1
\end{array}
\]
Hence
\[
m(8,5)=50-2-1=47.
\tag{12}
\]

The lifts, listed in scalar-block order, are:

\[
\begin{aligned}
F_{(7,11,13)}
=\bigl\{&
\{(2,1),(1,3),(5,1)\},\\
&\{(2,1),(4,1),(2,3)\}\bigr\},
\end{aligned}
\tag{13}
\]
and
\[
\begin{aligned}
F_{(15,16)}
=\bigl\{&
\{(0,5),(8,0)\},\\
&\{(6,1),(2,4)\},\\
&\{(3,3),(5,2)\}\bigr\}.
\end{aligned}
\tag{14}
\]

For an additional recurrence audit, the sums of \(\mu_V(\hat0,v)\) over their lower inverse images, grouped by block counts \(13,12,\ldots,2\), are respectively
\[
(1,-3,5,-9,16,-24,34,-48,50,-27,6,0)
\]
and
\[
(1,-3,5,-10,24,-53,93,-140,190,-170,70,-8).
\]
Their sums are \(1\) and \(-1\), giving the stated defects through (6).

The topology was checked beyond Euler characteristic:

| Lower fibre | Original vertices | Vertices after certified folds | Reduced critical cells |
|---|---:|---:|---|
| \(X_{(7,11,13)}\) | 471 | 42 | One in dimension 7 |
| \(X_{(15,16)}\) | 1,201 | 58 | One in dimension 8 |

The folds delete vertices whose links are cones. Subsequent certified acyclic matchings therefore establish
\[
\Delta X_{(7,11,13)}\simeq S^7,
\qquad
\Delta X_{(15,16)}\simeq S^8.
\tag{15}
\]

Thus contractibility genuinely fails. The exhaustive minimality claim is for **nonzero Euler defect**; zero Euler characteristic alone was not used to assert contractibility in all smaller cases.

### Other tested conjectures

| Candidate assertion | Result | Smallest counterexample by mass in the tested two-size family |
|---|---|---|
| Every point fibre is a singleton | **WRONG** | Mass 14, (11) |
| Every lower fibre has zero reduced Euler characteristic | **WRONG** | Mass 31, (13)–(15) |
| Every lower-fibre Euler characteristic has absolute value at most one | **WRONG** | Mass 33: \(a=9,b=5,q=(15,18)\), \(e_q=-3\) |
| Arithmetic identification cannot increase the absolute Möbius value | **WRONG** | Mass 34: \(181=|m(8,6)|>|\nu(8,6)|=173\) |

These are failures of specific simplifying assertions, not counterexamples to an exponential bound.

## 5. Nonlexicographic Morse matchings and genuine minima

I used two constructions independent of the earlier maximal-chain lexicographic order:

1. Randomized elementary collapses on the full order complex.
2. A matching tree on the incomparability graph, described in Section 6.

For elementary collapses, a face with exactly one immediate coface is paired with that coface. When no such pair remains, a maximal face is declared critical and removed.

**Why this is valid — PROVED.** The remaining faces always form a simplicial complex. A face with exactly one immediate coface has no higher coface, so the pair is an elementary collapse. A directed cycle in the resulting matching would contain an earliest removed pair; returning to its lower face would require a second coface still present at that step, contradicting freeness. Removing critical maximal faces introduces no matched edge. Thus the resulting matching is acyclic.

The computations use the **reduced convention**: the empty face is included and may be paired with a vertex. For the nonempty complexes below, restoring that pair adds one ordinary critical vertex.

### Exact minima

The following are **NUMERICAL, exact certified minima**, not merely the best observed values.

| Starting partition | \(\mu\) | Minimum reduced critical cells | Minimum ordinary critical cells |
|---|---:|---:|---:|
| \((2^2,3^2)\) | −1 | 1 | 2 |
| \((2^3,3^2)\) | 2 | 2 | 3 |
| \((2^3,3^3)\) | −3 | 3 | 4 |
| \((2^4,3^3)\) | 5 | 5 | 6 |
| \((2^5,3^3)\) | −8 | 8 | 9 |
| \((2^4,3^4)\) | −8 | **10** | **11** |
| \((2^5,3^4)\) | 13 | **15** | **16** |

For the first five rows, the achieved reduced critical count equals the Euler lower bound.

For the last two, optimality follows from homology lower bounds and matching certificates attaining them.

### The torsion obstruction at \((4,4)\)

The proper scalar interval has 97 vertices. Its augmented face vector is
\[
(f_{-1},f_0,\ldots,f_5)
=(1,97,1456,7419,16320,16066,5813).
\]
Direct Gaussian elimination over \(\mathbb F_2\) gives
\[
\operatorname{rank}\partial_d
=(1,96,1360,6059,10261,5804),
\qquad d=0,\ldots,5.
\]
Therefore
\[
\widetilde\beta_4(\mathbb F_2)=1,\qquad
\widetilde\beta_5(\mathbb F_2)=9.
\tag{16}
\]
Every reduced acyclic matching consequently has at least ten critical cells.

Seed 2 of the elementary-collapse search attains ten. Its integral Morse complex has only
\[
C_5=\mathbb Z^9,\qquad C_4=\mathbb Z,
\]
with boundary
\[
\partial_5=
\begin{pmatrix}
0&-2&2&-2&0&0&0&0&0
\end{pmatrix}.
\tag{17}
\]
Its Smith invariant is \(2\), proving the computed integral homology
\[
\widetilde H_i=
\begin{cases}
\mathbb Z/2,&i=4,\\
\mathbb Z^8,&i=5,\\
0,&\text{otherwise}.
\end{cases}
\tag{18}
\]

The corresponding calculation for the **vector** poset \(V_{4,4}\) has 107 proper vertices and 50,224 augmented faces. Its ten-cell Morse boundary is
\[
\begin{pmatrix}
0&0&-2&0&0&4&0&4&-2
\end{pmatrix},
\]
again with Smith invariant \(2\). Hence (18) already occurs before the block-sum quotient.

This is an obstruction to expecting a perfect integral matching with \(|\mu|\) reduced critical cells.

### The rational obstruction at \((5,4)\)

The proper scalar interval has 161 vertices and 488,485 augmented faces.

Direct \(\mathbb F_2\) elimination gives
\[
\widetilde\beta_5=1,\qquad \widetilde\beta_6=14.
\]
An initial 20-seed search found 17 critical cells. Continuing the search found, at seed 65, a matching with exactly
\[
c_5=1,\qquad c_6=14.
\]
Its integral Morse differential is zero. Thus
\[
\widetilde H_i=
\begin{cases}
\mathbb Z,&i=5,\\
\mathbb Z^{14},&i=6,\\
0,&\text{otherwise}.
\end{cases}
\tag{19}
\]
The minimum is therefore 15, including over rational coefficients as a homological lower bound.

The excess over \(|\mu|=13\) here is not torsion.

### Minimality and growth qualifications

For all 24 positive pairs with \(2a+3b<20\), the matching-tree search produced \(|\mu|\) reduced critical cells, all in the top dimension. Thus mass 20 is the first failure of the perfect-count assertion within this two-size family.

The larger matching-tree search covered
\[
3\le a+b\le13,\qquad 1\le b\le a,
\]
using eight seeds per case: 41 cases and 328 completed trials.

Some best counts were:

| \((a,b)\) | \(|\mu|\) | Best matching-tree count |
|---|---:|---:|
| \((4,4)\) | 8 | 32 |
| \((5,5)\) | 18 | 194 |
| \((6,6)\) | 4 | 1,900 |
| \((8,5)\) | 47 | 1,709 |
| \((7,6)\) | 57 | 3,713 |

These are **upper bounds**, not minima. Their distance from the certified optimum at \((4,4)\) illustrates the importance of that distinction.

The certified minima are too few to distinguish exponential from factorial asymptotics. No asymptotic conclusion is drawn from this table.

## 6. A positive, transfer-free matching polynomial

Let \(G\) be the incomparability graph of the proper interval \(P_z\setminus\{\hat0,\hat1\}\). Its independent sets are exactly the chains.

The following recursive matching uses augmented faces.

- If \(G\) has no vertices, leave the empty independent set critical.
- If \(G\) has an isolated vertex \(v\), pair every independent set not containing \(v\) with its union with \(\{v\}\).
- Otherwise choose a vertex \(w\). Split independent sets according to whether they contain \(w\). Recurse on \(G-w\) in the first class, and on \(G-N[w]\), with \(w\) forced, in the second.

**Theorem 7 — PROVED.** This construction is acyclic. If \(\Phi_G(t)\) counts its critical faces by cardinality, then
\[
\Phi_\varnothing(t)=1,
\]
\[
\Phi_G(t)=0\quad\text{if an isolated-vertex matching is used},
\]
and otherwise
\[
\Phi_G(t)=\Phi_{G-w}(t)+t\Phi_{G-N[w]}(t).
\tag{20}
\]
All coefficients are nonnegative, and
\[
\boxed{\mu(z,(n))=-\Phi_G(-1),\qquad
|\mu(z,(n))|\le\Phi_G(1).}
\tag{21}
\]

**Proof.** The isolated-vertex pairing is acyclic: every matched edge adds \(v\), and no unmatched edge removes \(v\).

For a split at \(w\), membership of \(w\) is an order-preserving map from the face poset to a two-element chain. Each recursively matched pair stays within one membership class. Along unmatched downward edges, membership can only decrease, so a directed cycle cannot move between classes and return. Induction proves acyclicity.

The two classes give the count in (20), with the factor \(t\) recording the forced vertex. Matched faces have opposite Euler signs and cancel. A critical face of cardinality \(k\) contributes \((-1)^{k-1}\), proving (21). ∎

This supplies a precise positive counting object without using rows, residue transforms, or assembly corrections.

A sufficient unresolved statement is:

> **Matching-tree bound.** There exists \(D>1\) such that, for every no-ones partition \(z\) of mass \(n\), choices in the recursion above can be made with
> \[
> \Phi_{G_z}(1)\le D^n.
> \tag{22}
> \]

Equation (22) would imply \(T_0(n)\le D^n\) immediately.

The exact failing line is the passage from the recursive critical-leaf count (20) to a bound in **mass \(n\)**. The available vertex-count bounds do not supply it. No mass-charging argument controlling these leaves was found.

## 7. Verification and reproducibility

All programs and computational artifacts are in the assigned task folder. No answer file was written.

The principal files are:

| File | Purpose |
|---|---|
| `topology_probe.py` | Independent merge-poset enumeration and fibre correction calculations |
| `fibre_summary.csv` | All 120 parameter summaries |
| `fibre_defects.json` | Every nonzero Euler defect through mass 40 |
| `matching_tree.py` | Transfer-free recursive acyclic matchings |
| `greedy_morse.py` | Randomized elementary-collapse search |
| `homology_check.py` | Direct augmented boundary ranks over \(\mathbb F_2\) |
| `morse_boundary.py` | Integral Morse boundary computation |
| `verify_certificates.py` | Independent packing comparisons and certificate replay |
| `verification.json` | Final verification results |
| `sha256.json` | Source and certificate checksums |

The final verifier completed with exit code zero:

| Certificate | Independent packing comparisons | Augmented faces | Reduced critical cells |
|---|---:|---:|---:|
| Scalar \((4,4)\) | 9,801 | 47,172 | 10 |
| Scalar \((5,4)\) | 26,569 | 488,485 | 15 |
| Vector \((4,4)\) | 11,881 | 50,224 | 10 |
| First lower-fibre core | 1,764 | 77,589 | 1 |
| Second lower-fibre core | 3,364 | 379,971 | 1 |

For the three full intervals, every ordered pair was compared using direct bin assignment, independently of merge reachability. For the fibre calculations, the verifier checked membership by scalar packing, replayed every vertex fold, and compared every ordered pair in the remaining core.

It also checked face completeness, every collapse or critical-face deletion, and agreement between two integral boundary calculations: reverse substitution and forward elimination. The resulting differentials square to zero.

These are exact computational certificates, not Lean formalizations. No Lean process was run. `nice -n 15` was refused, so computation proceeded without it as explicitly authorized.

## 8. Prior work and the unresolved conclusion

Prior-work searches were conducted on **2026-12-06 JST**.

- The local repository was searched for quotient, fibre, group-action, Morse, homology, and torsion material. ANS-071 and ANS-086 already explain the distinction between chain orbits and orbit-poset chains; ANS-090 independently checks the earlier Burnside counterexample.
- [Hersh–Kleinberg](https://pages.uoregon.edu/plhersh/muquestions.pdf) was consulted for multiset-partition orbit posets and the distinction between the ordinary Möbius function and their multiplicative deformation.
- [Babson–Hersh](https://arxiv.org/abs/math/0311265) and searches combining multiset partitions with homology, torsion, and \((4,4)\) were checked for overlap with the Morse calculations. I make no literature-priority claim for the finite witnesses.
- [Wachs’s poset-topology notes](https://services.math.duke.edu/~ezra/PCMI2004/wachs.jcp.pdf) supply standard context for the Möbius–Euler interpretation.
- The [Mirzavaziri–Yaqubi preprint](https://arxiv.org/abs/2611.18194) was checked. Its simple-prime result does not provide the missing balanced source estimate.
- The existing [trureturing issue #31640](https://github.com/the-omega-institute/trureturing/issues/31640) was read. Its vector value \(\nu(7,7)=344\) predates this work and was independently reproduced here.
- GitHub searches for `oeis-a369713` in Left to Solve returned [#81528](https://github.com/lefttosolve2/open-math-agents/pull/81528), [#142845](https://github.com/lefttosolve2/open-math-agents/pull/142845), and [#152491](https://github.com/lefttosolve2/open-math-agents/pull/152491).
- Direct access to the OEIS entry was unavailable through the web tool. That limitation was not bypassed.

The topology route now has a precise formulation and explicit obstructions:

1. The quotient map exists, and its point fibres are small.
2. Its lower fibres need not be contractible.
3. Their Euler corrections are multiplied by upper-link Möbius values.
4. The source orbit poset already has torsion and nontrivial topology.
5. Optimal Morse counts can exceed \(|\mu|\), for both torsion and rational-homology reasons.

What remains is a uniform exponential estimate for a genuine cancellation object, such as (22), or for the source-and-link terms in (7). Neither estimate is proved here.