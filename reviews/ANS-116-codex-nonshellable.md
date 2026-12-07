PROVED: For every \(a,b\ge5\), the proper-part order complex of \([(2^a,3^b),(2a+3b)]\) is not Cohen–Macaulay and admits no ordinary shelling, EL-labelling, or CL-labelling.

**Executive summary**

- **PROVED:** Every such interval contains a rank-three interval whose open order complex is the disjoint union of two circles. The obstruction already occurs inside the balanced interval \(a=b=5\).
- **PROVED:** Balanced intervals have superexponentially many saturated chains. More precisely, if \(S_N\) counts saturated chains above \((2^N,3^N)\), then
  \[
  S_{q(q+1)}\ge q!\prod_{j=1}^{q-1}(j!)^2.
  \]
  The same lower bound holds for \((r^N,s^N)\), for every \(r<s\).
- **PROVED:** Consequently, counting all merge histories, or forgetting their merge times and allowing exponentially bounded fibres, cannot establish the desired exponential bound. Cancellation is essential.
- **NUMERICAL:** Independently computed all 319 values with \(0<2a+3b\le59\), and the additional diagonal values \(12\le a=b\le17\): 325 distinct values altogether.
- **NUMERICAL:** All 325 satisfy \(|m(a,b)|\le3^{a+b}\). The final diagonal value is
  \[
  m(17,17)=800\,881\,939\,230.
  \]
- **CONJECTURE:** The requested exponential bound remains unproved, including in the balanced case.
- **Exact remaining gap:** A cancellation construction with exponentially many survivors is missing. Ordinary EL/CL shellability is impossible in the balanced region, while the uncancelled chain count is provably superexponential.

All statements concern nonempty partitions. One may assign \(m(0,0)=1\) separately without affecting the conjecture.

**1. A persistent obstruction to shellability — PROVED**

Write \(\lambda\sqcup\rho\) for multiset union of parts.

First, an elementary cancellation lemma will allow a small interval to persist throughout the balanced region.

**Lemma 1.** Suppose every part of \(\lambda\) and \(\nu\) is at least \(2\), and let \(\rho=(2^c,3^d)\). Then
\[
[\lambda,\nu]\longrightarrow
[\lambda\sqcup\rho,\nu\sqcup\rho],
\qquad \eta\longmapsto\eta\sqcup\rho
\]
is an isomorphism of posets.

**Proof.** A part equal to \(2\) or \(3\) cannot be obtained by merging two or more parts that are all at least \(2\). Therefore every target part equal to \(2\) or \(3\) must come from an identical singleton source part.

Consequently, in any refinement witness
\[
\alpha\sqcup\rho\le\beta\sqcup\rho,
\]
we may remove \(c\) singleton groups of weight \(2\) and \(d\) singleton groups of weight \(3\). The remaining witness proves \(\alpha\le\beta\). The converse follows by retaining the added parts as singletons.

Moreover, any \(\eta\) between \(\lambda\sqcup\rho\) and \(\nu\sqcup\rho\) must contain at least \(c\) twos and \(d\) threes, because the upper endpoint requires them. Removing these copies gives a partition \(\eta'\), and cancellation in the two comparisons gives
\[
\lambda\le\eta'\le\nu.
\]
This proves both surjectivity onto the interval and preservation of order in both directions. \(\square\)

Now consider
\[
L=(2,3,4,5,5,6),\qquad U=(7,8,10).
\]

**Lemma 2.** The interval \([L,U]\) consists of two copies of the Boolean lattice \(B_3\), with their bottom elements identified and their top elements identified, and with no other identifications or cross-comparisons.

**Proof.** Each part of \(U\) is greater than every part of \(L\). Thus each of the three groups producing \(U\) must contain at least two of the six parts of \(L\). Every group consequently contains exactly two parts.

There are exactly two pairings, up to interchanging the two equal fives:
\[
\begin{array}{c|ccc}
 &7&8&10\\ \hline
A&2+5&3+5&4+6\\
B&3+4&2+6&5+5.
\end{array}
\]
Indeed, the group producing \(7\) is either \(2+5\) or \(3+4\); the other two groups are then forced.

For either pairing, an intermediate partition is obtained by performing an arbitrary subset of its three pair-merges. These subsets give a copy of \(B_3\). The proper elements are:

| Pairing | One pair merged | Two pairs merged |
|---|---|---|
| \(A\) | \((3,4,5,6,7)\) | \((4,6,7,8)\) |
| \(A\) | \((2,4,5,6,8)\) | \((3,5,7,10)\) |
| \(A\) | \((2,3,5,5,10)\) | \((2,5,8,10)\) |
| \(B\) | \((2,5,5,6,7)\) | \((5,5,7,8)\) |
| \(B\) | \((3,4,5,5,8)\) | \((2,6,7,10)\) |
| \(B\) | \((2,3,4,6,10)\) | \((3,4,8,10)\) |

All twelve are distinct. Every chain from \(L\) to \(U\) induces a complete grouping of the original six parts into the three final groups. Hence it belongs to one of the two pairings already listed. This also excludes cross-comparisons between the two proper Boolean parts. \(\square\)

The proper-part order complex of \(B_3\) is a six-cycle. Therefore
\[
\Delta((L,U))\cong S^1\sqcup S^1,
\]
and its reduced integral homology is
\[
\widetilde H_0\cong\mathbb Z,\qquad
\widetilde H_1\cong\mathbb Z^2.
\]
In particular, this one-dimensional complex is disconnected and is not Cohen–Macaulay over any field.

For completeness, its Möbius value is
\[
\mu(L,U)=-[1-6+6]=-1.
\]
Thus this local topological obstruction is not detected by a wrong-sign Möbius value.

**Theorem 3.** For all \(a,b\ge5\), the proper-part order complex of
\[
I_{a,b}=[(2^a,3^b),(2a+3b)]
\]
is not Cohen–Macaulay and is not shellable. In particular, \(I_{a,b}\) has no EL- or CL-labelling.

**Proof.** The partition \(L\) is a coarsening of \((2^5,3^5)\), using the groups
\[
2,\quad 3,\quad 2+2,\quad 2+3,\quad 2+3,\quad 3+3.
\]
For general \(a,b\ge5\), put
\[
\rho=(2^{a-5},3^{b-5}).
\]
Both \(L\sqcup\rho\) and \(U\sqcup\rho\) belong to \(I_{a,b}\), and Lemma 1 gives
\[
[L\sqcup\rho,U\sqcup\rho]\cong[L,U].
\]

Choose saturated chains below \(L\sqcup\rho\) and above \(U\sqcup\rho\). Their union, with the endpoints of \(I_{a,b}\) omitted, is a face whose link is exactly
\[
\Delta((L\sqcup\rho,U\sqcup\rho))
\cong S^1\sqcup S^1.
\]
All other gaps in that face are covering relations.

This disconnected one-dimensional link violates the Cohen–Macaulay condition. It also prevents a pure shelling: links in a pure shellable complex are shellable, and a pure shellable graph is connected. Finally, EL- and CL-labellings imply shellability. \(\square\)

This rules out ordinary shellability for the requested balanced family. It leaves discrete Morse methods and other sign-cancellation methods available.

**2. Superexponentially many saturated chains — PROVED**

The next result explains why counting merge histories before cancellation cannot work.

Let \(S_N(r,s)\) be the number of saturated chains in
\[
[(r^N,s^N),((r+s)N)],
\qquad 0<r<s.
\]

**Theorem 4.** For every integer \(q\ge2\), with \(N=q(q+1)\),
\[
S_N(r,s)\ge A_q,
\qquad
A_q:=q!\prod_{j=1}^{q-1}(j!)^2.
\]
In particular, no constant \(C\) satisfies
\[
S_N(r,s)\le C^{2N}
\]
for all \(N\).

**Proof.**

First construct many saturated chains in \(P_N\) from \((1^N)\) to \((N)\).

Let \(\rho\) be a Young diagram contained in a \(q\times q\) square. Write \(|\rho|\) for its number of cells and \(\ell(\rho)\) for its number of nonempty rows. Associate the integer partition
\[
\Lambda(\rho)=
\bigl(\rho_1+1,\ldots,\rho_{\ell(\rho)}+1,\,
1^{\,N-|\rho|-\ell(\rho)}\bigr).
\]
The exponent is nonnegative because
\[
|\rho|\le q\ell(\rho),\qquad
\ell(\rho)\le q,\qquad N=q(q+1).
\]

Adding one cell to an existing row of \(\rho\) corresponds to merging a singleton \(1\) with the associated non-singleton part. Starting a new row corresponds to merging two singleton ones into a part \(2\). These operations are always available:

- For an existing row, the enlarged diagram still satisfies
  \(|\rho'|+\ell(\rho')\le N\), so at least one singleton was available.
- Before starting a new row, \(\ell(\rho)\le q-1\), and the number of available singletons is at least
  \[
  N-(q+1)\ell(\rho)\ge q+1.
  \]

Thus every saturated Young-diagram chain from the empty diagram to the square produces a saturated merge chain
\[
(1^N)\longrightarrow ((q+1)^q).
\]
The map is injective: the non-singleton parts of \(\Lambda(\rho)\), after subtracting one from each, recover \(\rho\). Append any fixed saturated chain from \(((q+1)^q)\) to \((N)\).

Now order the cells of the square by increasing \(i+j\), allowing an arbitrary permutation within each antidiagonal. Every such order has Young diagrams as its initial segments, since a strict predecessor of a cell has smaller \(i+j\). The antidiagonal lengths are
\[
1,2,\ldots,q-1,q,q-1,\ldots,2,1.
\]
Hence this construction gives
\[
A_q=q!\prod_{j=1}^{q-1}(j!)^2
\]
distinct saturated chains in \(P_N\).

To obtain chains in the two-size interval, first follow a fixed sequence merging all \(N\) copies of \(s\) into \(sN\). Keep that part fixed while following any of the constructed \(P_N\)-chains, with all its parts multiplied by \(r\). Finally merge \(rN\) and \(sN\).

Since \(sN>rN\), the fixed part is larger than the total weight of all remaining parts. Distinct chains in the remaining parts therefore remain distinct integer-partition chains. This proves the lower bound.

Finally, take \(q=2h\). At least \(2h+1\) antidiagonals have length at least \(h\), so
\[
A_{2h}\ge(h!)^{2h+1}.
\]
For \(N=2h(2h+1)\),
\[
S_N(r,s)^{1/(2N)}
\ge (h!)^{1/(4h)}
\longrightarrow\infty.
\]
The last limit follows already by multiplying the largest \(\lfloor h/2\rfloor\) factors in \(h!\). \(\square\)

This lower bound concerns saturated-chain counts, not Möbius values.

**Corollary 5: the precise failure of raw tree counting.**

A merge history above \((2^a,3^b)\), with \(k=a+b\), can be represented by a plane full binary tree with \(k\) leaves, of which \(a\) have weight \(2\) and \(b\) have weight \(3\). Internal weights are determined by addition. The number of possible trees is at most
\[
\operatorname{Cat}_{k-1}\binom{k}{a}<8^k.
\]

Nevertheless, forgetting merge times cannot have uniformly exponentially bounded fibres on all saturated chains. Choose any deterministic tree representation for each chain. By Theorem 4 and the pigeonhole principle, along the balanced subsequence some fibre has size at least
\[
\frac{S_N(2,3)}{8^{2N}},
\]
whose \(1/(2N)\)-th root tends to infinity.

Thus the line

> “There are exponentially many unranked merge trees, so the merge histories can be bounded exponentially”

is **wrong**. Cancellation must occur before a bounded-fibre tree argument can be applied.

**3. An exact membership criterion used in the computation — PROVED**

For a partition \(\lambda=(\lambda_1,\ldots,\lambda_t)\) of \(2a+3b\), with every part at least \(2\), define
\[
A(\lambda)=\sum_i (2\lambda_i\bmod3),
\qquad
B(\lambda)=\#\{i:\lambda_i\text{ is odd}\},
\]
where residues modulo \(3\) lie in \(\{0,1,2\}\).

**Lemma 6.**
\[
(2^a,3^b)\le\lambda
\quad\Longleftrightarrow\quad
A(\lambda)\le a\ \text{ and }\ B(\lambda)\le b.
\]

**Proof.** In a representation
\[
w=2u+3v,
\]
the minimum possible number of twos is
\[
\alpha(w)=2w\bmod3.
\]
The possible numbers of threes form the arithmetic progression
\[
v=\epsilon(w),\epsilon(w)+2,\ldots,V(w),
\]
where
\[
\epsilon(w)=w\bmod2,\qquad
V(w)=\frac{w-2\alpha(w)}3.
\]
These statements hold for every \(w\ge2\).

The possible total numbers of threes across all bins therefore comprise every integer of the appropriate parity between
\[
B(\lambda)
\quad\text{and}\quad
\sum_iV(\lambda_i)
=\frac{2a+3b-2A(\lambda)}3.
\]
The required parity is automatic:
\[
B(\lambda)\equiv\sum_i\lambda_i\equiv b\pmod2.
\]
The upper endpoint is at least \(b\) exactly when \(A(\lambda)\le a\). Hence the two displayed inequalities are necessary and sufficient. The resulting number of twos is automatically \(a\). \(\square\)

This criterion selects the vertices of the interval. It does not replace the refinement relation between arbitrary intermediate partitions; that relation was generated directly by merges.

**4. Independent computation and numerical findings — NUMERICAL**

The primary computation used only the defining merge operation and the Möbius recurrence.

For each partition \(\lambda\), let \(U(\lambda)\) be its set of coarsenings, including itself. Processing partitions in increasing order of their number of parts gives
\[
U(\lambda)=\{\lambda\}\cup
\bigcup_{\eta\text{ obtained by one merge from }\lambda}U(\eta).
\]
The union is a set union: different ways of obtaining the same integer partition contribute only once. Then
\[
\mu(\lambda)=
\begin{cases}
1,&\lambda=(n),\\[2mm]
-\displaystyle\sum_{\eta\in U(\lambda)\setminus\{\lambda\}}\mu(\eta),
&\text{otherwise}.
\end{cases}
\]

The first implementation used a triangular bit matrix. Later implementations retained rank layers or processed columns of the reachability matrix in blocks. No row or column generating-function recurrence was used.

Coefficients were stored as signed 64-bit integers, with explicit overflow checks; sums used signed 128-bit arithmetic. All completed runs passed those checks.

The independently computed domain was
\[
\mathcal D=
\{(a,b):a,b\ge0,\ 0<2a+3b\le59\}
\cup
\{(k,k):12\le k\le17\}.
\]
It contains **325 distinct pairs**. The last diagonal interval contained **3,187,079 vertices**.

Writing \(d_k=m(k,k)\), the results are:

| \(k\) | \(d_k\) | \(d_k/d_{k-1}\) | \(|d_k|^{1/(2k)}\) |
|---:|---:|---:|---:|
| 1 | \(-1\) | — | 1.000000 |
| 2 | \(-1\) | 1.000000 | 1.000000 |
| 3 | \(-3\) | 3.000000 | 1.200937 |
| 4 | \(-8\) | 2.666667 | 1.296840 |
| 5 | \(-18\) | 2.250000 | 1.335141 |
| 6 | \(-4\) | 0.222222 | 1.122462 |
| 7 | \(343\) | \(-85.750000\) | 1.517373 |
| 8 | \(3\,193\) | 9.309038 | 1.655817 |
| 9 | \(19\,671\) | 6.160664 | 1.731992 |
| 10 | \(103\,457\) | 5.259367 | 1.781304 |
| 11 | \(580\,829\) | 5.614207 | 1.828109 |
| 12 | \(5\,417\,043\) | 9.326399 | 1.907978 |
| 13 | \(74\,240\,130\) | 13.704918 | 2.007783 |
| 14 | \(974\,672\,629\) | 13.128649 | 2.094260 |
| 15 | \(10\,814\,602\,406\) | 11.095625 | 2.160066 |
| 16 | \(100\,931\,773\,390\) | 9.332916 | 2.207374 |
| 17 | \(800\,881\,939\,230\) | 7.934884 | 2.239262 |

Every value in \(\mathcal D\) satisfies
\[
|m(a,b)|\le3^{a+b}.
\]
The largest observed value of \(|m(a,b)|^{1/(a+b)}\) is approximately \(2.239262235\), at \((17,17)\).

The supplied value at \((20,20)\) was **not** independently recomputed.

**Signs and coordinate ratios.** All 271 interior pairs \(a,b\ge1\) with \(2a+3b\le59\) had nonzero Möbius value. The first violation, ordered by total weight, of the sign \((-1)^{a+b-1}\) was
\[
m(7,6)=-57,\qquad 2\cdot7+3\cdot6=32.
\]

Selected coordinate ratios are:

| \(k\) | \(m(k+1,k)/m(k,k)\) | \(m(k,k+1)/m(k,k)\) |
|---:|---:|---:|
| 6 | \(57/4\) | \(57/4\) |
| 7 | \(-1016/343\) | \(-1014/343\) |
| 8 | \(-7623/3193\) | \(-7573/3193\) |
| 10 | \(-215319/103457\) | \(-222301/103457\) |
| 11 | \(-1471265/580829\) | \(-1519908/580829\) |

Larger jumps occur away from the diagonal:
\[
m(18,4)=-1,\quad
m(19,4)=-798,\quad
m(18,5)=-52\,812.
\]
Thus the two corresponding ratios are \(798\) and \(52\,812\), respectively. These are the largest observed absolute ratios in their respective coordinate directions on the computed domain.

Consequently, the empirical bound \(3^{a+b}\) cannot be justified by a stepwise ratio bound of \(3\).

The computation also reproduced
\[
m(5,8)=50,\qquad m(8,5)=47,
\]
and verified \(m(a,3)=m(3,a)\) throughout the common computed range \(0\le a\le17\).

**Divisibility.** Trial division gave, among others,
\[
\begin{aligned}
d_7&=7^3,\\
d_8&=31\cdot103,\\
d_{13}&=2\cdot3\cdot5\cdot37\cdot66883,\\
d_{14}&=7\cdot29\cdot439\cdot10937,\\
d_{17}&=2\cdot3\cdot5\cdot139\cdot3389\cdot56671.
\end{aligned}
\]
Already \(d_7\) and \(d_8\) are coprime. The finite data therefore provide no common nontrivial divisor for the observed diagonal tail. They do not establish any general divisibility law.

**Diagonal asymptotics.** The root estimates are compatible with exponential growth, but the successive diagonal ratios are still strongly variable. In particular, ratios exceeding \(9\) occur even though every computed coefficient satisfies the proposed \(3^{2k}\) envelope. These data do not justify a limiting growth constant, a polynomial correction, or eventual sign behaviour.

**5. Verification and reproducibility**

The following checks completed successfully:

- **44 independent Möbius checks:** a separate Python implementation enumerated all set partitions of the list of parts, took block sums, deduplicated the resulting integer partitions, and applied the defining recurrence. It agreed for every \(1\le a+b\le8\).
- **44 membership checks:** exhaustive allocation sets agreed exactly with Lemma 6.
- **11 storage-algorithm checks:** blocked reachability, using blocks of only 64 columns, agreed with the full-matrix computation, including pure rows, both asymmetric examples, and \((6,6)\).
- **25 padding checks:** the explicit rank-three interval and all paddings \(0\le c,d\le4\) agreed with Lemma 1.
- The Young-diagram-to-merge-chain construction was checked explicitly for \(q=2,3,4,5\).

An exhaustive search of rank-three intervals inside \(I_{k,k}\), for \(1\le k\le5\), found no disconnected example for \(k\le4\), and found the displayed example for \(k=5\). This finite search does **not** establish shellability for \(k\le4\).

The work folder contains:

| Files | Purpose |
|---|---|
| `mobius.cpp` | Full reachability computation from merges |
| `mobius_layers.cpp`, `mobius_blocked.cpp` | Memory variants of the same exact recurrence |
| `independent_checks.py`, `verify.py` | Independent allocation checks and finite certificates |
| `values.csv`, `values56.csv`, `diagonal*.csv` | Computed Möbius values |
| `analyze_values.py`, `analysis.txt` | Ratios, signs, factorization, and bound checks |
| `obstruction_certificate.json` | Explicit vertices and covers of the rank-three obstruction |
| `chains.py`, `chains.txt` | Saturated-chain counts in \(P_n\), \(2\le n\le40\) |

No Lean process was run. `nice -n 15` was refused; subsequent computations ran without it, as authorized in the request. A physical-memory query was also refused and was not retried. Earlier storage methods reached a self-imposed 1 GiB reachability limit; column blocking allowed the subsequent diagonal computations to complete.

**6. Prior-art check and scope**

Searches were performed on **2026-12-07 JST**; the final verification timestamp read from the prescribed command was **10:03:53 JST**.

Ziegler had already established non-Cohen–Macaulay behaviour for integer-partition posets. The disconnected-interval method used here belongs to that established approach. The result proved above supplies an explicit obstruction inside every \(I_{a,b}\) with \(a,b\ge5\). See [Ziegler, *On the poset of partitions of an integer*](https://www.sciencedirect.com/science/article/pii/0097316586900920) and the discussion in [Hersh–Kleinberg](https://pages.uoregon.edu/plhersh/muquestions.pdf).

Lexicographic discrete Morse methods for related partition posets are also established; they permit critical cells in different dimensions and therefore remain relevant after shellability fails. See [Babson–Hersh, *Discrete Morse functions from lexicographic orders*](https://plhersh.math.ncsu.edu/lexmorse.pdf).

The search covered:

- OEIS queries for refinement-poset Möbius values, the diagonal fragment `343, 3193, 19671`, and maximal-chain counts. Accessible entries included [A300383](https://oeis.org/A300383) and [A330785](https://oeis.org/A330785/internal). The direct A002846 page could not be opened.
- arXiv-restricted queries for integer-partition Möbius functions and exponential bounds.
- Web queries restricted to `the-omega-institute/trureturing`.
- Web queries restricted to `lefttosolve2/open-math-agents`, including pull-request paths.

The repository-restricted searches produced no relevant indexed match; they were not exhaustive repository or pull-request audits. No claim of literature-wide novelty is made.

**7. Exact unresolved step**

For \(k=a+b\ge2\), Hall’s chain formula is
\[
m(a,b)=
\sum_{\substack{C\text{ a chain in }((2^a,3^b),(2a+3b))\\
\text{including }C=\varnothing}}
(-1)^{|C|+1}.
\]

Theorem 4 proves that taking absolute values term by term cannot yield the desired exponential estimate. Theorem 3 rules out obtaining the needed cancellation from an ordinary EL/CL shelling of these intervals.

A concrete sufficient statement for the binary-tree route is the following.

> **Unproved cancellation lemma.** There is a constant \(K\) and, for every \(a,b\), a sign-reversing involution on a subset of the chains in Hall’s formula, such that the unpaired chains map to plane full binary trees with \(a\) leaves of weight \(2\) and \(b\) leaves of weight \(3\), with at most \(K^{a+b}\) unpaired chains over any tree.

If proved, this would immediately give
\[
|m(a,b)|
\le K^{a+b}\operatorname{Cat}_{a+b-1}\binom{a+b}{a}
<(8K)^{a+b}.
\]

The missing assertion is the construction and survivor bound in this lemma. Exponentially bounded fibres **before** cancellation are false by Corollary 5.

For the general conjecture, the corresponding tree budget is also exponential: plane full binary trees whose positive integer leaf weights sum to \(n\) number at most
\[
\sum_{k=1}^{n}\operatorname{Cat}_{k-1}\binom{n-1}{k-1}
\le5^{n-1}.
\]
Again, the unproved step is a cancellation argument that reduces the Möbius chain sum to exponentially bounded multiplicities over these trees.

Neither the balanced Möbius bound nor the general bound \(|\mu(z)|\le D^n\) is established here.