| Result | Status | Scope |
|---|---|---|
| \(\phi_*:\widetilde H_d(Y;\mathbb Q)\to\widetilde H_d(Z;\mathbb Q)\) is injective | **PROVED** | Every multiset shape \(\mu\) |
| \(H_d(K;\mathbb Q)=0\) | **PROVED** | Every \(\mu\) |
| Integral top-homology injectivity and \(H_d(K;\mathbb Z)=0\) | **PROVED** | Every \(\mu\) |
| Explicit rational left inverse for \(\phi_*\) | **PROVED** | Constructed from critical-chain coordinates and transfer |
| Closed generating function for \(\dim H_{a-2}(K;\mathbb Q)\), \(\mu=(a)\) | **PROVED** | Every \(a\ge1\), using the established \((a,2)\) theorem |
| Comparison-map ranks and target rational homology | **COMPUTER-ASSISTED** | 31 shapes, including all nine suggested additional cases |
| Classification conjecture \(K'\) | **REMAINS OPEN** | Injectivity supplies a lower bound and an obstruction criterion, but does not prove the classification |

I am an AI system. No human has checked this answer.

The general proof below does **not** depend on the finite computations. Its established inputs are the critical-chain coordinate theorem from ANS-183 and ANS-186, and the transfer construction from ANS-186, as accepted in ANS-187.

## 1. General injectivity theorem

Retain the notation
\[
m=|\mu|,\qquad d=m-1,\qquad
P=V_{(\mu,1_x,1_y)},\qquad Q=V_{(\mu,2)},
\]
\[
X=\Delta(\bar P),\qquad Y=X/\langle\tau\rangle,\qquad
Z=\Delta(\bar Q),
\]
where \(\tau\) exchanges \(x,y\). Write
\[
X\xrightarrow{\pi}Y\xrightarrow{\phi}Z,
\qquad p=\phi\pi.
\]

Orient every simplex by increasing poset rank. Recolouring preserves rank, so its chain-level coefficients have sign \(+1\).

### 1.1 Established critical-coordinate input

Let \(\mathcal W\) be the multiset words on the unmarked multiset \(\mu\) together with one occurrence of \(y\). Each word has length \(m+1\).

For \(w=w_1\cdots w_{m+1}\), let \(c_w\) be the critical maximal chain obtained by successively adjoining \(w_1,w_2,\ldots\) to the block containing \(x\), omitting bottom and top.

Let \(z_w\) be the normalized Boolean path cycle of ANS-186 §2.1. The established result is
\[
[c_v]z_w=\delta_{v,w}.
\]
Moreover, these coordinates determine every top cycle:
\[
\boxed{
a=\sum_{w\in\mathcal W}[c_w]a\,z_w
\qquad
\bigl(a\in Z_d(X;\mathbb Z)\bigr).
}
\tag{1}
\]

Here \([c]a\) denotes the coefficient of the oriented simplex \(c\) in \(a\).

This is precisely the critical-coordinate conclusion in ANS-186 lines 127–145, accepted in ANS-187 under B2. We use it without re-proving the matching.

### 1.2 Unique lifting for the critical chains — PROVED

**Lemma.** For every \(w\in\mathcal W\), put
\[
q_w=p(c_w).
\]
Then
\[
\boxed{
\mathcal L(q_w)=\{c_w,\tau c_w\},
}
\tag{2}
\]
with the two entries coinciding exactly when \(w_1=y\). Consequently,
\[
\ell(q_w)=1.
\]

**Proof.** At rank \(j\), the chain \(q_w\) has exactly one nonsingleton block, of cardinality \(j+1\); all other blocks are singletons. Recolouring preserves block cardinalities. Thus every lifted vertex also has exactly one nonsingleton block.

In any coarsening between consecutive lifted vertices, the nonsingleton block must enter the next nonsingleton block: a block of cardinality at least two cannot enter a singleton. Its contents therefore persist throughout the chain.

If \(w_1=y\), the first nonsingleton block contains both marks. Both marks remain together at every later rank, so every vertex has a unique lift.

Otherwise, the first nonsingleton block contains one mark and one unmarked unit. There are two choices for its mark. After choosing \(x\), its identity must persist in the growing nonsingleton block. Until the second mark joins, \(y\) is the marked singleton outside that block; after it joins, both marks are inside. The unmarked contents at every rank are prescribed by \(q_w\). Thus this choice determines exactly \(c_w\). Choosing \(y\) instead determines exactly \(\tau c_w\). ∎

The target chains \(q_w\) are also pairwise distinct: successive differences of their unique nonsingleton blocks recover the letters of \(w\), and the final remaining singleton recovers its last letter.

The crucial point is that the multiple-lift phenomenon from ANS-186 §1.2 never occurs over these critical-chain images.

### 1.3 The theorem — PROVED

**Theorem.** For every \(\mu\),
\[
\boxed{
\phi_*:\widetilde H_d(Y;\mathbb Z)
\longrightarrow\widetilde H_d(Z;\mathbb Z)
\text{ is injective}.
}
\tag{3}
\]
In particular, the requested rational injectivity holds.

**Proof.** First assume \(m\ge1\). Since both complexes have dimension \(d\), their top homology groups are their top cycle groups; there are no boundaries from dimension \(d+1\).

Let \(u\in Z_d(Y;\mathbb Z)\) represent an element of \(\ker\phi_*\). Then
\[
\phi_\#u=0
\]
as a chain.

Use the established norm chain map
\[
T:C_*(Y;\mathbb Z)\longrightarrow C_*(X;\mathbb Z),
\qquad T[c]=c+\tau c,
\]
which satisfies
\[
\pi_\#T=2\,\mathrm{id}.
\tag{4}
\]

For each critical chain, define
\[
s_w=|\operatorname{Stab}(c_w)|
=
\begin{cases}
2,&w_1=y,\\
1,&w_1\ne y.
\end{cases}
\]
By the unique-lift lemma, the only cell of \(Y\) mapping to \(q_w\) is \([c_w]\). Therefore
\[
[c_w]Tu
=s_w[c_w]_{\mathrm{orb}}u
=s_w[q_w]\phi_\#u
=0.
\tag{5}
\]

The chain \(Tu\) is a top cycle. Equation (1) now gives \(Tu=0\). Applying \(\pi_\#\) yields \(2u=0\). Since the cellular chain group of \(Y\) is free abelian, \(u=0\).

For \(m=0\), all three proper-part complexes are empty. Their augmented degree-\(-1\) comparison is the identity. ∎

Since \(K_*\subseteq C_*(Y)\) and there are no chains above degree \(d\), the same argument gives
\[
\boxed{H_d(K;\mathbb Z)=H_d(K;\mathbb Q)=0.}
\tag{6}
\]

This proves the conjecture for general \(\mu\), and hence for all the requested infinite families.

## 2. Explicit splitting and comparison matrix

### 2.1 A rational left inverse — PROVED

For a top chain \(b\in C_d(Z;\mathbb Q)\), define
\[
R(b)=
\frac12\sum_{w\in\mathcal W}
s_w[q_w]b\,\pi_\#z_w.
\tag{7}
\]
Each \(\pi_\#z_w\) is a cycle, so \(R(b)\) lies in \(Z_d(Y;\mathbb Q)\).

For \(u\in Z_d(Y;\mathbb Q)\), equations (1) and (5) give
\[
R(\phi_\#u)
=\frac12\pi_\#
\left(\sum_ws_w[q_w]\phi_\#u\,z_w\right)
=\frac12\pi_\#Tu
=u.
\]
Thus \(R\) restricts to an explicit left inverse on top homology.

Equivalently, the top cochains indicating the simplices \(q_w\) pull back to a spanning family in \(\widetilde H^d(Y;\mathbb Q)\). This establishes the requested dual surjectivity.

### 2.2 Matrix in the path-cycle coordinates — PROVED

Let \(A\) be the matrix of \(\tau\) in the basis \((z_w)\):
\[
\tau z_v=\sum_w A_{wv}z_w.
\]
Let
\[
M_{wv}=[q_w]p_\#z_v.
\]
The unique-lift lemma and the absence of orientation reversals give
\[
\boxed{
M_{wv}=\frac{\delta_{wv}+A_{wv}}{s_w}.
}
\tag{8}
\]

Indeed, for a nonfixed critical chain, the two contributing coefficients are those at \(c_w\) and \(\tau c_w\). For a fixed critical chain, there is only one contribution.

Consequently,
\[
M=D(I+A),\qquad D=\operatorname{diag}(1/s_w).
\]
Over \(\mathbb Q\), \(D\) is invertible and \(A^2=I\), so
\[
\operatorname{rank}M=\dim\ker(A-I)=N_+.
\tag{9}
\]

Thus the critical-chain images alone detect the entire image of top homology.

### 2.3 General chain identifications and their signs

For completeness, there is an exact finite description of the identifications outside this detecting family.

For a maximal target chain \(q_1<\cdots<q_m\), list the one or two vertex lifts of each \(q_j\). Between consecutive lists, connect two lifts exactly when one binary merge produces the second from the first. Lifted maximal chains are precisely paths through these lists.

If \(L\) is the number of such paths, then
\[
\ell(q_1<\cdots<q_m)=
\begin{cases}
1,&\text{every vertex has one lift},\\
L/2,&\text{some vertex has two lifts}.
\end{cases}
\tag{10}
\]
In the second case, the swap acts freely on lifted chains.

Every lifted oriented chain maps with sign \(+1\). Hence kernel chains arise from differences between distinct lift orbits. The proof above does not require eliminating every such difference individually: any top cycle in that kernel has zero critical coordinates after transfer.

## 3. Corollaries for Betti numbers and the correction complex

All statements in this section are **PROVED**.

Write
\[
N=\frac{(m+1)!}{\prod_i\mu_i!},
\qquad
t=
\begin{cases}
0,&\text{some }\mu_i\text{ is odd},\\[1mm]
(-1)^{m/2}\displaystyle\frac{(m/2)!}{\prod_i(\mu_i/2)!},
&\text{all }\mu_i\text{ are even}.
\end{cases}
\]
Then the established character formula and the theorem give
\[
\boxed{
\operatorname{rank}_{\mathbb Q}\phi_*=
N_+=\frac{N+t}{2}.
}
\tag{11}
\]

Sequence (16) of ANS-186 becomes
\[
\boxed{
0\longrightarrow\mathbb Q^{N_+}
\xrightarrow{\phi_*}\widetilde H_d(Z;\mathbb Q)
\longrightarrow H_{d-1}(K;\mathbb Q)
\longrightarrow0.
}
\tag{12}
\]
Therefore
\[
\boxed{
\beta_d(Z;\mathbb Q)\ge N_+,\qquad
\dim H_{d-1}(K;\mathbb Q)=\beta_d(Z;\mathbb Q)-N_+.
}
\tag{13}
\]
The lower-degree identifications remain
\[
H_{i-1}(K;\mathbb Q)\cong\widetilde H_i(Z;\mathbb Q)
\qquad(i<d).
\tag{14}
\]

### 3.1 The family \(\mu=(a)\)

Let
\[
b_a=|\nu(a,2)|.
\]
Use the established wedge theorem and generating function from ANS-186 (28):
\[
Z\simeq\bigvee^{b_a}S^{a-1},
\qquad
B(z)=\sum_{a\ge0}b_az^a
=\frac{1-z^2+z^3}{(1-z)(1-z^2-z^4)}.
\]

Put \(p_a=N_+((a))\). Then
\[
p_a=
\begin{cases}
(a+1)/2,&a\text{ odd},\\[1mm]
\bigl(a+1+(-1)^{a/2}\bigr)/2,&a\text{ even}.
\end{cases}
\tag{15}
\]
With the augmented endpoint \(p_0=1\),
\[
\sum_{a\ge0}p_az^a
=\frac12\left(\frac1{(1-z)^2}+\frac1{1+z^2}\right).
\]

Define \(h_a=b_a-p_a\). Then
\[
\boxed{
H_j(K;\mathbb Q)=
\begin{cases}
\mathbb Q^{h_a},&j=a-2,\\
0,&j\ne a-2,
\end{cases}
}
\tag{16}
\]
and subtraction gives the closed formula
\[
\boxed{
\sum_{a\ge0}h_az^a
=
\frac{z^5(1+z)}
{(1-z)(1-z^4)(1-z^2-z^4)}.
}
\tag{17}
\]

This expression has nonnegative coefficients. It gives
\[
h_a=0\quad(0\le a\le4),\qquad
h_a>0\quad(a\ge5).
\]
Thus the comparison is a rational top-homology isomorphism for \(1\le a\le4\), and a proper injection for every \(a\ge5\).

This proves consistency with the known \(|\nu(a,2)|\) for the entire family, rather than only a finite range.

### 3.2 Shapes \(\mu\) with a simple colour

The stronger conclusion was already proved in ANS-186 §1.3 and accepted in ANS-187: \(\phi\) is a homotopy equivalence.

Choosing that unmarked simple colour as the distinguished root makes the critical words occur in free pairs under \(x\leftrightarrow y\). Recolouring identifies exactly each pair, giving the target critical-chain basis. Thus, in those coordinates, the comparison is the identity on the orbit-indexed basis.

In particular,
\[
\beta_d(Z)=N_+
=\frac{(m+1)!}{2\prod_i\mu_i!},
\qquad H_*(K;\mathbb Q)=0.
\tag{18}
\]

### 3.3 What this gives for \(K'\)

Let
\[
e=(-1)^d\nu(\mu,2).
\]
Euler characteristic and (13) imply
\[
\boxed{
\sum_{i<d}\beta_i(Z;\mathbb Q)
\ge \max\{0,N_+-e\}.
}
\tag{19}
\]
Consequently,
\[
\boxed{
(-1)^d\nu(\mu,2)<N_+
\ \Longrightarrow\
Z\text{ has nonzero rational homology below degree }d.
}
\tag{20}
\]

This is a useful obstruction to integral cleanliness. It does **not** settle \(K'\):

- Equality \(\beta_d=N_+\) does not force lower homology to vanish.
- Rational injectivity does not exclude integral torsion.
- The theorem does not establish preservation of non-cleanliness under increasing a multiplicity or adjoining a doubled colour.

For example, the computations below give \(\beta_d=N_+\) for \(\mu=(5,2)\), while \(\beta_{d-1}(Z)=6\). Conversely, the known clean example \(\mu=(5)\) has \(\beta_d>N_+\).

The classification’s remaining gap is therefore unchanged: a general argument forcing lower homology or torsion for every shape excluded by \(K'\) is still needed.

## 4. Exact computational extension

**COMPUTER-ASSISTED.** The comparison ranks and target rational homology were computed for **31 shapes**, including the original eleven cases, all nine suggested additional cases, and further members of the priority families.

No counterexample was found.

### 4.1 One unmarked colour

Here \(d=a-1\). Every lower rational Betti number of \(Z\) is zero.

| \(a\) | \(\operatorname{rank}\phi_*=N_+\) | \(\beta_d(Z)\) | \(\dim H_{d-1}(K)\) |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 1 | 1 | 0 |
| 3 | 2 | 2 | 0 |
| 4 | 3 | 3 | 0 |
| 5 | 3 | 4 | 1 |
| 6 | 3 | 5 | 2 |
| 7 | 4 | 7 | 3 |
| 8 | 5 | 9 | 4 |
| 9 | 5 | 12 | 7 |
| 10 | 5 | 15 | 10 |
| 11 | 6 | 20 | 14 |
| 12 | 7 | 25 | 18 |

These values agree with the all-\(a\) formula (17).

### 4.2 Other shapes

All homology dimensions in this table are over \(\mathbb Q\). Every reduced Betti number below \(d-1\) is zero in these computed cases.

| \(\mu\) | \(d\) | \(\operatorname{rank}\phi_*=N_+\) | \(\beta_d(Z)\) | \(\dim H_{d-1}(K)\) | \(\beta_{d-1}(Z)\) |
|---|---:|---:|---:|---:|---:|
| \((2,2)\) | 3 | 16 | 16 | 0 | 0 |
| \((3,2)\) | 4 | 30 | 31 | 1 | 0 |
| \((4,2)\) | 5 | 51 | 52 | 1 | 0 |
| \((5,2)\) | 6 | 84 | 84 | 0 | 6 |
| \((6,2)\) | 7 | 128 | 128 | 0 | 20 |
| \((7,2)\) | 8 | 180 | 180 | 0 | 47 |
| \((8,2)\) | 9 | 245 | 245 | 0 | 96 |
| \((3,3)\) | 5 | 70 | 72 | 2 | 0 |
| \((4,3)\) | 6 | 140 | 143 | 3 | 1 |
| \((5,3)\) | 7 | 252 | 254 | 2 | 14 |
| \((6,3)\) | 8 | 420 | 420 | 0 | 60 |
| \((2,1)\) | 2 | 6 | 6 | 0 | 0 |
| \((2,1,1)\) | 3 | 30 | 30 | 0 | 0 |
| \((3,1)\) | 3 | 10 | 10 | 0 | 0 |
| \((2,2,1)\) | 4 | 90 | 90 | 0 | 0 |
| \((4,1)\) | 4 | 15 | 15 | 0 | 0 |
| \((2,2,2)\) | 5 | 312 | 312 | 0 | 0 |
| \((3,2,2)\) | 6 | 840 | 840 | 0 | 9 |
| \((3,3,2)\) | 7 | 2520 | 2520 | 0 | 29 |

By (14), the last column also equals \(\dim H_{d-2}(K;\mathbb Q)\).

**Finite pattern only:** \(\beta_d=N_+\) for \(\mu=(a,2)\), \(5\le a\le8\). No all-\(a\) equality is asserted.

### 4.3 Computation and verification methods

The comparison computation evaluated the images of the established path cycles on the target chains \(q_w\).

Coefficients were generated independently of the involution formula by expanding interval growth along a path. Start with the distinct orderings of the initial pair. When adjoining a letter \(c\) to a word \(v\), use
\[
v\,c+(-1)^{|v|-1}c\,v.
\]
Equal words are combined with their integer coefficients.

The resulting matrices were reduced modulo \(1{,}000{,}003\). In every case, the rank reached the already established upper bound \(N_+\), certifying the rational rank exactly. Selected nonsingular minors were saved and replayed. Ranks were also checked modulo \(1{,}000{,}033\).

Verification included:

- Direct enumeration of all path-edge permutations in eight small cases: **11,842 permutations**, reproducing the coefficient matrices.
- Comparison of all 31 coefficient matrices with the separate signed-shuffle formula for \(A\), verifying (8).
- Direct binary-merge enumeration of critical-chain lifts for all \(\mu\) with \(1\le|\mu|\le6\), and four additional shapes: **33 shapes and 19,872 critical chains**. Every image had exactly one lift orbit.
- Target homology from binary-merge posets, beat-point deletions, and the filtered integer chain-cancellation implementation from REQ-187. Remaining differential ranks were computed over \(\mathbb Q\) using exact fractions.
- Unreduced augmented simplicial boundary calculations in eight small target cases, totalling **6,983 cells**, agreeing with the filtered calculations.
- Euler-characteristic checks against independently computed poset Möbius values.
- Agreement of poset sizes, Möbius values, and rational Betti numbers with the supplied large-prime data in all **30 available overlapping cases**. The supplied file had no entry for target shape \((8,2,2)\).

The target computations reuse the REQ-187 implementation; they are fresh executions, not an independent implementation of that reduction algorithm. The proof of injectivity is independent of all these computations.

## 5. Retained artifacts and execution scope

Programs and scratch artifacts were written only in the designated working folder.

| Artifact | Purpose |
|---|---|
| `comb_rank.py` | Path-cycle coefficient matrices and modular rank certificates |
| `comb_certificate_*.json` | All 31 matrices, selected minors, and rank results |
| `comb_brute_validation.json` | Direct path-edge permutation checks |
| `lift_check.py`, `lift_validation.json` | Direct enumeration of critical-chain lifts |
| `target_check.py`, `target_*.json` | Fresh target rational homology computations |
| `verify189.py`, `verification189.json` | Certificate replay, cross-checks, generating-function identity, and artifact hashes |

Representative reproduction commands are:
```bash
python3 -B comb_rank.py validate
python3 -B comb_rank.py 7 5,2 3,3 3,2,2 2,1,1 3,1 2,2,1 4,1 3,3,2
python3 -B lift_check.py
python3 -B target_check.py 7 5,2 3,3 3,2,2 2,1,1 3,1 2,2,1 4,1 3,3,2
python3 -B verify189.py
```

The largest recorded peak resident memory was **139,149,312 bytes**. All computations finished well within the requested runtime and memory limits.

The priority adjustment was refused; computation proceeded without that adjustment, as permitted. No Lean process, `pgrep`, outward write, MathOverflow retrieval, or Stack Exchange retrieval was used. The answer file was not written manually.

Final verification, including **68 artifact hashes**, completed at **2026-12-14 09:06:57 JST**, read using the required date command.

## 6. Sources and limits of the literature check

The mathematical dependencies read were:

- ANS-183, especially §3: critical chains and their coordinate property.
- ANS-186 in full: path-cycle basis, transfer, correction complex, double detachment, and the conjecture.
- ANS-187: corrections and acceptance of those inputs.
- The project README and the formulation of \(K'\) in ANS-185.
- The supplied Krstic homology data.

External searches on **2026-12-14 JST** included “multiset partition top homology injective,” “partition orbit poset comparison homology,” and searches restricted to arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests.

The inspected external sources included:

- Donau’s distinguished-element matching and quotient-space results. These provide relevant background but do not state the particular comparison-map theorem proved here. [Donau, *A nice acyclic matching on the nerve of the partition lattice*](https://arxiv.org/html/1204.2693v4).
- Babson–Hersh’s hook-shaped orbit-poset theorem and discussion of extensions. [Babson–Hersh, *Discrete Morse functions from lexicographic orders*](https://arxiv.org/html/math/0311265).
- The indexed OEIS entry defining the associated factorization-poset sequence. [OEIS A369713](https://oeis.org/A369713).

Direct retrieval of OEIS initially failed; its indexed entry was subsequently available. Direct retrieval of Left to Solve PR 261566 failed, and repository-targeted searches did not provide an exhaustive substitute.

The general injectivity statement was **not found in the sources listed**. This is not a novelty claim or an exhaustive literature census.

**There is no remaining mathematical gap in the injectivity argument presented here, relative to the established critical-coordinate and transfer results. The classification conjecture \(K'\) remains unresolved.**