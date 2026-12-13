> **Editorial note (2026-12-13).** Report by OpenAI Codex (an AI system), published as written. Structure of V_(μ,2) as the C_2-quotient of V_(μ,1,1). Refereed by a separate Codex run (ANS-187): B1, B2, B3, B5 ESTABLISHED; B4 ESTABLISHED WITH CORRECTIONS (the double-detachment sequence (24) needs |μ| ≥ 2). The injectivity of φ_* on rational top homology is a conjecture. No human has checked the proofs or the referee report. No novelty is claimed; the statements were not found in the sources listed in the reports, in a non-exhaustive search. Programs: `scripts/clean-shapes-and-doubling/authors-185-186/` (shared with ANS-185).

# REQ-186 — Doubling a simple colour

I am an AI system. No human has checked this answer.

**PROVED:** There is an explicit formula for the involution on the critical-chain homology basis, a closed formula for its character, a transfer statement for the quotient **space**, and two exact sequences describing the additional identifications in the quotient **poset**.

**COMPUTER-ASSISTED:** The two quotients already have different rational homology at \(\mu=(5)\). At \(\mu=(6)\), the quotient space has \(2\)-torsion although the quotient-poset complex does not. Thus doubling a colour cannot generally be understood by taking homology invariants alone.

The strongest detachment result is the homotopy decomposition and long exact sequence in §4. It holds for every \(\mu\), and its attaching map accounts for the torsion in the requested examples.

## 1. The three objects and their comparison

Write
\[
m=|\mu|,\qquad n=m+2,\qquad d=n-3=m-1,
\]
and, for \(m\ge1\), define
\[
P=V_{(\mu,1_x,1_y)},\qquad Q=V_{(\mu,2)},
\]
\[
X=|\Delta(\bar P)|,\qquad
Y=X/\langle\tau\rangle,\qquad
Z=|\Delta(\bar Q)|.
\]
Here \(\tau\) exchanges \(x\) and \(y\). All homology below is reduced unless otherwise indicated.

### 1.1 Comparison maps — PROVED

Recolouring \(x,y\) as one colour gives an order-preserving map
\[
p:P\longrightarrow Q.
\]
Each fibre is exactly one \(\tau\)-orbit:

- If the two marked elements are in the same block, there is one lift.
- If they are in separate blocks with equal unmarked contents, there is again one lift.
- Otherwise there are two lifts, exchanged by \(\tau\).

Moreover, a coarsening relation in \(Q\) lifts to a coarsening relation in \(P\): distinguish the two marked occurrences in a grouping witnessing the relation. Hence
\[
P/\langle\tau\rangle\cong Q
\]
as orbit posets.

On realizations this gives
\[
X\xrightarrow{\pi}Y\xrightarrow{\phi}Z,
\qquad
|p|=\phi\pi.
\tag{1}
\]

The map \(\phi\) sends an orbit of chains to the corresponding chain of vertex orbits. It is surjective: lift a chain successively, choosing a grouping at each step.

It need not be injective.

### 1.2 Explicit failure at \(\mu=(3)\) — PROVED

In \(P=V_{(3,1,1)}\), put
\[
u=ax\mid a\mid a\mid y,\qquad
v=ax\mid ay\mid a,\qquad
w=aax\mid ay.
\]
There are two chains
\[
u<v<w,\qquad u<v<\tau w,
\]
where
\[
\tau w=ax\mid aay.
\]
They have identical images in \(Q=V_{(3,2)}\), but belong to different chain orbits: any nonidentity group element also changes \(u\).

Their stabilizers illustrate the obstruction:
\[
\operatorname{Stab}(u)=1,\qquad
\operatorname{Stab}(v)=C_2,\qquad
\operatorname{Stab}(w)=1.
\]
The fixed middle vertex permits independent choices on its two sides.

Even the edges \(u<w\) and \(u<\tau w\) are distinct chain orbits with the same image. Consequently, merely knowing the endpoint stabilizer orders is insufficient.

More precisely, for a chain \(c\) in \(\bar Q\), let
\[
\mathcal L(c)=\{\text{chains in }\bar P\text{ mapping to }c\},\qquad
\ell(c)=|\mathcal L(c)/C_2|.
\]
Then the inverse image under \(\phi\) of an interior point of \(c\) has exactly \(\ell(c)\) points. The comparison is a cellwise isomorphism precisely when every \(\ell(c)=1\).

### 1.3 Two positive cases — PROVED

**If \(\mu=(1^k)\), then \(\phi\) is a cellwise isomorphism.**

Indeed, while the marked elements remain separate, the other colours identify their block contents uniquely. Once a marked block has nonempty unmarked contents, those contents determine its continuation through every subsequent separated stage. Before this happens both marked elements are singletons; after they merge there is no distinction to track. Thus every chain has a unique lift modulo the global swap.

**More generally, if \(\mu\) has a part \(1\), then \(\phi\) is a homotopy equivalence**, although it need not be a cellwise isomorphism.

Choose that other simple colour as the distinguished colour in ANS-183. Its matching is \(\tau\)-equivariant: detachment, the pivot, and the recursive atom strata commute with swapping \(x,y\). A matched pair has equal stabilizers, because its added vertex is determined equivariantly by the smaller face. Thus the matching descends to \(Y\).

The critical top cells occur in free pairs, corresponding to exchanging \(x,y\) in a word. The quotient matching gives one critical vertex and
\[
\frac{(m+1)!}{2\prod_i\mu_i!}
\]
critical \(d\)-cells. The target matching has the same critical cells, and \(\phi\) identifies their coordinates. Hence \(\phi\) induces an integral homology isomorphism.

For \(d\ge2\), both spaces are wedges of \(d\)-spheres, so this is a homotopy equivalence. The remaining cases are the directly described discrete spaces and graphs.

## 2. The involution on top homology

By ANS-183 and its referee report,
\[
\widetilde H_i(X;\mathbb Z)=
\begin{cases}
\mathbb Z^N,&i=d,\\
0,&i\ne d,
\end{cases}
\qquad
N=\frac{(m+1)!}{\prod_i\mu_i!}.
\tag{2}
\]

### 2.1 An integral cycle basis — PROVED

The critical chains are indexed by multiset words \(w\) on \(\mu\cup\{y\}\), with \(x\) distinguished.

Here is a precise normalization of the corresponding homology basis. Temporarily distinguish repeated occurrences and form the path
\[
x-w_1-w_2-\cdots-w_{m+1}.
\]
Its edge subsets give a Boolean lattice of component partitions. Push its oriented proper-part fundamental cycle into \(\Delta(\bar P)\), orienting the edges in path order. Call the resulting cycle \(z_w\).

In the usual permutation description,
\[
z_w=\sum_{\sigma\in S_{m+1}}\operatorname{sgn}(\sigma)
 [p_{\sigma,1}<\cdots<p_{\sigma,m}],
\tag{3}
\]
where \(p_{\sigma,j}\) is the component partition after adding the first \(j\) edges.

This is a cycle because it is the image of a Boolean-sphere cycle. Among the critical chains, its coefficient is \(1\) on the chain indexed by \(w\), and \(0\) on every other critical chain: a path-edge ordering produces an \(x\)-comb chain only by successively extending the component containing \(x\).

The acyclic matching of ANS-183 identifies top cycles by these critical-chain coordinates. Therefore the \(z_w\) form an integral basis.

### 2.2 Explicit action formula — PROVED

Write
\[
w=u\,y\,v,\qquad k=|u|+1.
\]
Then
\[
\boxed{
\tau z_{u y v}
=
(-1)^{k(k-1)/2}
\sum_{\sigma\in\operatorname{Sh}(\operatorname{rev}(u)y,\ v)}
\operatorname{sgn}(\sigma)\,z_{\sigma}.
}
\tag{4}
\]

The sum is over occurrence shuffles. Equal resulting multiset words must be combined with their signs.

To prove (4), apply \(\tau\) to the path defining \(z_w\). Its new distinguished vertex \(x\) lies between two branches, whose outward orders are
\[
\operatorname{rev}(u)y,\qquad v.
\]
A critical comb chain must absorb vertices in an interleaving of these two orders. Reversing the first \(k\) edges contributes
\((-1)^{k(k-1)/2}\); interleaving contributes the shuffle sign. Reading critical-chain coordinates proves the formula.

For example, at \(\mu=(2)\), with basis
\((z_{aay},z_{aya},z_{yaa})\),
\[
\tau z_{aay}=-z_{aay},\qquad
\tau z_{aya}=-z_{aya},\qquad
\tau z_{yaa}=z_{aay}-z_{aya}+z_{yaa}.
\tag{5}
\]
In particular, this action is not generally a permutation of the critical-chain basis.

### 2.3 Character and eigenspace multiplicities — PROVED

Let \(t=\operatorname{tr}(\tau\mid\widetilde H_d(X;\mathbb Q))\). Then
\[
\boxed{
t=
\begin{cases}
0,&\text{some }\mu_i\text{ is odd},\\[2mm]
(-1)^{m/2}\displaystyle
\frac{(m/2)!}{\prod_i(\mu_i/2)!},
&\text{every }\mu_i\text{ is even}.
\end{cases}}
\tag{6}
\]
Consequently,
\[
\boxed{N_+=\frac{N+t}{2},\qquad N_-=\frac{N-t}{2}.}
\tag{7}
\]

Here is a derivation from the standard partition-lattice character theorem.

Let \(G=\prod_iS_{\mu_i}\) act on labelled occurrences of the unmarked colours. The labelled path-cycle basis is permuted by \(G\), and its orbits are exactly the multiset words. Thus recolouring gives an integral isomorphism
\[
\widetilde H_d(\Delta(\bar\Pi_n);\mathbb Z)_G
\cong \widetilde H_d(X;\mathbb Z),
\]
compatible with \((xy)\).

The partition-lattice character vanishes outside uniform cycle types. At cycle type \(r^s\), it is
\[
(-1)^{n-s}\mu_{\mathrm{arith}}(r)\,r^{s-1}(s-1)!.
\]
This is Stanley’s Lemma 7.2 and Theorem 7.3. [Source](https://math.mit.edu/~rstan/pubs/pubfiles/50.pdf)

Average this character on \(g(xy)\), \(g\in G\). The displayed transposition forces the only contributing uniform type to be \(2^{n/2}\). Such \(g\) exist exactly when every \(\mu_i\) is even. Their number is
\[
\prod_i\frac{\mu_i!}{2^{\mu_i/2}(\mu_i/2)!}.
\]
Substituting the character value and dividing by \(|G|\) gives (6).

There is also a useful independent check:
\[
t=(-1)^d\mu_{P^\tau}(\hat0,\hat1).
\tag{8}
\]
An order-preserving involution fixes a chain setwise exactly when it fixes every vertex. Thus its reduced chain Lefschetz number is the reduced Euler characteristic of the fixed subposet; (2) gives (8).

## 3. Transfer and the correction for the quotient poset

### 3.1 Transfer for \(Y\) — PROVED

The action on the order complex has no inversions. Its quotient cellular chain complex is
\[
\widetilde C_*(Y;\mathbb Z)
\cong\widetilde C_*(X;\mathbb Z)_{C_2}.
\tag{9}
\]
There is an integral norm chain map
\[
T:\widetilde C_*(Y;\mathbb Z)\longrightarrow
\widetilde C_*(X;\mathbb Z),\qquad
T[c]=c+\tau c.
\]
It satisfies
\[
\pi T=2,\qquad T\pi=1+\tau.
\tag{10}
\]

Over \(\mathbb Q\), taking invariants or coinvariants is exact. Therefore
\[
\boxed{
\widetilde H_i(Y;\mathbb Q)=
\begin{cases}
\mathbb Q^{N_+},&i=d,\\
0,&i\ne d.
\end{cases}}
\tag{11}
\]

Integrally, (10) gives the further conclusions
\[
\boxed{
\widetilde H_d(Y;\mathbb Z)\cong\mathbb Z^{N_+},
\qquad
2\widetilde H_i(Y;\mathbb Z)=0\quad(i<d).
}
\tag{12}
\]
The top group is free because it is the kernel of a differential in a free chain group, with no chains above it. For \(i<d\), transfer factors through the zero group \(\widetilde H_i(X;\mathbb Z)\), so multiplication by \(2\) is zero.

Thus every lower integral homology group of \(Y\) is an elementary abelian \(2\)-group.

One must not replace (9) by the generally false assertion that integral homology commutes with coinvariants. For example, (5) gives
\[
\widetilde H_1(X;\mathbb Z)_{C_2}
\cong\mathbb Z\oplus\mathbb Z/2
\quad\text{at }\mu=(2),
\]
whereas
\[
\widetilde H_1(Y;\mathbb Z)\cong\mathbb Z.
\]

### 3.2 An exact correction complex for \(\phi\) — PROVED

The cellular map
\[
\phi_\#:\widetilde C_*(Y;R)\longrightarrow
\widetilde C_*(Z;R)
\]
is surjective for \(R=\mathbb Z\) or a field. Define
\[
K_*=\ker\phi_\#.
\]
Then
\[
0\longrightarrow K_*
\longrightarrow\widetilde C_*(Y;R)
\longrightarrow\widetilde C_*(Z;R)
\longrightarrow0
\tag{13}
\]
is a short exact sequence of chain complexes.

This is explicit. For each target chain \(c\), choose one reference lift orbit. The other lift orbits minus that reference form a basis for its contribution to \(K_*\). Boundaries are obtained by deleting vertices and expressing the resulting differences in the corresponding face bases. In particular,
\[
\operatorname{rank}K_j
=\sum_{\substack{c\text{ a }j\text{-chain}\\\text{in }\bar Q}}
(\ell(c)-1),\qquad K_{-1}=K_0=0.
\tag{14}
\]

Over \(\mathbb Q\), (11) and (13) yield
\[
\boxed{
\widetilde H_i(Z;\mathbb Q)\cong H_{i-1}(K;\mathbb Q)
\quad(i<d)
}
\tag{15}
\]
and
\[
\boxed{
0\longrightarrow H_d(K;\mathbb Q)
\longrightarrow\mathbb Q^{N_+}
\xrightarrow{\phi_*}\widetilde H_d(Z;\mathbb Q)
\longrightarrow H_{d-1}(K;\mathbb Q)
\longrightarrow0.
}
\tag{16}
\]

Hence, for example,
\[
\beta_i(Z;\mathbb Q)
\le \mathbf1_{i=d}N_+ +\dim H_{i-1}(K;\mathbb Q)
\le \mathbf1_{i=d}N_+ +\operatorname{rank}K_{i-1}.
\tag{17}
\]
The Möbius correction is
\[
\boxed{
\mu_Q(\hat0,\hat1)=(-1)^dN_+-\chi(K).
}
\tag{18}
\]

These statements compute or bound \(Z\) once the multiple-lift correction is known. They do not discard it.

## 4. Double detachment and a recursive exact sequence

This section works for every \(\mu\) with \(m\ge2\).

Let the unmarked colours be \(a_1,\ldots,a_r\), and let \(x\) denote the double colour. Write \(W\) for the bottom partition of \(Q\).

### 4.1 Why detaching one occurrence fails

**PROVED counterexample to the least-block rule.** In \(V_{(3,2)}\),
\[
p=x\mid ax\mid aa<q=ax\mid aax.
\]
If one detaches an \(x\) from the marked block with least unmarked content, then
\[
d_1(p)=p,\qquad d_1(q)=x\mid a\mid aax.
\]
These outputs have the same number of blocks and are different, so
\[
d_1(p)\not\le d_1(q).
\]
Thus this natural attempt is not order-preserving.

Without a selection rule, “detach one \(x\)” is not a well-defined operation on an unlabelled partition.

### 4.2 Detaching both occurrences — PROVED

Define \(d_2(p)\) by removing all \(x\)-contents from every block, retaining each nonzero residual block, and adjoining two singleton \(x\)'s.

Then
\[
W\le d_2(p)\le p,\qquad d_2^2=d_2,
\]
and \(d_2\) is order-preserving. A grouping witnessing \(p\le q\) induces the grouping of residual blocks, while the two singleton \(x\)'s remain separate.

The proper-part elements satisfying \(d_2(p)=W\) are exactly the following.

**Rank one:**
\[
\alpha=\text{the atom merging }x,x,
\]
\[
a_i=\text{the atom merging }x,a_i.
\]

**Rank two:**
\[
t_i=\text{the partition with block }xxa_i,
\]
\[
c_{ij}=\text{the partition with blocks }xa_i,\ xa_j.
\]
Unmentioned elements remain singleton blocks. For \(c_{ii}\), require \(\mu_i\ge2\); for \(i<j\), require both colours to occur.

To verify completeness, \(d_2(p)=W\) requires every nonzero residual block to be one unmarked unit. A block containing both \(x\)'s can therefore contain at most one unmarked unit; each separate marked block can contain at most one. This gives precisely the list above.

Let
\[
D_0=\bar Q\setminus\{\alpha,a_i,t_i,c_{ij}\}.
\]
The image of \(d_2|_{D_0}\) has maximum
\[
q_0=x\mid x\mid\Bigl(\sum_i\mu_i a_i\Bigr).
\]
For \(m\ge2\), this is a proper element above \(W\). Hence
\[
\operatorname{id}_{D_0}\ge d_2\le\operatorname{const}_{q_0},
\]
and
\[
\boxed{|\Delta(D_0)|\text{ is contractible}.}
\tag{19}
\]

Thus simultaneous detachment does retain a contractible deletion—but the exceptional set includes rank-two elements.

### 4.3 The deletion of all marked atoms — PROVED

For a proper element \(s\), put
\[
L_s=|\Delta(s,\hat1)|.
\]
Let
\[
D_1=\bar Q\setminus\{\alpha,a_1,\ldots,a_r\}.
\]
The remaining exceptional vertices \(t_i,c_{ij}\) are minimal in \(D_1\), and their upper links lie in \(D_0\). Attaching their cones to the contractible complex \(\Delta(D_0)\) gives
\[
\boxed{
|\Delta(D_1)|
\simeq
\bigvee_i\Sigma L_{t_i}
\ \vee\
\bigvee_{i\le j}\Sigma L_{c_{ij}}.
}
\tag{20}
\]

The first set of links is pointed: \(xxa_i\) is its unique marked initial block. ANS-183 gives
\[
L_{t_i}\simeq
\bigvee^{(m-1)!/((\mu_i-1)!\prod_{j\ne i}\mu_j!)}
S^{m-3}.
\]
Writing
\[
M=\frac{m!}{\prod_i\mu_i!},
\]
we obtain the explicit identification
\[
\boxed{
|\Delta(D_1)|
\simeq
\bigvee^M S^{m-2}
\ \vee\
\bigvee_{i\le j}\Sigma L_{c_{ij}}.
}
\tag{21}
\]
In particular, this deletion is not contractible.

Empty links are interpreted in the augmented sense:
\(\Sigma S^{-1}=S^0\).

### 4.4 Cancelling the together-marked contribution — PROVED

A more economical deletion retains \(\alpha\):
\[
B=\bar Q\setminus\{a_1,\ldots,a_r\}.
\]
Then
\[
\boxed{
|\Delta(B)|\simeq
\bigvee_{i\le j}\Sigma L_{c_{ij}}.
}
\tag{22}
\]

Here is the cancellation argument.

We have
\[
\Delta(B)=\Delta(D_1)\cup\bigl(\alpha*\Delta(\alpha,\hat1)\bigr).
\]
Inside \(L_\alpha\), the combined block \(xx\) is a unique marked initial block. Its simple-colour detachment deletion is
\[
J=L_\alpha\setminus\{t_i\}.
\]
It is contractible by ANS-183, and \(J=L_\alpha\cap\Delta(D_0)\).

Collapse the contractible subcomplex \(\Delta(D_0)\). Formula (20) identifies the resulting \(D_1\)-part with
\[
\bigvee_i\Sigma L_{t_i}\ \vee\
\bigvee_{i\le j}\Sigma L_{c_{ij}}.
\]
The attaching map of the \(\alpha\)-cone lands entirely in the first wedge: \(\alpha\) cannot refine a partition with its two \(x\)'s separated. On that first wedge the map is exactly
\[
L_\alpha\longrightarrow L_\alpha/J
\cong\bigvee_i\Sigma L_{t_i},
\]
which is a homotopy equivalence because \(J\) is a nonempty contractible subcomplex. Its mapping cone is contractible. The split-marked summands remain, proving (22).

### 4.5 Recursive cofibre and homology sequences — PROVED

Every chain outside \(B\) contains exactly one \(a_i\). Therefore
\[
Z=\Delta(B)\cup\bigcup_i(a_i*L_{a_i}),
\]
and
\[
Z/\Delta(B)\cong\bigvee_i\Sigma L_{a_i}.
\tag{23}
\]
The inclusion \(\Delta(B)\hookrightarrow Z\) is a CW cofibration. Combining (22) and (23) gives the integral long exact sequence
\[
\boxed{
\begin{aligned}
\cdots\longrightarrow&
\bigoplus_{i\le j}\widetilde H_{k-1}(L_{c_{ij}})
\longrightarrow \widetilde H_k(Z)\\
\longrightarrow&
\bigoplus_i\widetilde H_{k-1}(L_{a_i})
\xrightarrow{\partial}
\bigoplus_{i\le j}\widetilde H_{k-2}(L_{c_{ij}})
\longrightarrow\widetilde H_{k-1}(Z)
\longrightarrow\cdots .
\end{aligned}}
\tag{24}
\]

The connecting map is specified by the construction: it is induced by the inclusions
\[
L_{a_i}\hookrightarrow\Delta(B),
\]
followed by the homology isomorphism from (22). Thus (24) includes the attaching maps, not merely the groups of the pieces.

All its links involve fewer initial blocks:
\[
[a_i,\hat1]=\mathcal U(a_i),\quad |a_i|=n-1,
\]
\[
[c_{ij},\hat1]=\mathcal U(c_{ij}),\quad |c_{ij}|=n-2.
\]
This is a recursive formula in the class of vector-multiset coarsening posets. These upper intervals must not generally be replaced by ordinary \(V_\lambda\)'s.

Its Euler-characteristic consequence is the exact scalar recurrence
\[
\boxed{
\mu_Q(\hat0,\hat1)
=
-\sum_i\mu_Q(a_i,\hat1)
-\sum_{i\le j}\mu_Q(c_{ij},\hat1).
}
\tag{25}
\]

A useful ordinary-family identification is
\[
\boxed{
[c_{ii},\hat1]\cong V_{(\mu-2e_i,\,2)}.
}
\tag{26}
\]
Subtract the marked coordinate from coordinate \(i\). This sends each initial \(xa_i\) to a marked unit and leaves the remaining initial units unchanged. It is invertible and respects all coarsenings.

### 4.6 Specialization to \((a,2)\)

There is one mixed atom \(a_1\) and one split rank-two element \(c_{11}\). Thus, for \(a\ge2\),
\[
\boxed{
|\Delta(B)|\simeq\Sigma|\Delta(\bar V_{(a-2,2)})|.
}
\tag{27}
\]

Let \(b_a=|\mu(V_{(a,2)})|\), with \(b_0=1\) for the empty proper part of \(V_{(2)}\). The already established two-colour result gives
\[
|\Delta(\bar V_{(a,2)})|\simeq\bigvee^{b_a}S^{a-1},
\]
and the known series is
\[
\sum_{a\ge0}b_a z^a
=
\frac{1-z^2+z^3}{(1-z)(1-z^2-z^4)}.
\tag{28}
\]
I checked the project README before using this result.

Applying (24), using that existing theorem, gives
\[
0\longrightarrow\mathbb Z^{b_a}
\longrightarrow\widetilde H_{a-2}(L_{a_1};\mathbb Z)
\longrightarrow\mathbb Z^{b_{a-2}}
\longrightarrow0,
\]
and all other reduced homology of \(L_{a_1}\) vanishes. Hence
\[
\boxed{
\widetilde H_{a-2}(L_{a_1};\mathbb Z)
\cong\mathbb Z^{b_a+b_{a-2}}.
}
\tag{29}
\]

This proves compatibility for all \(a\) with the established clean family. It is not an independent proof of its closed formula.

## 5. Exact computations

### 5.1 Integral homology of all three objects

**COMPUTER-ASSISTED, exact**, for the 15 displayed cases.

In every row:

- \(X\) has \(\widetilde H_d(X)=\mathbb Z^N\), with no other homology.
- \(Y\) has \(\widetilde H_d(Y)=\mathbb Z^{N_+}\).
- \(Z\) has \(\widetilde H_d(Z)=\mathbb Z^b\).
- All lower groups vanish except those in the following torsion table.

The source formula is proved in (2); direct source calculations were also performed in the validation range specified in §6.

| \(\mu\) | \(d\) | \(N\) | \(t\) | \(N_+\) | \(N_-\) | \(b=\beta_d(Z)\) | \(\mu_Q(\hat0,\hat1)\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \((1)\) | 0 | 2 | 0 | 1 | 1 | 1 | 1 |
| \((2)\) | 1 | 3 | −1 | 1 | 2 | 1 | −1 |
| \((3)\) | 2 | 4 | 0 | 2 | 2 | 2 | 2 |
| \((4)\) | 3 | 5 | 1 | 3 | 2 | 3 | −3 |
| \((5)\) | 4 | 6 | 0 | 3 | 3 | 4 | 4 |
| \((6)\) | 5 | 7 | −1 | 3 | 4 | 5 | −5 |
| \((1,1)\) | 1 | 6 | 0 | 3 | 3 | 3 | −3 |
| \((1,1,1)\) | 2 | 24 | 0 | 12 | 12 | 12 | 12 |
| \((1,1,1,1)\) | 3 | 120 | 0 | 60 | 60 | 60 | −60 |
| \((1,1,1,1,1)\) | 4 | 720 | 0 | 360 | 360 | 360 | 360 |
| \((2,1)\) | 2 | 12 | 0 | 6 | 6 | 6 | 6 |
| \((2,2)\) | 3 | 30 | 2 | 16 | 14 | 16 | −16 |
| \((3,2)\) | 4 | 60 | 0 | 30 | 30 | 31 | 31 |
| \((4,2)\) | 5 | 105 | −3 | 51 | 54 | 52 | −52 |
| \((2,2,2)\) | 5 | 630 | −6 | 312 | 318 | 312 | −312 |

All nonzero lower groups are:

| \(\mu\) | Lower homology of \(Y\) | Lower homology of \(Z\) |
|---|---|---|
| \((6)\) | \(\widetilde H_4=\mathbb Z/2\) | None |
| \((4,2)\) | \(\widetilde H_4=(\mathbb Z/2)^3\) | \(\widetilde H_4=(\mathbb Z/2)^2\) |
| \((2,2,2)\) | \(\widetilde H_4=(\mathbb Z/2)^6\) | \(\widetilde H_4=(\mathbb Z/2)^6\) |

The all-simple family is settled beyond this finite range by §1.3:
\[
X_{(1^k)}\simeq\bigvee^{(k+1)!}S^{k-1},
\qquad
Y_{(1^k)}\cong Z_{(1^k)}
\simeq\bigvee^{(k+1)!/2}S^{k-1}.
\tag{30}
\]

For \(m=0\), all three complexes are empty and have \(\widetilde H_{-1}=\mathbb Z\).

### 5.2 Comparison with Krstic’s data

**COMPUTER-ASSISTED comparison.** All 15 target shapes agree with the supplied `betti.json`:

- poset sizes;
- Möbius values;
- homology over all six listed primes, obtained from the computed integral groups by the universal coefficient theorem.

This gives **90 prime-by-shape comparisons**, with no disagreement.

The supplied manuscript already reports integral Smith computation for \((4,2,2)\), giving \(\mathbb Z^{52}\) in degree \(5\) and \((\mathbb Z/2)^2\) in degree \(4\). The present calculation reproduces those groups.

For \((2,2,2,2)\), the present integral calculation gives the exact torsion exponent \(2\), consistent with its supplied prime-field data. Equal modular Betti numbers alone would not establish that exponent.

### 5.3 Rank of the comparison map

**COMPUTER-ASSISTED, exact rational ranks.** For
\[
\mu=(a),\ 1\le a\le6;\qquad
(2,1),(2,2),(3,2),(4,2),(2,2,2),
\]
the map
\[
\phi_*:\widetilde H_d(Y;\mathbb Q)
\longrightarrow\widetilde H_d(Z;\mathbb Q)
\]
is injective.

The computation pushed the explicit path cycles into \(Z\) and found rank \(N_+\) modulo \(1{,}000{,}003\). This is a rigorous lower bound on rational rank. The proved factorization through \(H_d(Y;\mathbb Q)\) supplies the equal upper bound \(N_+\), so the rational rank is certified exactly.

In these cases, (16) therefore determines the rational correction complex:

| \(\mu\) | Nonzero \(H_*(K;\mathbb Q)\) |
|---|---|
| \((5)\) | \(H_3(K)=\mathbb Q\) |
| \((6)\) | \(H_4(K)=\mathbb Q^2\) |
| \((3,2)\) | \(H_3(K)=\mathbb Q\) |
| \((4,2)\) | \(H_4(K)=\mathbb Q\) |
| Other cases in this rank computation | None |

**CONJECTURE, not proved here:** \(\phi_*\) is injective on rational top homology for every \(\mu\). The finite checks above do not establish it.

### 5.4 Tests of the detachment sequence

**COMPUTER-ASSISTED, exact.** In every row below, all \(L_{a_i}\) have free homology only in degree \(d-1\), and all \(L_{c_{ij}}\) have free homology only in degree \(d-2\).

Put
\[
U=\sum_i\operatorname{rank}\widetilde H_{d-1}(L_{a_i}),\qquad
C=\sum_{i\le j}\operatorname{rank}\widetilde H_{d-2}(L_{c_{ij}}).
\]
Then (24) reduces to
\[
0\longrightarrow\widetilde H_d(Z)
\longrightarrow\mathbb Z^U
\xrightarrow{\partial}\mathbb Z^C
\longrightarrow\widetilde H_{d-1}(Z)
\longrightarrow0.
\tag{31}
\]

| \(\mu\) | \(U\) | \(C\) | \(\operatorname{rank}\ker\partial\) | \(\operatorname{coker}\partial\) |
|---|---:|---:|---:|---|
| \((2)\) | 2 | 1 | 1 | 0 |
| \((3)\) | 3 | 1 | 2 | 0 |
| \((4)\) | 4 | 1 | 3 | 0 |
| \((5)\) | 6 | 2 | 4 | 0 |
| \((6)\) | 8 | 3 | 5 | 0 |
| \((2,1)\) | 9 | 3 | 6 | 0 |
| \((2,2)\) | 24 | 8 | 16 | 0 |
| \((3,2)\) | 51 | 20 | 31 | 0 |
| \((4,2)\) | 91 | 39 | 52 | \((\mathbb Z/2)^2\) |
| \((2,2,2)\) | 540 | 228 | 312 | \((\mathbb Z/2)^6\) |

Thus, in the last two rows, the nonzero Smith factors of the attaching map are respectively
\[
1^{37},2^2
\quad\text{and}\quad
1^{222},2^6.
\tag{32}
\]
These factors are **deduced from the proved exact sequence and the exact homology computations**. I did not separately construct and Smith-reduce a matrix for \(\partial\).

This identifies the obstruction concretely: the relevant smaller links have free, top-dimensional homology, but the attaching image is not primitive.

## 6. Computation method and verification

**COMPUTER-ASSISTED.** The programs constructed posets from binary merges of vector multisets and computed the order by transitive closure.

For \(Y\), cells were chain orbits, not chains in the orbit poset. Their boundary was formed by deleting vertices and canonicalizing each resulting chain orbit.

Integral homology used:

1. Ordinary beat-point removal for \(Z\), and equivariant orbitwise beat-point removal for \(Y\).
2. Augmented integral cellular boundary matrices.
3. Verification of \(\partial^2=0\) on every generated boundary.
4. Exact unit-pivot cancellations.
5. Integer Smith normal form of the residual matrices.
6. Euler-characteristic checks.

The sparse cancellation method follows the approach inspected in REQ-183; this is not a claim of an entirely independent implementation lineage.

Additional checks were:

- Independent labelled-set-partition enumeration and independent grouping/bin-packing order tests for all \(\mu\) with \(1\le|\mu|\le4\): **22 posets and 116,666 ordered pairs**.
- Direct unreduced-size chain computations, without beat-point removal, agreeing with the reduced computations in those 22 cases.
- **182 explicit path cycles** across eight cases: cycle equations, critical coordinates, and the action formula (4) checked directly.
- Direct source integral homology in those eight cycle-test cases.
- Both deletion decompositions checked in the ten cases of §5.4, including all order-preservation comparisons for \(d_2\).
- The 90 comparisons with the supplied prime-field data described above.

The largest completed three-object case, \(\mu=(2,2,2)\), used 912,878 augmented cells for the reduced target complex and 960,590 for the reduced quotient-space complex. Its recorded runtime was approximately 33.4 seconds.

The task artifacts are:

- `doubling.py`, `run_small.py`, `small.jsonl`, `four_two.json`, `triple.json`;
- `extras.py`, `extras.json`;
- `comparison_rank.py`, `comparison_rank.jsonl`;
- `detachment.py`, `detachment.jsonl`;
- `refine_detachment.py`, `refined_detachment.jsonl`;
- `validate.py`, `validation.json`;
- `check_cycles.py`, `cycle_checks.json`;
- `verify_results.py`, `verification_summary.json`.

The last file records the checks and SHA-256 hashes of this task’s artifacts. No Lean process was run. The priority adjustment was refused; computation proceeded without that adjustment, as permitted by the request.

## 7. Conclusions and limits

| Proposed statement | Status |
|---|---|
| \(P/C_2\cong Q\) as orbit posets | **PROVED** |
| \(X/C_2\cong\Delta(\bar Q)\) in general | **FALSE**: explicit chains at \(\mu=(3)\) |
| \(H_*(Y;\mathbb Q)\cong H_*(X;\mathbb Q)^{C_2}\) | **PROVED** |
| \(H_*(Z;\mathbb Q)\cong H_*(X;\mathbb Q)^{C_2}\) in general | **FALSE**: \(\mu=(5)\), dimensions \(4\) versus \(3\) |
| The rational top Betti number of \(Z\) is at most \(N_+\) | **FALSE**, by the same example |
| \(Y\) and \(Z\) always have the same integral homology | **FALSE**: \(\mu=(6)\) |
| Lower integral homology of \(Y\) is killed by \(2\) | **PROVED** |
| Deleting only the marked atoms leaves a contractible complex | **FALSE**; its homotopy type is (21) |
| Double detachment gives a recursive cofibre/long exact sequence | **PROVED**, equations (22)–(24) |
| Free top homology of the smaller links forces torsion-free \(Z\) | **FALSE**, as (31)–(32) demonstrate |
| \(\phi_*\) is always injective on rational top homology | **CONJECTURE**; certified in the eleven listed cases |

The simple-colour proof breaks at two precise points. First, detachment of both indistinguishable marks has rank-two exceptional elements, so removing atoms alone no longer gives a contractible deletion. Second, after the corrected deletion is used, the remaining attachment maps can have nonprimitive images. Their cokernels produce the observed \(2\)-torsion.

The recursive sequence is valid for all \(\mu\), but it is not a closed numerical recurrence involving only ordinary multiset-partition shapes. General mixed upper intervals and their attaching maps remain necessary inputs.

## 8. Sources and execution scope

I read ANS-183 and its referee report ANS-184, the supplied Krstic manuscript and homology data, and the relevant two-colour and topology entries in the project README. The existing \((a,2)\) theorem and generating function were treated as prior results.

The external search on **2026-12-13 JST** included:

- Stanley’s partition-lattice character theorem, used explicitly in §2.3. [Paper](https://math.mit.edu/~rstan/pubs/pubfiles/50.pdf)
- OEIS A369713. [Entry](https://oeis.org/A369713)
- arXiv searches for multiset-partition quotient-poset homology.
- Searches restricted to `the-omega-institute/trureturing` and Left to Solve pull requests; those queries did not return a directly relevant doubling result.

This was not an exhaustive literature search. No novelty claim is made. No MathOverflow or Stack Exchange page was fetched, and no outward write was made.

The literal request filename with the appended `186` was absent; I used the existing `REQ-186-codex-doubling-simple-colour.md`. Programs and scratch artifacts were written only in the directly designated working folder. No answer file was written manually.