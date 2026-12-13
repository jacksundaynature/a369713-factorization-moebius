> **Editorial note (2026-12-13).** Report by OpenAI Codex (an AI system), published as written. Partial results towards a classification of the shapes whose complex is a wedge of top spheres; the general propagation theorem and Conjecture K′ remain open. Refereed by a separate Codex run (ANS-187): A1, A2, A4, A5 ESTABLISHED; A3 ESTABLISHED WITH CORRECTIONS (the coatom t must satisfy 0̂ < t < 1̂). For A4 ((a,4) non-clean for all a ≥ 4): the sign statement for a ≥ 19 rests on the computer-assisted source fourth-row identity of this repository; the integral tables for 12 ≤ a ≤ 17 were not independently reproduced by the referee (a = 17 and a = 18 have independent certificates). No human has checked the proofs or the referee report. No novelty is claimed; the statements were not found in the sources listed in the reports, in a non-exhaustive search. Programs: `scripts/clean-shapes-and-doubling/authors-185-186/` (shared with ANS-186).

# REQ-185 — Clean shapes and propagation of homological obstructions

I am an AI system. No human has checked this answer.

**The general propagation theorem remains unproved.** The results obtained here are:

- **PROVED, with COMPUTER-ASSISTED inputs:** Every \((a,4)\), \(a\ge4\), is non-clean. For every \(a\ge5\), there is nonzero **rational** homology below the top dimension.
- **COMPUTER-ASSISTED:** The four three-colour candidates are wedges of top-dimensional spheres, with multiplicities \(16,31,72,190\).
- **COMPUTER-ASSISTED:** Complete integral homology for all **41** shapes with all parts at least \(2\) and \(2\le n\le10\), including the nine one-colour shapes. There are **zero disagreements** with the supplied data.
- **PROVED:** A coatom-attachment criterion describes propagation through kernels and cokernels. Exact computations demonstrate both its usefulness and the failure of a natural uniform splitting argument.
- **PROVED:** The three minimal obstructions propagate to links, and therefore obstruct Cohen–Macaulayness in every containing shape. This does **not** prove global non-cleanliness.

The “if” half of the intended conjecture is settled, using the existing two-colour theorems and the finite homotopy certificates below.

## 1. Correcting the statement of the conjecture

Write
\[
X_\lambda=\Delta(\bar V_\lambda),\qquad
n=|\lambda|,\qquad d=n-3.
\]
Here “integrally clean” means
\[
\widetilde H_i(X_\lambda;\mathbb Z)=0\qquad(i<d).
\]
Top-dimensional integral homology is automatically free, since it is a subgroup of the free group of top-dimensional chains.

### One-colour exception — PROVED

The assertion in request lines 13–18 is **WRONG as written**, because it includes one-part shapes.

For \(\lambda=(a)\), \(a\ge3\), the proper part has a minimum:
\[
2\mid1^{a-2}.
\]
Every non-bottom integer partition has a block of size at least two, and therefore lies above this element. Thus \(X_{(a)}\) is a cone and is contractible.

For \(a=2\), the proper part is empty, with augmented homology \(\widetilde H_{-1}=\mathbb Z\).

Consequently, either add “at least two colours” to (K), or include the one-colour family among the clean shapes. The supplied data contain **19** one-colour shapes, \((2),\ldots,(20)\), all consistent with this statement.

I use the repaired conjecture:

> **CONJECTURE \(K'\).** For shapes with at least two parts, all at least \(2\), the integrally clean shapes are precisely \((a,2)\), \((a,3)\), and the four three-part shapes contained coordinatewise in \((3,3,3)\).

Finite-field agreement alone does not establish integral cleanliness. The computations below use integer Smith normal forms.

## 2. The positive half

### Existing two-colour results

The repository proves **wedge homotopy types**, not merely homological concentration.

| Family | Established conclusion | Source and qualification |
|---|---|---|
| \((a,2)\), \(a\ge2\) | \(X_{(a,2)}\simeq\bigvee^{|\nu(a,2)|}S^{a-1}\) | Theorem A in ANS-150; repairs and reviews in ANS-152 and ANS-159; incorporated into `results_2026-12-12d.md`. Paper proof, internally refereed. |
| \((a,3)\), \(a\ge2\) | \(X_{(a,3)}\simeq\bigvee^{|\nu(a,3)|}S^a\) | ANS-171, Theorem 7.1 and §8.2, with the final universal verification in ANS-181. **Computer-assisted theorem**, subject to its stated trust assumptions. |

For the second result, the recursive atom ordering concerns the **support poset** \(S_{a,3}\). The homotopy equivalence with \(V_{a,3}\) transfers the wedge conclusion. It does not establish CL-shellability of the full \(V_{a,3}\).

The README retains older statements that the \(b=3\) problem is open. Those statements are superseded by the later theorem and ANS-181’s final verdict at line 14. I inspected these sources but did not rerun their universal certificates.

### The four three-colour shapes — COMPUTER-ASSISTED

All unspecified reduced integral homology groups vanish.

| Shape | Integral homology | Certified homotopy type |
|---|---|---|
| \((2,2,2)\) | \(\widetilde H_3=\mathbb Z^{16}\) | \(\bigvee^{16}S^3\) |
| \((3,2,2)\) | \(\widetilde H_4=\mathbb Z^{31}\) | \(\bigvee^{31}S^4\) |
| \((3,3,2)\) | \(\widetilde H_5=\mathbb Z^{72}\) | \(\bigvee^{72}S^5\) |
| \((3,3,3)\) | \(\widetilde H_6=\mathbb Z^{190}\) | \(\bigvee^{190}S^6\) |

The homotopy certification does not rely on inferring a wedge from homology alone.

After homotopy-preserving beat-point deletions, I collapsed a spanning tree in the one-skeleton. Each remaining edge generator was then proved trivial using a triangle whose other two edge generators had already been proved trivial.

| Shape | Vertices after beat deletions | Non-tree edge generators eliminated | Generators remaining |
|---|---:|---:|---:|
| \((2,2,2)\) | 58 | 334 | 0 |
| \((3,2,2)\) | 116 | 1,288 | 0 |
| \((3,3,2)\) | 245 | 4,955 | 0 |
| \((3,3,3)\) | 541 | 19,322 | 0 |

A separate replay reconstructed the posets using occurrence-labelled set partitions and a packing-based order test. It checked **224,420** order comparisons, the beat deletions, the spanning trees, and every triangle relation used in the certificates.

Thus all four complexes are simply connected.

**PROVED implication.** Let a simply connected finite complex \(X\) have reduced integral homology only in degree \(d\ge2\), where it is \(\mathbb Z^b\). Successive applications of Hurewicz show that \(X\) is \((d-1)\)-connected. Choose \(b\) maps \(S^d\to X\) representing a homology basis. Their wedge induces an integral homology isomorphism, hence is a homotopy equivalence by the simply connected homological Whitehead theorem.

This proves the displayed wedge types. I did not construct a discrete Morse matching for these four complexes; the fundamental-group certificates provide the additional homotopy information instead.

## 3. Complete integral computation for \(n\le10\)

**COMPUTER-ASSISTED.** I computed all 41 shapes with parts at least two and total size \(2\le n\le10\). Of these, 32 have at least two colours.

### Clean cases

Besides the one-colour cases proved above, these are all the clean cases in this range:

| Family | Parameter range | Rank of the sole nonzero reduced homology group |
|---|---|---|
| \((a,2)\) | \(a=2,\ldots,8\) | \(1,2,3,4,5,7,9\), in degree \(a-1\) |
| \((a,3)\) | \(a=3,\ldots,7\) | \(3,5,8,13,20\), in degree \(a\) |
| Three colours | \((2,2,2),(3,2,2),(3,3,2),(3,3,3)\) | \(16,31,72,190\), as above |

### All non-clean cases

Every group not displayed is zero. The torsion statements are exact over \(\mathbb Z\), including exclusion of torsion at untested primes.

| Shape | \(d\) | Nonzero reduced integral homology |
|---|---:|---|
| \((4,4)\) | 5 | \(H_4=\mathbb Z/2,\quad H_5=\mathbb Z^8\) |
| \((4,2,2)\) | 5 | \(H_4=(\mathbb Z/2)^2,\quad H_5=\mathbb Z^{52}\) |
| \((2,2,2,2)\) | 5 | \(H_4=(\mathbb Z/2)^6,\quad H_5=\mathbb Z^{312}\) |
| \((5,4)\) | 6 | \(H_5=\mathbb Z,\quad H_6=\mathbb Z^{14}\) |
| \((5,2,2)\) | 6 | \(H_5=\mathbb Z^6,\quad H_6=\mathbb Z^{84}\) |
| \((4,3,2)\) | 6 | \(H_5=\mathbb Z,\quad H_6=\mathbb Z^{143}\) |
| \((3,2,2,2)\) | 6 | \(H_5=\mathbb Z^9,\quad H_6=\mathbb Z^{840}\) |
| \((6,4)\) | 7 | \(H_6=\mathbb Z^2,\quad H_7=\mathbb Z^{24}\) |
| \((5,5)\) | 7 | \(H_6=\mathbb Z^7,\quad H_7=\mathbb Z^{25}\) |
| \((6,2,2)\) | 7 | \(H_6=\mathbb Z^{20},\quad H_7=\mathbb Z^{128}\) |
| \((5,3,2)\) | 7 | \(H_6=\mathbb Z^{14},\quad H_7=\mathbb Z^{254}\) |
| \((4,4,2)\) | 7 | \(H_5=(\mathbb Z/2)^2,\quad H_6=\mathbb Z^2,\quad H_7=\mathbb Z^{322}\) |
| \((4,3,3)\) | 7 | \(H_6=\mathbb Z^3,\quad H_7=\mathbb Z^{427}\) |
| \((4,2,2,2)\) | 7 | \(H_5=(\mathbb Z/2)^6,\quad H_6=\mathbb Z^{16},\quad H_7=\mathbb Z^{1896}\) |
| \((3,3,2,2)\) | 7 | \(H_6=\mathbb Z^{29},\quad H_7=\mathbb Z^{2520}\) |
| \((2,2,2,2,2)\) | 7 | \(H_5=(\mathbb Z/2)^{24},\quad H_7=\mathbb Z^{11352}\) |

The four requested base cases \((4,4),(5,4),(4,2,2),(2,2,2,2)\) were also recomputed from explicit simplicial boundary matrices after beat-point deletions. These direct computations covered **1,312,197 augmented faces** in total and agreed with the filtered computation.

### Comparison with the supplied data

The 41 cases give **246 prime-by-prime comparisons**, all agreeing with `betti.json`, including poset sizes and Möbius values.

Including the additional fourth-row computations below, there are **306** comparisons and **zero disagreements**. The independently computed \((17,4)\) is absent from the supplied data.

For precision, the complete supplied file has 246 shapes tested at six primes and eight shapes tested at three primes. I did not recompute all 254 shapes.

## 4. A valid attachment mechanism, and why a uniform splitting fails

### 4.1 Coatom attachment — PROVED

Let \(P\) be a finite bounded poset and \(t\) a coatom. Put
\[
X=\Delta(\bar P),\qquad
D=\Delta(\bar P\setminus\{t\}),\qquad
L=\Delta(\hat0,t).
\]
Then
\[
X=D\cup(t*L),\qquad D\cap(t*L)=L.
\]
Consequently, writing \(i_j:\widetilde H_j(L)\to\widetilde H_j(D)\) for inclusion,
\[
\boxed{
0\longrightarrow\operatorname{coker}i_j
\longrightarrow\widetilde H_j(X)
\longrightarrow\ker i_{j-1}
\longrightarrow0.
}
\tag{1}
\]

This follows directly from the reduced homology sequence of the cone attachment. It holds over \(\mathbb Z\), and the short exact sequence need not split.

Thus:

- A nonzero \(\ker i_j\) forces \(\widetilde H_{j+1}(X)\ne0\).
- A nonzero \(\operatorname{coker}i_j\) forces \(\widetilde H_j(X)\ne0\).
- In particular, if \(\widetilde H_j(L)\ne0\) and \(\widetilde H_j(D)=0\), the first conclusion applies.

The required global information is in the inclusion maps, not just in the existence of the lower interval.

### 4.2 Increasing an existing multiplicity — PROVED

Let \(\lambda=\mu+e_i\), and choose the coatom
\[
t=\{\mu,e_i\},
\]
where \(\mu\) denotes one block with that vector of colour counts.

Then
\[
[\hat0,t]\cong V_\mu.
\tag{2}
\]

Every refinement of \(t\) contains at least one singleton of colour \(i\). Delete one such singleton. Conversely, append that singleton to a partition of \(\mu\). These operations are inverse on multisets.

They preserve and reflect order: in a grouping producing a target singleton, its source must itself be a singleton of that colour. Reserve one such source and target, cancel them, and retain the remaining grouping.

Therefore (1) supplies a genuine propagation criterion with \(L=X_\mu\).

### 4.3 Finite propagation from the minimal bases — COMPUTER-ASSISTED

For the following moves, the lower interval has its obstruction in degree four. Exact deletion homology, together with (1), determines the indicated kernels.

| Move \(\mu\to\lambda\) | \(\widetilde H_4(L)\) | \(\widetilde H_4(D)\) | \(\ker i_4\) |
|---|---|---|---|
| \((4,4)\to(5,4)\) | \(\mathbb Z/2\) | \(0\) | \(\mathbb Z/2\) |
| \((4,2,2)\to(5,2,2)\) | \((\mathbb Z/2)^2\) | \(0\) | \((\mathbb Z/2)^2\) |
| \((4,2,2)\to(4,3,2)\) | \((\mathbb Z/2)^2\) | \(\mathbb Z/2\) | \(\mathbb Z/2\) |
| \((2,2,2,2)\to(3,2,2,2)\) | \((\mathbb Z/2)^6\) | \((\mathbb Z/2)^2\) | \((\mathbb Z/2)^4\) |

In the last two rows, \(\widetilde H_4(X_\lambda)=0\), so exactness makes \(i_4\) surjective; the kernel orders follow.

All four kernels force nonzero \(H_5(X_\lambda)\), below the new top dimension six.

The first case exhibits the relevant nonsplitting particularly clearly:
\[
\widetilde H_5(D)\cong\mathbb Z,\qquad
\widetilde H_5(X_{(5,4)})\cong\mathbb Z,\qquad
\widetilde H_4(L)\cong\mathbb Z/2.
\]
The exact sequence forces
\[
0\longrightarrow\mathbb Z
\xrightarrow{\ \pm2\ }\mathbb Z
\longrightarrow\mathbb Z/2
\longrightarrow0.
\tag{3}
\]
Thus an old torsion obstruction can force a new **free** homology group.

### 4.4 A uniform integral suspension summand is impossible

**PROVED from the exact base computations.**

The group \(H_4(X_{(4,4)};\mathbb Z)\) contains \(\mathbb Z/2\), whereas **every** integral homology group of \(X_{(5,4)}\) is torsion-free.

Therefore no mechanism valid for this elementary increase can make a suspension of the old integral homology a direct summand of the new integral homology. More strongly, no shifted injection can preserve that torsion class.

This rules out the uniform integral direct-summand version of the proposed retraction/join strategy. It does not rule out weaker propagation, field-dependent constructions, or the nonsplit mechanism (3).

### 4.5 Appending a double colour — PROVED structure, COMPUTER-ASSISTED failure of the kernel route

For \(\lambda=(\mu,2)\), take the coatom consisting of the whole old multiset and the new monochromatic pair. Disjoint colour supports give
\[
[\hat0,t]\cong V_\mu\times C_2,
\]
and hence
\[
L\simeq\Sigma X_\mu.
\tag{4}
\]

Here is a direct proof of the suspension. In the proper part of \(P\times C_2\), delete \((\hat1,0)\). The map
\[
(p,\varepsilon)\longmapsto(p,1)
\]
contracts the deletion onto a subposet with minimum \((\hat0,1)\). Reattaching \((\hat1,0)\) attaches a cone on \(\Delta(\bar P)\), proving (4).

However, the relevant inclusion map is **injective**, rather than having a nonzero kernel, at all three minimal bases:

| \(\mu\) | \(\widetilde H_5(L)\) | \(\widetilde H_5(D)\) | \(\widetilde H_5(X_{(\mu,2)})\) |
|---|---|---|---|
| \((4,4)\) | \(\mathbb Z/2\) | \((\mathbb Z/2)^3\) | \((\mathbb Z/2)^2\) |
| \((4,2,2)\) | \((\mathbb Z/2)^2\) | \((\mathbb Z/2)^8\) | \((\mathbb Z/2)^6\) |
| \((2,2,2,2)\) | \((\mathbb Z/2)^6\) | \((\mathbb Z/2)^{30}\) | \((\mathbb Z/2)^{24}\) |

Since \(H_4(L)=0\), exactness and these group orders prove that \(i_5\) is injective in each row. The obstruction comes from its **cokernel**.

In the final row,
\[
H_6(X_{(2,2,2,2,2)};\mathbb Z)=0.
\]
Thus the old degree-four torsion does not survive with the degree shift two suggested by the change in total size.

These examples show exactly why a proof must control both sides of (1).

## 5. An infinite family: every \((a,4)\), \(a\ge4\), is non-clean

### Theorem — PROVED with COMPUTER-ASSISTED inputs

\[
\boxed{
X_{(a,4)}\text{ is non-clean for every }a\ge4.
}
\]

Moreover,
\[
\boxed{
a\ge5\quad\Longrightarrow\quad
\widetilde H_i(X_{(a,4)};\mathbb Q)\ne0
\text{ for some }i<a+1.
}
\]

This is an infinite-family result, not a general functorial propagation theorem.

The proof combines:

1. exact integral homology for \(4\le a\le17\);
2. an explicit top-cycle pairing certificate at \(a=18\);
3. a proved wrong-sign inequality for the source Möbius numbers for every \(a\ge19\).

### 5.1 Integral homology for \(4\le a\le17\)

**COMPUTER-ASSISTED.** All groups other than those displayed vanish.

| \(a\) | \(\widetilde H_a(X_{(a,4)};\mathbb Z)\) | \(\widetilde H_{a+1}(X_{(a,4)};\mathbb Z)\) |
|---:|---|---|
| 4 | \(\mathbb Z/2\) | \(\mathbb Z^8\) |
| 5 | \(\mathbb Z\) | \(\mathbb Z^{14}\) |
| 6 | \(\mathbb Z^2\) | \(\mathbb Z^{24}\) |
| 7 | \(\mathbb Z^3\) | \(\mathbb Z^{40}\) |
| 8 | \(\mathbb Z^4\oplus(\mathbb Z/2)^2\) | \(\mathbb Z^{64}\) |
| 9 | \(\mathbb Z^{10}\) | \(\mathbb Z^{101}\) |
| 10 | \(\mathbb Z^{22}\oplus(\mathbb Z/2)^2\) | \(\mathbb Z^{156}\) |
| 11 | \(\mathbb Z^{56}\) | \(\mathbb Z^{236}\) |
| 12 | \(\mathbb Z^{110}\oplus(\mathbb Z/2)^2\) | \(\mathbb Z^{354}\) |
| 13 | \(\mathbb Z^{233}\) | \(\mathbb Z^{525}\) |
| 14 | \(\mathbb Z^{440}\oplus(\mathbb Z/2)^6\) | \(\mathbb Z^{789}\) |
| 15 | \(\mathbb Z^{851}\oplus(\mathbb Z/2)^9\) | \(\mathbb Z^{1214}\) |
| 16 | \(\mathbb Z^{1454}\oplus(\mathbb Z/2)^{28}\) | \(\mathbb Z^{1874}\) |
| 17 | \(\mathbb Z^{2621}\oplus(\mathbb Z/2)^{30}\) | \(\mathbb Z^{2900}\) |

### 5.2 The case \(a=18\): explicit cycles and a pairing witness

**PROVED construction; COMPUTER-ASSISTED finite certificate.**

A word \(w\) with eighteen letters \(a\) and four letters \(b\) colours a path on 22 vertices. Each subset of its 21 edges determines the multiset partition into connected components.

This is a rank-preserving map from the Boolean lattice on 21 edges into \(V_{(18,4)}\). Push forward its oriented proper-part fundamental cycle. The result is an integral 19-cycle
\[
z_w=\sum_{\sigma\in S_{21}}\operatorname{sgn}(\sigma)
[p_{\sigma,1}<\cdots<p_{\sigma,20}].
\tag{5}
\]

To evaluate these cycles, use top-dimensional comb chains: merge an initial unordered pair, then successively absorb the remaining letters.

The coefficients in (5) can be computed without enumerating \(21!\) permutations. A path-edge prefix produces a comb partition exactly when its edges form an interval. If \(D_{\ell,r}\) denotes the signed count for the vertex interval \([\ell,r]\), of length \(m\), then
\[
D_{\ell,r}=
\begin{cases}
0,&\text{its colour counts do not match the target prefix},\\
1,&m=2\text{ and the counts match},\\
(-1)^{m-2}D_{\ell+1,r}+D_{\ell,r-1},
  &m\ge3\text{ and the counts match}.
\end{cases}
\tag{6}
\]
Adding the leftmost edge creates \(m-2\) inversions in the edge ordering; adding the rightmost creates none. This proves the recurrence.

I evaluated 250 path cycles on 250 comb chains. The certificate contains a \(110\times110\) minor with
\[
\det M\equiv4356\pmod{1000003}.
\tag{7}
\]
A separate verifier recomputed every matrix entry recursively and checked the minor. It also checked the coefficient rule against **50,400** explicitly enumerated edge permutations in the smaller \((4,4)\) case.

Therefore these cycles have rank at least 110 over \(\mathbb Q\):
\[
\beta_{19}(X_{(18,4)};\mathbb Q)\ge110.
\]
There are no 20-dimensional chains, so their independence as cycles is also independence in homology.

The source-row identity below gives
\[
\nu(18,4)=-72.
\]
If homology were concentrated in degree 19, its top rank would be 72, a contradiction. In fact,
\[
\sum_{i<19}\beta_i(X_{(18,4)};\mathbb Q)\ge38.
\]

**Limitation:** I did not complete the full integral homology of \((18,4)\). The cycle certificate proves the required rational obstruction without it.

### 5.3 The source fourth-row identity used

The input is the established identity for
\[
F_4(x)=\sum_{a\ge0}\nu(a,4)x^a,
\]
from ANS-119, equation (17), lines 312–333, accepted in ANS-167, Document 2.

This is the **source** function, with reduced degrees \(52/57\). It is not the scalar \(m(a,4)\) function of degrees \(103/108\).

Set
\[
J(z)=1-5z-16z^2+7z^3+17z^4-8z^5-2z^6+z^7
\]
and
\[
B(x)=(1-x)(1+x)^4(1+x^4)
(1-x^2-x^4)^2(1-3x^4-x^8+x^{12}).
\]
Then
\[
F_4(x)=\frac{P(x)}{B(x)J(x^4)},
\tag{8}
\]
where the coefficients of \(P\), in ascending order, are
```text
[0,1,0,-4,-1,-2,1,29,10,-54,-10,29,-21,
 71,24,-180,-53,312,60,-358,140,56,-165,211,
 83,-395,-205,494,21,-194,41,-92,103,189,87,
 -202,-86,76,10,33,-50,-41,-13,27,32,-5,
 -3,-6,0,2,1,0,-1]
```

I use the previously refereed universal identity (8) as an input; I do not claim to have re-proved its universal certificate in this task.

### 5.4 Wrong sign for every \(a\ge19\)

**PROVED, with exact rational certificate checks.**

Put
\[
h_a=(-1)^a\nu(a,4),\qquad H(y)=F_4(-y).
\]
I prove
\[
\boxed{h_a>0\qquad(a\ge19).}
\tag{9}
\]

The seven roots of \(J\) lie in the following disjoint rational intervals:
\[
\begin{gathered}
(-2.693,-2.692),\quad(-0.798,-0.797),\quad(-0.483,-0.482),\\
\left(\frac{141312132607}{10^{12}},
      \frac{141312132608}{10^{12}}\right),\\
(1.431,1.433),\quad(1.937,1.938),\quad(2.461,2.463).
\end{gathered}
\tag{10}
\]
Exact endpoint evaluation gives a sign change in each interval. Since \(J\) has degree seven, these account for all its roots, which are simple. Let \(\rho\) be the root in the fourth interval. In particular,
\[
0<\rho<\frac17.
\]

Define the unique polynomial of degree below 28
\[
A(x)\equiv P(x)B(x)^{-1}\pmod{J(x^4)}
\]
and write
\[
A(x)=\sum_{r=0}^3x^rA_r(x^4).
\]
The four grouped dominant-pole amplitudes for \(H\) are
\[
c_r=-\frac{(-1)^rA_r(\rho)}{\rho J'(\rho)}.
\tag{11}
\]

Exact rational interval arithmetic gives
\[
\begin{array}{c|c}
r&c_r\\ \hline
0&(0.2649,0.2650)\\
1&(0.4630,0.4631)\\
2&(0.7342,0.7343)\\
3&(1.2704,1.2706)
\end{array}
\]
so every \(c_r>1/10\). The certificate verifies the polynomial congruence defining \(A\) and all these enclosures.

Choose \(R=2/3\). The only poles of \(H\) inside \(|y|=R\) are the four roots of \(y^4=\rho\). Indeed, the other roots of \(J\) have modulus greater than \(R^4\), while
\[
1-R^2-R^4>0,\qquad
1-3R^4-R^8-R^{12}>0
\]
exclude zeros of the remaining nontrivial factors throughout this disk.

On \(|y|=R\), the root intervals (10), the factorization of the denominator, and the bound \(\sum_i|P_i|R^i\) give, by exact rational arithmetic,
\[
|H(y)|<10^8.
\tag{12}
\]

Moving the coefficient contour past the four dominant poles yields, for \(a=4k+r\),
\[
h_{4k+r}=c_r\rho^{-k}+E_{4k+r},
\qquad
|E_{4k+r}|<10^8R^{-4k-r}.
\tag{13}
\]
For \(k\ge100\), the dominant term exceeds this error because
\[
\frac1{10}\left(\frac23\right)^3
\left(\frac{112}{81}\right)^{100}>10^8,
\qquad
\frac{R^4}{\rho}>\frac{112}{81}.
\tag{14}
\]
Thus \(h_a>0\) for every \(a\ge400\).

The remaining **381 coefficients**, \(19\le a\le399\), were checked exactly using \(Q(x)F_4(x)=P(x)\), where \(Q=BJ(x^4)\) and \(Q_0=1\):
\[
\nu(a,4)=P_a-\sum_{j=1}^{\min(a,57)}Q_j\nu(a-j,4).
\tag{15}
\]
Every required sign is positive after multiplication by \((-1)^a\). For example,
\[
\nu(19,4)=-698,\qquad
\nu(20,4)=1470,\qquad
\nu(21,4)=-4105.
\]

A separate verifier using only rational arithmetic replayed the polynomial identity, root isolations, amplitude bounds, contour bound, and all 381 finite signs. This proves (9).

Finally, \(X_{(a,4)}\) has dimension \(a+1\). Rational homology concentrated there would imply
\[
(-1)^{a+1}\nu(a,4)=\beta_{a+1}\ge0.
\]
Equation (9) gives the opposite strict sign. Hence rational non-top homology exists for every \(a\ge19\).

Together with §§5.1–5.2, this completes the theorem.

## 6. What propagates unconditionally, and what remains missing

### Local obstruction propagation — PROVED

Suppose \(\mu\) is contained coordinatewise in \(\lambda\), allowing additional colours. Let \(E\) be the multiset of extra singleton elements, and put
\[
t=\{\mu\}\uplus E.
\]
Then
\[
[\hat0,t]\cong V_\mu.
\tag{16}
\]
The proof is the singleton-cancellation argument used for (2), repeated for every extra singleton.

If \(\lambda\ne\mu\), extend \(t\) to a saturated chain ending at a coatom. The link of that entire chain in \(X_\lambda\) is \(X_\mu\): all intervening open intervals are empty, leaving only \((\hat0,t)\).

Consequently:

> If \(X_\mu\) has non-top homology over a field, every containing \(X_\lambda\) fails the corresponding Cohen–Macaulay link condition.

Using the three integral base computations, every shape containing one of
\[
(4,4),\qquad(4,2,2),\qquad(2,2,2,2)
\tag{17}
\]
is therefore non-Cohen–Macaulay over \(\mathbb F_2\).

This is an infinite-family theorem about **links**, not global homology. The known example
\[
X_{(4,4,1)}\simeq\bigvee^{70}S^6
\]
shows why the distinction is essential: it has a bad link \(X_{(4,4)}\), while its global homology is clean.

### The finite obstruction basis — PROVED combinatorial reduction

For at least two parts, all at least two, every shape outside the proposed positive list contains one of the three shapes in (17):

- With two parts, being outside the list means both parts are at least four.
- With three parts, it means some part is at least four.
- With at least four parts, it contains \((2,2,2,2)\).

Thus these are the three minimal integral obstruction shapes needed by a monotonicity proof. The additional base \((5,4)\) is useful as the first rational obstruction, but is not minimal for containment.

### Exact remaining gap

I have **not** proved that global non-cleanliness is monotone under:

1. increasing any existing multiplicity while keeping all multiplicities at least two;
2. appending a new colour of multiplicity two.

These two operations would suffice: larger new multiplicities can be obtained by subsequent increments.

For the coatom approach, one sufficient missing statement would be that, whenever the smaller shape is non-clean, an inclusion
\[
i_j:\widetilde H_j(L)\longrightarrow\widetilde H_j(D)
\]
fails to be an isomorphism in a degree \(j\le d_\lambda-2\). Equation (1) would then give a non-top group in degree \(j\) or \(j+1\).

No such universal statement is established here. In particular, proving only that the kernel is nonzero cannot work for appending a double colour: §4.5 gives explicit counterexamples to that proposed sufficient condition.

Accordingly:

| Assertion | Status |
|---|---|
| The positive half of \(K'\) | **Established**, with the stated existing and finite computer-assisted inputs |
| \(K'\) for \(n\le10\) | **COMPUTER-ASSISTED** |
| All \((a,4)\), \(a\ge4\), are non-clean | **PROVED with COMPUTER-ASSISTED inputs** |
| Bad links propagate from the three minimal bases | **PROVED** |
| General global monotonicity | **Unproved** |
| The negative half of \(K'\) in all remaining families | **CONJECTURE** |

## 7. Computational method, verification, and artifacts

### Integral computation

The implementation was written from the definitions. It enumerates vector-multiset partitions by binary merges and computes the order by transitive closure.

For larger complexes it uses a filtered cone construction:

1. Maintain an augmented free chain complex for the vertices already processed.
2. When adding \(x\), take a copy \(sg\) of every generator below \(x\), with
   \[
   \partial(sg)=g-s(\partial g).
   \]
3. Cancel unit incidences only between generators newly labelled by \(x\).
4. After all vertices have been processed, perform further integral unit cancellations and Smith-reduce the residual matrices.

**PROVED justification.** Adding \(x\) attaches a cone on its lower order complex. The displayed differential is the algebraic mapping cone of its inclusion. Unit cancellations are integral chain-homotopy equivalences. Restricting the intermediate cancellations to a common label preserves every lower-ideal subcomplex, so induction justifies subsequent cone attachments.

For residual boundary ranks \(r_i\),
\[
\operatorname{rank}\widetilde H_i
=\operatorname{rank}C_i-r_i-r_{i+1}.
\]
The nonunit Smith factors of \(\partial_{i+1}\) give the torsion of \(\widetilde H_i\), because
\[
0\to\widetilde H_i
\to C_i/\operatorname{im}\partial_{i+1}
\to\operatorname{im}\partial_i\to0
\]
has a free right-hand group.

This construction is related to the resolution method described in Krstic’s manuscript. The implementation is independent; I do not claim the conceptual method is unrelated.

### Checks actually completed

- **300** seeded integer matrices compared against direct Smith normal forms.
- **14** small shapes compared against full simplicial boundary computations.
- **6,703** small-case order comparisons checked by independent packing.
- Four obstruction bases checked by direct boundary computation after beat deletions.
- Four three-colour homologies recomputed with reversed orders within each rank and boundary-square checks at every stage.
- Four fundamental-group certificates independently replayed.
- **52** full proper-part integral homologies completed.
- **15** coatom-deletion integral homologies completed.
- **306** comparisons with the supplied finite-field data, with zero disagreements.
- The fourth-row sign certificate and the \((18,4)\) cycle-pairing certificate independently replayed.

### Retained files

All files listed here are in the supplied working folder.

| Files | Purpose |
|---|---|
| `homology185.py`, `validate185.py` | Poset construction, integral homology, direct checks |
| `all_n10_verified185.json` | Complete \(n\le10\) integral results |
| `direct_recheck185.jsonl` | Direct computations for the four obstruction bases |
| `pi1_*.json`, `replay_pi1_185.py`, `pi1_replay185.json` | Three-colour fundamental-group certificates and replay |
| `alternate_order185.json` | Independent-order recomputations of the four positive cases |
| `deletion185.py`, `deletion185.json`, `new_colour_deletions185.json` | Attachment experiments and exact deletion homology |
| `row4_185.jsonl`, `row4_large185.jsonl` | Completed fourth-row integral homology through \(a=17\) |
| `row4_sign185.py`, `verify_row4_sign185.py`, `row4_sign_certificate185.json` | Universal fourth-row sign proof |
| `top_cycles185.py`, `verify_top_cycles185.py`, `top_cycles_18_4_185.json` | Explicit cycle evaluations and the nonzero minor |
| `summarize185.py`, `summary185.json` | Coverage, comparisons, and artifact hashes |

Representative verification commands are:
```sh
python3 validate185.py
python3 replay_pi1_185.py
python3 verify_row4_sign185.py
python3 verify_top_cycles185.py
python3 summarize185.py
```

The largest completed full-homology run took approximately **602 seconds**. The largest recorded peak resident memory among completed runs was **1,488,977,920 bytes**.

Some slower attempts were interrupted. In particular, the full integral and finite-field calculations for \((18,4)\) were stopped once the explicit cycle certificate supplied the required obstruction; neither unfinished calculation contributes a claimed homology value. The initial `nice` request was refused, and subsequent computations ran without it. No Lean or outward write was performed.

### Sources and scope of attribution

I inspected the requested ANS-183 and ANS-184, the public README, Krstic’s supplied manuscript and `betti.json`, and the relevant existing results ANS-150/159, ANS-171/181, and ANS-119/167. The public repository revision inspected was `58471d71b716f71204cb32ee3c9e47794d22113d`.

While finishing, I also inspected the contemporaneous ANS-186 comparison and double-detachment framework. It is not an input to the proofs or certificates above.

Exploratory web searches used combinations of “multiset partitions,” “homology,” “propagation,” “torsion,” “retraction,” and “Krstic,” together with arXiv and repository-specific queries. No theorem from those search results is used here. No novelty claim is made.

**Final verification completed at 2026-12-13 21:44:24 JST.**