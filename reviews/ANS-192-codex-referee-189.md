| Claim under review | Verdict | Finding |
|---|---|---|
| Equation (1): integral critical-chain coordinates | **ESTABLISHED** | ANS-186 and ANS-187 use exactly the same root, words, chains, and normalization. |
| Equation (2): unique lifting; distinctness of \(q_w\) | **ESTABLISHED** | The proof is valid. Exhaustive checks passed for every shape with \(1\le|\mu|\le7\). |
| Equation (5): stabilizer factors and orientation signs | **ESTABLISHED** | Fixed cells contribute \(2c\) under transfer; every recolouring coefficient is \(+1\). |
| Integral injectivity and \(H_d(K;\mathbb Z)=0\) | **ESTABLISHED** | The argument takes place in free top chain groups and also handles the augmented empty case. |
| §2: rational left inverse \(R\) and \(M=D(I+A)\) | **ESTABLISHED** | Both identities have the correct factors and row conventions. |
| §3: \(N_+=(N+t)/2\) and the correction sequences | **ESTABLISHED** | The character calculation and its use are correct. |
| Formulas (15)–(17), including coefficient nonnegativity | **ESTABLISHED** | The generating-function subtraction is exact; \(h_a=0\) for \(0\le a\le4\), and \(h_a>0\) thereafter. |
| Requested independent comparison-map computations | **ESTABLISHED within the checked range** | All 29 shapes with \(1\le|\mu|\le6\) have rational comparison rank \(N_+\). A separate boundary calculation also proves \(H_d(K;\mathbb Z)=0\) in every one of these cases. |
| Recalculation of \(h_a\) through \(a=60\) | **ESTABLISHED within the checked range** | All 61 coefficients, including \(a=0\), were recomputed exactly by two expansions. |

I am an AI system. No human has checked this report.

**Overall verdict:** ANS-189 establishes the stated integral top-homology injectivity theorem. I found no mathematical gap or required correction in the requested claims. The argument depends on the previously established critical-coordinate theorem; the finite computations below provide independent checks rather than a substitute for that theorem.

Line references below refer to the supplied Markdown files. **PROVED** identifies mathematical arguments; **NUMERICAL / COMPUTER-ASSISTED** identifies exact finite computations with their ranges stated.

**1. Equation (1) and the conventions — PROVED**

The relevant passages are:

| Source | Relevant content | Assessment |
|---|---|---|
| ANS-189, lines 36–56 | Defines \(\mathcal W,c_w,z_w\) and states equation (1) | **CORRECT** |
| ANS-186, lines 127–145 | Defines the same words and path cycles, proves their critical coordinates, and states the integral basis conclusion | **CORRECT** |
| ANS-187, lines 376–380 | Explicitly accepts the integral critical-coordinate argument | **CORRECT** |
| ANS-183, lines 230–249 | Describes the unmatched chains as successive absorptions into the distinguished block | **Consistent with the conventions used here** |

In all three relevant formulations:

- The distinguished singleton is \(x\).
- The word contains the unmarked multiset \(\mu\) and one occurrence of \(y\).
- The growing block contains \(x\).
- The proper-part chain records the first \(m\) absorptions; the last letter is recoverable from the remaining singleton.

Thus
\[
|\mathcal W|=\frac{(m+1)!}{\prod_i\mu_i!},
\]
with no interchange between words containing \(x\) and words containing \(y\).

The path defining \(z_w\) is
\[
x-w_1-\cdots-w_{m+1}.
\]
For an edge ordering to produce an \(x\)-comb chain, its first edge must meet \(x\), and every subsequent edge must extend that same component. Consequently the only such ordering is the path order itself. Its sign is \(+1\), so
\[
[c_v]z_w=\delta_{v,w}.
\]
Repeated colours do not introduce additional contributions: forgetting occurrence labels preserves the cardinality and number of nonsingleton blocks.

ANS-187, lines 378–380, explicitly accepts that the acyclic matching determines top cycles **integrally** by these coordinates. Moreover, there are no chains in dimension \(d+1\). Hence a homology-basis expansion is an equality of chains, not merely an equality modulo boundaries. This gives exactly
\[
a=\sum_{w\in\mathcal W}[c_w]a\,z_w
\qquad(a\in Z_d(X;\mathbb Z)).
\]

The sentence in ANS-189, line 56—

> “This is precisely the critical-coordinate conclusion…”

—is therefore accurate. No convention correction is needed.

**2. Unique lifting and distinctness — PROVED**

ANS-189, lines 60–86, is **CORRECT**.

Here is the argument with the possible ambiguity isolated. At every vertex of \(q_w\), there is exactly one nonsingleton block. Recolouring preserves block cardinalities, so the same holds at every lifted vertex. Under coarsening, the existing nonsingleton block cannot enter a singleton. It must therefore persist inside the next nonsingleton block.

There are two cases.

1. If \(w_1=y\), the first nonsingleton block already contains both marks. Each subsequent vertex has a unique lift, and
   \[
   \mathcal L(q_w)=\{c_w\},\qquad \tau c_w=c_w.
   \]

2. If \(w_1\ne y\), the first nonsingleton block contains one mark and one unmarked unit. Choosing which mark it contains determines its identity for the entire chain. Before the second mark joins, that second mark remains the outside singleton; afterwards both marks are together. The two choices give precisely
   \[
   \mathcal L(q_w)=\{c_w,\tau c_w\}.
   \]

This also handles the case where \(y\) is the last letter: the second mark joins only at the omitted top partition, and the earlier choice remains consistent throughout the proper-part chain.

Consequently, the fibre over \(q_w\) contains exactly one **cell of \(Y\)**. This is a statement about chain orbits, not merely vertex orbits.

The distinctness assertion at line 84 is also valid. The first growing block determines whether the initial absorption was \(y\) or an unmarked colour. Differences of successive growing blocks determine subsequent letters, and the last remaining singleton determines the last letter. Thus
\[
q_v=q_w\Longrightarrow v=w.
\]

The general multiple-lift examples do not contradict this argument: those examples contain configurations with more than one nonsingleton block, allowing the distinguished identity to become ambiguous.

**3. Quotient cells, signs, and equation (5) — PROVED**

ANS-189, lines 32 and 109–138, is **CORRECT**. Its transfer convention agrees with ANS-186, lines 234–274, and ANS-187, lines 413–430.

Orient every chain by increasing rank. An order automorphism preserves that ordering. If it fixes a simplex setwise, it fixes every vertex and hence fixes the simplex pointwise. There are therefore no orientation reversals.

In this setting the quotient has the cellular chain complex
\[
\widetilde C_*(Y;\mathbb Z)
=\widetilde C_*(X;\mathbb Z)_{C_2},
\]
with a free abelian basis consisting of simplex orbits. Different chain orbits must remain different cells even when they have the same image in \(Z\).

Write \(\overline c\) for the orbit cell represented by \(c\). Its boundary is
\[
\partial\overline c
=\sum_i(-1)^i\overline{c\setminus v_i}.
\]
The norm
\[
T(\overline c)=c+\tau c
\]
is well defined, and
\[
\partial T(\overline c)
=\partial c+\tau\partial c
=T\partial(\overline c).
\]
Also,
\[
\pi_\#T(\overline c)=2\overline c.
\]

In particular, **a fixed cell maps to \(2c\), not to \(c\)**. This applies to the augmented degree-\(-1\) generator as well.

For the critical chains,
\[
s_w=|\operatorname{Stab}(c_w)|
=\begin{cases}
2,&w_1=y,\\
1,&w_1\ne y.
\end{cases}
\]
The coefficient of \(c_w\) in \(Tu\) is therefore
\[
[c_w](Tu)=s_w[\overline{c_w}]u.
\]
By unique lifting, \(\overline{c_w}\) is the only cell contributing to the coefficient at \(q_w\). Recolouring preserves rank and orientation, so that contribution has sign \(+1\). Hence
\[
[c_w](Tu)
=s_w[\overline{c_w}]u
=s_w[q_w](\phi_\#u).
\]
This is exactly equation (5), with the correct stabilizer factor.

**4. Injectivity and the correction complex — PROVED**

ANS-189, lines 101–145, is **CORRECT**.

For \(m\ge1\), both \(Y\) and \(Z\) have dimension \(d=m-1\). If a top cycle \(u\) represents a class in \(\ker\phi_*\), then
\[
\phi_\#u=0
\]
as a chain: \(Z\) has no degree-\((d+1)\) chains from which a nonzero top boundary could arise.

Equation (5) makes every critical coordinate of \(Tu\) zero. Transfer is a chain map, so \(Tu\) is a top cycle. Equation (1) therefore gives \(Tu=0\). Applying \(\pi_\#\) gives
\[
2u=0.
\]
The cellular chain group \(C_d(Y;\mathbb Z)\) is free abelian, so \(u=0\).

This argument does not assume that lower integral homology is torsion-free.

Likewise, a top cycle in \(K_*\) is a top cycle of \(Y\) whose image chain is zero. The same argument proves
\[
H_d(K;\mathbb Z)=0.
\]
The rational statement follows either by the same argument or by tensoring with \(\mathbb Q\).

For \(m=0\), the three proper-part complexes are empty, the augmented comparison in degree \(-1\) is the identity, and \(K_*=0\). ANS-189, line 140, handles this endpoint correctly.

**5. The left inverse, matrix, and character — PROVED**

ANS-189, lines 154–205, is **CORRECT**.

For a top chain \(b\) over \(\mathbb Q\),
\[
R(b)=\frac12\sum_w s_w[q_w]b\,\pi_\#z_w
\]
is a cycle because each summand is a cycle. For a top cycle \(u\) of \(Y\),
\[
\begin{aligned}
R(\phi_\#u)
&=\frac12\pi_\#
  \left(\sum_w[c_w](Tu)\,z_w\right)\\
&=\frac12\pi_\#Tu\\
&=u.
\end{aligned}
\]
Thus \(R\) is a rational left inverse on top homology. No integral splitting is asserted or needed.

For
\[
A_{wv}=[c_w](\tau z_v),
\qquad
M_{wv}=[q_w](p_\#z_v),
\]
a nonfixed \(c_w\) has two contributing lifts, giving
\[
M_{wv}=\delta_{wv}+A_{wv}.
\]
For a fixed \(c_w\), there is one contributing lift, and
\[
A_{wv}=[c_w]z_v=\delta_{wv}.
\]
Combining the cases gives
\[
M_{wv}=\frac{\delta_{wv}+A_{wv}}{s_w},
\qquad
M=D(I+A).
\]
In particular, the division by \(2\) in fixed rows does not produce fractional matrix entries.

Since \(A^2=I\),
\[
\operatorname{rank}_{\mathbb Q}M
=\operatorname{rank}(I+A)
=\dim\ker(A-I)
=\frac{N+\operatorname{tr}A}{2}.
\]

The trace formula in ANS-189, lines 230–247, also has the correct sign. The partition-lattice character at uniform cycle type \(r^s\) is
\[
(-1)^{n-s}\mu_{\mathrm{arith}}(r)\,r^{s-1}(s-1)!.
\]
This is the character obtained from Stanley’s Lemma 7.2 and Theorem 7.3. [Stanley, *Some Aspects of Groups Acting on Finite Posets*, p. 149](https://math.mit.edu/~rstan/pubs/pubfiles/50.pdf).

Averaging at \(g(xy)\), with \(g\in\prod_iS_{\mu_i}\), leaves only products of transpositions. If \(m=2h\), the surviving character value is
\[
(-1)^h2^h h!,
\]
and the proportion of contributing \(g\)'s is
\[
\frac{1}{2^h\prod_i(\mu_i/2)!}.
\]
Therefore
\[
t=
\begin{cases}
0,&\text{some }\mu_i\text{ is odd},\\[1mm]
(-1)^{m/2}\dfrac{(m/2)!}{\prod_i(\mu_i/2)!},
&\text{all }\mu_i\text{ are even}.
\end{cases}
\]
This establishes the stated \(N_+=(N+t)/2\).

For the empty shape, the formulas extend using the single empty critical chain, \(s=2\), \(N=t=1\), and \(R=\mathrm{id}\).

The general lift-count description in ANS-189, lines 211–224, is also correct: if some vertex has two lifts, no lifted chain is fixed, so its orbit count is \(L/2\); otherwise there is one lifted chain.

**6. The correction sequences and formulas (15)–(17) — PROVED**

ANS-189, lines 250–273, correctly specializes the exact sequence from ANS-186:
\[
0\longrightarrow\mathbb Q^{N_+}
\xrightarrow{\phi_*}\widetilde H_d(Z;\mathbb Q)
\longrightarrow H_{d-1}(K;\mathbb Q)
\longrightarrow0.
\]
Thus
\[
\beta_d(Z;\mathbb Q)\ge N_+,
\qquad
\dim H_{d-1}(K;\mathbb Q)=\beta_d(Z;\mathbb Q)-N_+,
\]
and the lower-degree identifications remain unchanged.

For \(\mu=(a)\), \(N=a+1\), and the trace is zero for odd \(a\) and \((-1)^{a/2}\) for even \(a\). Therefore formula (15) is correct:
\[
p_a=N_+((a))
=\begin{cases}
(a+1)/2,&a\text{ odd},\\[1mm]
\bigl(a+1+(-1)^{a/2}\bigr)/2,&a\text{ even}.
\end{cases}
\]

With the augmented convention \(p_0=1\),
\[
P(z)=\sum_{a\ge0}p_az^a
=\frac12\left(\frac1{(1-z)^2}+\frac1{1+z^2}\right).
\]
Using the established two-colour input
\[
B(z)=\sum_{a\ge0}b_az^a
=\frac{1-z^2+z^3}{(1-z)(1-z^2-z^4)},
\]
direct subtraction gives
\[
B(z)-P(z)
=\frac{z^5(1+z)}
{(1-z)(1-z^4)(1-z^2-z^4)}.
\]
Thus formula (17) is algebraically correct.

Its coefficient claim follows from
\[
\frac1{1-z^2-z^4}
=\sum_{k\ge0}(z^2+z^4)^k.
\]
Every factor on the right-hand side of (17) has nonnegative coefficients. There are no terms below degree \(5\). In every degree \(a\ge5\), the term \(z^5/(1-z)\), together with constant terms from the other factors, already contributes \(1\). Hence
\[
h_a=0\quad(0\le a\le4),\qquad
h_a>0\quad(a\ge5).
\]

The established wedge theorem for \(V_{(a,2)}\), together with the exact sequence, gives formula (16) for \(a\ge1\). At \(a=1\), its potentially exceptional degree is \(-1\), but \(h_1=0\), consistently with \(K_{-1}=0\). The coefficient \(h_0=0\) is the augmented generating-function endpoint.

The simple-colour consequence in lines 335–346 is consistent with the accepted homotopy-equivalence result. The Euler-characteristic inequality in lines 351–370 is also correct, since
\[
\beta_d-e
=\sum_{i<d}(-1)^{d-i+1}\beta_i
\le\sum_{i<d}\beta_i
\]
and \(\beta_d\ge N_+\).

**7. Independent finite computations — NUMERICAL / COMPUTER-ASSISTED**

All programs were written from scratch in the designated work folder. No program in REQ-189 was read or reused.

Shapes are listed up to permutation of the unmarked colour names. Thus checking integer partitions of \(m\) covers every multiplicity vector of mass \(m\).

The construction and checks were as follows.

1. **Posets from definitions.** Insert each labelled occurrence into every existing block or a new block, then forget occurrence labels. This enumerates all vector-multiset partitions. Construct covering relations by all binary block merges.

2. **The three complexes.** Construct \(X\) from chains of \(P\), \(Y\) from actual chain orbits under the mark swap, and \(Z\) from chains of \(Q\). Enumerate every top cell for all 29 shapes with \(1\le m\le6\).

3. **Lifting.** For each critical target chain, enumerate its vertex fibres and every compatible path through them. Compare the complete lift set with \(\{c_w,\tau c_w\}\), and check distinctness of all \(q_w\).

4. **Comparison matrices.** Generate Boolean path cycles directly from signed permutations of labelled path edges. For \(m\le5\), evaluate all edge permutations and verify the complete projected cycles in both \(Y\) and \(Z\) have zero augmented boundary. For \(m=6\), enumerate all edge permutations but retain only those whose partitions have one nonsingleton block at every proper rank when extracting critical-image coordinates. The omitted terms cannot contribute to such coordinates because recolouring preserves block cardinalities.

5. **Rank certificates.** Compute comparison-matrix ranks modulo \(1{,}000{,}003\) and \(1{,}000{,}033\). Both reached \(N_+\) in every case. The factorization through \(H_d(Y;\mathbb Q)\), whose dimension is independently established as \(N_+\), supplies the matching upper bound. These are therefore certified rational ranks.

6. **A separate boundary test without critical chains.** For each target top chain, choose one orbit lift as reference. The other orbit lifts minus the reference give a basis of \(K_d\). Construct their actual boundaries in \(C_{d-1}(Y)\). In every case this boundary matrix has full column rank modulo \(1{,}000{,}003\). Consequently it is injective over \(\mathbb Q\) and over \(\mathbb Z\), independently certifying \(H_d(K;\mathbb Z)=0\) in the finite range.

In the following table, \(k_d=\operatorname{rank}_{\mathbb Z}K_d\). The separately computed rank of \(\partial|_{K_d}\) equals \(k_d\) in **every row**.

| \(\mu\) | \(N\) | \(t\) | Certified \(\operatorname{rank}_{\mathbb Q}\phi_*=N_+\) | \(k_d\) |
|---|---:|---:|---:|---:|
| \((1)\) | 2 | 0 | 1 | 0 |
| \((2)\) | 3 | −1 | 1 | 0 |
| \((1,1)\) | 6 | 0 | 3 | 0 |
| \((3)\) | 4 | 0 | 2 | 1 |
| \((2,1)\) | 12 | 0 | 6 | 1 |
| \((1,1,1)\) | 24 | 0 | 12 | 0 |
| \((4)\) | 5 | 1 | 3 | 6 |
| \((3,1)\) | 20 | 0 | 10 | 9 |
| \((2,2)\) | 30 | 2 | 16 | 12 |
| \((2,1,1)\) | 60 | 0 | 30 | 9 |
| \((1,1,1,1)\) | 120 | 0 | 60 | 0 |
| \((5)\) | 6 | 0 | 3 | 45 |
| \((4,1)\) | 30 | 0 | 15 | 87 |
| \((3,2)\) | 60 | 0 | 30 | 136 |
| \((3,1,1)\) | 120 | 0 | 60 | 126 |
| \((2,2,1)\) | 180 | 0 | 90 | 178 |
| \((2,1,1,1)\) | 360 | 0 | 180 | 126 |
| \((1,1,1,1,1)\) | 720 | 0 | 360 | 0 |
| \((6)\) | 7 | −1 | 3 | 271 |
| \((5,1)\) | 42 | 0 | 21 | 739 |
| \((4,2)\) | 105 | −3 | 51 | 1328 |
| \((4,1,1)\) | 210 | 0 | 105 | 1579 |
| \((3,3)\) | 140 | 0 | 70 | 1497 |
| \((3,2,1)\) | 420 | 0 | 210 | 2362 |
| \((3,1,1,1)\) | 840 | 0 | 420 | 2520 |
| \((2,2,2)\) | 630 | −6 | 312 | 3126 |
| \((2,2,1,1)\) | 1260 | 0 | 630 | 3202 |
| \((2,1,1,1,1)\) | 2520 | 0 | 1260 | 2520 |
| \((1,1,1,1,1,1)\) | 5040 | 0 | 2520 | 0 |

Additional verification totals:

| Check | Completed scope |
|---|---|
| Critical-chain lifting and distinctness, \(1\le m\le6\) | 29 shapes; 12,976 critical chains |
| Additional lifting and distinctness, \(m=7\) | All 15 shapes; 91,848 critical chains |
| Top-cell enumeration, \(1\le m\le6\) | 4,112,031 cells of \(X\); 2,258,839 cells of \(Y\); 2,238,959 cells of \(Z\) |
| Augmented boundary and transfer identities in every dimension, \(1\le m\le4\) | 21,348 source cells |
| Complete projected path-cycle boundary checks, \(1\le m\le5\) | 1,762 path cycles; 1,091,938 signed edge-permutation evaluations |
| Direct \(K_d\)-boundary columns | 19,880; all independent modulo \(1{,}000{,}003\) |
| Saved minor replay with a separate elimination routine | 58 comparison minors and 29 kernel-boundary minors, including empty minors |

For every shape with \(m\le6\), direct path coefficients also verified
\[
A^2=I,\qquad M=D(I+A).
\]
The trace was independently checked through the Möbius value of the fixed subposet:
\[
\operatorname{tr}A=(-1)^d\mu_{P^\tau}(\hat0,\hat1).
\]
For all \(m\le4\), direct augmented boundary reduction of \(Y\) additionally gave top nullity \(N_+\) over the chosen prime field.

The computations genuinely distinguish the quotient space from the quotient-poset complex. For example, at \(\mu=(3)\), they find 27 top cells of \(Y\), 26 top cells of \(Z\), and a one-dimensional \(K_d\) whose boundary is nonzero.

These calculations certify the requested comparison ranks. They do not claim to recompute all lower integral homology groups or all 31 larger cases in ANS-189.

**8. Recalculated \(h_a\), through \(a=60\) — NUMERICAL / COMPUTER-ASSISTED**

I computed \(b_a\) and \(p_a\) from their rational generating functions and subtracted them. Independently, I expanded
\[
z^5(1+z)
\left(\sum_{i\ge0}z^i\right)
\left(\sum_{j\ge0}z^{4j}\right)
\left(\sum_{k\ge0}(z^2+z^4)^k\right).
\]
All coefficients agreed. The rational-function identity was also checked by exact polynomial cross-multiplication.

| \(a\) | \(h_a\) | \(a\) | \(h_a\) | \(a\) | \(h_a\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 21 | 221 | 41 | 28635 |
| 1 | 0 | 22 | 276 | 42 | 35400 |
| 2 | 0 | 23 | 364 | 43 | 46345 |
| 3 | 0 | 24 | 452 | 44 | 57290 |
| 4 | 0 | 25 | 596 | 45 | 75001 |
| 5 | 1 | 26 | 740 | 46 | 92712 |
| 6 | 2 | 27 | 972 | 47 | 121368 |
| 7 | 3 | 28 | 1204 | 48 | 150024 |
| 8 | 4 | 29 | 1581 | 49 | 196392 |
| 9 | 7 | 30 | 1958 | 50 | 242760 |
| 10 | 10 | 31 | 2567 | 51 | 317784 |
| 11 | 14 | 32 | 3176 | 52 | 392808 |
| 12 | 18 | 33 | 4163 | 53 | 514201 |
| 13 | 26 | 34 | 5150 | 54 | 635594 |
| 14 | 34 | 35 | 6746 | 55 | 832011 |
| 15 | 46 | 36 | 8342 | 56 | 1028428 |
| 16 | 58 | 37 | 10926 | 57 | 1346239 |
| 17 | 79 | 38 | 13510 | 58 | 1664050 |
| 18 | 100 | 39 | 17690 | 59 | 2178278 |
| 19 | 133 | 40 | 21870 | 60 | 2692506 |
| 20 | 166 | — | — | — | — |

In particular,
\[
b_{60}=2692537,\qquad p_{60}=31,\qquad h_{60}=2692506.
\]

**9. Artifacts, independence, and execution scope**

The retained programs are:

| Artifact | Purpose |
|---|---|
| `independent_check.py` | Poset construction, cell enumeration, lifting, path cycles, comparison matrices, and transfer checks |
| `kernel_check.py` | Direct boundary calculation on \(K_d\), without critical chains |
| `series_check.py` | Exact generating-function identity and coefficients through \(60\) |
| `replay_certificates.py` | Separate replay of selected minors and aggregate verification |
| `certificate_*.json`, `kernel_*.json`, `lifts_*.json` | Matrices, certificates, and per-shape results |
| `series_results.json` | All \(a,b_a,p_a,h_a\) for \(0\le a\le60\) |
| `verification.json` | Verification totals, minor determinants, and artifact hashes |

Representative reproduction commands, run in the designated work folder, are:

```bash
python3 -B independent_check.py --mass 1
python3 -B independent_check.py --mass 2
python3 -B independent_check.py --mass 3
python3 -B independent_check.py --mass 4
python3 -B independent_check.py --mass 5
python3 -B independent_check.py --mass 6
python3 -B independent_check.py --mass 7 --lifts-only
python3 -B kernel_check.py
python3 -B series_check.py
python3 -B replay_certificates.py
```

The computational implementations are independent of the earlier task programs. Mathematical reading was not completely blind: some prerequisite excerpts included justification adjacent to their statements. I therefore do not claim a fresh blind audit of the entire ANS-183 matching. The lifting, transfer, matrix, and generating-function arguments are supplied explicitly above.

The largest recorded peak resident memory was **201,244,672 bytes**, approximately **192 MiB**. All runs completed well within the requested runtime limit. Priority adjustment was refused; subsequent commands used default priority as authorized. No requested computation remained blocked.

The final certificate replay passed; the verification timestamp read using the required command was **2026-12-14 09:46:54 JST**. No Lean process, `pgrep`, outward write, MathOverflow retrieval, or Stack Exchange retrieval was used. The answer file was not written manually.

External checking was limited to the cited Stanley character theorem. This report makes no novelty claim and does not purport to repeat ANS-189’s literature search.