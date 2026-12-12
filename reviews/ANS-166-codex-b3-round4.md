PROVED: integral surjectivity through \(a=13\), Lemma 2 for every \(k\le7\) and all \(l\), and a stabilization theorem for largest-coordinate blocks; OPEN: unrestricted \(A_x\twoheadrightarrow\ker B_x\). The round-3 unitriangular-minor conjecture is false at \(a=13\) in its specified bases.

## 1. Scope and notation

**PROVED BY HAND — notation and established inputs.** Write
\[
J(k,l)=\{(k,2),(l,1)\},\qquad
D(p,q,r)=\{(p,1),(q,1),(r,1)\},
\]
with red singletons supplying the ambient total, and put
\[
Q_{k,l}=L(J(k,l)),\qquad y_l=J(a-l,l).
\]
Triple entries are sorted. Triples with two entries equal to \(1\) have zero homology and are omitted.

All homology below has coefficients in \(\mathbb Z\). I use the established two-blue theorem, triple recursions, support-poset equivalence, and the dominant-regime puncture proved in round 3:
\[
Q_{k,l}\setminus\{J(k,l-1)\}\simeq *,
\qquad l\ge k,\quad (k,l)\ne(3,3).
\tag{1.1}
\]

**NUMERICAL, EXACT — principal new findings.**

- The reduced global map \(\partial_{\ge2}\) is onto through \(a=13\).
- At \(a=13\), its matrix is \(112\times284\).
- That matrix has **no signed unitriangular full-row minor in the original bases**.
- A unimodular change involving just two basis vectors of \(H_{12}(Q_{9,4})\) restores a complete triangular matching.
- Actual unions \(L(y_2)\cup L(y_3)\) behave differently from the direct sum of their homology groups; this distinction removes the tested \((2,3,r)\) obstruction for \(4\le r\le8\).

The mathematical results below distinguish hand arguments from their finite computational seeds.

## 2. PROVED BY HAND — the \(p\le1\) blocks and a stabilization theorem

### 2.1. The \(p=0,1\) blocks are uniformly onto

This is the established round-2 reduction, restated to separate it from the finite Morse-basis observations.

Let \(T_0\) and \(T_1\) denote the target summands indexed by triples whose minimum is respectively \(0\) and \(1\).

For the two-blue poset, the coatom residues give an integral isomorphism
\[
\rho_k:
\widetilde H_{k-1}(\bar V_{k,2})
\;\xrightarrow{\cong}\;
\bigoplus_{\substack{u\le v\\u+v=k}}
\widetilde H_{k-2}(L(u,v)).
\tag{2.1}
\]
This follows by removing the all-blue-containing coatoms: their complement is contractible, and the relative sequence identifies the map with the direct sum of residues.

Singleton cancellation identifies the \(y_0\)-map with (2.1). Therefore
\[
\widetilde H_{a-1}(Q_{a,0})\xrightarrow{\cong}T_0.
\tag{2.2}
\]
This source has no components outside \(T_0\).

For \(y_1=J(a-1,1)\), split its unique mixed pair. The resulting coatom \(c\) gives an isomorphism
\[
\alpha:
\widetilde H_{a-1}(Q_{a-1,1})
\xrightarrow{\cong}
\widetilde H_{a-2}(\bar V_{a-1,2}).
\tag{2.3}
\]
For \(z=D(1,q,r)\), \(q,r\ge2\), splitting its mixed pair similarly gives
\[
\beta_z:
\widetilde H_{a-2}(L(z))
\xrightarrow{\cong}
\widetilde H_{a-3}(L(q,r)).
\tag{2.4}
\]

Let \(w\) be the partition obtained from \(z\) by that split. The rank-two interval \((w,y_1)\) has exactly the intermediate elements \(c,z\). The coefficient of a chain ending at \(w\) in the boundary of a cycle consequently gives
\[
\beta_z\partial_{y_1,z}
=\pm\rho_{q,r}\alpha.
\tag{2.5}
\]
Projection of (2.1) onto the pairs \(q,r\ge2\) is split onto. Hence the \(y_1\)-map onto \(T_1\) is split onto. Any additional \(T_0\)-components can be corrected using \(y_0\).

Thus, for all parameters,
\[
\operatorname{coker}\partial
\cong\operatorname{coker}\partial_{\ge2}.
\tag{2.6}
\]
No assumption about concentration of the unresolved \(Q_{k,l}\) is needed to define or prove this cokernel reduction.

### 2.2. Largest-coordinate block stabilization

For \(k\ge4\), define
\[
E_{k,r}
=
\bigoplus_{\substack{2\le p\le q\\p+q=k}}
\widetilde H_{k+r-2}(L(p,q,r))
\]
and let
\[
\Phi_{k,r}:
\widetilde H_{k+r-1}(Q_{k,r})
\longrightarrow E_{k,r}
\tag{2.7}
\]
be the direct sum of the indicated coatom residues.

**Theorem.** For every \(k\ge4\) and \(r\ge k\), there are integral isomorphisms identifying \(\Phi_{k,r}\), up to signs, with \(\Phi_{k,r-1}\). In particular,
\[
\boxed{\operatorname{coker}\Phi_{k,r}
\cong\operatorname{coker}\Phi_{k,k-1}
\qquad(r\ge k-1).}
\tag{2.8}
\]

**Proof.** The residue
\[
s:\widetilde H_{k+r-1}(Q_{k,r})
\longrightarrow
\widetilde H_{k+r-2}(Q_{k,r-1})
\]
is an isomorphism by (1.1).

For \(p+q=k\), \(p\ge2\), we have \(q\le k-2\), so \(r\ge q+2\). The generic triple puncture therefore makes
\[
t_{p,q}:
\widetilde H_{k+r-2}(L(p,q,r))
\longrightarrow
\widetilde H_{k+r-3}(L(p,q,r-1))
\]
an isomorphism.

Set
\[
w=D(p,q,r-1),\quad z=D(p,q,r),\quad
c=J(k,r-1),\quad y=J(k,r).
\]
The rank-two interval \((w,y)\) has exactly \(z,c\) as intermediate elements:

- merging the two smaller blue blocks gives \(c\);
- adding the red singleton to the largest block gives \(z\);
- adding it to a smaller block leaves no single-blue block of red size \(r\);
- merging the largest block with a smaller one gives red size at least
  \(p+r-1\ge k+1\), exceeding the two-blue capacity \(k\).

The cycle relation at \(w\) gives
\[
t_{p,q}\operatorname{res}_{y,z}
=\pm\operatorname{res}_{c,w}s.
\tag{2.9}
\]
Taking the direct sum proves the theorem. \(\square\)

This proves stabilization of the **maps**, not merely stabilization of their dimensions.

## 3. NUMERICAL, EXACT — finite seeds and their rigorous infinite consequences

### 3.1. Stable blocks

The following seed maps were computed in the saved integral bases and checked by integer image invariants.

| \(k\) | Seed \(r=k-1\) | Matrix size | Rank | Cokernel |
|---:|---:|---:|---:|---|
| 4 | 3 | \(3\times7\) | 3 | \(0\) |
| 5 | 4 | \(8\times12\) | 8 | \(\mathbb Z/2\) |
| 6 | 5 | \(19\times17\) | 13 | \(\mathbb Z^6\) |
| 7 | 6 | \(45\times37\) | 33 | \(\mathbb Z^{12}\) |

**PROVED BY HAND, using these NUMERICAL, EXACT seeds.** By (2.8), every cokernel in the last column persists for **all** \(r\ge k-1\).

In particular,
\[
\boxed{
\widetilde H_{r+3}(Q_{4,r})
\twoheadrightarrow
\widetilde H_{r+2}(L(2,2,r))
\qquad(r\ge2).
}
\tag{3.1}
\]
For \(r=3\), the seed matrix is
\[
\begin{pmatrix}
0&0&0&0&1&0&0\\
0&0&0&0&0&1&0\\
0&0&0&0&0&0&1
\end{pmatrix}.
\]
For \(r=2\), the separate seed is \((3,0,0,1,1)\).

Thus (3.1) is an infinite family with a hand-proved propagation argument and finite exact computational bases. It is not presented as a computation-free hand proof.

### 3.2. A persistent parity obstruction

**NUMERICAL, EXACT — seed.** For \(\Phi_{5,4}\), the complete matrix is
\[
N=
\begin{pmatrix}
0&0&0&0&0&1&0&0&0&0&0&0\\
-4&2&0&0&-2&0&2&0&-2&-1&0&-1\\
0&0&0&0&0&0&1&0&0&0&0&0\\
0&0&0&0&0&0&0&1&0&0&0&0\\
0&0&0&0&0&0&0&0&1&0&0&0\\
0&0&0&0&0&0&0&0&0&1&0&0\\
0&0&0&0&0&0&0&0&0&0&1&0\\
0&0&0&0&0&0&0&0&0&0&0&1
\end{pmatrix}.
\tag{3.2}
\]

**PROVED BY HAND — arithmetic of the displayed matrix.** Its image is exactly
\[
\{v\in\mathbb Z^8:v_2+v_6+v_8\equiv0\pmod2\}.
\tag{3.3}
\]
Necessity follows column by column. For sufficiency, columns \(6,\ldots,12\) prescribe all coordinates except the second, while column \(2=2e_2\) supplies every remaining even correction.

Combining this calculation, the certified seed, and (2.8) gives
\[
\boxed{
\operatorname{coker}\!\left(
\widetilde H_{r+4}(Q_{5,r})
\longrightarrow
\widetilde H_{r+3}(L(2,3,r))
\right)
\cong\mathbb Z/2
\quad(r\ge4).
}
\tag{3.4}
\]
The obstruction at \((2,3,4)\) therefore persists indefinitely for the single largest-coordinate source.

### 3.3. Middle exactness through \(a=13\)

**NUMERICAL, EXACT.** I reconstructed every support-poset lower interval of total red weight at most \(13\). For the three-term flag complexes, I checked
\[
BA=0,\qquad B\text{ onto},\qquad
\operatorname{im}A\text{ saturated},\qquad
\operatorname{rank}A+\operatorname{rank}B=\dim F_1.
\tag{3.5}
\]
These conditions imply \(\operatorname{im}A=\ker B\) over \(\mathbb Z\).

The newly reached open-region cases are:

| \((k,l)\) | \((\dim F_0,\dim F_1,\dim F_2)\) | \(\operatorname{rank}A\) | Top homology rank |
|---|---:|---:|---:|
| \((11,2)\) | \((100,68,11)\) | 57 | 43 |
| \((10,3)\) | \((127,96,18)\) | 78 | 49 |
| \((9,4)\) | \((149,99,12)\) | 87 | 62 |
| \((8,5)\) | \((152,105,10)\) | 95 | 57 |
| \((7,6)\) | \((117,89,9)\) | 80 | 37 |

For the global top at \(a=13\),
\[
(\dim F_0,\dim F_1,\dim F_2)=(474,403,110),
\]
with
\[
\operatorname{rank}A=293,\qquad \operatorname{rank}B=110.
\]
Consequently,
\[
\boxed{
\widetilde H_i(\bar V_{13,3};\mathbb Z)=
\begin{cases}
\mathbb Z^{181},&i=13,\\
0,&i\ne13.
\end{cases}}
\tag{3.6}
\]

### 3.4. Uniform coverage in \(l\)

**PROVED BY HAND, using the NUMERICAL, EXACT finite verification.**
Lemma 2 holds for
\[
\boxed{0\le k\le7,\qquad l\ge0}
\tag{3.7}
\]
with the usual interpretation of degenerate endpoints.

Indeed, the remaining region \(2\le l<k\) satisfies
\[
k+l\le2k-1\le13.
\]
Every such case is covered by the finite certificates. The cases \(l=0,1\) are established, and (1.1) propagates concentration through \(l\ge k\), with the already resolved \((3,3)\) exception.

This is a computer-assisted infinite-family result, not an extrapolation from a numerical pattern.

## 4. The matching rule: success through \(12\), failure and repair at \(13\)

### 4.1. PROVED BY HAND — singleton-support matching

Let \(M\) be an integer matrix with its specified source and target bases.

Start with all rows unmatched. Repeatedly choose the first column whose restriction to the unmatched rows has exactly one nonzero entry, equal to \(1\) or \(-1\). Match that column to its unique supported row, then remove that row.

If the successive pairs are
\[
(i_1,j_1),\ldots,(i_m,j_m),
\]
then
\[
M[(i_1,\ldots,i_m),(j_1,\ldots,j_m)]
\]
is upper triangular with diagonal entries \(\pm1\). Column sign changes make it unitriangular. This gives the requested matching and triangular order without performing row elimination.

There is also a useful obstruction certificate:

> If a nonempty row set \(S\) has no column restricting to a singleton \(\pm1\) on \(S\), then no full-row signed unitriangular minor exists.

To prove this, suppose such a triangular minor existed. Retain the rows in \(S\) and their matched diagonal columns. The resulting triangular matrix has a column supported at just one row of \(S\), with coefficient \(\pm1\), a contradiction.

Thus a stalled singleton-support matching certifies more than failure of a particular greedy choice.

### 4.2. NUMERICAL, EXACT — test through \(a=13\)

The bases and ordering are exactly those specified in round 3. The seven earlier matrices were reproduced unchanged.

| \(a\) | Matrix size | Rows matched in original bases | Remaining rows |
|---:|---:|---:|---:|
| 6 | \(1\times5\) | 1 | 0 |
| 7 | \(3\times14\) | 3 | 0 |
| 8 | \(6\times26\) | 6 | 0 |
| 9 | \(12\times45\) | 12 | 0 |
| 10 | \(22\times73\) | 22 | 0 |
| 11 | \(40\times116\) | 40 | 0 |
| 12 | \(67\times183\) | 67 | 0 |
| 13 | \(112\times284\) | 89 | 23 |

At \(a=13\), the remaining row set, using one-based indices, is
```text
13,16,21,23,26,29,34,36,39,42,54,59,
62,67,69,72,91,94,99,101,104,106,109.
```
Exactly 59 columns have nonzero restrictions to these rows. Every such restriction either has at least two nonzero entries or has a single entry of absolute value greater than one.

By §4.1, this proves that **no full-row signed unitriangular minor exists in these original bases**.

**NUMERICAL, EXACT — verdict on the previous conjecture.** The universal conjecture in ANS-162, line 539, is **WRONG**:
> “The resulting square submatrix admits complete peeling…”

The finite assertion at line 541, for \(6\le a\le12\), remains **CORRECT**. The first failure in the tested sequence is \(a=13\), and it defeats every possible original-basis triangular minor, not just the selected pivot minor.

### 4.3. NUMERICAL, EXACT — a two-vector repair

Let \(c_j\) denote column \(j\) of \(M_{13}\), with one-based indexing. On the residual row set \(S\),
\[
c_{97}|_S=4e_{69},\qquad
c_{98}|_S=-7e_{69}.
\tag{4.1}
\]
Both columns belong to \(J(9,4)=y_4\); their within-source basis indices are \(4,5\), using the saved zero-based convention.

Replace the corresponding source basis vectors \(b_{97},b_{98}\) by
\[
b'_{97}=2b_{97}+b_{98},\qquad
b'_{98}=b_{97}+b_{98}.
\tag{4.2}
\]
The change matrix
\[
\begin{pmatrix}2&1\\1&1\end{pmatrix}
\]
has determinant \(1\), and the first new column restricts to \(e_{69}\).

After this change, singleton-support matching covers all 112 rows. The saved certificate supplies the complete row and column orders and an integer right inverse in the **original** coordinates:
\[
M_{13}R_{13}=I_{112}.
\tag{4.3}
\]
The largest absolute entry of this right inverse is \(384\).

The failure is therefore a limitation of the original-basis triangular-minor strategy, not a failure of surjectivity.

### 4.4. CONJECTURE — a corrected, restricted matching strategy

A candidate replacement is:

1. perform singleton-unit matching;
2. when it stalls, seek singleton-supported columns in one source block whose coefficients have gcd \(1\);
3. make a unimodular basis change within that block to create a singleton unit;
4. continue.

This succeeds for \(6\le a\le13\), with one such repair needed at \(13\). I have no proof that it always terminates, and no closed rule in coatom-path or tiling labels that guarantees the required columns exist.

## 5. NUMERICAL, EXACT — adjacent direct sums versus actual unions

For \(a=r+5\), consider the target \(z=D(2,3,r)\). I compared
\[
H_{a-1}(L(y_l))\oplus H_{a-1}(L(y_{l+1}))
\longrightarrow H_{a-2}(L(z))
\tag{5.1}
\]
with the coatom residue
\[
H_{a-1}(L(y_l)\cup L(y_{l+1}))
\longrightarrow H_{a-2}(L(z)).
\tag{5.2}
\]

These are different maps with different domains.

For \(l=2\):

| \(r\) | \(a\) | Cokernel of direct-sum map | Rank of union top homology | Cokernel of union map |
|---:|---:|---|---:|---|
| 4 | 9 | \(\mathbb Z\) | 31 | \(0\) |
| 5 | 10 | \(\mathbb Z\) | 42 | \(0\) |
| 6 | 11 | \(\mathbb Z\) | 61 | \(0\) |
| 7 | 12 | \(\mathbb Z\) | 79 | \(0\) |
| 8 | 13 | \(\mathbb Z\) | 102 | \(0\) |

Thus the actual union supplies cycles unavailable from the direct sum.

There is also a small obstruction to an overly broad adjacent-block claim. At \(a=10\), for \(z=(2,3,5)\), only \(y_2,y_3,y_5\) contribute to (5.1):

- \(y_2+y_3\) has rank \(7<8\);
- \(y_3+y_4\) has rank \(7<8\);
- \(y_4+y_5\) and \(y_5+y_6\) each have cokernel \(\mathbb Z/2\).

All other adjacent pairs are equally insufficient or have zero contribution. Therefore no adjacent **direct sum** is onto this target.

Actual unions improve some, but not all, of these maps:
\[
\begin{array}{c|c}
\text{Union at }a=10&\text{Cokernel onto }H_8(L(2,3,5))\\ \hline
L(y_2)\cup L(y_3)&0\\
L(y_3)\cup L(y_4)&\mathbb Z/2\\
L(y_4)\cup L(y_5)&0\\
L(y_5)\cup L(y_6)&\mathbb Z/2
\end{array}
\tag{5.3}
\]

**CONJECTURE.**
\[
H_{r+4}\!\left(L(y_2)\cup L(y_3)\right)
\twoheadrightarrow H_{r+3}(L(2,3,r))
\qquad(r\ge4).
\tag{5.4}
\]
Only \(4\le r\le8\) was verified here.

Even a proof of (5.4) would require an additional argument to establish Lemma 3: union cycles need not come from the original direct-sum domain of \(\partial\).

## 6. Remaining gap and smallest cases beyond these certificates

**CONJECTURE — unrestricted middle exactness.**
\[
A_x:F_0(x)\twoheadrightarrow\ker B_x
\]
remains unresolved for arbitrary local and global parameters.

The specific obstructions found here concern proposed proof mechanisms:

- **NUMERICAL, EXACT plus hand propagation:** the single largest-coordinate block has a persistent \(\mathbb Z/2\) cokernel for \((2,3,r)\), \(r\ge4\).
- **NUMERICAL, EXACT:** adjacent direct sums already fail for \((2,3,5)\).
- **NUMERICAL, EXACT:** original-basis unitriangular minors fail at \(a=13\).
- None of these is a counterexample to the full surjectivity statement.

**NUMERICAL, EXACT — frontier of this verification.** The next total red count not covered by this run is \(a=14\). After applying the proved regimes, the local cases requiring new certificates are
\[
(8,6),\ (9,5),\ (10,4),\ (11,3),\ (12,2).
\]
Thus \((8,6)\) is the next local case in increasing \(k\), and \(\bar V_{14,3}\) is the next global case. This describes the frontier of this answer, not a claim that no other worker has computed those cases.

**NUMERICAL, EXACT — scope correction to the supplied context.** ANS-155, lines 163–165, records the negative coatom-wedge search for
\[
(k,l)=(7,2),(8,2),(7,3).
\]
An interpretation asserting nonexistence for every \(k\ge7,\ 2\le l<k\) has a **GAP**: that universal conclusion is not established by the cited finite search. No such universal conclusion is used here.

## 7. Verification, files, and rerunning

### 7.1. NUMERICAL, EXACT — verification performed

The completed replay checked:

- **68,933** order comparisons reconstructed by packing actual blocks;
- **390** lower intervals;
- **3,302** integral differential checks;
- saturation and completeness of every saved top kernel;
- all eight reduced global matrices and their integer right inverses;
- the triangular matchings and the \(a=13\) obstruction certificate;
- agreement with **168** applicable successful records in the supplied tables.

The additional analysis checked **92** flag complexes, **16** stable-block maps, and **19** union maps.

The arithmetic used integers and exact normal forms. The independent image checker performs sparse unit cancellations followed by Smith normal form on the residual matrix. Neither floating-point ranks nor modular-rank extrapolation was used.

### 7.2. NUMERICAL, EXACT — artifacts

The files were:

| File | Purpose |
|---|---|
| `cellular.py` | Recursive integral rank-filtration construction; copied from round 3. |
| `cellular_13.json` | Complete basis coordinates and labels through weight \(13\). |
| `matrices_13.json` | Reduced global matrices for \(6\le a\le13\). |
| `certificates.py` | Matching, obstruction, basis-change, and right-inverse certificates. |
| `matching_certificates.json` | Explicit matching orders, residual core, and right inverses. |
| `integer_replay.py` | Independent integer image-invariant calculation. |
| `verify_artifacts.py` | Actual-block order reconstruction and arithmetic replay. |
| `analyze_maps.py` | Flag complexes, stable blocks, and adjacent-union calculations. |
| `flag_complexes.json` | The 92 three-term complexes, with coordinates and matrices. |
| `stable_blocks.json` | Stable-block seed matrices and cokernel invariants. |
| `union_maps.json` | Union chain matrices, integral kernels, and residue maps. |

Execution logs are `run13.log`, `certificates.log`, `analyze_maps.log`, and `verify_artifacts.log`.

The environment used Python 3 and SymPy 1.14.0. The following reruns the construction and verification.

```bash
run_low() {
  python3 "$@"
}

run_low cellular.py 13
run_low certificates.py
run_low analyze_maps.py
run_low verify_artifacts.py
```

### 7.3. Provenance and blocked action

**NUMERICAL, EXACT — execution record.** The final logs were inspected at **2026-12-12 17:01:53 JST**, read from `TZ=Asia/Tokyo date`.

The computations ran within fixed resource limits.

No Lean run, outward write, or answer-file write was performed. No literature search or novelty claim is made.

---

*Editorial note (added on publication; not part of the report; lines 497, 501–511, 515, 519, 532 and 534 were neutralized: links into a local working folder, process settings and a private file name).* Source version sha256 035eec04d4c73e4dddbb6f40b1fec280e1d60ee3beb68f2a2e93e70937f506ff (533 lines). This report is by OpenAI Codex and is **not refereed**. Its labels are the author's: "PROVED BY HAND" (§§2.1, 2.2, 4.1) is unrefereed; "Lemma 2 for 0 ≤ k ≤ 7" (§3.4) is a computer-assisted result resting on finite certificates and on the dominant-regime puncture of ANS-162 §2; the rest is NUMERICAL or CONJECTURE. Surjectivity of the boundary map for all a, and Lemmas 2 and 3 in general, are open. The programs, data and logs named in the report are not part of this repository. See `proofs/results_2026-12-12g.md` §3. No human has checked this report.
