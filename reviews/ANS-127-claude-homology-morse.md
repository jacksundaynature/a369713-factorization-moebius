# ANS-127 (Claude): homology of the open interval (0̂,1̂) ⊂ V_{a,b} and acyclic matchings [English translation; not refereed]

Written: 2026-12-11 15:34 JST (Claude instance). No Lean, no git, no writes to the public repository.
Computation and data: working folder, not published (tables `homology_table.csv`, `support_sizes.csv`, outputs per (a,b) `out/V_a_b*.txt`).

## Conclusions (first)

1. **The homology is concentrated in the top 2 dimensions only.** In all 34 computed pairs (a+b ≤ 13; for b ≥ 4 only up to a+b ≤ 11), H̃_* occurs only in d = a+b−3 (the top dimension of the order complex) and d−1.
   - For b ≤ 3, H̃_{d−1} = 0 and β = |ν| holds exactly. For 26 of the 28 pairs with b ≤ 3, an acyclic matching with exactly |ν| critical cells was actually found (optimal as a Morse matching). For the remaining (8,3) (41 against 29) and (9,3) (90 against 42) the search was insufficient.
   - For b ≥ 4 with a ≥ 5, H̃_{d−1} ≠ 0 appears.
2. **The sign of ν is decided by the difference of H̃_d and H̃_{d−1}.** ν(a,b) = (−1)^d (β_d − β_{d−1}).
   - On the diagonal d = 2k−3 is odd, so ν(k,k) = β_{d−1} − β_d.
   - ν(5,5) = 7 − 25 = −18. β_{d−1}/β_d is 0.07 at (5,4), 0.28 at (5,5) and 0.45 at (6,5), increasing toward the diagonal.
   - Conjecture: the sign change at k = 6→7 (ν(6,6) = −4, ν(7,7) = 344) is **the phenomenon of the next-to-top homology overtaking the top homology**. Hence ν(6,6) = −4 is a difference of 2 large numbers, and β(6,6) ≫ 4 is expected. (6,6) itself was not computed (the order complex has 3.1×10^8 cells and exceeds the memory limit).
3. **β looks exponential, with no sign of superexponential growth. However, the quantity (P3) should aim at is β, not |ν|.**
   - β^{1/(a+b)} goes from 1.41 ((5,5)) to 1.45 ((6,5)). The maximal β per antidiagonal is 15 at L=9, 32 at L=10, 61 at L=11 (about 2 times per 1 step).
   - β/|ν| increases from 1 up to 2.65 ((6,5)). Near the sign change β/|ν| should be large (where ν(6,6) = −4), so an argument bounding |ν| directly by the number of critical cells loses there in principle. Still, this is no obstacle to merely getting an exponential upper bound.
4. **The best acyclic matchings stay within 1–3.3 times β.**
   - The largest: (6,5) has 189 critical (β = 61), (7,4) 143 (β = 43), (9,3) 90 (β = 42).
   - The (a+b)-th root of the number of critical cells is around 1.6, so numerically (P3) looks plausible.
   - However, with the greedy method and random orders, the gap to β widens as a+b grows. This gap is a weakness of the method, not evidence of a structural limit.
5. **On the poset of mixed cores.**
   - The core recurrence of ANS-120 is not the naive Möbius function of the "packing order of cores" (table below; the values do not agree).
   - Its correct realization as a poset is the **support subposet S_{a,b}** (the elements of V_{a,b} with no pure block of size ≥ 3 and no repeated block of size 2), whose μ(0̂,1̂) is ν (Theorems 1 and 2).
   - For every computed (a,b) (a+b ≤ 11), the open intervals of V and of S **shrink to the same core** by removing beat points. Hence the two are homotopy equivalent, and the homology and matching results are exactly the same.
   - Moreover, all elements of the open interval of S except 1 element at (6,3) remain in the core; that is, "beat core ≈ support subposet".
6. **Conjecture on the type of critical chains.**
   - For b ≤ 2, the critical chains of the best matching (element matching in linear-extension order) are "chains that grow a block by adding 1 atom at a time". They start [2.0] → [2.1] and extend 1 block along a lattice path up to a coatom. For b = 2 and large a, "chains growing 2 blocks of type (x,1) side by side" are added.
   - For b ≥ 3, no clear type could be read off the critical chains of the best matchings obtained with random orders.

## 1. Objects computed and justification of the reductions

- **Object**: the order complex Δ(P) of P = V_{a,b} \ {0̂,1̂} (open interval). Reduced homology was computed with the chain complex including the empty chain (dimension −1).
  - |ν(a,b)| = |χ̃(Δ(P))| ≤ Σ_i β_i (any field) ≤ the number of critical cells of any acyclic matching.
- **Reduction 1 (removing beat points)**: when x has exactly 1 upper cover y in P (or, dually, a unique lower cover y), remove x.
  - Δ(P_{<x}) * Δ(P_{>x}) is then a cone with apex y. Hence Δ(P) collapses simplicially onto Δ(P−x) (Stong's beat points; corollary of Proposition 1.3.4 in Barmak's textbook).
  - The sequence of collapses can be written as an acyclic matching, so a matching built on the core extends to the whole without changing the critical cells.
  - The "core elements" in the table are counted after this reduction; no other reduction was used.
- **Reduction 2 (only tried, not used in the table)**: remove elements whose lower link or upper link is acyclic over a field (by Mayer–Vietoris). At (5,5) only 2 of 169 elements disappeared, so it was not adopted (`linkred.cpp`).
- **Homotopy equivalence of V and S**: with `support_sizes.csv` it was checked, for all 29 pairs with a+b ≤ 11, that the beat core of the open interval of V and the beat core of the open interval of S coincide as sets of elements. Beat removal is a strong deformation retraction, so Δ(open interval of V) ≃ Δ(open interval of S). This is a case-by-case computational proof; it is not shown for general (a,b).
- **Homology**: the ranks of the boundary matrices of the reduced order complex were computed mod 2, mod 3 and mod 1000003 (with clearing from the top dimension; `hm.cpp`).
  - χ̃ agreed with ν in all 34 pairs (values of ν from the table of ANS-122).
  - Rational values are replaced by mod 1000003. β_Q ≤ β_p holds for every p, and here mod 3 and mod 1000003 agreed in all cases.

## 2. Table (open interval of V_{a,b}; V and S give the same values)

"Core" is the number of elements after removing beat points; "chains" is the number of nonempty chains. Best critical is the minimum over all matchings tried.

| (a,b) | ν | core | chains | H̃ (rational) | mod 2 | β | β/\|ν\| | β^{1/(a+b)} | best critical | critical/β |
|---|---|---|---|---|---|---|---|---|---|---|
| (3,3) | −3 | 22 | 454 | H3=3 | same | 3 | 1 | 1.201 | 3 | 1 |
| (4,2) | −3 | 17 | 260 | H3=3 | same | 3 | 1 | 1.201 | 3 | 1 |
| (4,3) | 5 | 36 | 2880 | H4=5 | same | 5 | 1 | 1.259 | 5 | 1 |
| (5,2) | 4 | 24 | 1151 | H4=4 | same | 4 | 1 | 1.219 | 4 | 1 |
| (4,4) | −8 | 64 | 25691 | H5=8 | **H4=1 H5=9** | 8 | 1 | 1.297 | 10 | 1.25 |
| (5,3) | −8 | 54 | 17921 | H5=8 | same | 8 | 1 | 1.297 | 8 | 1 |
| (6,2) | −5 | 33 | 5372 | H5=5 | same | 5 | 1 | 1.223 | 5 | 1 |
| (5,4) | 13 | 101 | 214604 | **H5=1** H6=14 | same | 15 | 1.154 | 1.351 | 19 | 1.27 |
| (6,3) | 13 | 76 | 107424 | H6=13 | same | 13 | 1 | 1.330 | 13 | 1 |
| (7,2) | 7 | 42 | 24452 | H6=7 | same | 7 | 1 | 1.241 | 7 | 1 |
| (5,5) | −18 | 169 | 2375067 | **H6=7** H7=25 | same | 32 | 1.778 | 1.414 | 60 | 1.88 |
| (6,4) | −22 | 152 | 1725737 | **H6=2** H7=24 | same | 26 | 1.182 | 1.385 | 36 | 1.38 |
| (7,3) | −20 | 104 | 643433 | H7=20 | same | 20 | 1 | 1.349 | 20 | 1 |
| (8,2) | −9 | 53 | 115910 | H7=9 | same | 9 | 1 | 1.246 | 9 | 1 |
| (6,5) | 23 | 265 | 24182400 | **H7=19** H8=42 | same | 61 | 2.652 | 1.453 | 189 | 3.10 |
| (7,4) | 37 | 215 | 13297360 | **H7=3** H8=40 | same | 43 | 1.162 | 1.408 | 143 | 3.33 |
| (8,3) | 29 | 137 | 3809730 | H8=29 | same | 29 | 1 | 1.358 | 41 | 1.41 |
| (9,2) | 12 | 64 | 537911 | H8=12 | same | 12 | 1 | 1.254 | 12 | 1 |
| (9,3) | −42 | 174 | 22541465 | H9=42 | same | 42 | 1 | 1.365 | 90 | 2.14 |
| (10,2) | −15 | 77 | 2580956 | H9=15 | same | 15 | 1 | 1.253 | 15 | 1 |
| (11,2) | 20 | 90 | 12144995 | H10=20 | same | 20 | 1 | 1.259 | 20 | 1 |

Notes to the table:
- b = 1 (a ≤ 12): all have β = 1, with an optimal matching with 1 critical cell.
- Details of small pairs such as (2,1)–(4,1), and of (9,3), are in `homology_table.csv`.
- mod 3 gave the same values as rational coefficients everywhere.
- From the mod 2 difference at (4,4), by the universal coefficient theorem H_4(Δ;Z) has 2-torsion. No torsion was detected in the other pairs (for p = 2, 3).
- At (4,4), over any field at least β_{mod 2} = 10 critical cells are needed. The 10 found is optimal.

## 3. How the matchings were built (all acyclic)

- **Element matching (Jonsson's sequential element matching)**: take the elements in an order x_1, x_2, …, and pair each unmatched σ with σ ∪ {x_i}.
  - 4 kinds of order were tried: ascending linear extension, descending, random within heights, fully random.
  - The best were "from low height upward, random within a height" and "ascending linear extension".
- **Random collapses (Benedetti–Lutz type) and co-collapses (collapses from below)**: when stuck, a randomly chosen cell is made critical.
- Every best matching was checked directly to be acyclic by DFS on the modified Hasse diagram (`acyclic=yes` in the output).
- Number of trials: 300–600 orders for small pairs, 22 orders for (6,5) and (7,4). For (6,5), (7,4) and (9,3) more trials may still lower the count.

## 4. Types of critical chains

Block notation: [i.t …] is the list of blocks of size 2 or more.

- **b = 1, b = 2 (a ≤ 6)**: the critical chains of the element matching in linear-extension order were all "single-block growth chains".
  - [2.0] → [2.1] → …, adding 1 atom at a time to 1 block up to a coatom.
  - Example (5,2): [2.0][2.1][2.2][3.2][4.2] / [2.0][2.1][3.1][3.2][4.2] / [2.0][2.1][3.1][4.1][4.2] / [2.0][2.1][3.1][4.1][5.1].
  - Their number equals the number of lattice paths from (2,1) to a coatom (a−1,b) or (a,b−1), and agrees with |ν|.
- **b = 2, a ≥ 7**: "2-block growth chains" are added.
  - Examples: [2.0][2.1][2.1 2.0][2.1 2.1][3.1 2.1] …, [2.0][2.1][3.1][3.1 2.0][3.1 2.1][3.1 3.1][4.1 3.1] ….
  - At (10,2) there are 9 single-block chains and 6 2-block chains, in total 15 = |ν(10,2)|.
  - Conjecture: for general b, "chains growing k blocks of type (x,1) side by side" pile up.
- **b ≥ 3**: no clean type is visible in the critical chains of the best random-order matchings (all written out in `out/V_7_3.txt`, `out/V_5_5_elem.txt`).
  - Still, the 20 chains at (7,3) and the 13 at (6,3) are optimal matchings in the top dimension only. At (8,3) and (9,3) the optimum was not reached.
  - To conjecture a type, the matchings would have to be rebuilt in a systematic order with a designed labelling (EL type). This was not reached here.
- **Critical chains carrying H̃_{d−1}** (the (d−1)-dimensional critical cells that appear for b ≥ 4): e.g. the d−1 = 6 dimensional critical chains at (5,5) mostly start at 1.1 or 0.2, as in [1.1][1.1 0.2][2.1 0.2][2.2 1.2] …, and have 2 blocks along the way. This is the part connected with the sign change.

## 5. The poset of mixed cores (request item 4)

- **Naive core poset**: ordering mixed cores (blocks (i,t), i,t ≥ 1, i+t ≥ 3) by "each block of Q fits coordinatewise into a bin of P", the Möbius value μ(∅,{(a,b)}) was computed (`corecheck.py`). It does not agree with ν.
  - Examples: 0 at (3,3) (ν = −3), 3 at (4,4) (ν = −8), 1 at (5,5) (ν = −18).
  - Reason: the coefficient c(P,Q) of the core recurrence is an inclusion–exclusion sum over subsets S of atoms, which differs from the 0/1 of the naive order.
- **Correct realization**: the support subposet S_{a,b}. By Theorem 1 (adding an atom flips the sign), the recurrence of μ on S is exactly the core recurrence.
  - Sizes of the open intervals: at (5,5), 337 elements for V and 169 for S.
  - The number of elements of the open interval of S agrees with the number of elements of the beat core (exception: 77 vs 76 at (6,3)).
  - Hence the results for S are exactly the table of §2.

## 6. Unconfirmed points

- (6,6), (7,5) and beyond were not computed. Their numbers of chains are 3.1×10^8 and 2.3×10^8, which do not fit in 12 GB with the present naive implementation (keeping all cells). The conjecture on the sign change (β_{d−1} overtaking β_d) goes only as far as "at (6,6) one should have β_8 = β_9 − 4"; it was not checked directly.
- Rational Betti numbers are replaced by mod 1000003 (agreeing with mod 3 as well). Integer torsion was examined only for p = 2, 3.
- The justification of the reduction (beat points) holds in general. The coincidence of the cores of V and S, on the other hand, is only checked by computation for a+b ≤ 11.
- The best matching values are values within the explored range; optimality is known only for the pairs reaching β. For the large pairs with b ≥ 4, critical/β exceeds 3. Whether this gap narrows is unconfirmed.
- The growth of β (about 2 times per antidiagonal) is an observation from about 3 points with L ≤ 11, not long enough to decide between exponential and superexponential. Note, however, that β ≥ |ν|, and |ν| itself looks exponential in ANS-122 (root about 2.2).

## Files

All in the working folder (not published).
- `poset.py`: generation of V_{a,b} and beat-point reduction.
- `export.py`: writes out the open interval; mode V for V, mode S for the support subposet.
- `hm.cpp`: computes homology mod 2, 3 and 1000003, performs element matchings, random collapses and co-collapses, and checks acyclicity.
- `linkred.cpp`: reduction 2 (only tried).
- `sweep.sh`: batch run.
- `collect.py`: builds the table `homology_table.csv`.
- `support_sizes.py`: builds `support_sizes.csv`.
- `corecheck.py`: computes the Möbius values of the naive core poset.
- `out/`: raw output per (a,b) and lists of critical chains.
- `posets/`: the reduced posets.

---

## Addendum (2026-12-11 21:05 JST): extension to (6,6) and beyond, table of β_d and β_{d−1}

Data and code: working folder, not published (`beta_table.csv`, `topk.cpp`, `top1.cpp`, `merge_ranks.py`, `collect2.py`, outputs of each run `out_a_b_*.txt`).

### Conclusions

1. **The conjecture was confirmed at (6,6), (7,5) and (8,4).** For these 3 pairs the ranks in all dimensions were computed. H̃ occurs only in d = a+b−3 and d−1 (table below).
   - **ν(6,6) = −4 is β_8 − β_9 = 71 − 75.** As conjectured, it is a difference of 2 large numbers.
2. **The overtaking of β_d by β_{d−1} already happens at (7,6).** β_10 = 132 was computed directly. β_9 = 189 is obtained from χ, assuming that everything below d−1 vanishes.
   - Near the diagonal the ratio β_{d−1}/β_d increases monotonically: (5,5) 0.28 → (6,5) 0.45 → (6,6) 0.95 → (7,6) 1.43.
   - Hence ν(7,7) = 344 > 0 indicates that the side β_10 > β_11 (next-to-top dimension dominant) has been entered. (7,7) itself could not be computed.
3. **Growth.** The L-th roots of the maxima per antidiagonal all increase with L. The exponent is not yet determined.
   - Total β: 32, 61, 146, 321 at L = 10, 11, 12, 13. Roots 1.414, 1.453, 1.515, 1.559.
   - Maximum of β_d: 25, 42, 75, 132. Roots 1.38–1.46. Ratios per 1 step 1.68, 1.79, 1.76.
   - Maximum of β_{d−1}: 7, 19, 71, 189. Ratios per 1 step 2.7, 3.7, 2.7.
   - β_{d−1} grows faster and is the leading term for now. Neither shows signs of superexponential growth. They grow more slowly than the antidiagonals of |ν| (about 2.8 times per step, ANS-122), but since β ≥ |ν| they should eventually catch up.
4. **Torsion (2-torsion only; nothing is visible mod 3).**
   - (4,4): 1 in H_4.
   - (8,4): 2 in H_8.
   - (10,4): 2 in H_10 (because the mod 2 value 158 in the top dimension exceeds the rational 156).
   - (6,6): 3 in H_8.
   - In every case the position is the next-to-top H_{d−1}(Z).
5. **No combinatorial identification was found.**
   - Simple statistics made by hand (number of elements, number per number of blocks, mixed only, distinct blocks, size ≥ 2, and each restriction with ±1 shifts) were matched exhaustively (`v2/fish.py`), but none agreed with β_d, β_{d−1} or |ν|.
   - Rows b ≤ 3 have β = |ν|, which is known. For example for b = 2, |ν(2k,2)| = 2F_{k+1} − 1 and |ν(2k+1,2)| = F_{k+3} − 1 (F the Fibonacci numbers), agreeing with the table for a ≤ 11.
   - β_{d−1} of row 4 is 0, 1, 2, 3, 4 (= a − 4) for a = 4..8, but breaks down at a = 9 with 10 (computed directly) and at a = 10 with 22 (from χ).
6. **Rationality of the generating function of row 4 cannot be decided.**
   - The rational generating function of ν on row 4 (from the unfinished Codex row draft ANS-119; certificate not published) has a denominator of degree 57, so the 7 terms of β (a = 4..10) are no test.
   - If the homology is concentrated in 2 dimensions, then β_d − β_{d−1} = |ν(a,4)|. Hence if one of β_d and β_{d−1} is rational, so is the other.

### Table (rational values agree mod 1000003 and mod 998244353)

In the column "dimensions computed", "all" means that the ranks in all dimensions were computed. "χ" means that β_{d−1} was obtained from χ = ν, assuming that everything below d−1 vanishes.

| (a,b) | L | ν | β_d | β_{d−1} | β_{d−1}/β_d | mod 2 (torsion) | dimensions computed |
|---|---|---|---|---|---|---|---|
| (4,4) | 8 | −8 | 8 | 0 | 0 | H4=1 H5=9 | all (hm) |
| (5,4) | 9 | 13 | 14 | 1 | 0.071 | same | all (hm) |
| (6,4) | 10 | −22 | 24 | 2 | 0.083 | same | all (hm) |
| (5,5) | 10 | −18 | 25 | 7 | 0.28 | same | all (hm) |
| (7,4) | 11 | 37 | 40 | 3 | 0.075 | same | all (hm) |
| (6,5) | 11 | 23 | 42 | 19 | 0.45 | same | all (hm) |
| (8,4) | 12 | −60 | 64 | 4 | 0.063 | H8=6 H9=66 | all (note 1) |
| (7,5) | 12 | −31 | 71 | 40 | 0.56 | same | all |
| (6,6) | 12 | −4 | 75 | 71 | 0.95 | H8=74 H9=78 | d−2, d−1, d recomputed (note 2) |
| (9,4) | 13 | 91 | 101 | 10 | 0.099 | same | d−1, d |
| (8,5) | 13 | 50 | 122 | 72 | 0.59 | same | d only, χ |
| (7,6) | 13 | −57 | 132 | 189 | 1.43 | same | d only, χ |
| (10,4) | 14 | −134 | 156 | 22 | 0.14 | H11=158 | d only, χ |

- β_d of row 4: 8, 14, 24, 40, 64, 101, 156. The ratio per 1 step decreases 1.75 → 1.55 (near Γ_4 = 1.631).
- β_d of row 5: 25, 42, 71, 122. Ratios 1.68, 1.69, 1.72.
- β_{d−1} of row 5: 7, 19, 40, 72. Ratios 2.7, 2.1, 1.8.
- β_d on the diagonal: 1, 3, 8, 25, 75 (k = 2..6).
- β_{d−1} on the diagonal: 0, 0, 0, 7, 71.

### Method (computation without building the order complex) and justification

- **Perfect ranking**: the rank of a chain of size s in lexicographic order is computed in O(s) by DP (the number of chains of each length starting from each element). The chains themselves are not stored.
- **Sequential element matching only between sizes s and s−1** (Jonsson): only 1 byte per s-chain and 1 bit (or a 4-byte partner index) per (s−1)-chain are stored.
  - A matching between 2 layers is acyclic, so the matrix of the matched part is a ±1 triangular matrix (invertible over Z). Hence rank ∂_s = number of pairs + rank(Schur complement) holds over every field.
  - From β_{s−1} = |C_s| − rank ∂_s − rank ∂_{s+1}, the Betti numbers are determined by the ranks of each layer alone.
- **2 ways of obtaining the Schur complement.**
  - (a) `topk`: follow gradient paths exactly over Z (with memoization).
  - (b) `top1` (top dimension only): coboundary flow. A random integer function w (rows are 20-bit pseudo-random numbers) is extended by solving in topological order over the matched chains, and projected onto the critical columns. This builds P·S (P is K × rows, K = number of columns + 40) exactly over Z, and its rank is taken modulo each prime.
  - The rank in (b) is probabilistic; the probability of a drop is at most about p^{−40} for a prime p (at most r/p for large p).
  - Checks: (b) agreed with (a) for all primes at (4,4), (5,5), (6,5), (8,4) and (6,6) (including the mod 2 torsion). (a) agreed with `hm` of the main computation (naive computation keeping all cells) at (4,4), (5,4), (5,5) (all dimensions) and (6,5), (7,4) (top 2 dimensions).
- Indicative running times: the top dimension of (6,6) takes 13 seconds with (b). d−1 of (6,6) takes 16 minutes with (a).

### Provenance of values from large runs

All results are valid; some runs required large memory, and some values rest on a single run.
- (6,6): the lower dimensions (H0–H6 = 0) come from the first full run only.
  - Only d−2, d−1, d (H7 = 0, H8 = 71, H9 = 75) were recomputed in a second run.
  - "d−2, d−1, d recomputed" in the table above means this; the lower dimensions rest on the single first run.
- (8,4): the ranks of the low dimensions in the table (size ≤ 8, the part computed) are taken from the output of a full run that was stopped before it finished. The top 2 dimensions are from a separate run.
- 3 other attempts were stopped before finishing: the first version of (7,6), the top dimension of (9,5), and the first attempt at (9,4).
  - Later runs estimate the memory needed before starting.

### Not reached

- (7,7): there are 4.7×10^9 chains in the next-to-top dimension and 8.6×10^8 in the top dimension, which do not fit in the available memory with the present method (keeping 4-byte partner indices). (9,5) and (11,4) were stopped for the same reason.
- Direct computation of β_{d−1} reaches only (9,4). For (8,5), (7,6) and (10,4) the values come from χ.
- For (9,4), (8,5), (7,6) and (10,4), the vanishing below d−1 was not checked directly; only consistency with χ.
- The (P3) argument on the number of critical cells was not advanced in this addendum.

### Recheck (2026-12-11 22:17 JST): values recomputed with smaller runs only

Policy: before each run its memory was estimated (`topk` prints the estimate per size), and runs above a fixed bound were not started. Each run was limited in time, run with nice -n 15, one at a time, with reduced memo limits set by arguments. The beat cores of V and S are the same file, so the values were recomputed on the same poset layer by layer (with matchings between 2 layers).

- **(6,6): all dimensions rechecked by a second, separate run of the same programs.** The result is H̃_0–H̃_7 = 0, H̃_8 = 71, H̃_9 = 75 (mod 3, 1000003, 998244353), and mod 2 H8 = 74, H9 = 78. It agrees exactly with the values of the earlier runs.
  - Each size s = 2–9 was computed within the bound; size 9 took 20 minutes.
  - The top dimension (s = 10) was computed with `top1`.
- **(8,4): all dimensions rechecked by a second, separate run of the same programs.** The result is H̃_0–H̃_7 = 0, H̃_8 = 4, H̃_9 = 64, and mod 2 H8 = 6, H9 = 66. It agrees with the values of the run that had been stopped.
  - Each size s = 2–10 was computed within the bound.
- The outputs of the earlier runs were renamed to exclude them from the comparison. `merge_ranks.py` now combines only the runs within the bound.
- Values in the table above not yet recomputed within this bound: all dimensions of (7,5), (7,6), (10,4), and β_9 of (9,4). They were computed earlier under a larger limit and have not been recomputed.

---

*Editorial note (2026-12-12; added on publication, not part of the report, lines 1–236 unchanged).* **Correction: concentration in the top two dimensions is refuted by Krstic's data (betti.json of the Zenodo record of A. Krstic, preprint, 29 November 2026, DOI 10.5281/zenodo.24662811; numerical, not reproduced here; read in ANS-145, not refereed):** the smallest two-colour counterexample is (8,6) (d = 11): H~_9 has rank 1 at the odd primes and 4 at p = 2, H~_10 = 400, H~_11 = 226, mu = 173; further two-colour shapes with homology at d-2 are (8,7), (9,6), (8,8), (10,6), (11,6), (12,6), (13,6). In those data the homology is in the top two dimensions for every two-colour shape with a+b <= 13 and for (7,7), (9,5), (10,4). Conclusion 1 (line 8), the addendum's conclusion 1 (line 146) and the overtaking conjecture (line 14, addendum conclusion 2) are statements about the computed range only; from (8,6) on three or more dimensions contribute to mu. Likewise "2-torsion only; in every case the position is H_{d-1}(Z)" (addendum conclusion 4) describes the computed range: Krstic's data show 3-torsion ((9,6), (6,6,3), (11,6), (12,6), (13,6)) and torsion below d-1 (for example at d-2 for (8,6) and at d-3 for (8,8)). All 41 two-colour pairs of this report (both Betti numbers, mod 2, mu) agree with Krstic's independent computation, including the chi-derived beta_{d-1} = 72, 189, 22 at (8,5), (7,6), (10,4). See ANS-145 and `proofs/results_2026-12-12b.md`.
