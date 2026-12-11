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
