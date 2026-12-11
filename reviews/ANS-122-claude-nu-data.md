# ANS-122 — numerical data for ν(a,b) and its growth (Claude, computation instance) [English translation]

Written: 2026-12-11 11:10 JST (value read with `TZ=Asia/Tokyo date`). Working folder: not published. No Lean was used. No git operations and no writes to the public repository.

## 0. Conclusion (first)

**Verdict (NUMERICAL + HEURISTIC; not a proof):** in the range that could be computed (diagonal k ≤ 19, antidiagonals L ≤ 35 complete, L = 36–38 partial), the growth of |ν| is **consistent with exponential growth, and shows no sign of superexponential acceleration**. The 3 reasons:

1. **The local growth oscillates, but averaged over a window of about 1 period it is constant.** The diagonal ratio ν(k,k)/ν(k−1,k−1) goes up and down, 5.6 → 11.0 → 4.5 (local minimum at k = 11, maximum at k = 14, small again at k = 19; the period appears to be about 8–10 in k). The geometric means over windows of length 8 are 7.90, 7.78, 7.83, 7.76, 7.55 (windows 8–15 through 12–19), with **no upward trend** (per 1 unit of a+b this is √7.7 ≈ 2.78).
2. **The local growth of the antidiagonal maximum M(L) = max_{a+b=L}|ν(a,b)|** (for L ≤ 35, where all points are available), averaged over windows of length 16, is 2.838, 2.810, 2.804, 2.789, 2.802, 2.798, 2.801 (window centres L ≈ 21.5–27.5). It is almost constant, about **2.80**. Growth of type L^{cL} would raise the logarithm of the window average by ≈ 0.25c over this range. The actual change is about −0.01, which is inconsistent with growth with c above roughly 0.15 (a heuristic that treats the window as one period).
3. **The root |ν(k,k)|^{1/(2k)} has stalled near 2.18**: 2.1081 (15), 2.1502, 2.1745, **2.1807 (18), 2.1775 (19)**. This is, however, largely due to the phase of the oscillation. If the window average stays at 2.78–2.80, the root is expected to rise slowly toward about 2.8 (a guess).

What the data allow us to say is therefore the following.
- **(Established lower bound)** A ≥ |ν(18,18)|^{1/36} = 2.1807… (previously 2.1081).
- **(Guess)** If the growth is exponential, A is about 2.8–3. This is also consistent with the (unverified) claim of an unpublished Codex row note that the row growth rates are bounded by 3^{1−1/b} < 3.
- **(What cannot be said)** Very slow superexponential growth (e.g. L^{0.1L}, (log L)^L) cannot be excluded with data in this range. Only about 1.5 periods of the oscillation are visible so far, so the judgement "the window average is constant" itself rests on about 2 periods of data.

**Sign pattern (NUMERICAL):** in the computed range, the sign of ν(k, k+j) has the form (−1)^j × s(k). s(k) is − for k ≤ 5–6 and + for k ≥ 6–7 (shifted by 1 depending on j), and does not change after that up to k = 19 (SIGNS section of `analysis_output.txt`). The diagonal is negative for k ≤ 6 and positive for 7 ≤ k ≤ 19.

## 1. Diagonal values (newly computed: k = 16–19)

| k | ν(k,k) | ratio to previous | \|ν\|^{1/(2k)} |
|---:|---:|---:|---:|
| 1 | −1 | | 1.0000 |
| 2 | −1 | 1.000 | 1.0000 |
| 3 | −3 | 3.000 | 1.2009 |
| 4 | −8 | 2.667 | 1.2968 |
| 5 | −18 | 2.250 | 1.3351 |
| 6 | −4 | 0.222 | 1.1225 |
| 7 | 344 | −86.0 | 1.5177 |
| 8 | 3,250 | 9.448 | 1.6576 |
| 9 | 20,880 | 6.425 | 1.7377 |
| 10 | 117,708 | 5.637 | 1.7928 |
| 11 | 661,048 | 5.616 | 1.8389 |
| 12 | 4,751,910 | 7.188 | 1.8976 |
| 13 | 47,924,458 | 10.085 | 1.9743 |
| 14 | 527,466,250 | 11.006 | 2.0488 |
| 15 | 5,207,967,512 | 9.874 | 2.1081 |
| **16** | **43,572,269,696** | 8.366 | 2.1502 |
| **17** | **295,067,901,249** | 6.772 | 2.1745 |
| **18** | **1,546,806,628,271** | 5.242 | 2.1807 |
| **19** | **6,961,199,440,431** | 4.500 | 2.1775 |

New values next to the diagonal: ν(15,16) = −14,878,043,141, ν(16,17) = −113,012,089,017, ν(17,18) = −676,585,909,387, ν(18,19) = −3,138,082,445,869, ν(16,18) = 260,241,021,840, ν(17,19) = 1,356,823,523,498, ν(20,15) = −328,310,044,610, ν(20,16) = 919,144,891,813, ν(21,15) = 499,275,395,632, ν(21,16) = −1,290,804,474,131.

The 1st and 2nd differences of log|ν(k,k)| are in `nu_diagonal.csv`. The 2nd differences are positive for k = 12–14 (0.25, 0.34, 0.09) and negative for k = 15–19 (−0.11, −0.17, −0.21, −0.26, −0.15). The sign keeps alternating; it is not biased in one direction.

**k = 20 was not reached.** The limit of 40 minutes for 1 run was respected. Progress: level 32/39 after 1,090 seconds with 16 threads, 776 × 10^8 nodes in total. Extrapolating from the per-level distribution at k = 19 gives 2,700–3,100 seconds and about 2,000 × 10^8 nodes in total. This exceeds the limit, so the run was stopped at 10:36 JST (`core_20_20.log`, `core_20_20.meta`). A speed-up of 1.2–1.3 times, or permission for 50 minutes for 1 run, would reach it.

## 2. Antidiagonal maximum M(L)

| L | complete? | M(L) | position | M^{1/L} |
|---:|:---:|---:|:---:|---:|
| 14 | yes | 344 | (7,7) | 1.5177 |
| 18 | yes | 20,880 | (9,9) | 1.7377 |
| 22 | yes | 661,048 | (11,11) | 1.8389 |
| 26 | yes | 47,924,458 | (13,13) | 1.9743 |
| 28 | yes | 527,466,250 | (14,14) | 2.0488 |
| 30 | yes | 5,207,967,512 | (15,15) | 2.1081 |
| 31 | yes | 14,878,043,141 | (15,16) | 2.1289 |
| 32 | yes | 43,572,269,696 | (16,16) | 2.1502 |
| 33 | yes | 113,012,089,017 | (16,17) | 2.1624 |
| 34 | yes | 295,067,901,249 | (17,17) | 2.1745 |
| 35 | yes | 676,585,909,387 | (17,18) | 2.1778 |
| 36 | partial ((25,11) missing) | 1,546,806,628,271 | (18,18) | 2.1807 |
| 37 | partial (4 points missing) | 3,138,082,445,869 | (18,19) | 2.1764 |
| 38 | partial (7 points missing) | 6,961,199,440,431 | (19,19) | 2.1775 |

The table for all L is `nu_antidiagonal_max.csv` (missing points are listed as well). For L ≥ 14, the maximum on every complete antidiagonal is always on the diagonal or next to it. For L ≤ 13 the maximum lies on rows near b = 4, and the values are small. Local growth and window averages are in the "ANTIDIAGONAL MAX local growth" section of `analysis_output.txt`.

## 3. Rows (b fixed, a increasing)

| b | upper limit of a | \|ν(a_max,b)\|^{1/a} | geometric mean of the last 12 step ratios | Γ_b of the row note | amplitude \|ν\|/Γ_b^a |
|---:|---:|---:|---:|---:|---:|
| 3 | 399 (rational function) | 1.4759 | 1.4758 | 1.475807 | 1.04 |
| 4 | 150 (own computation up to 120) | 1.6171 | 1.6310 | 1.631004 | 0.28 |
| 5 | 90 (own computation up to 60) | 1.7695 | 1.7529 | ≤ 1.753287 | 2.29 |
| 6 | 60 (own computation) | 1.8787 | 1.8517 | ≤ 1.852477 | 2.33 |
| 7 | 40 | 2.0166 | 2.238 | — | — |
| 8 | 40 | 2.1560 | 2.224 | — | — |
| 10 | 32 | 2.4738 | 2.302 | — | — |

- For b = 3–6, the average row ratio matches Γ_b of the row note. For b = 5, 6 it also appears to match as the actual growth rate, not only as an upper bound (NUMERICAL).
- **The row growth rate increases with b, but slowly**: 1, 1.272, 1.476, 1.631, 1.753, 1.852. If the row note's upper bound Γ_b ≤ 3^{1−1/b} < 3 is correct, it is bounded. That upper bound was not verified here.
- For b ≥ 7, a ≤ 40 is not yet in the asymptotic regime (the ratios fluctuate strongly). Γ_b for b = 7, 8 was not computed.
- The amplitudes for b = 3–6 are 1.04, 0.28, 2.29, 2.33. There is no sign of factorial growth. However, this is only 4 points, and large b is unmeasured. Whether the diagonal is exponential ultimately depends on whether this amplitude C_b is bounded exponentially in b, which the present data do not reach.

## 4. Verification range (which values were checked by how many methods)

Methods used:
- **(N) Naive computation from the definition** (`naive.py`, own code). Enumerate all of V_{a,b}, build the cover relation from merges of two blocks, take the transitive closure, and compute the Möbius function. All (a,b) with a+b ≤ 14 (96 points with a ≥ b, axes included).
- **(C) Core recurrence** (`core_engine*.cpp`, own C++). Own implementation of the recurrence of ANS-120 Theorem 4 (cores only; the coefficient c(P,Q) is computed from whether the atoms (2,0),(1,1),(0,2) can be packed). The down-set is enumerated not by ANS-120's bitset unions, but by a DFS that adds the blocks of Q in nonincreasing order while carrying "the set of reachable multisets of residual capacities". The program is independent of ANS-120.
- **(T) Upper transfer** (a copy of the `source_transfer.cpp` program of an unpublished Codex task, copied into the working folder and rebuilt). It uses the generating function in x for the upper-interval recurrence R1; theory and implementation are both different from (C). It was confirmed that the rebuilt version reproduces `transfer_b4.jsonl` exactly up to a = 150.
- **(F) Closed formulas**: b = 1 (±1), b = 2 (ANS-120 (17)), b = 3 (the rational function of the row note `rows_analytic`), b = 4 (P4/Q4 of the row note).

Results of the comparisons (all with 0 disagreements):

| comparison | points |
|---|---|
| (N) vs (C), a+b ≤ 14 | 96 |
| (C) vs the published table `nu_source_table.csv` (values of ANS-120 and ANS-115), within 15×15 | 214 |
| (C) vs (T), overlap of rows b = 4,5,6,8,10,12 (19×19 rectangle) | 188 |
| (C) vs (F) for b ≤ 3, a ≤ 120 | 360 |
| (C) vs the row-4 rational function P4/Q4 of the row note, a ≤ 120 | 123 |
| overlapping points between separate rectangle runs of (C) | 595 |
| pairs in asymmetric rectangles of (C) where (a,b) and (b,a) were computed separately | 171 |
| agreement among versions 1–3, 5, 7 of (C) (all rectangles with k ≤ 15–17) | all points |

**The new diagonal values (k = 16–19) were checked only by (C).** 2 programs of different versions agreed for k = 16–18 (k = 18 with version 2, k = 19 with version 3). However, they use the same algorithm, so this is not an independent confirmation. (T) is too slow near the diagonal (per the Codex record, 135 seconds for the 1 point (6,12)). On the other hand, the multi-block core values of (C) have been compared with (T) on rows b ≤ 12 and with (N) for a+b ≤ 14.

**Note (a GAP in ANS-120's description of its verification):** the check in ANS-120 §8, "each 1-block result was additionally checked using (8)", **holds automatically whatever the multi-block core values are**. Reason: put S(s) = Σ_{σ(P)=s} w(P); since c(P,Q) for the 1-block P = {s} depends only on σ(Q), the recurrence becomes a recurrence in S alone, S(s) = −Σ_{s′<s} c(s−s′) S(s′). (8) is just its solution. In fact my version 4 had a bug that missed multi-block down-sets (it output the wrong value ν(3,7) = −17), yet it passed the (8) check. This check is not counted in the present comparisons. ANS-120's values themselves agree with (N) and (C), so there is no problem with the values.

## 5. Verification of interim results of the unpublished Codex row note (spare capacity)

- **core_notes (C2) — CORRECT (arithmetic checked).** The Euler-product upper bound via ζ(2)/u gives p(n) ≤ exp(π√(2n/3)), and substituting n = 2a+3b ≤ 3L gives exp(π√(2L)). That the number of compositions into parts ≥ 2 only is F_{n−1}, and φ³ ≈ 4.236 < 5, are also correct. Injectivity of the padding map (r has no parts 2 and 3, so i, j can be recovered from the numbers of 2's and 3's) also holds.
- **(C1) — not verified.** It depends on the definitions of ANS-115's scalar-side defect e_r and M, which were not followed here. The (C4) examples M(15,16) = −1, M(2,15,16) = 2 (the pair sums 17, 18, 31 are all distinct, so the interval is Π₃) were checked by hand. **(C3)** follows if (C1) and (C2) are correct (conditionally CORRECT).
- **rows_analytic (R2) (the triple formula) — numerically CORRECT.** Checked on 540 cases by a naive upper-interval computation from the definition (`naive_upper.py`, own code; the row note's code was not used). Tags (1,1,2),(1,2,2),(1,2,3),(2,3,5),(1,3,3), coordinate 1 in 0..2, a = 0..3. Also, ν computed from above agreed with the naive computation from below at (3,3),(4,3),(5,2),(4,4).
- **(R1) (the upper recurrence) — proof not followed.** (T), which implements it, agrees with (C) on about 200 points, so the numerical support is strong.
- **Row b = 3 rational function**: agrees with (C) for a ≤ 120.
- **Row b = 4 rational function P4/Q4 (rows_rational_certificates)**: the coefficients agreed with (C) for a = 0..120. The certificate has the form "numerator degree ≤ 105, denominator degree 72, so agreement of 106 coefficients suffices", so **the coefficient-agreement part was confirmed independently**. The chamber argument giving the degree bound (256 chambers, `rows_chambers_vector.py`) was not verified. Hence the b = 4 growth rate 1.631004… is "proved if the degree bound is correct".
- **Γ_5, Γ_6**: the row note claims them only as upper bounds, but the average data ratios (1.7529, 1.8517) match the values themselves (NUMERICAL).
- **(R3)–(R5), Γ_b ≤ 3^{1−1/b}**: not verified.

## 6. Programs and data (working folder, not published)

| file | content |
|---|---|
| `naive.py` / `naive_nu.csv` | naive computation from the definition, a+b ≤ 14 |
| `naive_upper.py` | naive upper-interval computation and the R2 check |
| `core_engine.cpp` | reference implementation of the core recurrence (hash lookup) |
| `core_engine2.cpp`, `core_engine3.cpp` | version halved by symmetry; version with trie lookup (int128) |
| `core_engine5.cpp` | small speed-up of version 3 (int128). Used for row (120,4) |
| `core_engine6.cpp`, `core_engine7.cpp` | int64 with overflow detection, linear scan of children. Used for most rectangles |
| `codex_source_transfer.cpp` | copy of the row note's `source_transfer.cpp` (unchanged) |
| `check_rows.py`, `check_b4_rational.py` | comparison with closed formulas, (T), and P4/Q4 |
| `analysis.py` → `analysis_output.txt` | assembly of the tables and growth analysis |
| `count_states.py` | number of cores K(A,B) |
| `run_capped.sh` | runs with a time limit |
| `core_A_B.csv` / `.log` | ν(a,b) on the rectangle [1..A]×[1..B]. (18,18), (19,19), (21,16), (24,14), (22,12), (26,10), (32,10), (30,8), (40,8), (60,6), (120,4) |
| `stats_19_19.csv` | per σ: number of multi-block core weights, Σ\|w\|, max\|w\| |
| `nu_table.csv` | all values (a ≥ b) and their sources |
| `nu_diagonal.csv`, `nu_diagonal_windows.csv` | diagonal, ratios, roots, differences, window averages |
| `nu_antidiagonal_max.csv` | M(L), whether complete, missing points |
| `nu_rows_summary.csv` | row growth rates and amplitudes |
| `rows_b*_codex_transfer.csv` | row values from (T) (b = 4: a ≤ 150, 5: ≤ 90, 6: ≤ 60, 8: ≤ 20) |

Running times: k = 18 took 351 seconds (version 2, 12 threads), k = 19 took 868 seconds (version 3, 14 threads), (21,16) 557 seconds, (24,14) 546 seconds. Peak memory about 0.2 GB. All heavy computations ran with `nice -n 15`, 1 at a time.

Supplementary data: the n-th root of the quantity corresponding to ANS-120's (27), Σ_{|σ|=n} Σ|w| (multi-block cores), keeps increasing, 1.20 → 2.03, up to n = 19 (inside the 19×19 rectangle everything with n ≤ 19 is available). On the diagonal, Σ|w| is 3–15 times ν. The window-8 averages of the ratio go 8.40 → 8.74, slightly more upward than for ν.

## 7. Not checked

- Checking the diagonal values k = 16–19 by another algorithm (as stated above, only (C)).
- k ≥ 20 (stopped at the 40-minute limit; the required-time estimate is in §1).
- The missing points of the antidiagonals L = 36–38 (L = 36: (25,11); L = 38: 7 points such as (20,18)).
- The asymptotic growth rates and amplitudes of rows b ≥ 7. A proof of Γ_b ≤ 3^{1−1/b}.
- The judgement "exponential" is a heuristic from about 2 periods of oscillation data, not a proof.
- (C1), R1, R3–R5 of the row note, and the degree-bound part of the b = 4 certificate.

---

## Addendum (2026-12-11 13:54 JST): k = 20, independent confirmation, row amplitudes

### A. Diagonal k = 20 (NUMERICAL, core recurrence)

**ν(20,20) = 65,196,773,447,548**, **ν(19,20) = −17,201,668,893,938**.

- Computed with version 7 of the core recurrence. 2,971 seconds with 16 threads (11:24–12:13 JST), 2,094 × 10^8 nodes, within the limit of 75 minutes.
- Comparisons: all 360 points overlapping with the 19×19 run and all 319 points overlapping with (21,16) agree. 0 disagreements with the closed formulas for b ≤ 3 and with the Codex transfer rows (196 points).
- Updated root: |ν(20,20)|^{1/40} = 2.2149, hence **A ≥ 2.2149** (previously 2.1807).
- The ratio is ν(20,20)/ν(19,19) = **9.37**. The ratio, which had fallen from 11.0 to 4.5 over k = 14–19, rises again here.
- The geometric means over windows of length 8 are 7.90, 7.78, 7.83, 7.76, 7.55, **7.80** (window 13–20). There is still no upward trend, and the earlier judgement "consistent with exponential growth" is unchanged (heuristic).
- **ν(20,21) was not computed.** The (21,20) rectangle is about 1.9 times as heavy as (20,20) and was not expected to fit in 75 minutes. For this reason the neighbouring values stop at ν(19,20). Of the request's "2 hours in total", 50 minutes were used for k = 20.
- Antidiagonals: L = 36 is now complete as well (maximum at (18,18)). L = 39, 40 are partial. The maxima are at (19,20) and (20,20), with roots 2.1846 and 2.2149. The 16-window average of the local growth of the antidiagonal maximum M(L) stays near 2.80 (2.786 for window 21–36).

### B. Range in which k = 16–19 was checked by a method other than the core recurrence

A new program `full_engine.cpp` (newly written for this addendum) was used. It has 2 modes.

- **Mode 0 (whole poset)**: handles all multisets of blocks with |v| ≥ 2 and computes w(P) = −Σ_{Q<P} w(Q) by the definition. The only thing used is padding with units (ANS-120 (2)).
- **Mode 1 (support poset)**: drops only the elements that vanish by Theorems 1 and 2 of ANS-120 (pure blocks of size 3 or more, repeated blocks of size 2) and computes the rest by the definition.

| what is independent | what is shared |
|---|---|
| No reduction to cores, no coefficient c(P,Q) collecting the atoms, no use of (9). The element set is different (the support poset has about 3–8 times as many elements as the cores). The down-set enumeration is written differently, trying the children of a trie in order. No mirror symmetry: (a,b) and (b,a) are computed separately. int128. | The principle of the down-set enumeration (add the blocks of Q in nonincreasing order, carrying the set of multisets of residual capacities). Mode 1 depends on Theorems 1 and 2. |

Results (all with 0 disagreements):

| comparison | points |
|---|---|
| mode 0 vs mode 1, common points in 10×10 | 103 |
| mode 0 vs naive computation, 8×8 | 82 |
| mode 1 vs core recurrence, **all mixed points of 16×16 (including ν(16,16))**, 510 seconds | 255 |
| mode 1 vs core recurrence, **all mixed points of 17×17 (including ν(17,17))**, 2,757 seconds | 288 |
| symmetric pairs (a,b), (b,a) within the same run, 16×16 and 17×17 | 121 / 137 |

The agreement of mode 0 and mode 1 (10×10) is also a numerical check of Theorems 1 and 2 themselves.

- **What was confirmed: ν(16,16) and ν(17,17) agree between 2 computations of different lineage.**
- **ν(18,18), ν(19,19), ν(20,20) come from the core recurrence only.** Computing k = 18 in mode 1 is expected to take about 3 hours (a factor 5.4 from k = 16 to 17). That exceeds the limit, so it was not computed.
- Computation modulo primes was not pursued, because it does not reduce the number of nodes. Extending the row transfer (T) close to the diagonal is not practical either: at b = 12 the 1 point (6,12) takes 135 seconds.

### C. Row growth rates Γ_b and amplitudes C_b (b = 2–15)

**Computing Γ_b.** The candidate Γ_b = ρ(T_b)^{1/b} of the row draft was recomputed with `gamma_rows.py`. The indices of T_b are Dyck words of length 2b, and a transition is allowed only when the right adjacency mask and the left adjacency mask are disjoint. The matrix was factored through the masks, and the power method was run with a partial-sum transform.

- For b ≤ 6 the values agree with those of the row draft to 9 digits. This time they were extended **up to b = 15**.
- For b ≤ 7 the average row ratio (last 10 steps) agrees with Γ_b: 1.928 vs 1.935 at b = 7.
- b = 8 is still at 1.941 vs 2.004 at a = 48, still converging. b ≥ 9 is not yet asymptotic (the ratios fluctuate between 1.8 and 2.9).

**Lower bounds for C_b.** Lower bound of C_b = max_{a ≤ a_max} |ν(a,b)|/Γ_b^a. Own rectangles were added for the rows: (48,8), (36,10), (28,12). All have 0 disagreements against (T) and the closed formulas.

| b | Γ_b | 3^{1−1/b} | ratio | a_max | mean of the last ratios | lower bound of C_b | a attaining the max | ln(lower bound) | \|ν\|/Γ^a at the last 5 points |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 1.2720 | 1.7321 | 0.734 | 400 | 1.272 | 1.49 | 83 | 0.40 | 1.45–1.49 (converged) |
| 3 | 1.4758 | 2.0801 | 0.710 | 400 | 1.476 | 1.31 | 7 | 0.27 | 1.04 (converged) |
| 4 | 1.6310 | 2.2795 | 0.716 | 150 | 1.638 | 1.21 | 7 | 0.19 | 0.28 (converged) |
| 5 | 1.7533 | 2.4082 | 0.728 | 90 | 1.753 | 2.34 | 28 | 0.85 | 2.29 (converged) |
| 6 | 1.8525 | 2.4981 | 0.742 | 60 | 1.852 | 5.69 | 20 | 1.74 | 2.33 (converged) |
| 7 | 1.9348 | 2.5643 | 0.755 | 48 | 1.928 | 8.66 | 21 | 2.16 | 5.25→5.03 |
| 8 | 2.0045 | 2.6151 | 0.767 | 48 | 1.941 | 19.8 | 36 | 2.99 | 15.8→14.1 (decreasing) |
| 9 | 2.0643 | 2.6553 | 0.778 | 36 | 2.229 | 33.5 | 10 | 3.51 | 2.5–4.6 (fluctuating) |
| 10 | 2.1164 | 2.6879 | 0.787 | 36 | 2.668 | 194 | 36 | 5.27 | 147→194 (increasing) |
| 11 | 2.1622 | 2.7149 | 0.796 | 28 | 2.653 | 149 | 12 | 5.00 | 7–117 (fluctuating) |
| 12 | 2.2028 | 2.7375 | 0.805 | 28 | 2.075 | 647 | 16 | 6.47 | 70–346 |
| 13 | 2.2392 | 2.7569 | 0.812 | 24 | 1.921 | 2,881 | 17 | 7.97 | |
| 14 | 2.2719 | 2.7736 | 0.819 | 24 | 2.050 | 9,577 | 18 | 9.17 | |
| 15 | 2.3016 | 2.7881 | 0.826 | 21 | 2.924 | 26,670 | 17 | 10.19 | |

(CSV: `nu_row_amplitudes.csv`, `gamma_rows.csv`. The rows b = 13–15 only reach a ≤ 21–24.)

**Does Γ_b follow 3^{1−1/b}?** No. Γ_b is always smaller than 3^{1−1/b}, and the ratio rises slowly from 0.71 (b=3) to 0.826 (b=15). ρ(T_{b+1})/ρ(T_b) increases, 2.678, 2.703, 2.725, 2.744, 2.760 (b = 10→11 through 14→15), but the increments 0.025, 0.022, 0.019, 0.016 shrink geometrically. Extrapolation gives lim Γ_b ≈ 2.86 (HEURISTIC). Whether it reaches 3 is unknown. Boundedness depends on the row draft's upper bound 3^{1−1/b}, whose proof remains unverified.

**Is C_b exponential or factorial? (NUMERICAL, only about the lower bounds)**
- For b ≤ 6, where the amplitude has converged, C_b ≈ 1.5, 1.0, 0.28, 2.3, 2.3 (limit values). Small.
- For b ≥ 7 only lower bounds are available. The increments of ln(lower bound) in b are 0.66, 0.89, 0.42, 0.83, 0.53, 1.75, −0.26, 1.47, 1.49, 1.20, 1.02 for b = 5–15. The average is about 0.93, and the slope over b = 10–15 is about 0.98.
- If it were factorial (C_b ~ b!^c), the increments would grow like c·ln b: for c = 1, 2.3 at b = 10 and 2.7 at b = 15. The actual increments for b = 12–15 go down instead, 1.47 → 1.02.
- **Therefore, in the data range, the lower bound of C_b is exponential (roughly e^{1.0b} ≈ 2.7^b), and no factorial acceleration is visible.**
- 3 caveats.
  - (i) For b ≥ 9 the lower bound is determined by values near the diagonal, at a ≈ b+2–6. It only shows the same information as the diagonal growth in another form.
  - (ii) The rows b ≥ 8 are not yet asymptotic. At b = 10, |ν|/Γ^a is still rising at a = 36, so the true C_b may be larger than this lower bound.
  - (iii) Γ_b is used only as an upper bound. If the actual growth rate is smaller, the definition of C_b changes.
- Consistency check (HEURISTIC): putting C_k ≈ e^{1.0k} and Γ_k ≈ 2.2–2.3 into |ν(k,k)| ≈ C_k Γ_k^k gives a 1-step diagonal ratio of ≈ 2.7 × 2.3 ≈ 6–8. This is of the same order as the observed window averages 7.6–7.9.

### D. Added files (working folder, not published)

| file | content |
|---|---|
| `full_engine.cpp` | for independent confirmation. Whole poset / support poset |
| `support_16_16.*`, `support_17_17.*` | its results |
| `core_20_20.*` | k = 20 |
| `core_48_8.*`, `core_36_10.*`, `core_28_12.*` | rectangles for the rows |
| `gamma_rows.py`, `gamma_rows.csv` | Γ_b, b ≤ 15 |
| `row_amplitude.py` → `nu_row_amplitudes.csv`, `row_amplitude_output.txt` | row amplitudes |
| `nu_table.csv`, `nu_diagonal*.csv`, `nu_antidiagonal_max.csv`, `analysis_output.txt` | updated to include k = 20 |

### E. Still not checked at the time of this addendum

- Confirmation of ν(18,18)–ν(20,20) by a computation of different lineage.
- ν(20,21) and the missing points of the antidiagonals L ≥ 37.
- The asymptotic amplitudes of the rows b ≥ 8 (lower bounds only).
- The value of lim Γ_b, and a proof of Γ_b ≤ 3^{1−1/b}.
- The judgement "exponential" is still a heuristic, not a proof.
