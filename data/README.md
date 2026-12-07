# Exact two-size data

**NUMERICAL.** These three CSV files are byte-for-byte copies of the data retained with ANS-098. They concern scalar partition values m(a,b) = μ(2^a,3^b), where exponents are multiplicities; they are not the multiplicative factorization-poset value at the integer 2^a 3^b.

| File | Rows excluding header | Coverage |
|---|---:|---|
| `rows_b4_extended.csv` | 271 | b = 4, 0 ≤ a ≤ 270 |
| `rows_b5_extended.csv` | 111 | b = 5, 0 ≤ a ≤ 110 |
| `diag_diagonal.csv` | 20 | (a,b) = (k,k), 1 ≤ k ≤ 20 |

The row files contain `a,b,mu,nonzero_source_states`; `mu` is the exact integer value, and the final column is source-algorithm metadata. The diagonal file records interval counts and lower-column statistics as well as `mu`; its two root columns are rounded floating-point diagnostics, not exact algebraic values. The final exact value is m(20,20) = 302011977998222.

The author used a deduplicated survivor recurrence for the long rows and Boolean propagation of lower Möbius coefficients over distinct binary-merge edges for the diagonal. The latter counts each reachable endpoint once and retains adjacent-rank frontiers instead of a full reachability matrix. See [ANS-098](../reviews/ANS-098-codex-all-rows.md), “The diagonal and the improved exact algorithm” and “Verification ranges and retained artifacts”.

Independent coverage in [ANS-101](../reviews/ANS-101-codex-referee-of-ANS-098.md) reaches row four through a = 24, row five through a = 22 in its definition-based recurrence checks, and the diagonal through k = 12. It independently reproduced the mass-100 vertex and edge counts, but not m(20,20), the other mass-100 statistics, or the fourth-row chamber/degree certificate. No independent value verification of the larger entries is implied. The finite-sum-dependent fourth-row norm enclosure in ANS-102 was not independently certified in ANS-105.

The earlier editorial update verified copy identity, schema, contiguous ranges, overlap with the earlier mass-65 public table, the displayed diagonal values, and agreement of the fourth-row CSV with the reported rational function through a = 270. That update did not recompute Möbius values or reproduce the degree-108 proof certificate. The exact rational function is transcribed in [the statement inventory](../proofs/results_2026-12-06e.md), with its review qualification.

## Source Möbius grid ν

`nu_source_table.csv` (5,591 bytes) is the unchanged source table accompanying [ANS-115](../reviews/ANS-115-codex-quotient-defects.md). It is a rectangular grid: the first column indexes a=0,…,25; subsequent columns index b=0,…,25; cells give ν(a,b), the bottom-to-top Möbius value of the vector partition poset V_(a,b), not the scalar value m(a,b). The empty total is `NOT_APPLICABLE`. There are 365 computed positive cells, 260 positive `NOT_COMPUTED` cells, and 50 computed nonempty axis cells. Missing cells are not zero.

**NUMERICAL, exact, author data.** The complete positive range a+b≤26 and square through 13 are included. ANS-118 independently reproduced source diagonals through 9 and the stated 183-pair source/target/defect audit, not all 365 grid entries or the full mass-60 sweep. [ANS-118](../reviews/ANS-118-codex-referee-of-ANS-115.md) records the precise coverage. This editorial update verified byte identity and grid structure, not the underlying enumeration. See [current inventory](../proofs/results_2026-12-07a.md), §4.
