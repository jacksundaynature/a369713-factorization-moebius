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

## Source values ν through the diagonal k=20, row rates, and the Conjecture 8 sign check

**NUMERICAL, exact.** Six CSV files from [ANS-122](../reviews/ANS-122-claude-nu-data.md) (updated with its addendum) and one program. All values are ν(a,b), the bottom-to-top Möbius value of V_(a,b) (equivalently, μ at the prime factorization of p^a q^b), not the scalar m(a,b). ν(a,b)=ν(b,a).

| File | Rows excluding header | Content |
|---|---:|---|
| `nu_table.csv` | 2,104 | `a,b,nu,source` for a≥b: all values used in ANS-122, with the method that produced each (`proved` for formulas, `core engine ...` for the core recurrence, rational generating functions, or the upper-transfer program) |
| `nu_diagonal.csv` | 20 | k, ν(k,k) for 1≤k≤20, ratio to the previous value, \|ν\|^(1/(2k)), ln\|ν\| and its first and second differences |
| `nu_antidiagonal_max.csv` | 39 | L=a+b for 2≤L≤40, whether all points are available, max\|ν\|, its position, M^(1/L), and the missing points as `a:b` |
| `nu_rows_summary.csv` | 14 | for 3≤b≤16: largest a computed, ν at that a, root, geometric mean of the last 12 ratios, comparison rate Γ_b (b≤6), amplitude |
| `gamma_rows.csv` | 15 | for 1≤c≤15: number of Dyck-word states, ρ(T_c), Γ=ρ^(1/c), and 3^(1−1/c) (floating point, power method) |
| `nu_row_amplitudes.csv` | 14 | for 2≤b≤15: Γ_b, 3^(1−1/b), their ratio, largest a computed, mean of the last 10 row ratios, the lower bound max_a \|ν(a,b)\|/Γ_b^a with its argmax and logarithm, the last 5 normalized values, and ln(\|ν(b,b)\|/Γ_b^b) |
| `nu_sign_check.py` | — | 24-line program from the definition; prints ν(a,b) for a≥b≥2, a+b≤13 and flags violations of the sign rule of Conjecture 8 |

Coverage and verification (ANS-122 §4 and addendum §§A–C): diagonal through k=20, antidiagonals complete for a+b≤36, rows to a=399 (b=3, rational function), 150 (b=4), 90 (b=5), 60 (b=6) and shorter for larger b. A naive computation from the definition agrees on all 96 points with a+b≤14; the core program agrees with [`nu_source_table.csv`](nu_source_table.csv) on 214 points inside 15×15 and with an upper-transfer program of different theory on 188 row points. A second program of different lineage (support poset, no core reduction) agrees with the core program at all mixed points of 17×17. **The diagonal values for k=18–20 were computed by one algorithm only.** The comparison rates Γ_b and the b=3 rational function come from the unfinished Codex draft [ANS-119](../reviews/ANS-119-codex-rows-draft.md), refereed in [ANS-125](../reviews/ANS-125-claude-rows-and-amplitude.md); the b=4 rational certificate is not published. Γ_b for b≤15 was recomputed in ANS-122 (`gamma_rows.csv`). Floating-point columns are rounded diagnostics.

Editorial changes: `nu_diagonal.csv`, `nu_antidiagonal_max.csv`, `gamma_rows.csv`, `nu_row_amplitudes.csv` and `nu_sign_check.py` are byte-identical to the working files. In `nu_rows_summary.csv` one header field was renamed to `Gamma_b_row_draft`, and in the `source` column of `nu_table.csv` two labels that named an internal task were replaced by neutral descriptions (the b=3 label now cites ANS-119); no number was changed. See [the inventories](../proofs/results_2026-12-11a.md), §§0 and 2, and [of the addendum](../proofs/results_2026-12-11b.md), §§1–3.
