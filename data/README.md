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

## Homology of the open intervals of V_(a,b) (not refereed)

**NUMERICAL, exact; not refereed.** Two CSV files from [ANS-127](../reviews/ANS-127-claude-homology-morse.md), byte-identical to the working files.

| File | Rows excluding header | Content |
|---|---:|---|
| `nu_homology_table.csv` | 34 | `a,b,nu,chi,chi_ok,open_elems,core_elems,chains,betti_Q,beta_Q,betti_mod2,beta_2,betti_mod3,beta_3,top_dim,beta_over_absnu,beta_root,best_critical,crit_over_beta` for the open interval (0̂,1̂) of V_(a,b), a≥b: ν, reduced Euler characteristic, elements before and after beat-point removal, number of nonempty chains, nonzero reduced Betti numbers (rational from mod 1000003, mod 2, mod 3) and their sums, top dimension d=a+b−3, β/\|ν\|, β^(1/(a+b)), and the fewest critical cells among the acyclic matchings tried |
| `nu_support_sizes.csv` | 29 | `a,b,V_open,S_open,V_core,S_core,cores_identical`: sizes of the open intervals of V_(a,b) and of the support subposet S_(a,b), and of their beat cores, with a flag that the two cores coincide as sets |

Coverage: the 34 pairs a≥b with a+b≤13 for b≤2, a+b≤12 for b=3, a+b≤11 for b≥4; `chi_ok` is true in every row (χ̃=ν, with ν from `nu_table.csv`). The cores coincide for all 29 pairs with a+b≤11. Only p=2 and 3 were used to look for torsion. All 34 rows agree with Krstic's independent computation (`betti.json` of the Zenodo record; ANS-145, not refereed). `best_critical` is a search result, optimal only where it equals β. See [the inventory](../proofs/results_2026-12-11c.md), §1.

## Betti numbers β_d and β_(d−1) to a+b=13 (not refereed)

**NUMERICAL; not refereed.** `nu_betti_table.csv` (41 rows excluding header) from the addendum to [ANS-127](../reviews/ANS-127-claude-homology-morse.md), byte-identical to the working file. Columns `a,b,L,nu,beta_d,beta_d1,ratio,beta,chi_ok,other_dims,mod2,source`: L=a+b; ν(a,b); β_d and β_(d−1) (rational, d=a+b−3); their ratio and sum; `chi_ok` (β_d and β_(d−1) reproduce ν, true in every row); `other_dims`, the total rational Betti number outside d and d−1 (0 where all dimensions were computed, empty otherwise); `mod2`, the nonzero Betti numbers mod 2; `source`, the dimensions whose ranks were computed (`hm(all dims)` is the ANS-127 table, `topk dims …` the layered computation of the addendum).

Qualifications that must be read with the table:
- **β_(d−1) at (8,5), (7,6) (a+b=13) and (10,4) is not computed.** It is derived from χ=ν, assuming that H̃_i=0 for all i<d−1, which was not checked there (`source` says so). Krstic's computation gives the same values 72, 189, 22, so the assumption holds for these three pairs (ANS-145, not refereed). (9,4) has β_(d−1)=10 computed directly.
- **(6,6) and (8,4): all dimensions were confirmed by a second, separate run** of the same programs with a smaller resource bound (recheck section of ANS-127, not refereed): (6,6) H̃_0–H̃_7=0, H8=71, H9=75 (mod 2: 74, 78); (8,4) H8=4, H9=64 (mod 2: 6, 66), all others 0. (Earlier: the low dimensions of (6,6) rested on a single run, and those of (8,4) on a run stopped after computing them.) **Not rerun in this way:** all dimensions of (7,5), (7,6), (10,4), and β_9 of (9,4).
- **The top-dimension method is probabilistic.** β_d at (8,5), (7,6), (10,4) (and the top dimension of (6,6)) comes from a random-projection rank (`top1` in the report; the `source` column lists these as `topk dims 10` or `11`), with failure probability about p^(−40) per prime p. It agreed with the exact method at (4,4), (5,5), (6,5), (8,4) and (6,6).
- In the `mod2` column, H8=74 H9=78 at (6,6) against rational 71, 75 is the effect of three copies of Z/2 in H_8(Z) (each raises the mod 2 Betti numbers in degrees 8 and 9 by one). Likewise H8=6 H9=66 at (8,4) (two copies), H4=1 H5=9 at (4,4) (one copy), and H11=158 at (10,4) (top dimension only; two copies in H_10(Z)).
- Ranks were computed mod 2, 3, 1000003 and 998244353; the rational values are those mod 1000003 and 998244353, which agree. See [the inventory](../proofs/results_2026-12-11d.md), §1.
- **Agreement with an independent computation.** All 41 rows (both Betti numbers, the `mod2` column and ν) agree with `betti.json` of Krstic's Zenodo record (DOI 10.5281/zenodo.24662811), including the rows not rerun here. The qualifications above remain: this is an agreement with another program, not a recomputation. Krstic's data also show that the concentration in d and d−1 seen in this table fails from (8,6) on (`proofs/results_2026-12-12b.md`; ANS-145, not refereed).

## Integral certificates for (4,4) and (5,4) (not refereed; mechanically checkable)

These certificates are later, independently made confirmations of Theorem 1(a),(b) of A. Krstic (preprint, Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811), which answered Babson–Hersh Question 1.1 first, with its own certificates; they are not new results (`proofs/results_2026-12-12a.md` §1). Two JSON files from [ANS-137](../reviews/ANS-137-claude-integral-certificate.md), byte-identical to the working files. Each is an object with keys `dim`, `modulus`, `times`, `cycle`, `witness`, `cocycle`; a simplex is written as a list of elements of V̄_(a,b) (from bottom to top), each element as a list of vectors [i,j], and each chain or cochain as a list of [simplex, coefficient].

| File | Size (bytes) | SHA-256 | Content |
|---|---:|---|---|
| `cert_4_4_torsion.json` | 707,205 | `f5c7f123fefcabfff4e2c8b21ac3333bcbd903623b4fa62ce3574019ea8d124f` | degree 4, modulus 2: integral cycle z (2,544 simplices), witness w with ∂w = 2z (848 simplices), mod 2 cocycle φ (28 simplices) with φ(z) = 1 |
| `cert_5_4_rational.json` | 458,448 | `b9ca35cb79f34a699bf482616a4d200268d843f73aebe6322debcd046b814b50` | degree 5, modulus 0: integral cycle z (1,536 simplices), integral cocycle φ (91 simplices) with φ(z) = 2 |

Check with `python3 compute/multiset_partition_homology.py 4 4 data/cert_4_4_torsion.json` (about 0.5 s) and `... 5 4 data/cert_5_4_rational.json` (about 11 s, about 1 GB of memory). The program (SHA-256 `bd9b83903488be5af12e54a43381f00266534cb366feadd0c93a96300a7d0fb9`) rebuilds the order complex from the definition, verifies the boundary identities and the cocycle condition over every simplex one dimension up, and then prints the integral homology. The program does not itself test that each simplex of a certificate lies in the complex; this was checked separately in the verification of this update (every simplex is a strictly increasing chain of V̄_(a,b) present in the complex). See [the inventory](../proofs/results_2026-12-11e.md), §3.
