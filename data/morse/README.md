# morse/: kill-test of the lexicographic Babson–Hersh Morse route for A369713 — CLOSED

**Status.** The route was closed after the exact DP up to k = 60, which shows the count of
all-singleton critical chains growing like k^{ck}. All runs were stopped. The k = 18 all-x run and the ones-free
k = 30 / one-1 k = 28 columns are incomplete.

**Setting.**
- Poset: the interval [x, (k)] in the partition-refinement poset.
- Cover label: (−size of the new part, resulting partition as a descending tuple); smaller labels first.
- MSI: the segment c_{i−1}..c_{j+1} is not the greedy lex-min path of [c_{i−1}, c_{j+1}]. Truncation is greedy from
  the bottom.
- A chain is critical iff the truncated intervals cover all interior ranks; the critical cell has dimension #J − 1.

**Code.**
- `bh.py`: Python reference.
- `bhc.c` / `bhc2.c` / `bhc3.c` / `bhc4.c`: C. The later versions add, in turn, the inv/r statistic, the filter by
  number of 1s, and the critical-chain dump.
- `keys.py`: key, replicating inject.py verbatim.
- `classes.py`: class sizes and tie entropy.
- `breakdown.py`: breakdown by the number of 2s.

**Validation.** Σ(−1)^dim over critical cells = μ(x, (k)) for every x at every k run, with 0 mismatches. The code
reproduces 428 critical chains (k = 12, ≤ 7 parts) and the small cases 5432 → 6, 4332 → 3.

## All x ⊢ k

| k | Σ#crit | S(k) − 1 | ratio | max m per tree | max descents | max inv/r |
|---|---|---|---|---|---|---|
| 10 | 133 | 109 | 1.22 | 2 | 1 | 0.333 |
| 12 | 663 | 407 | 1.63 | 3 | 2 | 0.667 |
| 14 | 4,161 | 1,513 | 2.75 | 7 | 4 | 1.111 |
| 16 | 32,119 | 5,731 | 5.60 | 17 | 5 | 1.455 |

The maxima are attained at many-ones x: 3·2³·1^b for m, and 2⁴1^b for inv/r.

## Ones-free column (x with no part 1)

| k | Σ#crit | Σ\|μ\| | ratio | max m | max desc | max inv/r |
|---|---|---|---|---|---|---|
| 16 | 185 | 141 | 1.31 | 4 | 1 | 0.50 |
| 18 | 533 | 331 | 1.61 | 6 | 2 | 0.60 |
| 20 | 1,709 | 791 | 2.16 | 8 | 2 | 0.75 |
| 22 | 5,405 | 1,887 | 2.86 | 12 | 3 | 1.00 |
| 24 | 18,273 | 4,477 | 4.08 | 20 | 3 | 1.22 |
| 26 | 65,187 | 10,599 | 6.15 | 29 | 4 | 1.40 |
| 28 | 237,419 | 24,767 | 9.59 | 39 | 4 | 1.60 |

**By number of 2s (k = 24), crit/|μ|:** 1.6 (no 2s), 2.1, 2.9, 4.1, 6.1, 7.6, then 10.5 at six 2s.

## Exactly one 1

| k | Σ#crit | Σ\|μ\| | ratio | max m | max desc | max inv/r |
|---|---|---|---|---|---|---|
| 18 | 2,803 | 1,023 | 2.74 | 6 | 3 | 0.875 |
| 20 | 10,797 | 2,671 | 4.04 | 9 | 3 | 1.143 |
| 22 | 40,913 | 6,789 | 6.03 | 15 | 4 | 1.375 |
| 24 | 163,009 | 16,791 | 9.71 | 25 | 5 | 1.667 |
| 26 | 681,814 | 40,670 | 16.76 | 47 | 6 | 1.900 |

## key (tree, descent set, delayed set)

| k (all x) | critical chains | collisions | max class | max tie entropy |
|---|---|---|---|---|
| 12 | 657 | 0 | 1 | |
| 14 | 4,154 | 0 | 1 | log 8 |
| 16 | 32,111 | 26 | 2 | log 24 |

**Smallest collision.** x = 4·3·2⁴·1. Two equal-size nodes, 5 = 4+1 and 5 = 3+2, are created in swapped order.
D = {1} and delayed = {4} in both chains.

## Note on two slightly different totals

The Σ#crit table above (663 / 4,161 / 32,119 at k = 12, 14, 16) comes from `bhc.c`; the critical-chain dumps used
for the key test (`bhc4.c`) contain 657 / 4,154 / 32,111 chains at the same k. The difference (under 1%) between
the two program versions has not been tracked down. Both versions pass the Euler check (signed sum of critical
cells = μ) for every x. None of the conclusions depends on the exact totals.
