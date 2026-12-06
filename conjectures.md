# Data-supported conjectures (not proved)

Notation: c_ν(m) := μ(ν ∪ 1^m, (|ν| + m)) for a core ν (all parts ≥ 2); 2^ℓ is the core of ℓ twos.

## 1. Peak rule (exact on 80 shapes)

Let w = 6^i 5^j 4^k, a = i + j + k, and P_w(z) = Σ_b μ_𝒩(3^b 2^{a−b}, w) z^b. Take one letter X per even bin, one
Y per 6 and one F per 5, and keep the words whose height (X: +1, Y: −1, F: 0) never goes below 0. Then

    P_w(z) = Σ_{words} (−y)^{#F} · y^{#peaks},   y = 1 − z,

where a peak is an X followed immediately by Y or by the end of the word. Verified with exact equality (sign
included) on all 80 shapes with a ≤ 6 (`compute/peakrule.py` against `data/rows_all.txt` from
`compute/nrowt.c`). At z = 0 this is the balanced-6 theorem (`proofs/basic.md` §4), which is proved; the general
statement is not.

## 2. (M) Majorisation by the 2-core with the same number of parts

    (M)   |c_ν(k − |ν|)| ≤ A_ν · max_{k′ ∈ [k−3, k]} |c_{2^ℓ}(k′ − 2ℓ)|,   ℓ = ℓ(ν),   with A_ν ≤ e^{c|ν|}.

Tested: every core with |ν| ≤ 12 at k = 30 and 40 (`data/coredata_12_40.json`), A_ν ≤ 4.1 and
log A_ν / |ν| ≤ 0.136; and the larger cores 5³3², 4⁴, 65432, 3⁶, 3²2⁴, 3·2⁵, 3³2³, 3²2⁵, 3³2⁴ up to k = 44–46
(`compute/stressM.sh`, `data/cM_*.txt`), largest A about 5 (for 3²2^{ℓ−2}), log A / |ν| ≤ 0.14.

## 3. (U2) Uniform bound for the 2-cores

    (U2)   |c_{2^a}(m)| ≤ A^a B^m.

Holds on all exact data with 2a + m ≤ 54 (`data/f_2a1b.tsv`) for (A, B) = (4, 1.961) and (2, 3.268). With A = 1 no B ≤ 27 works.

(M) with A_ν ≤ e^{c|ν|} together with (U2) (with A, B ≥ 1) implies S(k) ≤ (2e^c max(√A, B))^k (proved:
`reviews/ANS-073-codex-walk-bound.md` §5, refereed in `reviews/ANS-074-claude-referee.md`).

## 4. (W1), (W2): the walk sums of the assembly lemma

W(ν, y) is the signed unit-bump walk sum of `proofs/upper_bounds.md` §9 (it does not involve μ). With
h = |y| − |ν| and d(ν) the number of distinct part sizes of ν:

- (W1) |W(ν, y)| ≤ 2^h. Tested for ν = (3,2), (4,3,2), 2^4, 2^8, (3,3,2,2), (5,4,3,2) and others, k ≤ 30 (2^4 to
  k = 44, 2^8 to k = 36); the observed growth rates in h are 1.27–1.62 (`compute/fc/wsum.py`, `wsum2.py`, `wmax.py`).
- (W2) Σ_y |W(ν, y)| C^{−h} ≤ c^{d(ν)} for C ≥ 2.5. **Proved for every C > 5.2193** (c = 14 at C = 6,
  c = 14151 for C ≥ 5.22): `proofs/walk_bound.md`. Open for 2.5 ≤ C ≤ 5.2193. At k = 34 and C = 5.22 the sum is
  1.24 for ν = 2^ℓ and 3^ℓ (ℓ ≤ 8) and about 1.238^ℓ for staircases; at k ≤ 36 the largest sum at C = 2.5 is
  24.4 (ν = (7,6,5,4,3,2)).

(W2) alone does not imply S(k) ≤ C^k: by `proofs/walk_bound.md` §4, S(k) ≤ C^k is now equivalent to a uniform
exponential bound on the merge corrections and the terminal values, and the merged endpoints still compound
superexponentially over ℓ levels if they are bounded one level at a time, so cancellation among them is needed.

## 5. Dominant-part formula

See `proofs/basic.md` §0 (verified exactly at k = 12, 16, 20; not proved in general).
