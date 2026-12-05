# Crosscut over the merge types, and μ = −Σ G·X̃

> Paper proof written by AI, not machine-checked, not refereed by a human.

Notation as in `upper_bounds.md` §0 and `merge_vanishing.md`.

## 1. The crosscut identity

Let A_1, …, A_t be the minimal single merges of ν (two parts of ν united). An element y ∈ [ν, w] is
**merge-free** if y ≱ A_i for all i, equivalently if every packing of ν into y is injective. Merge-free y have
ℓ(y) ≥ ℓ(ν).

**Proposition 1.1.** For ν < w: μ_𝒩(ν, w) = − Σ_{y ∈ (ν, w], y merge-free} μ(y, w) − X(ν, w), where

    X(ν, w) := Σ_{y ∈ ∪_i ↑A_i} μ(y, w)

(the top w belongs to exactly one of the two sums: to the first if w is merge-free over ν, to X otherwise)
can be computed from the order relations among upper bounds of the A_i alone, without Möbius values:
- for a principal up-set, Σ_{y ≥ m} μ(y, w) = [m = w] (column relation);
- for an antichain M, S(M) := Σ_{y ∈ ∪_{m∈M} ↑m} μ(y, w) = Σ_{∅≠T⊆M} (−1)^{|T|+1} S′(T), with S′({m}) = [m = w]
  and S′(T) = S(minimal common upper bounds of T) for |T| ≥ 2;
- X = S({A_1, …, A_t}). The recursion terminates because the sets of upper bounds shrink.

*Proof.* Inclusion–exclusion on the indicator functions of the up-sets ↑A_i, and the column relation
Σ_{z ∈ [x, w]} μ(z, w) = 0 for x < w, which splits [ν, w] into ν, the merge-free part, and ∪↑A_i. ∎

With a single merge type X = 0; this is the situation of `merge_vanishing.md`.

Checks: `compute/crosscut.py` at k = 13 for ν = 322, 3222, 3322, 422, 4322 gives X = −1, 1, 7, 0, 4, equal to the
direct sum of μ over ∪↑A_i.

## 2. Unrolling at w = (k)

Definitions.
- For y < z < (k), z is a **merge-free step** from y if no single merge of y packs into z. Steps may bump parts by
  any amount and may add new parts made of ones.
- X̃(y, (k)) := Σ { μ(z, (k)) : z ∈ (y, (k)], z = (k) or z not merge-free over y } (X of §1 with the top term
  included; ℓ(y) = 1 gives X̃ = 1).
- G(ν, y) := Σ over chains ν = y_0 → y_1 → … → y_m = y of merge-free steps, all y_i ≠ (k), of (−1)^m.

**Proposition 2.1.** μ(ν, (k)) = − Σ_y G(ν, y) · X̃(y, (k)).

*Proof.* Proposition 1.1 at w = (k) reads μ(ν, (k)) = −Σ_{merge-free z} μ(z, (k)) − X̃(ν, (k)). Apply it again to
each μ(z, (k)) and iterate. Every step strictly increases the element, so the iteration is finite, and the
accumulated signed sums over chains of merge-free steps are the G(ν, y). ∎

Verified for all ν at k = 13 (99 cores) and k = 16 (229 cores), 0 failures (`compute/unroll.py`).

The merge-free step relation is not transitive (22 → 32 → 43 are merge-free steps, but 22 → 43 is not, since
2 + 2 packs into the 4), so G is not a Möbius function.

## 3. Size of X (data)

Maximum over ν with ℓ(ν) ≥ 2 and |ν| ≤ k − 2 (`compute/xgrowth.py`). The row k = 30 is max |X̃| instead, computed
from full μ dumps (at k = 20 the two maxima coincide):

| k | max \|X\| | argmax ν | max \|μ\| | ratio |
|---|---|---|---|---|
| 12 | 1 | 422 | 34 | 0.03 |
| 14 | 10 | 3322 | 101 | 0.10 |
| 16 | 26 | 33222 | 311 | 0.08 |
| 18 | 60 | 332222 | 845 | 0.07 |
| 20 | 229 | 333222 | 1908 | 0.12 |
| 30 | 998331 | 4·3²·2⁶ | 22529406 | 0.044 |

X is not negligible: a bound |X̃(y, (k))| ≤ C^k is a genuine part of the open problem.
