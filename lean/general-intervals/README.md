# Lean files for Paper 6 (general intervals)

Paper: [`../../papers/general-intervals/paper.md`](../../papers/general-intervals/paper.md). AI-written; no human has checked the files. Lean 4.33.1 with Mathlib, standard axioms only, no `sorry`. Compile with `build.sh` (usage in the file; a few seconds, about 3 GB).

| module | content | paper |
|---|---|---|
| `GenDefs.lean` | values in an additive commutative monoid; merging `VRefines`; the interval `GInt W y` and its partial order; realizations, groups `MSet`, `SumFree`, lower covers | Section 1, Definition 2.4 |
| `GenProd.lean` | `prod_iso_card`: (P1) and (P2) imply that the sum of multisets is an order isomorphism from the product of the two intervals; `prod_iso`: the same with (P2) replaced by injectivity; `gint_finite`: intervals are finite | Proposition 2.6 |

In Lean, the values are not assumed to be nonzero vectors; instead the theorems assume that 0 is not an entry of y.
