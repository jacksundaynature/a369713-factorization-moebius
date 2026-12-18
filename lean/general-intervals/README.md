# Lean files for Paper 6 (general intervals)

Paper: [`../../papers/general-intervals/paper.md`](../../papers/general-intervals/paper.md). AI-written; no human has checked the files. Lean 4.33.1 with Mathlib, standard axioms only, no `sorry`. Compile with `build.sh` (usage in the file; about 45 seconds, about 3.3 GB).

| module | content | paper |
|---|---|---|
| `GenDefs.lean` | values in an additive commutative monoid; merging `VRefines`; the interval `GInt W y` and its partial order; realizations, groups `MSet`, `SumFree`, lower covers | Section 1, Definition 2.4 |
| `GenProd.lean` | `prod_iso_card`: (P1) and (P2) imply that the sum of multisets is an order isomorphism from the product of the two intervals; `prod_iso`: the same with (P2) replaced by injectivity; `gint_finite`: intervals are finite | Proposition 2.6 |
| `GenCov.lean` | description of the lower covers; Lemma 2.5 | Section 1, Lemma 2.5 |
| `GenLC.lean` | `lc_ne`: different non-simple elements of a sum-free interval have different sets of lower covers | Theorem 3.3 |
| `GenSame.lean` | `same_lc`: the three forms of two elements of rank at least two with the same lower covers | Theorem 3.5 |
| `GenNat.lean` | the three results for values in `Fin c → ℕ` (`prod_iso_card_nat`, `lc_ne_nat`, `same_lc_nat`) | |
| `GenGlue.lean` | families, packing, `br W z` = [z], realizations listed by their classes with at least two elements (`Real2`), `DSet`; Lemma 1.1 (`br_mem`, `br_surj`, `br_le`); `local_gluing`: a local gluing (`IsGluing`, conditions a, b, c) gives an order isomorphism | Lemma 1.1, Definition 1.2, Theorem 2.3 |
| `GenSep.lean` | `separated`: replacing a separated group `u^k v^ε` (k = 3, 4; ε = 0, 1) by `u^2` and `u^(k-1) v^ε` gives an isomorphic interval; the hypotheses C1, C2, C3a, C3b are (C1), (C2) and the two parts of (C3); the finite step is checked by kernel evaluation (`decide +kernel`) | Definition 5.1, Theorem 5.2 |

The general versions of Theorems 3.3 and 3.5 are stated for a cancellative additive commutative monoid with an additive map ℓ to ℕ that vanishes only at 0 and with `3 • a = 3 • b → a = b`; "non-simple" means at least two entries (with multiplicity) that are not in W, and the rank of Z is `W.card - Z.card`.
In Lean, the values are not assumed to be nonzero vectors; instead the theorems assume that 0 is not an entry of y.
