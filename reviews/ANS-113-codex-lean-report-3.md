LEAN: a_le_partitionMass; partition_two_size_cancellation; partition_mu_two_equal_even; partition_mu_two_equal_odd; Walk.valid_walk_involution; Walk.mem_fixedWalks; Walk.fixed_walk_mass_count_bound.

Delivered [A369713c.lean](../lean/A369713.lean), 5,067 lines. Its first 2,289 lines are byte-identical to the previously published Lean file.
The namespace is `OMA.S_oeis_a369713`; target 4 uses its nested namespace `Walk`.
The following full-file compile validates every statement below, from working directory `a compatible Mathlib project`:
```sh
lake env lean ../lean/A369713.lean
```
**Exit code: 0.** Compiler log (`final-compile.log`, retained working artifact): no errors or `sorryAx`; linter warnings remain. No `sorry`, `admit`, added `axiom`, or `native_decide` occurs.

**1. PROVED: unconditional embedding for every positive integer**, choosing the embedding alternative.
```lean
noncomputable def partitionMass (k : ℕ) : ℕ := ∑ s : IntegerPartitions k, (partitionMu k s).natAbs
theorem a_le_partitionMass (n : ℕ) (hn : 0 < n) : a n ≤ partitionMass (n.divisors.card - 1)
```
`'OMA.S_oeis_a369713.a_le_partitionMass' depends on axioms: [propext, Classical.choice, Quot.sound]`

**2. PROVED: general two-size cancellation.** `twoSizePartition` represents the parts \(r^{a-t},s^{b-t},(r+s)^t\).
```lean
theorem partition_two_size_cancellation (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) (ha : 0 < a) (hb : 0 < b) :
    (∑ t : Fin (min a b + 1), partitionMu (a * r + b * s)
      (twoSizePartition r s a b hr hs t)) = 0
```
`'OMA.S_oeis_a369713.partition_two_size_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]`

**3. PROVED: both Fibonacci formulas.** `twoEqualPartition r s m hr hs` represents two copies of \(r\) and \(m\) copies of \(s\).
```lean
theorem partition_mu_two_equal_even (r s j : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    partitionMu (2 * r + (2 * j) * s) (twoEqualPartition r s (2 * j) hr hs) =
      1 - 2 * (Nat.fib (j + 1) : ℤ)
theorem partition_mu_two_equal_odd (r s j : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    partitionMu (2 * r + (2 * j + 1) * s) (twoEqualPartition r s (2 * j + 1) hr hs) =
      (Nat.fib (j + 3) : ℤ) - 1
```
`'OMA.S_oeis_a369713.partition_mu_two_equal_even' depends on axioms: [propext, Classical.choice, Quot.sound]`
`'OMA.S_oeis_a369713.partition_mu_two_equal_odd' depends on axioms: [propext, Classical.choice, Quot.sound]`

**4. PROVED: the requested combinatorial core for multisets of naturals.**
Steps canonically list selected values in decreasing order, retaining multiplicities; allowed selections contain no consecutive values. `Valid` checks availability and allowedness. `toggle` splits or merges at the first eligible position; `finish` is the endpoint. `fixedWalks y h` contains exactly its fixed walks with total-size increment \(h\), and \(d=y.toFinset.card\).
```lean
theorem valid_walk_involution (y : Multiset ℕ) (w : List (List ℕ)) (h : Valid y w) :
    Valid y (toggle w) ∧ finish y (toggle w) = finish y w ∧ toggle (toggle w) = w ∧
    (toggle w ≠ w → (-1 : ℤ) ^ (toggle w).length = -((-1 : ℤ) ^ w.length))
theorem mem_fixedWalks (y : Multiset ℕ) (h : ℕ) (w : List (List ℕ)) :
    w ∈ fixedWalks y h ↔ Valid y w ∧ toggle w = w ∧ (finish y w).sum = y.sum + h
theorem fixed_walk_mass_count_bound (y : Multiset ℕ) (h : ℕ) (x : ℝ) (hx : 1 < x) :
    ((fixedWalks y h).card : ℝ) ≤ x ^ y.toFinset.card * (1 + 1 / (x - 1) + x ^ 2) ^ h
```
`'OMA.S_oeis_a369713.Walk.valid_walk_involution' depends on axioms: [propext, Classical.choice, Quot.sound]`
`'OMA.S_oeis_a369713.Walk.mem_fixedWalks' depends on axioms: [propext, Classical.choice, Quot.sound]`
`'OMA.S_oeis_a369713.Walk.fixed_walk_mass_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]`

**Stopping point:** targets 1–3 and target 4’s explicitly permitted combinatorial core are complete. The terminal-truncation and \(R\)-weighted extension of `walk_bound.md` were not formalized; no unresolved obstacle remains within the selected scope. The open scalar exponential bound was not attempted.
**Environment:** the sandbox refused `nice -n 15`; subsequent compilation used the explicitly authorized fallback without `nice`.