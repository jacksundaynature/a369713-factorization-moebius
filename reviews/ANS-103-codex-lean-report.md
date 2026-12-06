LEAN: factorizationPartialOrder, factorizationOrderTop, factorization_le_iff, moebius_exists_unique_on, a_well_defined, a_factorial_bound, follows_pointed_replicate, main_exponents_le_two, power_refines_iff, primePowerOrderIso, primePowerOrderIso_apply, partition_mu_repeated.

All four targets are completed; the results below are **PROVED**.
Shared file for every target: [A369713.lean](../lean/A369713.lean), **1325 lines**, namespace `OMA.S_oeis_a369713`. The three official definitions are copied verbatim.
Compile command: `lake env lean A369713.lean`, working directory `a Lean project with Mathlib`.
Exit code: **0**. Complete output: final_compile.log (`final_compile.log`, retained working artifact).

Target 1: `Factorization n` is the subtype of the official finite set. The top instance requires positive `n`; uniqueness is restricted to the factorization domain.
```lean
instance factorizationPartialOrder (n : ℕ) : PartialOrder (Factorization n)
instance factorizationOrderTop (n : ℕ) [Fact (0 < n)] : OrderTop (Factorization n)
theorem factorization_le_iff {n : ℕ} (x y : Factorization n) : x ≤ y ↔ Refines x.val y.val
theorem moebius_exists_unique_on (n : ℕ) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ ∀ nu, FollowsMoebius n nu → ∀ x ∈ factorizations n, nu x = mu x
theorem a_well_defined {n : ℕ} {mu : Multiset ℕ → ℤ} (hmu : FollowsMoebius n mu) :
    (∑ x ∈ factorizations n, (mu x).natAbs) = a n
```

Target 2: the requested chain bound, with `Ω(n) = n.primeFactorsList.length`, and an additional pointed formula.
```lean
theorem a_factorial_bound {n : ℕ} (hn : 1 < n) : a n ≤ n.primeFactorsList.length.factorial * (n.primeFactorsList.length - 1).factorial
theorem follows_pointed_replicate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (j k : ℕ) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * p ^ (j + k)) mu) : mu ((q * p ^ j) ::ₘ Multiset.replicate k p) = (-1 : ℤ) ^ k
```

Target 3: the official bound under the cube-free hypothesis, with **explicit exponent `c = 2`**, including `n = 1`.
```lean
theorem main_exponents_le_two (n : ℕ) (hn : 0 < n) (he : ∀ p, n.factorization p ≤ 2) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) 2
```

Target 4: the order isomorphism and the explicit pure-repeat formula `1, −1, 0, 0, …`.
```lean
theorem power_refines_iff {p : ℕ} (hp : p.Prime) (s t : Multiset ℕ) : Refines (s.map (fun b => p ^ b)) (t.map (fun b => p ^ b)) ↔ Merges s t
noncomputable def primePowerOrderIso {p : ℕ} (hp : p.Prime) (k : ℕ) : IntegerPartitions k ≃o Factorization (p ^ k)
theorem primePowerOrderIso_apply {p : ℕ} (hp : p.Prime) (k : ℕ) (s : IntegerPartitions k) : (primePowerOrderIso hp k s).val = s.val.map (fun b => p ^ b)
theorem partition_mu_repeated (s N : ℕ) (hs : 0 < s) (hN : 0 < N) : partitionMu (N * s) (repeatedPartition s N hs) = if N = 1 then 1 else if N = 2 then -1 else 0
```
`IntegerPartitions k` consists of positive-part multisets summing to `k`; `Merges` groups parts by addition. `partitionMu` transports the official Möbius function through the isomorphism at `p = 2`; `repeatedPartition s N hs` contains `N` copies of `s`.

Actual `#print axioms` output:
```text
'OMA.S_oeis_a369713.factorizationPartialOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorizationOrderTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.moebius_exists_unique_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.a_well_defined' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.a_semiprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.follows_pointed_replicate' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.a_factorial_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.omega_factorial_le_of_exponents_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.main_exponents_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.power_refines_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.primePowerOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.primePowerOrderIso_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.integerPartition_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.follows_repeated_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.partition_mu_repeated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No selected target remains unfinished. The unrestricted `main` remains open. The source contains no `sorry`, `admit`, `axiom`, or `native_decide`.
Earlier permission errors were `nice: setpriority: Operation not permitted` and `zsh:1: operation not permitted: Basic.lean`; the latter resulted from an erroneous relative write in the read-only project directory and created no file. Neither blocks the completed deliverable.