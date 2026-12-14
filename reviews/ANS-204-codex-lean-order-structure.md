LEAN: factorization_covBy_iff_pairMerges, factorization_covBy_iff_elementaryMerge, factorization_covBy_card, factorization_card_le_omega, factorization_covBy_rank, refines_add_primes_iff, containmentOrderIso, containmentOrderIso_apply, containmentTop_val, containmentOrderIso_one, factorization_upper_diamond, simple_prime_factorizationCount, factorizationCount_one, prime_pow_five_common_covers, factorization_prime_pow_five_no_join, rank_two_middle_bound, rank_two_middle_bound_of_card_le_four

**PROVED:** T1–T4 and the negative half of T5. **T6 is partial.** Deliverable: [FactorizationOrder.lean](FactorizationOrder.lean), **855 lines**, namespace `OMA.S_oeis_a369713`.
Official declarations were copied verbatim and independently compared with the source. The file contains no forbidden proof constructs or local absolute paths. A separate AI review found no correctness issues in the stated results.
`ElementaryMerge` replaces two occurrences, allowing equal values. `factorizationRank x = n.primeFactorsList.length - x.val.card`. `containmentPrimes d n` is the multiset `(n / d).primeFactorsList`. `factorizationCount n k` counts factorizations with exactly `k` factors; `intervalMiddles x y` contains the strict intermediate factorizations.

Final validation for **every declaration below**: `cd <formal-conjectures> && lake env lean -M 4096 /absolute/path/to/FactorizationOrder.lean` — **exit code 0**, no warnings or errors; [complete log](compile-final.log).
The initial broad import exceeded its 4096 MB Lean limit; narrower imports resolved this. `nice` was denied. Resource profiling was blocked by `sysctl`; that failed wrapper run is not counted as successful validation.

Verbatim declaration signatures, with proof bodies omitted:
```lean
-- T1: FactorizationOrder.lean, lines 369–469 (101 lines).
theorem factorization_covBy_iff_elementaryMerge {n : ℕ} (x y : Factorization n) :
    x ⋖ y ↔ ElementaryMerge x.val y.val
theorem factorization_covBy_card {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    y.val.card + 1 = x.val.card
theorem factorization_covBy_rank {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    factorizationRank y = factorizationRank x + 1
-- T2: FactorizationOrder.lean, lines 470–613 (144 lines).
noncomputable def containmentOrderIso {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    Factorization d ≃o Set.Iic (containmentTop hd hn)
theorem containmentOrderIso_apply {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (x : Factorization d) :
    (containmentOrderIso hd hn x).val.val = x.val + containmentPrimes d n
theorem containmentTop_val {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    (containmentTop hd hn).val = (if d = 1 then 0 else {d}) + containmentPrimes d n
theorem containmentOrderIso_one {n : ℕ} (hn : 0 < n) (x : Factorization 1) :
    (containmentOrderIso (one_dvd n) hn x).val.val = (n.primeFactorsList : Multiset ℕ)
-- T3: FactorizationOrder.lean, lines 614–664 (51 lines).
theorem factorization_upper_diamond {n : ℕ} {z x y : Factorization n}
    (hzx : z ⋖ x) (hzy : z ⋖ y) (hxy : x ≠ y) :
    ∃ w : Factorization n, x ⋖ w ∧ y ⋖ w
-- T4: FactorizationOrder.lean, lines 665–747 (83 lines).
theorem simple_prime_factorizationCount {q N k : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) (hk : 1 ≤ k) :
    factorizationCount (q * N) k = ∑ d ∈ N.divisors, factorizationCount d (k - 1)
theorem factorizationCount_one (k : ℕ) :
    factorizationCount 1 k = if k = 0 then 1 else 0
-- T5: FactorizationOrder.lean, lines 748–811 (64 lines).
theorem prime_pow_five_common_covers {p : ℕ} (hp : p.Prime) :
    ∃ x y u v : Factorization (p ^ 5),
      x ≠ y ∧ u ≠ v ∧ x ⋖ u ∧ y ⋖ u ∧ x ⋖ v ∧ y ⋖ v
theorem factorization_prime_pow_five_no_join {p : ℕ} (hp : p.Prime) :
    ∃ x y : Factorization (p ^ 5), ¬ ∃ w, IsLUB ({x, y} : Set (Factorization (p ^ 5))) w
-- T6: FactorizationOrder.lean, lines 812–853 (42 lines); partial only.
theorem rank_two_middle_bound {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) :
    (intervalMiddles x y).card ≤ x.val.card.choose 2
theorem rank_two_middle_bound_of_card_le_four {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) (hx : x.val.card ≤ 4) :
    (intervalMiddles x y).card ≤ 6
```

`#print axioms` output:
```text
'OMA.S_oeis_a369713.factorization_covBy_iff_pairMerges' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_covBy_iff_elementaryMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_covBy_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_card_le_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_covBy_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.refines_add_primes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.containmentOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.containmentOrderIso_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.containmentTop_val' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.containmentOrderIso_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_upper_diamond' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.simple_prime_factorizationCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorizationCount_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.prime_pow_five_common_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorization_prime_pow_five_no_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.rank_two_middle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.rank_two_middle_bound_of_card_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**T5 scope:** the witnesses have exponent partitions `1+1+3`, `1+2+2`, with distinct minimal common upper bounds `1+4`, `2+3`. This proves non-latticehood. The optional positive half for `k ≤ 4` was not pursued.
**T6 unfinished:** the binomial bound does not imply six when the lower endpoint has more than four factors. The missing lemma must classify all middle merges relative to a triple or two-pair grouping, including spectator factors equal to complementary products. That classification and the alternative squarefree order isomorphism remain unformalized.
I am an AI system. No human has read the delivered file.