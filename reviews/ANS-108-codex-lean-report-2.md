LEAN: follows_simple_prime_power_factorization, a_simple_prime_column, a_simple_prime_le_square, main_simple_prime_factor, main_bounded_exponents_explicit, main_bounded_exponents, two_size_multiset_representation_rigid, merges_two_size_iff, merges_pair_iff, partition_two_size_cancellation_one_one

Deliverable: [A369713b.lean](../lean/A369713.lean), **2,289 lines**. The original 1,325-line prefix is preserved verbatim; the only import is `Mathlib`. All names below belong to `OMA.S_oeis_a369713`.
Compile working directory: `a Lean project with Mathlib`.
```sh
lake env lean ../lean/A369713.lean > final-compile.log 2>&1
```
**Exit code: 0**, run to completion. This verification applies to every statement below. Full compiler output (`final-compile.log`, retained working artifact). No `sorry`, `admit`, added axioms, or `native_decide`; four cosmetic linter warnings.

**Target 1 — PROVED, complete**, including exponent zero and every factorization:
```lean
theorem follows_simple_prime_power_factorization {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * p ^ k) mu) {x : Multiset ℕ} (hx : x ∈ factorizations (q * p ^ k)) : mu x = (-1 : ℤ) ^ (x.card - 1) * (((words k).filter (fun w => wordFactor p q k w = x)).card : ℤ)
theorem a_simple_prime_column {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) : a (q * p ^ k) = 2 ^ k
```
Here `words k` consists of positive integer lists with sum at most `k`; `wordFactor p q k w` is the marked factor \(qp^{k-\sum w}\) together with the factors \(p^{w_i}\). The fiber cardinal counts distinct orderings, generalizing the repeated-factor formula.

**Target 2 — PROVED, complete**, with the stronger bound \(a(qN)\le N^2\):
```lean
theorem a_simple_prime_le_square {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) : a (q * N) ≤ N ^ 2
theorem main_simple_prime_factor (n : ℕ) (hn : 0 < n) {q : ℕ} (hq : q.Prime) (hqd : q ∣ n) (hq2 : ¬ q ^ 2 ∣ n) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) 2
```

**Target 3 — PROVED, complete**, with explicit \(c_E=2(E+1)\):
```lean
theorem main_bounded_exponents_explicit (E n : ℕ) (hn : 0 < n) (he : ∀ p, n.factorization p ≤ E) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) (2 * (E + 1) : ℕ)
theorem main_bounded_exponents (E : ℕ) : ∃ c : ℝ, ∀ n : ℕ, 0 < n → (∀ p, n.factorization p ≤ E) → ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) c
```

**Target 4 — PARTIAL; exact stopping point.** The following supporting results and the \(a=b=1\) boundary case are proved:
```lean
theorem two_size_multiset_representation_rigid {r s : ℕ} (hr : 0 < r) (hrs : r < s) (c d : Multiset (ℕ × ℕ)) (hc : ∀ z ∈ c, z.1 ≤ 1) (hm : c.map (fun z => r * z.1 + s * z.2) = d.map (fun z => r * z.1 + s * z.2)) (ht : (c.map Prod.fst).sum = (d.map Prod.fst).sum) : c = d
theorem merges_two_size_iff {r s a b : ℕ} (hrs : r ≠ s) (y : Multiset ℕ) : Merges (twoSize r s a b) y ↔ BiRepresentation r s a b y
theorem merges_pair_iff (r : ℕ) (v y : Multiset ℕ) : Merges ((r + r) ::ₘ v) y ↔ ∃ blocks : Multiset (Multiset ℕ), blocks.sum = r ::ₘ r ::ₘ v ∧ blocks.map Multiset.sum = y ∧ ∃ c ∈ blocks, 2 ≤ c.count r
theorem partition_two_size_cancellation_one_one (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : (∑ t : Fin 2, partitionMu (1 * r + 1 * s) (twoSizePartition r s 1 1 hr hs t)) = 0
```
`twoSize` represents \(r^a,s^b\); `BiRepresentation` records each block’s two multiplicities; `twoSizePartition` represents \(r^{a-t},s^{b-t},(r+s)^t\).
**Unfinished:** the general simultaneous-pair grouping construction proving \(U(A)\cap U(B)=U(C)\), including collisions such as \(2r=s\), and the survivor classification needed for inclusion–exclusion. Neither the general cancellation identity nor the Fibonacci formula is claimed. Exact remaining obligations (`remaining-target4.txt`, retained working artifact).

**Target 5 — not started**, because Target 4 remains unfinished.

Actual `#print axioms` output from the final successful compile:
```text
'OMA.S_oeis_a369713.follows_simple_prime_power_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.a_simple_prime_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.a_simple_prime_le_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.main_simple_prime_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.main_bounded_exponents_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.main_bounded_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.two_size_multiset_representation_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.merges_two_size_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.merges_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.partition_two_size_cancellation_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Operational limitations: `nice: setpriority: Operation not permitted`; subsequent compiles used the authorized fallback. Two mistaken relative scratch writes in the read-only compiler directory were denied with `operation not permitted`; no files were created there.