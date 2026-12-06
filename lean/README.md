# Machine-checked results for A369713

**PROVED (Lean).** `A369713.lean` was written by OpenAI Codex and recompiled by Claude; no human has read it. The publication request reports exit code 0 and no errors. This editorial update copies the 1,325-line source unchanged and does not run Lean.

`main_exponents_le_two` is the official open statement `main` restricted to positive n with all prime exponents ≤ 2, with c = 2. It includes n = 1. The unrestricted `main` remains open. The statements below do not formalize the fixed-row, regional, or rescaling results in the paper reports.

## Compilation and versions

Use Lean 4 with Mathlib. Put `A369713.lean` in the root of any project with the compatible Mathlib dependency, and run from that project:

```sh
lake env lean A369713.lean
```

The reference environment pins Lean `leanprover/lean4:v4.33.1` and Mathlib `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474` (read from the reference project's toolchain and package manifest). Other versions have not been tested here.

The source ends with `#print axioms` commands. The author's report records only `[propext, Classical.choice, Quot.sound]` for the declarations listed below. Claude separately recompiled and checked this exact axiom list for `main_exponents_le_two`, `a_factorial_bound`, `moebius_exists_unique_on`, `follows_pointed_replicate`, `primePowerOrderIso`, and `partition_mu_repeated`. No `sorry`, `admit`, added `axiom`, or `native_decide` occurs in the source. These compilation and axiom results are attributed to the reported runs, not a new run in this editorial task.

## Definitions and scope

The namespace is `OMA.S_oeis_a369713`. The definitions `factorizations`, `Refines`, and `FollowsMoebius` are identical to the official `statements/oeis-a369713.lean` in `lefttosolve2/open-math-agents`; this was also checked by a text comparison in this update. `Factorization n` is the subtype of `factorizations n`, and `a n` is the sum of natural absolute values of the constructed Möbius function. Uniqueness is on that finite domain, not on arbitrary multisets outside it.

`IntegerPartitions k` consists of multisets of positive integers summing to k. `Merges` groups parts by addition. `partitionMu` transports the official function through the prime-power isomorphism at p = 2. `repeatedPartition s N hs` is the partition with N copies of s. The factorial bound is elementary; the cube-free result is a restricted case of the original problem.

## Main declarations, with statements verbatim

Each block reproduces the declaration header directly from the source, omitting only its proof or implementation body.

### `factorizationPartialOrder`

```lean
instance factorizationPartialOrder (n : ℕ) : PartialOrder (Factorization n)
```

Factorizations form a partial order under the official refinement relation.

### `factorizationOrderTop`

```lean
instance factorizationOrderTop (n : ℕ) [Fact (0 < n)] : OrderTop (Factorization n)
```

For positive n, the factorization order has the official top element (empty at n = 1).

### `factorization_le_iff`

```lean
theorem factorization_le_iff {n : ℕ} (x y : Factorization n) : x ≤ y ↔ Refines x.val y.val
```

The subtype order is exactly the official relation Refines.

### `moebius_exists_unique_on`

```lean
theorem moebius_exists_unique_on (n : ℕ) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ ∀ nu, FollowsMoebius n nu → ∀ x ∈ factorizations n, nu x = mu x
```

A function satisfying the official recurrence exists and is unique on the finite factorization domain.

### `a_well_defined`

```lean
theorem a_well_defined {n : ℕ} {mu : Multiset ℕ → ℤ} (hmu : FollowsMoebius n mu) :
    (∑ x ∈ factorizations n, (mu x).natAbs) = a n
```

Every function satisfying that recurrence gives the same absolute sum a(n).

### `a_semiprime`

```lean
theorem a_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : a (p * q) = 2
```

The absolute sum is two for a product of two primes, including equal primes.

### `a_factorial_bound`

```lean
theorem a_factorial_bound {n : ℕ} (hn : 1 < n) : a n ≤ n.primeFactorsList.length.factorial * (n.primeFactorsList.length - 1).factorial
```

For n > 1 and K = Ω(n), the elementary chain bound is a(n) ≤ K!(K−1)!.

### `follows_pointed_replicate`

```lean
theorem follows_pointed_replicate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (j k : ℕ) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * p ^ (j + k)) mu) : mu ((q * p ^ j) ::ₘ Multiset.replicate k p) = (-1 : ℤ) ^ k
```

For distinct primes p and q, the pointed factorization with k separate copies of p has value (−1)^k.

### `omega_factorial_le_of_exponents_le_two`

```lean
theorem omega_factorial_le_of_exponents_le_two {n : ℕ} (hn : 0 < n)
    (he : ∀ p, n.factorization p ≤ 2) : n.primeFactorsList.length.factorial ≤ n
```

For positive n whose prime exponents are at most two, Ω(n)! ≤ n.

### `main_exponents_le_two`

```lean
theorem main_exponents_le_two (n : ℕ) (hn : 0 < n) (he : ∀ p, n.factorization p ≤ 2) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) 2
```

For positive n whose prime exponents are at most two, the official recurrence has an absolute sum at most n².

### `power_refines_iff`

```lean
theorem power_refines_iff {p : ℕ} (hp : p.Prime) (s t : Multiset ℕ) : Refines (s.map (fun b => p ^ b)) (t.map (fun b => p ^ b)) ↔ Merges s t
```

Refinement of prime-power multisets is equivalent to grouping their exponents by addition.

### `primePowerOrderIso`

```lean
noncomputable def primePowerOrderIso {p : ℕ} (hp : p.Prime) (k : ℕ) : IntegerPartitions k ≃o Factorization (p ^ k)
```

Integer partitions of k and factorizations of p^k are order-isomorphic for prime p.

### `primePowerOrderIso_apply`

```lean
theorem primePowerOrderIso_apply {p : ℕ} (hp : p.Prime) (k : ℕ) (s : IntegerPartitions k) : (primePowerOrderIso hp k s).val = s.val.map (fun b => p ^ b)
```

The order isomorphism sends each exponent b to the factor p^b.

### `integerPartition_le_iff`

```lean
theorem integerPartition_le_iff {k : ℕ} (s t : IntegerPartitions k) : s ≤ t ↔ Merges s.val t.val
```

The integer-partition order is exactly the grouping-by-addition relation Merges.

### `follows_repeated_factor`

```lean
theorem follows_repeated_factor {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (d ^ k) mu) : mu (Multiset.replicate k d) = if k = 1 then 1 else if k = 2 then -1 else 0
```

For d ≥ 2, the factorization into k identical factors has value 1, −1, or 0 according as k is 1, 2, or at least 3.

### `partition_mu_repeated`

```lean
theorem partition_mu_repeated (s N : ℕ) (hs : 0 < s) (hN : 0 < N) : partitionMu (N * s) (repeatedPartition s N hs) = if N = 1 then 1 else if N = 2 then -1 else 0
```

A partition consisting of N identical positive parts has top Möbius value 1, −1, 0, 0, ….

The preserved author report is [ANS-103](../reviews/ANS-103-codex-lean-report.md). Its references to compilation logs identify retained working artifacts, not additional published files.

## Second version (added later the same day)

`A369713.lean` is now a 2,289-line file whose first 1,325 lines are the file described above, unchanged. The added declarations `main_simple_prime_factor`, `main_bounded_exponents_explicit`, `main_bounded_exponents`, `a_simple_prime_column` and `partition_two_size_cancellation_one_one` are listed with their meaning in the repository README, section "Machine-checked (Lean)". Claude recompiled the whole file (exit code 0, no errors) and checked `#print axioms` = [propext, Classical.choice, Quot.sound] for these five and for `main_exponents_le_two`. No human has read the file.
