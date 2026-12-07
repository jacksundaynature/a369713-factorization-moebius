# Machine-checked results for A369713

**PROVED (Lean, compilation reported).** `A369713.lean` was written by OpenAI Codex and recompiled by Claude; no human has read it. The publication request reports exit code 0 and no errors. This editorial update copies the 2,289-line source unchanged, replacing the earlier 1,325-line file; that entire earlier file remains its byte-identical prefix. No Lean process was run in this editorial update.

The official open statement `main` is now proved on two classes: positive integers with a prime factor of exponent exactly one (c=2), and positive integers with all prime exponents at most E (c=2(E+1), for each fixed E). The earlier exponent-≤2 theorem retains the sharper c=2. The first class is the simple-prime case of Mirzavaziri–Yaqubi, not a claim of new mathematics. The unrestricted statement still needs a single c independent of the prime exponents on all powerful n>1, meaning every prime divisor has exponent at least two. Each individual n has finite exponents; the missing uniformity is as their maximum grows across this class. The case n=1 is already covered.

## Compilation and versions

Use Lean 4 with Mathlib. Put `A369713.lean` in the root of a compatible Mathlib project and run from that project:

```sh
lake env lean A369713.lean
```

The reference toolchain and package manifest pin Lean `leanprover/lean4:v4.33.1` and Mathlib `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`. These pins were read in this editorial update; compatibility with other versions was not tested.

ANS-108 reports a successful compile, four cosmetic linter warnings, and axiom lists containing only `[propext, Classical.choice, Quot.sound]` for its ten named target declarations. The publication request reports a separate successful recompilation and that exact axiom list for `main_simple_prime_factor`, `main_bounded_exponents_explicit`, `main_bounded_exponents`, `a_simple_prime_column`, `partition_two_size_cancellation_one_one`, and `main_exponents_le_two`. The first publication also reported separate axiom checks for `a_factorial_bound`, `moebius_exists_unique_on`, `follows_pointed_replicate`, `primePowerOrderIso`, and `partition_mu_repeated`. The source contains no `sorry`, `admit`, added `axiom`, or `native_decide`. Compilation and axiom results are attributed to those reported runs, not a new run here.

## Definitions and scope

The namespace is `OMA.S_oeis_a369713`. The official definitions `factorizations`, `Refines`, and `FollowsMoebius` lie in the unchanged prefix; the preceding publication reports their text comparison with `statements/oeis-a369713.lean` in `lefttosolve2/open-math-agents`. `Factorization n` is the subtype of `factorizations n`; `a n` is the sum of natural absolute values of the constructed Möbius function. Uniqueness applies on the finite factorization domain, not to arbitrary multisets outside it.

`IntegerPartitions k` consists of multisets of positive integers summing to k. `Merges` groups parts by addition; `partitionMu` transports the official function through the prime-power isomorphism at p=2. `repeatedPartition s N hs` has N copies of s. `twoSize r s a b` has a copies of r and b copies of s; `BiRepresentation` records each block’s two multiplicities. `twoSizePartition` represents r^(a−t),s^(b−t),(r+s)^t.

The two-size cancellation identity is formalized only for a=b=1. The general simultaneous-pair grouping argument, including arithmetic collisions such as 2r=s, and its survivor classification remain unfinished. The general cancellation identity and Fibonacci formulas are paper results, not formalized here. Fixed-row rationality, regional estimates, rescaling identities, and block-sum topology are also outside this Lean file.

## Main declarations, with statements verbatim

Every block below is the exact declaration header from the source, with only the proof or implementation body omitted. The list includes all main declarations from both author reports and additional supporting bounds.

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

### `follows_simple_prime_power_factorization`

```lean
theorem follows_simple_prime_power_factorization {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * p ^ k) mu) {x : Multiset ℕ} (hx : x ∈ factorizations (q * p ^ k)) : mu x = (-1 : ℤ) ^ (x.card - 1) * (((words k).filter (fun w => wordFactor p q k w = x)).card : ℤ)
```

For distinct primes p and q and k ≥ 0, every factorization of qp^k has Möbius value equal to its signed number of representing words. Here words are positive integer lists of sum at most k; the marked factor is qp^(k−sum w), and the remaining factors are p^(w_i).

### `a_simple_prime_column`

```lean
theorem a_simple_prime_column {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) : a (q * p ^ k) = 2 ^ k
```

For distinct primes p and q, a(qp^k)=2^k for every k ≥ 0, including a(q)=1.

### `card_boundedWords_le_square`

```lean
theorem card_boundedWords_le_square (n : ℕ) : (boundedWords n).card ≤ n ^ 2
```

There are at most n² ordered lists of integers greater than one with product at most n (including the empty list when permitted).

### `a_simple_prime_eq_card`

```lean
theorem a_simple_prime_eq_card {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) :
    a (q * N) = (divisorWords N).card
```

For prime q not dividing positive N, a(qN) equals the number of ordered lists of integers greater than one whose product divides N; the empty list is included.

### `a_simple_prime_le_square`

```lean
theorem a_simple_prime_le_square {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) : a (q * N) ≤ N ^ 2
```

For prime q not dividing positive N, the stronger estimate a(qN)≤N² holds. This formalizes the simple-prime mechanism of Mirzavaziri–Yaqubi.

### `main_simple_prime_factor`

```lean
theorem main_simple_prime_factor (n : ℕ) (hn : 0 < n) {q : ℕ} (hq : q.Prime) (hqd : q ∣ n) (hq2 : ¬ q ^ 2 ∣ n) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) 2
```

The official statement main holds with c=2 for every positive n having a prime q with q dividing n and q² not dividing n; other prime exponents are unrestricted.

### `omega_factorial_le_of_bounded_exponents`

```lean
theorem omega_factorial_le_of_bounded_exponents {n E : ℕ} (hn : 0 < n)
    (he : ∀ p, n.factorization p ≤ E) : n.primeFactorsList.length.factorial ≤ n ^ (E + 1)
```

For positive n with every prime exponent at most E, Ω(n)!≤n^(E+1).

### `a_le_of_bounded_exponents`

```lean
theorem a_le_of_bounded_exponents {n E : ℕ} (hn : 0 < n)
    (he : ∀ p, n.factorization p ≤ E) : a n ≤ n ^ (2 * (E + 1))
```

For positive n with every prime exponent at most E, a(n)≤n^(2(E+1)), including n=1.

### `main_bounded_exponents_explicit`

```lean
theorem main_bounded_exponents_explicit (E n : ℕ) (hn : 0 < n) (he : ∀ p, n.factorization p ≤ E) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) (2 * (E + 1) : ℕ)
```

The official recurrence and bound hold with explicit c=2(E+1) whenever all prime exponents are at most E.

### `main_bounded_exponents`

```lean
theorem main_bounded_exponents (E : ℕ) : ∃ c : ℝ, ∀ n : ℕ, 0 < n → (∀ p, n.factorization p ≤ E) → ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧ (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) c
```

For each fixed E there is one exponent c valid for every positive n with prime exponents at most E. This is ∀E ∃c_E, not the unrestricted ∃c ∀n.

### `two_size_representation_rigid`

```lean
theorem two_size_representation_rigid {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hrs : r < s) (u v u' v' : ι → ℕ)
    (hu : ∀ i, u i ≤ 1) (htotal : ∑ i, u i = ∑ i, u' i)
    (hbin : ∀ i, r * u i + s * v i = r * u' i + s * v' i) : u = u' ∧ v = v'
```

For 0<r<s, equal indexed scalar block weights and equal total r-count force identical two-size representations if each original block has at most one r.

### `two_size_multiset_representation_rigid`

```lean
theorem two_size_multiset_representation_rigid {r s : ℕ} (hr : 0 < r) (hrs : r < s) (c d : Multiset (ℕ × ℕ)) (hc : ∀ z ∈ c, z.1 ≤ 1) (hm : c.map (fun z => r * z.1 + s * z.2) = d.map (fun z => r * z.1 + s * z.2)) (ht : (c.map Prod.fst).sum = (d.map Prod.fst).sum) : c = d
```

The analogous rigidity holds for unordered multisets of two-size block counts, including arithmetic collisions allowed by the stated hypotheses.

### `merges_two_size_iff`

```lean
theorem merges_two_size_iff {r s a b : ℕ} (hrs : r ≠ s) (y : Multiset ℕ) : Merges (twoSize r s a b) y ↔ BiRepresentation r s a b y
```

For distinct sizes r and s, grouping r^a,s^b is equivalent to a multiset of block multiplicity pairs with the required totals and scalar sums.

### `merges_pair_iff`

```lean
theorem merges_pair_iff (r : ℕ) (v y : Multiset ℕ) : Merges ((r + r) ::ₘ v) y ↔ ∃ blocks : Multiset (Multiset ℕ), blocks.sum = r ::ₘ r ::ₘ v ∧ blocks.map Multiset.sum = y ∧ ∃ c ∈ blocks, 2 ≤ c.count r
```

Grouping a premerged pair of r parts is equivalent to a grouping of the original parts with at least two copies of r in one block.

### `partition_two_size_cancellation_one_one`

```lean
theorem partition_two_size_cancellation_one_one (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : (∑ t : Fin 2, partitionMu (1 * r + 1 * s) (twoSizePartition r s 1 1 hr hs t)) = 0
```

For positive r,s, the two terms μ(r,s)+μ(r+s) sum to zero. Only multiplicities a=b=1 are proved here; this declaration also allows r=s.

The preserved author reports are [ANS-103](../reviews/ANS-103-codex-lean-report.md) and [ANS-108](../reviews/ANS-108-codex-lean-report-2.md). References to compilation logs and remaining-obligation files describe retained working artifacts, not additional published files.
