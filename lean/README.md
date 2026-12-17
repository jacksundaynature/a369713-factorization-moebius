# Machine-checked results for A369713

**PROVED (Lean, compilation reported).** `A369713.lean` was written by OpenAI Codex and recompiled by Claude; no human has read it. The publication request reports exit code 0 and no errors. This editorial update copies the 5,067-line source unchanged, replacing the earlier 2,289-line file; that entire earlier file remains its byte-identical prefix. No Lean process was run in this editorial update.

The official open statement `main` is now proved on two classes: positive integers with a prime factor of exponent exactly one (c=2), and positive integers with all prime exponents at most E (c=2(E+1), for each fixed E). The earlier exponent-≤2 theorem retains the sharper c=2. The first class is the simple-prime case of Mirzavaziri–Yaqubi, not a claim of new mathematics. The unrestricted statement still needs a single c independent of the prime exponents on all powerful n>1, meaning every prime divisor has exponent at least two. Each individual n has finite exponents; the missing uniformity is as their maximum grows across this class. The case n=1 is already covered.

## Compilation and versions

Use Lean 4 with Mathlib. Put `A369713.lean` in the root of a compatible Mathlib project and run from that project:

```sh
lake env lean A369713.lean
```

The reference toolchain and package manifest pin Lean `leanprover/lean4:v4.33.1` and Mathlib `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`. These pins were recorded in the preceding editorial update; compatibility with other versions was not tested.

ANS-108 reports a successful compile, four cosmetic linter warnings, and axiom lists containing only `[propext, Classical.choice, Quot.sound]` for its ten named target declarations. The previous publication request reports a separate successful recompilation and that exact axiom list for `main_simple_prime_factor`, `main_bounded_exponents_explicit`, `main_bounded_exponents`, `a_simple_prime_column`, `partition_two_size_cancellation_one_one`, and `main_exponents_le_two`. The first publication also reported separate axiom checks for `a_factorial_bound`, `moebius_exists_unique_on`, `follows_pointed_replicate`, `primePowerOrderIso`, and `partition_mu_repeated`. The source contains no `sorry`, `admit`, added `axiom`, or `native_decide`. Compilation and axiom results are attributed to those reported runs, not a new run here.

## Definitions and scope

The namespace is `OMA.S_oeis_a369713`. The official definitions `factorizations`, `Refines`, and `FollowsMoebius` lie in the unchanged prefix; the preceding publication reports their text comparison with `statements/oeis-a369713.lean` in `lefttosolve2/open-math-agents`. `Factorization n` is the subtype of `factorizations n`; `a n` is the sum of natural absolute values of the constructed Möbius function. Uniqueness applies on the finite factorization domain, not to arbitrary multisets outside it.

`IntegerPartitions k` consists of multisets of positive integers summing to k. `Merges` groups parts by addition; `partitionMu` transports the official function through the prime-power isomorphism at p=2. `repeatedPartition s N hs` has N copies of s. `twoSize r s a b` has a copies of r and b copies of s; `BiRepresentation` records each block’s two multiplicities. `twoSizePartition` represents r^(a−t),s^(b−t),(r+s)^t.

The general two-size cancellation identity for positive distinct sizes and positive multiplicities, both Fibonacci formulas, and the unconditional embedding a(n)≤S(τ(n)−1) are now formalized. Here S(k)=partitionMass k is the total absolute top Möbius mass over integer partitions of k. The nested namespace `Walk` formalizes the endpoint-preserving sign-reversing involution, exact fixed-walk enumeration, and the fixed-walk mass count. Terminal truncation and the R-weighted extension of `proofs/walk_bound.md` are not formalized, so (W2) itself is not a Lean theorem here. Fixed-row rationality, regional estimates, rescaling identities, and block-sum topology remain outside the Lean file.

## Main declarations, with statements verbatim

Every block below is the exact declaration header from the source, with only the proof or implementation body omitted. The list includes all main declarations from all three author reports and additional supporting bounds.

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

For positive r,s, the two terms μ(r,s)+μ(r+s) sum to zero. This retained special-case declaration also allows r=s; the general theorem below assumes r≠s.

The preserved author reports are [ANS-103](../reviews/ANS-103-codex-lean-report.md) and [ANS-108](../reviews/ANS-108-codex-lean-report-2.md). References to compilation logs and remaining-obligation files describe retained working artifacts, not additional published files.

## Third-file verification provenance

The publication request reports that the full 5,067-line file was recompiled on 2026-12-07 (exit code 0, zero errors), with axiom lists exactly `[propext, Classical.choice, Quot.sound]` for `a_le_partitionMass`, `partition_two_size_cancellation`, `partition_mu_two_equal_even`, `partition_mu_two_equal_odd`, `Walk.valid_walk_involution`, `Walk.mem_fixedWalks`, `Walk.fixed_walk_mass_count_bound`, `main_simple_prime_factor`, and `main_bounded_exponents_explicit`. [ANS-113](../reviews/ANS-113-codex-lean-report-3.md) is the third author report. No Lean compilation or axiom check was performed for this editorial update.

## Additional declarations and definitions

The previous declaration entries above are retained. The blocks below reproduce source headers, or complete short definitions, verbatim. Names prefixed by `Walk.` are in `OMA.S_oeis_a369713.Walk`; their source declarations use the short name inside that namespace.

### `partitionMass`

```lean
noncomputable def partitionMass (k : ℕ) : ℕ := ∑ s : IntegerPartitions k, (partitionMu k s).natAbs
```

S(k), the sum of absolute top Möbius values over all integer partitions of k, including S(0)=1.

### `a_le_partitionMass`

```lean
theorem a_le_partitionMass (n : ℕ) (hn : 0 < n) : a n ≤ partitionMass (n.divisors.card - 1)
```

For every positive n, a(n)≤S(τ(n)−1), with τ(n)=n.divisors.card. This unconditional embedding bound does not supply a polynomial bound on a(n).

### `twoSizePartition`

```lean
def twoSizePartition (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s)
    (t : Fin (min a b + 1)) : IntegerPartitions (a * r + b * s)
```

The partition with a−t copies of r, b−t copies of s, and t copies of r+s. The finite index guarantees 0≤t≤min(a,b).

### `partition_two_size_cancellation`

```lean
theorem partition_two_size_cancellation (r s a b : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) (ha : 0 < a) (hb : 0 < b) :
    (∑ t : Fin (min a b + 1), partitionMu (a * r + b * s)
      (twoSizePartition r s a b hr hs t)) = 0
```

For positive distinct r,s and a,b≥1, the sum of the top Möbius values of those min(a,b)+1 partitions is zero; no coprimality assumption is needed.

### `twoEqualPartition`

```lean
def twoEqualPartition (r s m : ℕ) (hr : 0 < r) (hs : 0 < s) :
    IntegerPartitions (2 * r + m * s)
```

The integer partition with two copies of r and m copies of s.

### `partition_mu_two_equal_even`

```lean
theorem partition_mu_two_equal_even (r s j : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    partitionMu (2 * r + (2 * j) * s) (twoEqualPartition r s (2 * j) hr hs) =
      1 - 2 * (Nat.fib (j + 1) : ℤ)
```

For positive distinct r,s and j≥0, μ(r²,s^(2j))=1−2F_(j+1), where F_0=0 and F_1=1.

### `partition_mu_two_equal_odd`

```lean
theorem partition_mu_two_equal_odd (r s j : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    partitionMu (2 * r + (2 * j + 1) * s) (twoEqualPartition r s (2 * j + 1) hr hs) =
      (Nat.fib (j + 3) : ℤ) - 1
```

For positive distinct r,s and j≥0, μ(r²,s^(2j+1))=F_(j+3)−1.

### `Walk.Allowed`

```lean
def Allowed (e : List ℕ) : Prop := ∀ a ∈ e, ∀ b ∈ e, a + 1 ≠ b
```

A selection contains no two consecutive natural values; repeated equal values are allowed.

### `Walk.GoodStep`

```lean
def GoodStep (e : List ℕ) : Prop := e ≠ [] ∧ e.Pairwise (fun a b => b ≤ a) ∧ Allowed e
```

A step is a nonempty list in decreasing order, retaining multiplicities, with an allowed selection.

### `Walk.Good`

```lean
def Good (w : List (List ℕ)) : Prop := ∀ e ∈ w, GoodStep e
```

Every step in the walk is a good step.

### `Walk.CanMerge`

```lean
def CanMerge (a : ℕ) (e : List ℕ) : Prop := (∀ b ∈ e, b ≤ a) ∧ Allowed (a :: e)
```

The singleton value can be prepended to the next step while retaining decreasing order and allowedness.

### `Walk.toggle`

```lean
noncomputable def toggle : List (List ℕ) → List (List ℕ)
  | [] => []
  | [] :: w => [] :: toggle w
  | (a :: b :: e) :: w => [a] :: (b :: e) :: w
  | [a] :: [] => [[a]]
  | [a] :: e :: w => if CanMerge a e then (a :: e) :: w else [a] :: toggle (e :: w)
```

At the first eligible position, split off a singleton or merge it into the next step; continue past ineligible singleton positions.

### `Walk.bump`

```lean
def bump (y : Multiset ℕ) (e : List ℕ) : Multiset ℕ :=
  y - (e : Multiset ℕ) + (e : Multiset ℕ).map Nat.succ
```

Replace every selected occurrence of a part by its successor; availability is required separately by Valid.

### `Walk.Valid`

```lean
def Valid : Multiset ℕ → List (List ℕ) → Prop
  | _, [] => True
  | y, e :: w => (e : Multiset ℕ) ≤ y ∧ GoodStep e ∧ Valid (bump y e) w
```

Each step selects available occurrences, is a good step, and leaves a valid remaining walk after the bump.

### `Walk.finish`

```lean
def finish : Multiset ℕ → List (List ℕ) → Multiset ℕ
  | y, [] => y
  | y, e :: w => finish (bump y e) w
```

Apply successive bumps to obtain the final multiset.

### `Walk.valid_walk_involution`

```lean
theorem valid_walk_involution (y : Multiset ℕ) (w : List (List ℕ)) (h : Valid y w) :
    Valid y (toggle w) ∧ finish y (toggle w) = finish y w ∧ toggle (toggle w) = w ∧
    (toggle w ≠ w → (-1 : ℤ) ^ (toggle w).length = -((-1 : ℤ) ^ w.length))
```

On valid walks, toggle preserves validity and the endpoint, is involutive, and reverses (−1)^(number of steps) unless fixed.

### `Walk.Next`

```lean
def Next (last : Option ℕ) (v : ℕ) : Prop :=
  match last with
  | none => True
  | some a => a < v ∨ v + 1 = a
```

With no previous value, every value is permitted; otherwise the next value is larger, or exactly one less.

### `Walk.moves`

```lean
noncomputable def moves (y : Multiset ℕ) (last : Option ℕ) : Finset ℕ :=
  y.toFinset.filter (Next last)
```

The distinct currently available values permitted by Next.

### `Walk.upperValues`

```lean
noncomputable def upperValues (y : Multiset ℕ) (last : Option ℕ) : Finset ℕ :=
  match last with
  | none => y.toFinset
  | some a => y.toFinset.filter (fun v => a < v)
```

The distinct available values strictly greater than the last value, or all distinct values initially.

### `Walk.potential`

```lean
noncomputable def potential (y : Multiset ℕ) (last : Option ℕ) : ℕ := (upperValues y last).card
```

The number of available upper values used in the counting argument.

### `Walk.fixedWords`

```lean
noncomputable def fixedWords (y : Multiset ℕ) (last : Option ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | h + 1 => (moves y last).biUnion (fun v => (fixedWords (bump y [v]) (some v) h).image (List.cons v))
```

Recursively enumerate words of h singleton bumps following the availability and Next rules.

### `Walk.walkConstant`

```lean
noncomputable def walkConstant (x : ℝ) : ℝ := 1 + 1 / (x - 1) + x ^ 2
```

The real counting constant C(x)=1+1/(x−1)+x².

### `Walk.Reduced`

```lean
def Reduced : List (List ℕ) → Prop
  | [] => True
  | [a] :: w => Reduced w ∧ (match w with | [] => True | e :: _ => ¬ CanMerge a e)
  | _ => False
```

Every step is a singleton, and no adjacent pair permits the toggle merge.

### `Walk.WordCondition`

```lean
def WordCondition : Option ℕ → List ℕ → Prop
  | _, [] => True
  | last, a :: w => Next last a ∧ WordCondition (some a) w
```

Successive values obey Next, starting from the supplied optional previous value.

### `Walk.singletons`

```lean
def singletons (w : List ℕ) : List (List ℕ) := w.map (fun a => [a])
```

Convert a value word into a walk of singleton steps.

### `Walk.fixedWalks`

```lean
noncomputable def fixedWalks (y : Multiset ℕ) (h : ℕ) : Finset (List (List ℕ)) :=
  (fixedWords y none h).image singletons
```

The finite set of fixed walks encoded by the singleton words with total mass increment h.

### `Walk.mem_fixedWalks`

```lean
theorem mem_fixedWalks (y : Multiset ℕ) (h : ℕ) (w : List (List ℕ)) :
    w ∈ fixedWalks y h ↔ Valid y w ∧ toggle w = w ∧ (finish y w).sum = y.sum + h
```

Membership is equivalent to validity, being fixed by toggle, and increasing the total sum by exactly h.

### `Walk.fixed_walk_mass_count_bound`

```lean
theorem fixed_walk_mass_count_bound (y : Multiset ℕ) (h : ℕ) (x : ℝ) (hx : 1 < x) :
    ((fixedWalks y h).card : ℝ) ≤ x ^ y.toFinset.card * (1 + 1 / (x - 1) + x ^ 2) ^ h
```

For every natural multiset y, h≥0 and real x>1, the number of fixed walks of mass increment h is at most x^d C(x)^h, where d counts distinct starting values. This is the combinatorial core, without terminal truncation or R-weights.



## `FactorizationOrder.lean` (added 2026-12-14)

**PROVED (Lean).** A separate self-contained 855-line file written by OpenAI Codex (report:
`reviews/ANS-204-codex-lean-order-structure.md`) and recompiled once by Claude on 2026-12-14 with
`lake env lean FactorizationOrder.lean` in the same pinned project: exit code 0, no errors or warnings, and all 17
`#print axioms` lines show exactly `[propext, Classical.choice, Quot.sound]`. As a sanity check, a copy with a false
theorem appended fails to compile. The file contains no `sorry`, `admit`, added `axiom` or `native_decide`. The
official definitions `factorizations`, `Refines`, `FollowsMoebius` are copied verbatim (text-compared with
`A369713.lean`); supporting declarations copied from `A369713.lean` keep their names. No human has read the file.

Main declarations (headers verbatim):

```lean
theorem factorization_covBy_iff_elementaryMerge {n : ℕ} (x y : Factorization n) :
    x ⋖ y ↔ ElementaryMerge x.val y.val
theorem factorization_covBy_card {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    y.val.card + 1 = x.val.card
theorem factorization_covBy_rank {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    factorizationRank y = factorizationRank x + 1
noncomputable def containmentOrderIso {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    Factorization d ≃o Set.Iic (containmentTop hd hn)
theorem containmentOrderIso_apply {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (x : Factorization d) :
    (containmentOrderIso hd hn x).val.val = x.val + containmentPrimes d n
theorem containmentTop_val {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    (containmentTop hd hn).val = (if d = 1 then 0 else {d}) + containmentPrimes d n
theorem factorization_upper_diamond {n : ℕ} {z x y : Factorization n}
    (hzx : z ⋖ x) (hzy : z ⋖ y) (hxy : x ≠ y) :
    ∃ w : Factorization n, x ⋖ w ∧ y ⋖ w
theorem simple_prime_factorizationCount {q N k : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) (hk : 1 ≤ k) :
    factorizationCount (q * N) k = ∑ d ∈ N.divisors, factorizationCount d (k - 1)
theorem factorization_prime_pow_five_no_join {p : ℕ} (hp : p.Prime) :
    ∃ x y : Factorization (p ^ 5), ¬ ∃ w, IsLUB ({x, y} : Set (Factorization (p ^ 5))) w
theorem rank_two_middle_bound {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) :
    (intervalMiddles x y).card ≤ x.val.card.choose 2
```

Meaning: covering relations are exactly merges of two factor occurrences, and the order is graded by
Ω(n) − (number of factors); for d ∣ n the factorization poset of d is order-isomorphic to the lower interval of the
factorization poset of n below `{d}` plus the prime factors of n/d (Lemma 1 of `reviews/ANS-190-…`, the heredity
statement behind the Cohen–Macaulay, shellability and sign-alternation classifications); the global upper diamond
condition; the counting recurrence for a simple prime; the factorization poset of p^5 is not a lattice. Not
formalized: the bound "at most 6 middle elements" for all rank-two intervals (only the binomial bound, which gives
6 when the lower endpoint has at most 4 factors), and none of the topological results.


## `FactorizationOrder2.lean` (added 2026-12-14)

**PROVED (Lean).** 2,969 lines, written by OpenAI Codex (report: `reviews/ANS-205-codex-lean-order-structure-2.md`);
its first 854 lines are identical to the first 854 lines of `FactorizationOrder.lean` (only the closing `end` line
was moved), so it supersedes that file. Recompiled once by Claude on 2026-12-14 with
`lake env lean FactorizationOrder2.lean` in the same pinned project: exit code 0, no errors, a few linter warnings
(unused simp arguments, `simpa`/`simp`), and all 54 `#print axioms` lines list only `propext`, `Classical.choice`,
`Quot.sound` (four of them print the second as `choice` because of an `open Classical`). No `sorry`, `admit`, added
`axiom` or `native_decide`; `decide` is used only for small closed multiset facts. No human has read the file.

Main new declarations (headers verbatim):

```lean
theorem rank_two_interval_bounds {n : ℕ} (x y : Factorization n)
    (hxy : x ≤ y) (hr : y.val.card + 2 = x.val.card) :
    1 ≤ (intervalMiddles x y).card ∧ (intervalMiddles x y).card ≤ 6
theorem six_middle_example :
    sixMiddleLower ≤ sixMiddleUpper ∧
    sixMiddleUpper.val.card + 2 = sixMiddleLower.val.card ∧
    (intervalMiddles sixMiddleLower sixMiddleUpper).card = 6
noncomputable def squarefreeFactorizationOrderIso {n : ℕ} (hn : Squarefree n) :
    Factorization n ≃o Setoid ↥n.primeFactors
theorem squarefree_factorization_lattice {n : ℕ} (hn : Squarefree n)
    (x y : Factorization n) :
    (∃ z, IsLUB ({x, y} : Set (Factorization n)) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization n)) z)
theorem prime_power_small_lattice {p k : ℕ} (hp : p.Prime) (hk : k ≤ 4)
    (x y : Factorization (p ^ k)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ k))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ k))) z)
theorem prime_square_prime_lattice {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : Factorization (p ^ 2 * q)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 2 * q))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ 2 * q))) z)
theorem prime_square_prime_square_lattice {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : Factorization (p ^ 2 * q ^ 2)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 2 * q ^ 2))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ 2 * q ^ 2))) z)
theorem factorization_joins_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z) :
    ∀ x y : Factorization d, ∃ z, IsLUB ({x, y} : Set (Factorization d)) z
theorem forbidden_divisor_no_all_joins {n : ℕ} (hn : 0 < n)
    (H : (∃ p, p.Prime ∧ p ^ 5 ∣ n) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 3 * q ∣ n) ∨
      (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        p ^ 2 * q * r ∣ n)) :
    ¬ ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z
theorem containmentOrderIso_moebius {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (x y : Factorization d) :
    intervalMoebius x y =
      intervalMoebius (containmentOrderIso hd hn x).val (containmentOrderIso hd hn y).val
theorem followsMoebius_eq_intervalMoebius {n : ℕ} [Fact (0 < n)]
    {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu) (x : Factorization n) :
    mu x.val = intervalMoebius x ⊤
theorem follows_simple_prime_strict_sign {q N : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * N) mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations (q * N)) :
    0 < (-1 : ℤ) ^ (x.card - 1) * mu x
theorem simple_prime_power_factorizationCount {p q a k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hk : 1 ≤ k) :
    factorizationCount (q * p ^ a) k =
      ∑ s ∈ Finset.range (a + 1), integerPartitionCount s (k - 1)
```

Meaning: every rank-two interval of a factorization poset has between 1 and 6 intermediate elements, and 6 occurs
(in 2^18); for squarefree n the factorization poset is order-isomorphic to the lattice of equivalence relations
(set partitions) on the prime factors; the factorization posets of p^k (k ≤ 4), p²q and p²q² have all binary joins
and meets, while any n divisible by p^5, p³q or p²qr (distinct primes) fails to have all joins — together with the
squarefree case this is the lattice classification of `reviews/ANS-202-…` in number language; the containment
isomorphism preserves the two-variable Möbius function, and the official one-variable function is μ(x, ⊤); for n with
a simple prime factor the official Möbius function is nonzero with strictly alternating sign; a counting formula
for q·p^a. Not formalized: the two-variable atom-sum recurrence for a simple prime (hence not yet the theorem that
adding a simple prime preserves sign alternation on all intervals), and none of the topological results.


## `FactorizationOrder3.lean` (added 2026-12-14)

**PROVED (Lean).** 4,150 lines, written by OpenAI Codex (report: `reviews/ANS-206-codex-lean-order-structure-3.md`);
its first 2,968 lines are identical to those of `FactorizationOrder2.lean`, so it supersedes both earlier files.
Recompiled once by Claude on 2026-12-14 with `lake env lean FactorizationOrder3.lean` in the same pinned project:
exit code 0, no errors, and all 86 `#print axioms` outputs list only `propext`, `Classical.choice`, `Quot.sound`.
No `sorry`, `admit`, added `axiom` or `native_decide`. No human has read the file.

Main new declarations (headers verbatim, as given in the report):

```lean
def HasAllJoins (n : ℕ) : Prop :=
  ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z
def HasAllMeets (n : ℕ) : Prop :=
  ∀ x y : Factorization n, ∃ z, IsGLB ({x, y} : Set (Factorization n)) z
def LatticeNumber (n : ℕ) : Prop :=
  Squarefree n ∨
  (∃ p, p.Prime ∧ (n = p ^ 2 ∨ n = p ^ 3 ∨ n = p ^ 4)) ∨
  (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (n = p ^ 2 * q ∨ n = p ^ 2 * q ^ 2))
theorem hasAllJoins_iff_latticeNumber {n : ℕ} (hn : 0 < n) :
    HasAllJoins n ↔ LatticeNumber n
theorem hasAllMeets_iff_latticeNumber {n : ℕ} (hn : 0 < n) :
    HasAllMeets n ↔ LatticeNumber n
theorem no_forbidden_iff_latticeNumber {n : ℕ} (hn : 0 < n) :
    ¬ HasForbiddenDivisor n ↔ LatticeNumber n
theorem intervalMoebius_simple_prime_recurrence {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) {u v : Factorization (q * N)} (huv : u < v)
    (hmark : qFactor q u ≠ qFactor q v) :
    intervalMoebius u v = -∑ a ∈ markedCovers q u v, intervalMoebius a v
theorem intervalMoebius_delete_qFactor {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x y : Factorization (q * N)) (h : qFactor q x = qFactor q y) :
    intervalMoebius x y = intervalMoebius
      (deleteFactor x (qFactor q x) (qFactor_mem_dvd hq x).1)
      (deleteFactor y (qFactor q x) (by rw [h]; exact (qFactor_mem_dvd hq y).1))
def IntervalAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, x ≤ y →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y
theorem intervalAlternating_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : IntervalAlternating n) : IntervalAlternating d
theorem intervalAlternating_simple_prime_iff {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) : IntervalAlternating (q * N) ↔ IntervalAlternating N
instance factorizationOrderBot (n : ℕ) [Fact (0 < n)] : OrderBot (Factorization n) where
  bot := factorizationBottom Fact.out
  bot_le := factorizationBottom_le Fact.out
def BottomAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, (∀ p ∈ x.val, p.Prime) →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y
theorem bottomAlternating_iff {n : ℕ} [Fact (0 < n)] :
    BottomAlternating n ↔ ∀ y : Factorization n,
      0 ≤ (-1 : ℤ) ^ ((⊥ : Factorization n).val.card - y.val.card) * intervalMoebius ⊥ y
theorem bottomAlternating_simple_prime_iff {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) : BottomAlternating (q * N) ↔ BottomAlternating N
theorem intervalMoebius_rank_two {n : ℕ} (x y : Factorization n) (hxy : x ≤ y)
    (hr : y.val.card + 2 = x.val.card) :
    intervalMoebius x y = ((intervalMiddles x y).card : ℤ) - 1
theorem six_middle_interval_moebius :
    sixMiddleLower ≤ sixMiddleUpper ∧
    sixMiddleLower.val.card - sixMiddleUpper.val.card = 2 ∧
    intervalMoebius sixMiddleLower sixMiddleUpper = 5
```

Meaning: (V1) the factorization poset of n > 0 has all binary joins — equivalently all binary meets — exactly when
n is squarefree, or p², p³, p⁴, or p²q, p²q² for distinct primes; equivalently n is divisible by none of p⁵, p³q,
p²qr. This is the lattice classification of `reviews/ANS-202-…` in number language. (V2) For a prime q ∤ N, the
two-variable Möbius function of the factorization poset of qN satisfies the simple-prime recurrence: if the factor
containing q changes between u and v, μ(u,v) is minus the sum of μ(a,v) over the covers a of u obtained by merging
that factor with another one; if it does not change, it can be deleted. (V3) Sign alternation of μ on all intervals
is inherited by divisors and is unaffected by multiplying by a simple prime: this is statement (1) of
`reviews/ANS-197-…`. (V4) The same for lower intervals (from the bottom element, the prime factorization). Not
formalized: any topological statement (Cohen–Macaulayness, shellability), and the finite classifications of sign
alternation.

## `FactorizationOrder4.lean` (added 2026-12-15)

Extends `FactorizationOrder3.lean` (its first 4,150 lines are unchanged; 5,327 lines in total). Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, every `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`. No human has read it. These formalize statements of earlier reports in this repository; none is claimed as new.

Method: explicit finite intervals are handled by certificates (elements, covers, up-sets, Möbius values) produced by exhaustive search outside Lean and checked inside Lean by `decide +kernel`; `certValid_moebius` proves that a valid certificate gives the values of the official `intervalMoebius`.

### `certValid_moebius`

```lean
theorem certValid_moebius {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) (V : Factorization n) (hV : V.val = certElem E t) :
    ∀ i < E.length, ∀ z : Factorization n, z.val = certElem E i →
      intervalMoebius z V = M.getD i 0
```

### `alternation_failure_5442`

```lean
theorem alternation_failure_5442 :
    alternationLower ≤ alternationUpper ∧
    alternationLower.val.card - alternationUpper.val.card = 5 ∧
    intervalMoebius alternationLower alternationUpper = 1
```

### `alternation_failure_5442_card`

```lean
theorem alternation_failure_5442_card :
    (strictIntervalAbove alternationLower alternationUpper).card = 39
```

### `not_intervalAlternating_5442`

```lean
theorem not_intervalAlternating_5442 : ¬ IntervalAlternating (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2)
```

### `bottom_alternation_failure_7776`

```lean
theorem bottom_alternation_failure_7776 :
    bottomFailureLower ≤ bottomFailureUpper ∧
    bottomFailureLower.val.card - bottomFailureUpper.val.card = 8 ∧
    intervalMoebius bottomFailureLower bottomFailureUpper = -2
```

### `not_intervalAlternating_7776`

```lean
theorem not_intervalAlternating_7776 : ¬ IntervalAlternating (2 ^ 5 * 3 ^ 5)
```

### `not_bottomAlternating_7776`

```lean
theorem not_bottomAlternating_7776 : ¬ BottomAlternating (2 ^ 5 * 3 ^ 5)
```

### `intervalMoebius_rank_three`

```lean
theorem intervalMoebius_rank_three {n : ℕ} (x y : Factorization n) (hxy : x ≤ y)
    (hr : y.val.card + 3 = x.val.card) :
    intervalMoebius x y =
      (((strictIntervalAbove x y).filter (fun z => z.val.card = y.val.card + 2)).card : ℤ) +
      (((strictIntervalAbove x y).filter (fun z => z.val.card = y.val.card + 1)).card : ℤ) - 1 -
      ∑ a ∈ (strictIntervalAbove x y).filter (fun z => z.val.card = y.val.card + 2),
        ((intervalMiddles a y).card : ℤ)
```

### `hexagon_interval_disconnected`

```lean
theorem hexagon_interval_disconnected :
    hexagonLower ≤ hexagonUpper ∧
    hexagonUpper.val.card + 3 = hexagonLower.val.card ∧
    intervalMoebius hexagonLower hexagonUpper = -1 ∧
    ∃ P : Factorization (2 ^ 9 * 3 ^ 2) → Prop,
      (∃ z, hexagonLower < z ∧ z < hexagonUpper ∧ P z) ∧
      (∃ z, hexagonLower < z ∧ z < hexagonUpper ∧ ¬ P z) ∧
      ∀ z w, hexagonLower < z → w < hexagonUpper → z ≤ w → (P z ↔ P w)
```

### `factorization_36_not_lower_semimodular`

```lean
theorem factorization_36_not_lower_semimodular :
    ∃ x y z : Factorization 36, x ≠ y ∧ x ⋖ z ∧ y ⋖ z ∧ ¬ ∃ w, w ⋖ x ∧ w ⋖ y
```

## `FactorizationOrder5.lean` and `FactorizationOrder5_p16.lean` (added 2026-12-15)

Written by an AI instance (Claude, made by Anthropic). The coordinator recompiled each file once on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound` (a few print `choice` under `open Classical`, the same axiom). No human has read these files. They formalize statements of earlier reports and of Paper 2 of this repository; none is claimed as new.

- `FactorizationOrder5.lean` (14,003 lines) contains every declaration of `FactorizationOrder4.lean` (all 331 names; lines 1–5,030 are identical). Only the proofs of `altCert_valid` and `botCert_valid` were replaced (statements verbatim) by a row-by-row check, because the original proof of `botCert_valid` needs more than 6 GB of memory. **`FactorizationOrder4.lean` as a whole needs more than 6 GB to compile; `FactorizationOrder5.lean` compiles in about 5 minutes with a peak of about 5.2 GB** and supersedes it.
- `FactorizationOrder5_p16.lean` (9,037 lines) is self-contained (it repeats the definitions it needs) and holds the heavy all-intervals certificate for p^16; about 10 minutes, peak about 5.5 GB.

New in this round: one-colour failures of sign alternation at 2^20 (all intervals) and 2^22 (upper intervals) and their consequences for every n divisible by p^20, p^5 q^5 or p^5 q^4 r^4 s^2 (via a proof that relabelling primes is an order isomorphism preserving the interval Möbius function); all-interval sign alternation for p^k, k ≤ 12 (main file) and k ≤ 16 (second file), also after multiplying by a squarefree number prime to p; the characteristic polynomial of p^3 q is X^3 − 2X^2 + 2X − 1 and does not split over the integers; rank-two intervals with every number 1,…,6 of middle elements exist. **Not formalized:** sign alternation for p^17, p^18, p^19 (true by the computations of Paper 2, too heavy for this method), the positive side of the upper-interval condition, and every topological statement.

Statements (verbatim, generated from the files):

```lean
== FactorizationOrder5.lean: v4 declarations whose proofs were replaced (statements verbatim)

theorem altCert_valid : CertValid (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39

theorem botCert_valid : CertValid (2 ^ 5 * 3 ^ 5) botE botC botU botM 186



== FactorizationOrder5.lean: fifth batch

theorem certFast_valid {n : ℕ} {E : List (List ℕ)} {CT : List (List (ℕ × ℕ × ℕ))}
    {masks : List ℕ} {M : List ℤ} {t : ℕ} (h : CertFast n E CT masks M t) :
    CertValid n E (fastC CT) (fastU E.length masks) M t

theorem intervalMoebius_orderIso {d n : ℕ} (e : Factorization d ≃o Factorization n)
    (x y : Factorization d) : intervalMoebius x y = intervalMoebius (e x) (e y)

theorem intervalAlternating_of_relabel (hn : n ≠ 0) (hm : relabel σ n = m)
    (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) (H : IntervalAlternating m) :
    IntervalAlternating n

theorem bottomAlternating_of_relabel (hn : n ≠ 0) (hm : relabel σ n = m)
    (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) (H : BottomAlternating m) :
    BottomAlternating n

theorem topAlternating_of_relabel (hn : n ≠ 0) (hm : relabel σ n = m)
    (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) (H : TopAlternating m) :
    TopAlternating n

theorem intervalAlternating_prime_pow_of {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : IntervalAlternating (q ^ k)) : IntervalAlternating (p ^ k)

theorem topAlternating_prime_pow_of {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : TopAlternating (q ^ k)) : TopAlternating (p ^ k)

theorem intervalAlternating_two_pows_of {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (H : IntervalAlternating (p ^ a * q ^ b)) :
    IntervalAlternating (2 ^ a * 3 ^ b)

theorem bottomAlternating_two_pows_of {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (H : BottomAlternating (p ^ a * q ^ b)) :
    BottomAlternating (2 ^ a * 3 ^ b)

theorem intervalAlternating_four_pows_of {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (H : IntervalAlternating (p ^ a * q ^ b * r ^ c * s ^ d)) :
    IntervalAlternating (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d)

theorem certValid_card {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {b : ℕ} (hb : b < E.length) (x V : Factorization n)
    (hx : x.val = certElem E b) (hV : V.val = certElem E t) :
    (strictIntervalAbove x V).card = (U.getD b []).length

theorem colValid_moebius {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {tG : ℕ}
    (hv : CertValid n E C U M tG) {t : ℕ} (ht : t < E.length) {col : List ℤ}
    (hc : ColValid E.length t U col) (V : Factorization n) (hV : V.val = certElem E t) :
    ∀ i < E.length, ∀ z : Factorization n, z.val = certElem E i →
      intervalMoebius z V = col.getD i 0

theorem intervalAlternating_of_columns {n : ℕ} {E : List (List ℕ)}
    {CT : List (List (ℕ × ℕ × ℕ))} {masks : List ℕ} {M : List ℤ} {tG b : ℕ}
    (hf : CertFast n E CT masks M tG) (hb : b < E.length)
    (hbot : ∀ z : Factorization n, Refines (certElem E b) z.val)
    (htop : ∀ z : Factorization n, Refines z.val (certElem E tG)) (col : ℕ → List ℤ)
    (hcols : ∀ t < E.length, ColCheck E masks t (col t)) :
    IntervalAlternating n

theorem a20Cert_valid :
    CertValid (2 ^ 20) a20E (fastC a20T) (fastU a20E.length a20K) a20M 177

theorem c22Cert_valid :
    CertValid (2 ^ 22) c22E (fastC c22T) (fastU c22E.length c22K) c22M 690

theorem botFCert_valid :
    CertValid (2 ^ 5 * 3 ^ 5) botFE (fastC botFT) (fastU botFE.length botFK) botFM 186

theorem altFCert_valid :
    CertValid (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altFE (fastC altFT) (fastU altFE.length altFK) altFM 39

theorem alternation_failure_5442_fast :
    alternationLower ≤ alternationUpper ∧
    alternationLower.val.card - alternationUpper.val.card = 5 ∧
    intervalMoebius alternationLower alternationUpper = 1

theorem alternation_failure_5442_card_fast :
    (strictIntervalAbove alternationLower alternationUpper).card = 39

theorem not_intervalAlternating_5442_fast :
    ¬ IntervalAlternating (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2)

theorem bottom_alternation_failure_7776_fast :
    bottomFailureLower ≤ bottomFailureUpper ∧
    bottomFailureLower.val.card - bottomFailureUpper.val.card = 8 ∧
    intervalMoebius bottomFailureLower bottomFailureUpper = -2

theorem not_intervalAlternating_7776_fast : ¬ IntervalAlternating (2 ^ 5 * 3 ^ 5)

theorem not_bottomAlternating_7776_fast : ¬ BottomAlternating (2 ^ 5 * 3 ^ 5)

theorem alternation_failure_2p20 :
    alt20Lower ≤ alt20Upper ∧
    alt20Lower.val.card - alt20Upper.val.card = 8 ∧
    intervalMoebius alt20Lower alt20Upper = -2

theorem alternation_failure_2p20_card :
    (strictIntervalAbove alt20Lower alt20Upper).card = 177

theorem not_intervalAlternating_2p20 : ¬ IntervalAlternating (2 ^ 20)

theorem upper_alternation_failure_2p22 :
    top22Lower ≤ top22Upper ∧ (∀ z, z ≤ top22Upper) ∧
    top22Lower.val.card - top22Upper.val.card = 11 ∧
    intervalMoebius top22Lower top22Upper = 148

theorem upper_alternation_failure_2p22_card :
    (strictIntervalAbove top22Lower top22Upper).card = 690

theorem not_topAlternating_2p22 : ¬ TopAlternating (2 ^ 22)

theorem not_intervalAlternating_of_prime_pow_twenty_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : p ^ 20 ∣ n) : ¬ IntervalAlternating n

theorem not_topAlternating_prime_pow_22 {p : ℕ} (hp : p.Prime) : ¬ TopAlternating (p ^ 22)

theorem not_intervalAlternating_of_55_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : 0 < n) (h : p ^ 5 * q ^ 5 ∣ n) : ¬ IntervalAlternating n

theorem not_bottomAlternating_of_55_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : 0 < n) (h : p ^ 5 * q ^ 5 ∣ n) : ¬ BottomAlternating n

theorem not_intervalAlternating_of_5442_dvd {p q r s n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (hn : 0 < n) (h : p ^ 5 * q ^ 4 * r ^ 4 * s ^ 2 ∣ n) :
    ¬ IntervalAlternating n

theorem v12Cert_valid :
    CertValid (2 ^ 12) v12E (fastC v12T) (fastU v12E.length v12K) v12M 76

theorem intervalAlternating_2p12 : IntervalAlternating (2 ^ 12)

theorem intervalAlternating_prime_pow_le_12 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 12) :
    IntervalAlternating (p ^ k)

theorem intervalAlternating_prime_pow_mul_squarefree_le_12 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 12) :
    ∀ m : ℕ, Squarefree m → ¬ p ∣ m → IntervalAlternating (p ^ k * m)

theorem intervalAlternating_prime_pow_summary_le_12 {p k : ℕ} (hp : p.Prime) :
    (k ≤ 12 → IntervalAlternating (p ^ k)) ∧ (20 ≤ k → ¬ IntervalAlternating (p ^ k))

theorem rk1Cert_valid :
    CertValid (2 ^ 3) rk1E (fastC rk1T) (fastU rk1E.length rk1K) rk1M 2

theorem rank_two_width_1 :
    rk1Lower ≤ rk1Upper ∧ rk1Upper.val.card + 2 = rk1Lower.val.card ∧
    (intervalMiddles rk1Lower rk1Upper).card = 1

theorem rk2Cert_valid :
    CertValid (2 ^ 5) rk2E (fastC rk2T) (fastU rk2E.length rk2K) rk2M 3

theorem rank_two_width_2 :
    rk2Lower ≤ rk2Upper ∧ rk2Upper.val.card + 2 = rk2Lower.val.card ∧
    (intervalMiddles rk2Lower rk2Upper).card = 2

theorem rk3Cert_valid :
    CertValid (2 ^ 7) rk3E (fastC rk3T) (fastU rk3E.length rk3K) rk3M 4

theorem rank_two_width_3 :
    rk3Lower ≤ rk3Upper ∧ rk3Upper.val.card + 2 = rk3Lower.val.card ∧
    (intervalMiddles rk3Lower rk3Upper).card = 3

theorem rk4Cert_valid :
    CertValid (2 ^ 10) rk4E (fastC rk4T) (fastU rk4E.length rk4K) rk4M 5

theorem rank_two_width_4 :
    rk4Lower ≤ rk4Upper ∧ rk4Upper.val.card + 2 = rk4Lower.val.card ∧
    (intervalMiddles rk4Lower rk4Upper).card = 4

theorem rk5Cert_valid :
    CertValid (2 ^ 15) rk5E (fastC rk5T) (fastU rk5E.length rk5K) rk5M 6

theorem rank_two_width_5 :
    rk5Lower ≤ rk5Upper ∧ rk5Upper.val.card + 2 = rk5Lower.val.card ∧
    (intervalMiddles rk5Lower rk5Upper).card = 5

theorem rank_two_middles_realized (m : ℕ) (h1 : 1 ≤ m) (h6 : m ≤ 6) :
    ∃ n, ∃ x y : Factorization n,
      x ≤ y ∧ y.val.card + 2 = x.val.card ∧ (intervalMiddles x y).card = m

theorem cp0Cert_valid :
    CertValid (24) cp0E (fastC cp0T) (fastU cp0E.length cp0K) cp0M 0

theorem cp1Cert_valid :
    CertValid (24) cp1E (fastC cp1T) (fastU cp1E.length cp1K) cp1M 1

theorem cp2Cert_valid :
    CertValid (24) cp2E (fastC cp2T) (fastU cp2E.length cp2K) cp2M 1

theorem cp3Cert_valid :
    CertValid (24) cp3E (fastC cp3T) (fastU cp3E.length cp3K) cp3M 3

theorem cp4Cert_valid :
    CertValid (24) cp4E (fastC cp4T) (fastU cp4E.length cp4K) cp4M 2

theorem cp5Cert_valid :
    CertValid (24) cp5E (fastC cp5T) (fastU cp5E.length cp5K) cp5M 3

theorem cp6Cert_valid :
    CertValid (24) cp6E (fastC cp6T) (fastU cp6E.length cp6K) cp6M 6

theorem rankPoly_24 :
    rankPoly 24 (by norm_num) =
      Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1

theorem cubic_31_not_split :
    ¬ ∃ s : Multiset ℤ,
      (Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1 : Polynomial ℤ) =
        (s.map (fun a => Polynomial.X - Polynomial.C a)).prod

theorem rankPoly_24_not_split :
    ¬ ∃ s : Multiset ℤ,
      rankPoly 24 (by norm_num) = (s.map (fun a => Polynomial.X - Polynomial.C a)).prod

theorem rankPoly_orderIso {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : Factorization n ≃o Factorization m) (hcard : ∀ z, (e z).val.card = z.val.card) :
    rankPoly m hm = rankPoly n hn

theorem rankPoly_prime_cube_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    rankPoly (p ^ 3 * q) (by have



== FactorizationOrder5_p16.lean: p^16 part (not in the main file)

theorem v16Cert_valid :
    CertValid (2 ^ 16) v16E (fastC v16T) (fastU v16E.length v16K) v16M 230

theorem intervalAlternating_2p16 : IntervalAlternating (2 ^ 16)

theorem intervalAlternating_prime_pow_le_16 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 16) :
    IntervalAlternating (p ^ k)

theorem intervalAlternating_prime_pow_mul_squarefree_le_16 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 16) :
    ∀ m : ℕ, Squarefree m → ¬ p ∣ m → IntervalAlternating (p ^ k * m)

theorem intervalAlternating_prime_pow_summary_le_16 {p k : ℕ} (hp : p.Prime) :
    (k ≤ 16 → IntervalAlternating (p ^ k)) ∧ (20 ≤ k → ¬ IntervalAlternating (p ^ k))
```

## `RankNumbers.lean` (added 2026-12-15)

Foundations for Paper 3 (rank numbers W_k(n) = number of factorizations of n into k factors > 1). Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`. No human has read it. 1,058 lines, self-contained: it repeats verbatim the 45 declarations it needs from `FactorizationOrder5.lean` (official `factorizations`, `Factorization`, …); about 10 seconds, about 3.3 GB. These are formalizations of known or elementary facts; nothing is claimed as new.

Contents: definition and basic properties of `rankNumber`; for squarefree n it is the Stirling number of the second kind (Mathlib's `Nat.stirlingSecond`); for prime powers it counts partitions with k parts (Mathlib's `Nat.Partition`); the identities for adjoining a simple prime (Paper 3, Proposition 2.3 and, in a Dirichlet-convolution form of the kernel, Theorem 2.4); W(24) = (1,3,2,1); W(p^4) = (1,2,1,1) is not log-concave; W_1·W_3 ≤ W_2² for every n. **Not formalized:** the preservation lemma and every certified log-concavity statement of Paper 3, the binomial form of the kernel, the inequalities at the ends of the row other than W_1W_3 ≤ W_2², and the many-colour theorem.

Statements (verbatim, generated from the file):

```lean
== RankNumbers.lean: rank-number section (definitions in full; theorem statements up to `:=`)

def rankNumber (n k : ℕ) : ℕ :=
  ((factorizations n).filter (fun x => x.card = k)).card

theorem rankNumber_eq_factorizationCount (n k : ℕ) :
    rankNumber n k = factorizationCount n k

theorem rankNumber_one_right {n : ℕ} (hn : 1 < n) : rankNumber n 1 = 1

theorem rankNumber_zero_right (n : ℕ) : rankNumber n 0 = if n = 1 then 1 else 0

theorem rankNumber_one (k : ℕ) : rankNumber 1 k = if k = 0 then 1 else 0

theorem rankNumber_eq_zero_of_lt {n k : ℕ} (hk : n.primeFactorsList.length < k) :
    rankNumber n k = 0

theorem sum_rankNumber (n : ℕ) :
    ∑ k ∈ Finset.range (n.primeFactorsList.length + 1), rankNumber n k =
      (factorizations n).card

theorem rankNumber_simple_prime_divisors {q N k : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (hN : 0 < N) (hk : 1 ≤ k) :
    rankNumber (q * N) k = ∑ d ∈ N.divisors, rankNumber d (k - 1)

theorem rankNumber_mul_prime {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N) (k : ℕ) :
    rankNumber (q * N) (k + 1) = rankNumber N k +
      ∑ x ∈ (factorizations N).filter (fun x => x.card = k + 1), x.toFinset.card

theorem rankNumber_mul_prime_squarefree {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N)
    (hN : Squarefree N) (k : ℕ) :
    rankNumber (q * N) (k + 1) = rankNumber N k + (k + 1) * rankNumber N (k + 1)

theorem rankNumber_squarefree {n : ℕ} (hn : Squarefree n) (k : ℕ) :
    rankNumber n k = Nat.stirlingSecond n.primeFactors.card k

theorem rankNumber_prime_pow {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    rankNumber (p ^ m) k =
      (Finset.univ.filter (fun π : Nat.Partition m => π.parts.card = k)).card

theorem rankNumber_24 :
    rankNumber 24 1 = 1 ∧ rankNumber 24 2 = 3 ∧ rankNumber 24 3 = 2 ∧ rankNumber 24 4 = 1 ∧
      ∀ k, 4 < k → rankNumber 24 k = 0

theorem rankNumber_prime_pow_four {p : ℕ} (hp : p.Prime) :
    rankNumber (p ^ 4) 1 = 1 ∧ rankNumber (p ^ 4) 2 = 2 ∧ rankNumber (p ^ 4) 3 = 1 ∧
      rankNumber (p ^ 4) 4 = 1

theorem rankNumber_prime_pow_four_not_logConcave {p : ℕ} (hp : p.Prime) :
    rankNumber (p ^ 4) 3 ^ 2 < rankNumber (p ^ 4) 2 * rankNumber (p ^ 4) 4

theorem rankNumber_one_right_le_one (n : ℕ) : rankNumber n 1 ≤ 1

def tripleSplit (x : Multiset ℕ) : Multiset ℕ × Multiset ℕ :=
  match x.sort with
  | [a, b, c] => ({a, b * c}, {b, a * c})
  | _ => (0, 0)

theorem rankNumber_three_le_sq (n : ℕ) : rankNumber n 3 ≤ rankNumber n 2 ^ 2

theorem rankNumber_logConcave_two (n : ℕ) :
    rankNumber n 1 * rankNumber n 3 ≤ rankNumber n 2 ^ 2

theorem rankNumber_zero_left (k : ℕ) : rankNumber 0 k = 0

def rankFn (k : ℕ) : ArithmeticFunction ℕ := ⟨fun n => rankNumber n k, rankNumber_zero_left k⟩

theorem rankFn_apply (k n : ℕ) : rankFn k n = rankNumber n k

def rankKernel (N k r : ℕ) : ℕ :=
  if r ≤ k then (rankFn (k - r) * ArithmeticFunction.zeta ^ r) N else 0

theorem sum_divisors_stirlingSecond {M : ℕ} (hM : Squarefree M) (r : ℕ) :
    ∑ b ∈ M.divisors, Nat.stirlingSecond b.primeFactors.card r =
      Nat.stirlingSecond (M.primeFactors.card + 1) (r + 1)

theorem rankNumber_kernel_identity {N M : ℕ} (hN : 0 < N) (hM : Squarefree M)
    (hNM : N.Coprime M) (k : ℕ) :
    rankNumber (N * M) k = ∑ r ∈ Finset.range (M.primeFactors.card + 1),
      Nat.stirlingSecond M.primeFactors.card r * rankKernel N k r
```

## `RankNumbers2.lean` (added 2026-12-15)

Extends `RankNumbers.lean` (its first 1,058 lines are that file, unchanged) to 1,913 lines. Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. About 40 seconds, about 4.3 GB. No human has read it. It formalizes parts of Paper 3 of this repository; nothing is claimed as new.

Contents: the preservation lemma of Paper 3 (Lemma 3.1) as a statement about sequences and kernels (`kernelApply_logConcave`: a kernel satisfying the WY condition for k ≥ 2 maps log-concave sequences with interval support to log-concave sequences); log-concavity of the rows of the Stirling numbers of the second kind, proved inside the file (`stirlingSecond_row`); the link to factorizations (`rankNumber_logConcave_of_wy`); and three unconditional consequences: for every prime p and every squarefree M prime to p, the rank numbers of p^2·M and of p^3·M are log-concave, and those of p^4·M are log-concave when M ≠ 1 (the families (2,1^j), (3,1^j), and (4,1^j) with j ≥ 1). Here "log-concave" is `SeqLogConcave`, i.e. W_i·W_{i+2} ≤ W_{i+1}^2 for all i; interval support of these rows is not part of the three corollaries.

**Differences from the paper and what is not formalized:** interval support of the output (`kernelApply_intervalSupport`) takes the band condition of Lemma 2.5 as an explicit hypothesis, and Lemma 2.5 itself is not proved for general kernels; the factorization K_(β,1) = K_β∘K_(1) of Theorem 4.1, every kernel other than p^2, p^3, p^4 (in particular all kernels with two or more repeated colours and the 1-colour range up to a = 120), the inequalities at the ends, and the many-colour theorem are not formalized.

Statements (verbatim, generated from the file; the first part repeats `RankNumbers.lean`'s additions only where listed):

```lean
== RankNumbers2.lean: seventh batch (definitions in full; theorem statements up to `:=`)

def SeqLogConcave (x : ℕ → ℕ) : Prop := ∀ i, x i * x (i + 2) ≤ x (i + 1) ^ 2

def SeqIntervalSupport (x : ℕ → ℕ) : Prop :=
  ∀ i j l, i ≤ j → j ≤ l → 0 < x i → 0 < x l → 0 < x j

def kernelApply (K : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (R k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (R + 1), K k r * x r

def wyCoeff (K : ℕ → ℕ → ℕ) (k r s : ℕ) : ℤ :=
  if r = s then (K k r : ℤ) ^ 2 - K (k - 1) r * K (k + 1) r
  else 2 * K k r * K k s - K (k - 1) r * K (k + 1) s - K (k - 1) s * K (k + 1) r

def WYCondition (K : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ m ℓ, 1 ≤ ℓ → 0 ≤ ∑ r ∈ Finset.Icc ℓ (m / 2), wyCoeff K k r (m - r)

theorem kernelApply_logConcave {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ} {R : ℕ} (hx0 : x 0 = 0)
    (hxR : ∀ r, R < r → x r = 0) (hlc : SeqLogConcave x) (hint : SeqIntervalSupport x)
    (hK0 : ∀ r, 1 ≤ r → K 0 r = 0) (hwy : ∀ k, 2 ≤ k → WYCondition K k) :
    SeqLogConcave (kernelApply K x R)

theorem kernelApply_intervalSupport {K : ℕ → ℕ → ℕ} {x : ℕ → ℕ} {R b : ℕ} (hx0 : x 0 = 0)
    (hxR : ∀ r, R < r → x r = 0) (hint : SeqIntervalSupport x)
    (hband : ∀ k r, 1 ≤ r → (0 < K k r ↔ r ≤ k ∧ k ≤ r + b)) :
    SeqIntervalSupport (kernelApply K x R)

def bandKernel (b : ℕ) (Q : ℕ → ℕ → ℕ) (k r : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ k ∧ k ≤ r + b then Q (k - r) r else 0

theorem bandKernel_ne_zero {b : ℕ} {Q : ℕ → ℕ → ℕ} {k r : ℕ} (h : bandKernel b Q k r ≠ 0) :
    r ≤ k ∧ k ≤ r + b

theorem wy_of_bounded {K : ℕ → ℕ → ℕ} {b k : ℕ}
    (hband : ∀ k' r', K k' r' ≠ 0 → r' ≤ k' ∧ k' ≤ r' + b)
    (h : ∀ m < 2 * k + 3, ∀ ℓ < m / 2 + 1, 1 ≤ ℓ →
      0 ≤ ∑ r ∈ Finset.Icc ℓ (m / 2), wyCoeff K k r (m - r)) :
    WYCondition K k

theorem wy_of_partialSums {K : ℕ → ℕ → ℕ} {b k : ℕ}
    (hband : ∀ k' r', K k' r' ≠ 0 → r' ≤ k' ∧ k' ≤ r' + b) (hk : b + 2 ≤ k)
    (hP : ∀ σ ≤ 2 * b + 4, ∀ I ≤ b + 2,
      0 ≤ ∑ i ∈ Finset.Icc ((σ + 1) / 2) I, wyCoeff K k (k + 1 - i) (k + 1 + i - σ)) :
    WYCondition K k

theorem wy_of_scaled {K K' : ℕ → ℕ → ℕ} {L k : ℕ} (hL : 0 < L)
    (h : ∀ k' r, 1 ≤ r → K' k' r = L * K k' r) (hwy : WYCondition K' k) :
    WYCondition K k

def kernelOne : ℕ → ℕ → ℕ := bandKernel 1 (fun d r => if d = 0 then r else 1)

theorem kernelOne_wy (k : ℕ) (hk : 2 ≤ k) : WYCondition kernelOne k

theorem stirlingSecond_succ_eq_kernelApply (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    Nat.stirlingSecond (j + 1) k = kernelApply kernelOne (Nat.stirlingSecond j) j k

theorem stirlingSecond_row (j : ℕ) (hj : 1 ≤ j) :
    Nat.stirlingSecond j 0 = 0 ∧ (∀ r, j < r → Nat.stirlingSecond j r = 0) ∧
      SeqLogConcave (Nat.stirlingSecond j) ∧ SeqIntervalSupport (Nat.stirlingSecond j)

theorem rankNumber_logConcave_of_wy {N M : ℕ} (hN : 0 < N) (hM : Squarefree M) (hM1 : M ≠ 1)
    (hNM : N.Coprime M) (hwy : ∀ k, 2 ≤ k → WYCondition (rankKernel N) k) :
    SeqLogConcave (fun k => rankNumber (N * M) k)

theorem zeta_pow_succ_prime_pow {p : ℕ} (hp : p.Prime) (r e : ℕ) :
    (ArithmeticFunction.zeta ^ (r + 1) : ArithmeticFunction ℕ) (p ^ e) = (e + r).choose e

theorem rankKernel_prime_pow {p : ℕ} (hp : p.Prime) (e k s : ℕ) :
    rankKernel (p ^ e) k (s + 1) = if s + 1 ≤ k then
      ∑ i ∈ Finset.range (e + 1), integerPartitionCount i (k - (s + 1)) *
        (s + (e - i)).choose (e - i) else 0

def kernelSq : ℕ → ℕ → ℕ :=
  bandKernel 2 (fun d r => if d = 0 then r * (r + 1) else if d = 1 then 2 * (r + 1) else 2)

theorem kernelSq_eq {p : ℕ} (hp : p.Prime) (k r : ℕ) (hr : 1 ≤ r) :
    kernelSq k r = 2 * rankKernel (p ^ 2) k r

theorem kernelSq_wy (k : ℕ) (hk : 2 ≤ k) : WYCondition kernelSq k

theorem rankKernel_prime_sq_wy {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    WYCondition (rankKernel (p ^ 2)) k

theorem rankNumber_prime_sq_mul_logConcave {p M : ℕ} (hp : p.Prime) (hM : Squarefree M)
    (hpM : ¬ p ∣ M) : SeqLogConcave (fun k => rankNumber (p ^ 2 * M) k)

def kernelCube : ℕ → ℕ → ℕ :=
  bandKernel 3 (fun d r => if d = 0 then r * (r + 1) * (r + 2)
    else if d = 1 then 3 * r * (r + 1) + 6 * r + 6 else if d = 2 then 6 * (r + 1) else 6)

def kernelFourth : ℕ → ℕ → ℕ :=
  bandKernel 4 (fun d r => if d = 0 then r * (r + 1) * (r + 2) * (r + 3)
    else if d = 1 then 4 * r * (r + 1) * (r + 2) + 12 * r * (r + 1) + 24 * r + 24
    else if d = 2 then 12 * r * (r + 1) + 24 * r + 48
    else if d = 3 then 24 * (r + 1) else 24)

theorem kernelCube_eq {p : ℕ} (hp : p.Prime) (k r : ℕ) (hr : 1 ≤ r) :
    kernelCube k r = 6 * rankKernel (p ^ 3) k r

theorem kernelCube_wy (k : ℕ) (hk : 2 ≤ k) : WYCondition kernelCube k

theorem rankKernel_prime_pow_3_wy {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    WYCondition (rankKernel (p ^ 3)) k

theorem kernelFourth_eq {p : ℕ} (hp : p.Prime) (k r : ℕ) (hr : 1 ≤ r) :
    kernelFourth k r = 24 * rankKernel (p ^ 4) k r

theorem kernelFourth_wy (k : ℕ) (hk : 2 ≤ k) : WYCondition kernelFourth k

theorem rankKernel_prime_pow_4_wy {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    WYCondition (rankKernel (p ^ 4)) k

theorem rankNumber_prime_cube_mul_logConcave {p M : ℕ} (hp : p.Prime) (hM : Squarefree M)
    (hpM : ¬ p ∣ M) : SeqLogConcave (fun k => rankNumber (p ^ 3 * M) k)

theorem rankNumber_prime_pow_four_mul_logConcave {p M : ℕ} (hp : p.Prime) (hM : Squarefree M)
    (hM1 : M ≠ 1) (hpM : ¬ p ∣ M) : SeqLogConcave (fun k => rankNumber (p ^ 4 * M) k)
```

## `RankNumbers3.lean` (added 2026-12-15)

Extends `RankNumbers2.lean` (its first 1,913 lines are that file, unchanged) to 2,740 lines; it is the file to compile if you want everything about rank numbers. Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. About 1 minute, about 4.7 GB. No human has read it. It formalizes parts of Paper 3; nothing is claimed as new.

Added: positivity of rank numbers and interval support of every row (`rankNumber_pos_iff`, `rankNumber_intervalSupport`); the positivity part of Lemma 2.5 for every N (`rankKernel_pos_iff`), which removes the extra hypothesis of the previous file, so the corollaries for p^2·M, p^3·M, p^4·M now include interval support; Theorem 4.1 (`rankKernel_prime_mul`: K_{qN} = K_N·K_(1) for a prime q not dividing N) and its consequences in the paper's form (`KernelPreserves`, `kernelPreserves_prime_mul`, `kernelPreserves_mul_squarefree`); a first two-colour kernel: for distinct primes p, q and squarefree M prime to pq, the rank numbers of p^2·q^2·M are log-concave with interval support (`rankNumber_prime_sq_mul_prime_sq_mul_logConcave_intervalSupport`).

**Differences from the paper and what is not formalized:** Theorem 4.1 is proved by a direct computation with divisor sums, not by the paper's argument; of Lemma 2.5, the statements "Q_i is a polynomial of degree b−i" and "the support is exactly [s_1, s_2+b]" are not proved; Proposition 4.2 (K_(2,2) ≠ K_(2)·K_(2)) is not formalized; no kernel other than (2), (3), (4), (2,2) is certified in Lean (the paper certifies all kernels of mass ≤ 22 and a ≤ 120 by computer); the inequalities at the ends and the many-colour theorem are not formalized.

Statements added in this file (verbatim, generated from the file):

```lean
== RankNumbers3.lean: eighth batch (definitions in full; theorem statements up to `:=`)

theorem rankNumber_pos {n i : ℕ} (hn : 0 < n) (hi1 : 1 ≤ i)
    (hi : i ≤ n.primeFactorsList.length) : 0 < rankNumber n i

theorem rankNumber_pos_iff {n i : ℕ} (hn : 0 < n) :
    0 < rankNumber n i ↔ (i = 0 ∧ n = 1) ∨ (1 ≤ i ∧ i ≤ n.primeFactorsList.length)

theorem rankNumber_intervalSupport {n : ℕ} (hn : 0 < n) :
    SeqIntervalSupport (fun k => rankNumber n k)

theorem zeta_pow_pos {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    0 < (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) n

theorem rankKernel_pos_iff {N k r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) :
    0 < rankKernel N k r ↔ r ≤ k ∧ k ≤ r + N.primeFactorsList.length

theorem rankNumber_row_eq_kernelApply {N M : ℕ} (hN : 0 < N) (hM : Squarefree M)
    (hNM : N.Coprime M) :
    (fun k => rankNumber (N * M) k) =
      kernelApply (rankKernel N) (Nat.stirlingSecond M.primeFactors.card) M.primeFactors.card

theorem rankNumber_logConcave_intervalSupport_of_wy {N M : ℕ} (hN : 0 < N) (hM : Squarefree M)
    (hM1 : M ≠ 1) (hNM : N.Coprime M) (hwy : ∀ k, 2 ≤ k → WYCondition (rankKernel N) k) :
    SeqLogConcave (fun k => rankNumber (N * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (N * M) k)

theorem rankNumber_prime_sq_mul_logConcave_intervalSupport {p M : ℕ} (hp : p.Prime)
    (hM : Squarefree M) (hpM : ¬ p ∣ M) :
    SeqLogConcave (fun k => rankNumber (p ^ 2 * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (p ^ 2 * M) k)

theorem rankNumber_prime_cube_mul_logConcave_intervalSupport {p M : ℕ} (hp : p.Prime)
    (hM : Squarefree M) (hpM : ¬ p ∣ M) :
    SeqLogConcave (fun k => rankNumber (p ^ 3 * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (p ^ 3 * M) k)

theorem rankNumber_prime_pow_four_mul_logConcave_intervalSupport {p M : ℕ} (hp : p.Prime)
    (hM : Squarefree M) (hM1 : M ≠ 1) (hpM : ¬ p ∣ M) :
    SeqLogConcave (fun k => rankNumber (p ^ 4 * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (p ^ 4 * M) k)

theorem zeta_pow_prime_mul {q m r : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hr : 1 ≤ r) :
    (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) (q * m) =
      r * (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) m

theorem rankKernel_prime_mul_eq {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N)
    (k r : ℕ) (hr : 1 ≤ r) :
    rankKernel (q * N) k r = r * rankKernel N k r + rankKernel N k (r + 1)

theorem rankKernel_prime_mul {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N)
    (k r : ℕ) (hr : 1 ≤ r) :
    rankKernel (q * N) k r = ∑ s ∈ Finset.range (k + 1), rankKernel N k s * kernelOne s r

theorem kernelApply_prime_mul {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N)
    {x : ℕ → ℕ} {R : ℕ} (hx0 : x 0 = 0) (k : ℕ) :
    kernelApply (rankKernel (q * N)) x R k =
      kernelApply (rankKernel N) (kernelApply kernelOne x R) (R + 1) k

def KernelPreserves (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ (x : ℕ → ℕ) (R : ℕ), x 0 = 0 → (∀ r, R < r → x r = 0) → SeqLogConcave x →
    SeqIntervalSupport x →
      kernelApply K x R 0 = 0 ∧ (∃ R', ∀ k, R' < k → kernelApply K x R k = 0) ∧
        SeqLogConcave (kernelApply K x R) ∧ SeqIntervalSupport (kernelApply K x R)

theorem kernelPreserves_prime_mul {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N)
    (h : KernelPreserves (rankKernel N)) : KernelPreserves (rankKernel (q * N))

theorem kernelPreserves_mul_squarefree {N M : ℕ} (hM : Squarefree M)
    (hNM : N.Coprime M) (h : KernelPreserves (rankKernel N)) :
    KernelPreserves (rankKernel (N * M))

theorem rankKernel_one (k r : ℕ) : rankKernel 1 k r = if k = r then 1 else 0

theorem kernelPreserves_squarefree {M : ℕ} (hM : Squarefree M) :
    KernelPreserves (rankKernel M)

theorem kernelPreserves_of_wy {N : ℕ} (hN : 0 < N)
    (hwy : ∀ k, 2 ≤ k → WYCondition (rankKernel N) k) : KernelPreserves (rankKernel N)

theorem rankNumber_logConcave_intervalSupport_of_kernelPreserves {N M : ℕ} (hN : 0 < N)
    (hM : Squarefree M) (hM1 : M ≠ 1) (hNM : N.Coprime M)
    (h : KernelPreserves (rankKernel N)) :
    SeqLogConcave (fun k => rankNumber (N * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (N * M) k)

def vecPartitionBox (a b k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter
    (fun v => v ≠ (0, 0) ∧ v.1 + v.2 + (k - 1) ≤ a + b)

def vecPartitionCount (a b k : ℕ) : ℕ :=
  (((vecPartitionBox a b k).sym k).filter (fun s => s.toMultiset.sum = (a, b))).card

theorem rankNumber_prime_pow_mul_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b k : ℕ) : rankNumber (p ^ a * q ^ b) k = vecPartitionCount a b k

theorem rankKernel_prime_sq_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (k s : ℕ) :
    rankKernel (p ^ 2 * q ^ 2) k (s + 1) = if s + 1 ≤ k then
      ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, vecPartitionCount i j (k - (s + 1)) *
        ((2 - i + s).choose (2 - i) * (2 - j + s).choose (2 - j)) else 0

def kernelSqSq : ℕ → ℕ → ℕ :=
  bandKernel 4 (fun d r => if d = 0 then r * r * (r + 1) * (r + 1)
    else if d = 1 then 4 * (r + 1) * (r + 1) * (r + 1)
    else if d = 2 then 8 * r * r + 20 * r + 16
    else if d = 3 then 8 * r + 12 else 4)

theorem kernelSqSq_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k r : ℕ)
    (hr : 1 ≤ r) : kernelSqSq k r = 4 * rankKernel (p ^ 2 * q ^ 2) k r

theorem kernelSqSq_wy (k : ℕ) (hk : 2 ≤ k) : WYCondition kernelSqSq k

theorem rankKernel_prime_sq_mul_prime_sq_wy {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (k : ℕ) (hk : 2 ≤ k) : WYCondition (rankKernel (p ^ 2 * q ^ 2)) k

theorem kernelPreserves_prime_sq_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : KernelPreserves (rankKernel (p ^ 2 * q ^ 2))

theorem kernelPreserves_prime_pow_two_three_four {p : ℕ} (hp : p.Prime) :
    KernelPreserves (rankKernel (p ^ 2)) ∧ KernelPreserves (rankKernel (p ^ 3)) ∧
      KernelPreserves (rankKernel (p ^ 4))

theorem rankNumber_prime_sq_mul_prime_sq_mul_logConcave_intervalSupport {p q M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (hqM : ¬ q ∣ M) :
    SeqLogConcave (fun k => rankNumber (p ^ 2 * q ^ 2 * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (p ^ 2 * q ^ 2 * M) k)
```

## `RankNumbers4.lean` (added 2026-12-15)

Extends `RankNumbers3.lean` (its first 2,740 lines are that file, unchanged) to 3,835 lines; it is now the file to compile for everything about rank numbers. Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. About 80 seconds, about 5.1 GB. No human has read it. It formalizes parts of Paper 3; nothing is claimed as new.

Added: Proposition 4.2 (`rankKernel_two_two_ne_comp`: K_(2,2) ≠ K_(2)·K_(2), 11 ≠ 13 at k = 3, r = 1); the top end of every row (Paper 3, §6.2): with n = Ω(N), W_n = 1, W_{n−1} = C(d,2) + r, the closed formula for W_{n−2}, and `rankNumber_top_logConcave_iff`: W_{n−2}·W_n ≤ W_{n−1}^2 holds exactly unless N has at most two distinct primes and all exponents are ≥ 4; the kernel (5): for squarefree M ≠ 1 prime to p, the rank numbers of p^5·M are log-concave with interval support.

**Stated but not proved:** `ManyColoursStatement` is only a *definition* (a `Prop`) transcribing Theorem 7.1 of Paper 3; there is no Lean proof of it. **Differences from the paper and what is not formalized:** the formula for W_{n−2} is proved by a different route (recurrences in the exponents) and under the weaker hypothesis Ω(N) ≥ 2; Theorems 6.3 and 6.4 (including W_3^2 ≥ W_2W_4), Proposition 2.2, the proof of Theorem 7.1, and every kernel other than (2), (3), (4), (5), (2,2) are not formalized.

Statements added in this file (verbatim, generated from the file):

```lean
== RankNumbers4.lean: ninth batch (definitions in full; theorem statements up to `:=`)

theorem rankKernel_two_two_column_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    [1, 2, 3, 4, 5].map (fun k => rankKernel (p ^ 2 * q ^ 2) k 1) = [1, 8, 11, 5, 1] ∧
      [1, 2, 3, 4, 5].map (fun k => ∑ s ∈ Finset.Icc 1 k,
        rankKernel (p ^ 2) k s * rankKernel (q ^ 2) s 1) = [1, 8, 13, 6, 1]

theorem rankKernel_two_two_ne_comp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    rankKernel (p ^ 2 * q ^ 2) 3 1 ≠
      ∑ s ∈ Finset.Icc 1 3, rankKernel (p ^ 2) 3 s * rankKernel (q ^ 2) s 1

def topStructures (N m : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.range (m + 1)).biUnion fun j =>
    ((N.divisors.filter fun t => 2 ≤ t.primeFactorsList.length).sym j).image Sym.toMultiset).filter
    (fun y => y.prod ∣ N ∧ (y.map fun t => t.primeFactorsList.length - 1).sum = m)

theorem mem_topStructures {N m : ℕ} (hN : N ≠ 0) {y : Multiset ℕ} :
    y ∈ topStructures N m ↔ (∀ t ∈ y, 2 ≤ t.primeFactorsList.length) ∧ y.prod ∣ N ∧
      (y.map fun t => t.primeFactorsList.length - 1).sum = m

theorem rankNumber_top_sub {N m : ℕ} (hN : N ≠ 0) (hm : m ≤ N.primeFactorsList.length) :
    rankNumber N (N.primeFactorsList.length - m) = (topStructures N m).card

theorem rankNumber_top {N : ℕ} (hN : N ≠ 0) : rankNumber N N.primeFactorsList.length = 1

theorem card_divisors_two_primeFactors {N : ℕ} (hN : N ≠ 0) :
    (N.divisors.filter fun t => t.primeFactorsList.length = 2).card =
      N.primeFactors.card.choose 2 +
        (N.primeFactors.filter fun p => 2 ≤ N.factorization p).card

theorem rankNumber_top_sub_one {N : ℕ} (hN : 2 ≤ N) :
    rankNumber N (N.primeFactorsList.length - 1) =
      N.primeFactors.card.choose 2 +
        (N.primeFactors.filter fun p => 2 ≤ N.factorization p).card

def pairCount (N x y : ℕ) : ℕ :=
  ((N.divisors ×ˢ N.divisors).filter fun t => t.1.primeFactorsList.length = x ∧
    t.2.primeFactorsList.length = y ∧ t.1 * t.2 ∣ N).card

def sqDivCount (N x : ℕ) : ℕ :=
  (N.divisors.filter fun t => t.primeFactorsList.length = x ∧ t * t ∣ N).card

def expCount (N c : ℕ) : ℕ := (N.primeFactors.filter fun q => c ≤ N.factorization q).card

theorem pairCount_prime_pow_mul {p M : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
    (a x y : ℕ) :
    pairCount (p ^ a * M) x y = ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      if i + j ≤ a then pairCount M (x - i) (y - j) else 0

theorem sqDivCount_prime_pow_mul {p M : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
    (a x : ℕ) :
    sqDivCount (p ^ a * M) x = ∑ i ∈ Finset.range (x + 1),
      if i + i ≤ a then sqDivCount M (x - i) else 0

theorem expCount_prime_pow_mul {p M a : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hM : M ≠ 0)
    (ha : 1 ≤ a) (c : ℕ) :
    expCount (p ^ a * M) c = expCount M c + if c ≤ a then 1 else 0

theorem expCount_one (N : ℕ) : expCount N 1 = N.primeFactors.card

theorem expCount_anti (N : ℕ) {c c' : ℕ} (h : c ≤ c') : expCount N c' ≤ expCount N c

theorem rankNumber_top_sub_two {N : ℕ} (hN : N ≠ 0) (h2 : 2 ≤ N.primeFactorsList.length) :
    rankNumber N (N.primeFactorsList.length - 2) =
      (expCount N 1).choose 3 + 3 * (expCount N 1).choose 4 +
        expCount N 2 * (expCount N 1 - 1) ^ 2 + expCount N 2 * (expCount N 2 - 1) +
          expCount N 1 * expCount N 3 + expCount N 4

theorem rankNumber_top_lc_defect {N : ℕ} (hN : N ≠ 0) (h2 : 2 ≤ N.primeFactorsList.length) :
    (rankNumber N (N.primeFactorsList.length - 1) : ℚ) ^ 2 -
        rankNumber N (N.primeFactorsList.length - 2) * rankNumber N N.primeFactorsList.length =
      (expCount N 1 : ℚ) * (expCount N 1 + 1) * (expCount N 1 + 2) * (3 * expCount N 1 - 7) / 24 +
        ((expCount N 1 : ℚ) - expCount N 2) + expCount N 1 * ((expCount N 2 : ℚ) - expCount N 3) +
          ((expCount N 2 : ℚ) - expCount N 4)

theorem rankNumber_top_logConcave_iff {N : ℕ} (hN : N ≠ 0) (h2 : 2 ≤ N.primeFactorsList.length) :
    rankNumber N (N.primeFactorsList.length - 2) * rankNumber N N.primeFactorsList.length ≤
        rankNumber N (N.primeFactorsList.length - 1) ^ 2 ↔
      ¬ (N.primeFactors.card ≤ 2 ∧ ∀ q ∈ N.primeFactors, 4 ≤ N.factorization q)

theorem rankNumber_top_strict {N : ℕ} (hN : N ≠ 0) (h3 : 3 ≤ N.primeFactors.card) :
    rankNumber N (N.primeFactorsList.length - 2) * rankNumber N N.primeFactorsList.length <
        rankNumber N (N.primeFactorsList.length - 1) ^ 2

def kernelFifth : ℕ → ℕ → ℕ :=
  bandKernel 5 (fun d r => if d = 0 then r * (r + 1) * (r + 2) * (r + 3) * (r + 4)
    else if d = 1 then 5 * (r + 1) * (r + 2) * (r + 3) * (r + 4)
    else if d = 2 then 20 * (r + 1) * (r * r + 5 * r + 12)
    else if d = 3 then 60 * (r * r + 3 * r + 4)
    else if d = 4 then 120 * (r + 1) else 120)

theorem kernelFifth_eq {p : ℕ} (hp : p.Prime) (k r : ℕ) (hr : 1 ≤ r) :
    kernelFifth k r = 120 * rankKernel (p ^ 5) k r

theorem kernelFifth_wy (k : ℕ) (hk : 2 ≤ k) : WYCondition kernelFifth k

theorem rankKernel_prime_pow_5_wy {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    WYCondition (rankKernel (p ^ 5)) k

theorem kernelPreserves_prime_pow_five {p : ℕ} (hp : p.Prime) :
    KernelPreserves (rankKernel (p ^ 5))

theorem rankNumber_prime_pow_five_mul_logConcave_intervalSupport {p M : ℕ} (hp : p.Prime)
    (hM : Squarefree M) (hM1 : M ≠ 1) (hpM : ¬ p ∣ M) :
    SeqLogConcave (fun k => rankNumber (p ^ 5 * M) k) ∧
      SeqIntervalSupport (fun k => rankNumber (p ^ 5 * M) k)

def ManyColoursStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ N : ℕ, N ≠ 0 →
    ⌈max (((k : ℝ) + 1) * Real.log ((k + 1).factorial)) ((k : ℝ) ^ 2 * Real.log 16)⌉₊ ≤
      N.primeFactors.card →
    rankNumber N (k - 1) * rankNumber N (k + 1) ≤ rankNumber N k ^ 2
```

## `RankNumbersMany.lean` (added 2026-12-15): Theorem 7.1 of Paper 3 is now proved

A separate self-contained file (844 lines; it repeats verbatim the 33 declarations it needs from `RankNumbers4.lean`, including the definition `ManyColoursStatement`, which the coordinator checked to be identical in both files). Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, all 14 `#print axioms` list only `propext`, `Classical.choice`, `Quot.sound`. About 15 seconds, about 3 GB. No human has read it. Nothing is claimed as new.

Main result: `theorem manyColours : ManyColoursStatement`, i.e. for every k ≥ 2 and every N ≠ 0 with at least ⌈max{(k+1)·ln((k+1)!), k²·ln 16}⌉ distinct prime factors, W_{k−1}(N)·W_{k+1}(N) ≤ W_k(N)². (The doc comment copied with the definition still says "not proved"; that comment is superseded by this file. The statement in `RankNumbers4.lean` remains a definition there.)

**Differences from the paper:** Proposition 2.2 (the Burnside formula) is not formalized and not used; in place of (6.3) the file proves by direct counting M_{q+1} ≤ (q+1)!·W_{q+1} + (q+1)·M_q and (q+1)!·W_{q+1} ≤ M_{q+1} + (q+1)!·M_q, where M_q is the number of ordered q-tuples with product N. No gap or error in the paper's proof was found.

Statements (verbatim, generated from the file):

```lean
RankNumbersMany.lean (round 10): Theorem 7.1 of paper 3 (many colours), proved without a computer.
Copied verbatim from RankNumbers4.lean (dependency closure, 33 declarations, checked by checkcopy.py):
  factorizations ... mem_factorizations_iff, rankNumber, zeta_pow_succ_prime_pow, ManyColoursStatement (with its doc comment).
Notation: M_q(N) = ζ^q(N) = number of ordered q-tuples of positive integers with product N; d = ω(N) = N.primeFactors.card; W_q = rankNumber N q.

 1. tuples q N : Finset (List ℕ)                       ordered q-tuples with product N (recursive definition)
 2. mem_tuples        l ∈ tuples q N ↔ l.length = q ∧ l.prod = N ∧ N ≠ 0
 3. card_tuples       (tuples q N).card = ζ^q(N)
 4. pow_omega_mul_le  f, g multiplicative, α f(p^a) ≤ β g(p^a) for all prime powers (a ≥ 1)
                      ⇒ α^ω(N) f(N) ≤ β^ω(N) g(N)   (N ≠ 0)
 5. choose_step       (r+1) C(a+r+1, a) = (a+r+1) C(a+r, a)
 6. zeta_pow_ratio    (q+1)^d ζ^q(N) ≤ q^d ζ^{q+1}(N)                      [(6.5), multiplied out; all q ≥ 0]
 7. zeta_pow_logconcave  ((j+2)^2)^d ζ^{j+1}(N) ζ^{j+3}(N) ≤ ((j+1)(j+3))^d ζ^{j+2}(N)^2
                      [k = j+2: P = ∏ ρ_k(λ_i) ≤ (1 - 1/k^2)^d in (6.4)]
 8. eraseIdx_idxOf_one   list lemma (remove the first 1 from a list and put it back)
 9. card_tuples_le    M_{q+1} ≤ (q+1)! W_{q+1} + (q+1) M_q                 [replaces the lower half of (6.3)]
10. rankNumber_le_tuples  (q+1)! W_{q+1} ≤ M_{q+1} + (q+1)! M_q            [replaces the upper half of (6.3)]
11. one_sub_inv_pow_le_exp  1 ≤ m, m L ≤ d ⇒ (1 - 1/m)^d ≤ e^{-L}
12. le_pow_mul_of_pow_mul_le  A^d u ≤ B^d v, B/A ≤ y ⇒ u ≤ y^d v
13. final_inequality  the last step of the proof of Theorem 7.1 as an inequality between reals
14. manyColours : ManyColoursStatement
    ∀ k ≥ 2, ∀ N ≠ 0, ⌈max((k+1) ln((k+1)!), k^2 ln 16)⌉₊ ≤ ω(N) → W_{k-1}(N) W_{k+1}(N) ≤ W_k(N)^2

Differences from the paper:
 - Proposition 2.2 (slot-Burnside) is not formalized. It is not needed: items 9 and 10 are proved by direct
   counting (list → multiset map with fibres of size ≤ q!; split into multisets with distinct entries and
   multisets with a repeated entry x, the latter injected into q-tuples via x·x).
 - Item 9 gives W_q/M_q ≥ (1 - q((q-1)/q)^d)/q!, slightly stronger than the paper's 1/q! - ((q-1)/q)^d.
   Item 10 gives W_q/M_q ≤ 1/q! + ((q-1)/q)^d, the same as the paper's bound.
 - The hypotheses used from d ≥ d₀(k): (k/(k+1))^d ≤ 1/(k+1)! and (1 - 1/k^2)^d ≤ 1/16. The other three
   bounds of step 3 follow from the first one.
 - The doc comment of ManyColoursStatement (copied verbatim) still says that the proof is not formalized;
   in this file it is proved by manyColours.

Full compile: exit 0, 11 s, max RSS 3,024,176 KB; every #print axioms gives [propext, Classical.choice, Quot.sound].
```

## `RankNumbersEnds.lean` (added 2026-12-15)

A separate self-contained file (892 lines; it repeats verbatim 50 declarations of `RankNumbers4.lean`) with parts of Section 6 of Paper 3. Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. About 10 seconds, about 3 GB. No human has read it. Nothing is claimed as new.

Proved: strictness in Theorem 6.1 (W_1·W_3 < W_2² when Ω(N) ≥ 3 and ω(N) ≥ 2; by a different proof, not using Proposition 2.2); the eight one-colour exceptions of Theorem 6.4 (they do fail); Theorem 6.3, part 2, for one colour (ω(N) = 1: W_{n−2}·W_{n−4} ≤ W_{n−3}² holds iff n ≤ 7; with natural-number subtraction this is trivially true for n ≤ 3). **Not formalized:** Theorem 6.3 part 1 and part 2 for two or more colours, the positive direction of Theorem 6.4, Corollary 6.5 as a whole.

Main statements (verbatim, extracted from the file by the coordinator):

```lean
theorem rankNumber_logConcave_two_strict {N : ℕ} (hn : 3 ≤ N.primeFactorsList.length)
    (hd : 2 ≤ N.primeFactors.card) :
    rankNumber N 1 * rankNumber N 3 < rankNumber N 2 ^ 2

theorem rankNumber_bottom_exceptions {p : ℕ} (hp : p.Prime) :
    rankNumber (p ^ 4) 3 ^ 2 < rankNumber (p ^ 4) 2 * rankNumber (p ^ 4) 4 ∧
    rankNumber (p ^ 5) 4 ^ 2 < rankNumber (p ^ 5) 3 * rankNumber (p ^ 5) 5 ∧
    rankNumber (p ^ 6) 5 ^ 2 < rankNumber (p ^ 6) 4 * rankNumber (p ^ 6) 6 ∧
    rankNumber (p ^ 8) 5 ^ 2 < rankNumber (p ^ 8) 4 * rankNumber (p ^ 8) 6 ∧
    rankNumber (p ^ 7) 6 ^ 2 < rankNumber (p ^ 7) 5 * rankNumber (p ^ 7) 7 ∧
    rankNumber (p ^ 9) 6 ^ 2 < rankNumber (p ^ 9) 5 * rankNumber (p ^ 9) 7 ∧
    rankNumber (p ^ 11) 6 ^ 2 < rankNumber (p ^ 11) 5 * rankNumber (p ^ 11) 7 ∧
    rankNumber (p ^ 13) 6 ^ 2 < rankNumber (p ^ 13) 5 * rankNumber (p ^ 13) 7

theorem rankNumber_top_sub_three_one_colour {N : ℕ} (hN : N.primeFactors.card = 1) :
    rankNumber N (N.primeFactorsList.length - 2) * rankNumber N (N.primeFactorsList.length - 4) ≤
        rankNumber N (N.primeFactorsList.length - 3) ^ 2 ↔
      N.primeFactorsList.length ≤ 7
```

## `CMObstructions.lean` (added 2026-12-15): first machine-checked piece of Paper 1

A separate self-contained file (648 lines; it repeats the official definitions it needs). Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. About 10 seconds, about 3.7 GB. No human has read it. Nothing is claimed as new.

It checks the combinatorial part of the direct proof for the shape (9,2) in Proposition 5.7 of Paper 1: in the factorization order of N = 2^9·3^2, the open interval between u = 2·4·4·8·3·6 and v = 16·12·24 (a rank-3 interval) consists of exactly 12 elements, the two hexagons listed in the paper; every element is comparable with exactly 2 others; and the comparability graph has exactly 2 connected components. **Not formalized:** the topological conclusion (the order complex is two disjoint circles, so reduced H_0 ≠ 0 and the poset is not Cohen–Macaulay), and every other statement of Paper 1. Mathlib has no order complex, shellability, EL-labelling or Cohen–Macaulay property to state them with.

```lean
theorem openInterval92_eq : openInterval92 = H1 ∪ H2
theorem card_openInterval92 : openInterval92.card = 12
theorem openInterval92_degree : ∀ x ∈ openInterval92,
    (openInterval92.filter fun y => y ≠ x ∧ (Refines x y ∨ Refines y x)).card = 2
theorem openInterval92_components :
    Nat.card (comparabilityGraph openInterval92).ConnectedComponent = 2
```

(Displayed for orientation; the exact text is in the file.)

## `CMObstructions2.lean` (added 2026-12-15)

Extends `CMObstructions.lean` (its first 648 lines are that file, unchanged) to 1,590 lines. Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. About 30 seconds, about 4.8 GB. No human has read it. Nothing is claimed as new.

**What this is and is not.** These are the *combinatorial* statements of Paper 1 that can be said without topology. Cohen–Macaulayness, shellability and CL-shellability are not defined in Lean, so **no classification theorem of Paper 1 is machine-checked**; the predicates named `ShapeCond…` are conditions on shapes (lists of exponents), and the theorems about them say only that two ways of writing the same condition agree.

Contents: the two counterexamples of Proposition 3.1 (3 elements below 2|2 in V_(4), against 4 in the product; 14 elements above a|b|ab|x in V_(2,2,1), against 15 for four independent blocks); the sizes 43, 64, 117, 57, 77 of the five intervals of Proposition 4.5 and 14 for the closed (9,2) interval; the equivalence of the "contained in a maximum" and "avoids every obstruction" forms of the shape conditions in Theorem A ((4)⇔(5)) and Theorem B ((2)⇔(3)), minimality of the listed obstructions, and the remark that (3,3,3,1^k) are exactly the shapes satisfying A but not the CL condition; the table of Section 7 for mass ≤ 10 (totals 138/111/122/111/109); the shape form of Corollary 7.1 (n ≤ 14, dual n ≤ 13) and the remark after it (`cone_apex`).

Statements added in this file (verbatim, generated from the file; proofs omitted):

```lean
Round 13: declarations appended to CMObstructions.lean (lines 649-), statements verbatim from CMObstructions2.lean (proofs omitted).

/-- All ways of distributing the entries of a list into two lists (position by position). -/
def splitsL : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: l => (splitsL l).flatMap fun p => [(a :: p.1, p.2), (p.1, a :: p.2)]

theorem splitsL_sound : ∀ (l : List ℕ) (p : List ℕ × List ℕ), p ∈ splitsL l →
    (l : Multiset ℕ) = (p.1 : Multiset ℕ) + (p.2 : Multiset ℕ)

theorem splitsL_complete : ∀ (l : List ℕ) (m1 m2 : Multiset ℕ), (l : Multiset ℕ) = m1 + m2 →
    ∃ p ∈ splitsL l, (p.1 : Multiset ℕ) = m1 ∧ (p.2 : Multiset ℕ) = m2

/-- The elements of `[u, v]` (with repetitions), for a factor list `uL` and the list `vL`
of the blocks of `v`: send a sublist of `uL` with product `v_1` to the first block,
coarsen it, and recurse on the rest. -/
def intervalL (uL : List ℕ) : List ℕ → List (List ℕ)
  | [] => if uL = [] then [[]] else []
  | v :: vs => (splitsL uL).dedup.flatMap fun p =>
      if p.1.prod = v then (coarseL p.1).dedup.flatMap fun c => (intervalL p.2 vs).map (c ++ ·)
      else []

theorem refines_prod {x y : Multiset ℕ} (h : Refines x y) : x.prod = y.prod := ...

theorem refines_zero_right {x : Multiset ℕ} (h : Refines x 0) : x = 0 := ...

theorem mem_intervalL_iff : ∀ (vL uL : List ℕ) (z : Multiset ℕ), (∀ x ∈ uL, 2 ≤ x) → 1 ∉ z →
    ((Refines (uL : Multiset ℕ) z ∧ Refines z (vL : Multiset ℕ)) ↔
      ∃ g ∈ intervalL uL vL, (g : Multiset ℕ) = z)

/-- The closed interval `[u, v]` in the factorization poset of `N`. -/
noncomputable def closedInterval (N : ℕ) (u v : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N).filter fun z => Refines u z ∧ Refines z v

/-- A closed interval equals the set of a list `E` of sorted representatives, when every
enumerated element, once sorted, lies in `E`, and every member of `E` is enumerated. -/
theorem closedInterval_eq (N : ℕ) (uL vL : List ℕ) (E : List (List ℕ))
    (hu2 : ∀ x ∈ uL, 2 ≤ x) (hprod : uL.prod = N)
    (hE : ∀ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) ∈ E)
    (hE' : ∀ e ∈ E, (∀ x ∈ e, 2 ≤ x) ∧ ∃ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) = e) :
    closedInterval N (uL : Multiset ℕ) (vL : Multiset ℕ) =
      (E.map fun e : List ℕ => (e : Multiset ℕ)).toFinset := ...

/-- Counting a closed interval from a duplicate-free list of representatives. -/
theorem closedInterval_card (N : ℕ) (uL vL : List ℕ) (E : List (List ℕ))
    (hu2 : ∀ x ∈ uL, 2 ≤ x) (hprod : uL.prod = N)
    (hE : ∀ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) ∈ E)
    (hE' : ∀ e ∈ E, (∀ x ∈ e, 2 ≤ x) ∧ ∃ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) = e)
    (hnd : (E.map fun e : List ℕ => (e : Multiset ℕ)).Nodup) :
    (closedInterval N (uL : Multiset ℕ) (vL : Multiset ℕ)).card = E.length := ...

/-- Shape `(4,4)`, `N = 2^4 3^4`: the interval `[0̂, a^2b^2 | a^2b^2]` of Proposition 4.5 has 43 elements (closed size). -/
theorem card_interval_44 :
    (closedInterval (2 ^ 4 * 3 ^ 4) ([2, 2, 2, 2, 3, 3, 3, 3] : List ℕ) ([36, 36] : List ℕ)).card = 43 := ...

/-- Shape `(4,2,2)`, `N = 2^4 3^2 5^2`: the interval `[0̂, a^2bc | a^2bc]` of Proposition 4.5 has 64 elements. -/
theorem card_interval_422 :
    (closedInterval (2 ^ 4 * 3 ^ 2 * 5 ^ 2) ([2, 2, 2, 2, 3, 3, 5, 5] : List ℕ) ([60, 60] : List ℕ)).card = 64 := ...

/-- Shape `(2,2,2,2)`, `N = 2^2 3^2 5^2 7^2`: the interval `[0̂, abcd | abcd]` of Proposition 4.5 has 117 elements. -/
theorem card_interval_2222 :
    (closedInterval (2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2) ([2, 2, 3, 3, 5, 5, 7, 7] : List ℕ) ([210, 210] : List ℕ)).card = 117 := ...

/-- Shape `(8,2)`, `N = 2^8 3^2`: the interval `[a|a|a|a|a^2|a^2|b|b, a^4b | a^4b]` of Proposition 4.5 has 57 elements. -/
theorem card_interval_82 :
    (closedInterval (2 ^ 8 * 3 ^ 2) ([2, 2, 2, 2, 4, 4, 3, 3] : List ℕ) ([48, 48] : List ℕ)).card = 57 := ...

/-- Shape `(15)`, `N = 2^15` (a block of size `k` is the factor `2^k`): the interval `[1|1|1|2|2|2|3|3, 7|8]` of Proposition 4.5 has 77 elements. -/
theorem card_interval_15 :
    (closedInterval (2 ^ 15) ([2, 2, 2, 4, 4, 4, 8, 8] : List ℕ) ([128, 256] : List ℕ)).card = 77 := ...

/-- The lower interval below `v` in the factorization poset of `N`. -/
noncomputable def lowerInterval (N : ℕ) (v : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N).filter fun z => Refines z v

/-- The upper interval above `u` in the factorization poset of `N`. -/
noncomputable def upperInterval (N : ℕ) (u : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N).filter fun z => Refines u z

/-- Below `v`, the lower interval is the closed interval from the bottom (all prime factors). -/
theorem lowerInterval_eq_closedInterval (N : ℕ) (uL : List ℕ) (v : Multiset ℕ)
    (hu : (uL : Multiset ℕ) = (N.primeFactorsList : Multiset ℕ)) :
    lowerInterval N v = closedInterval N (uL : Multiset ℕ) v := ...

/-- Above `u`, the upper interval is the closed interval up to the top `{N}`. -/
theorem upperInterval_eq_closedInterval (N : ℕ) (u : Multiset ℕ) :
    upperInterval N u = closedInterval N u {N} := ...

/-- In `V_(4)` (`N = 2^4`), the elements below `2|2` are exactly `1|1|1|1`, `2|1|1` and
`2|2`. Together with `card_V2_prod_V2` this is the paper's counterexample to
"lower intervals are products of the partition posets of their upper blocks". -/
theorem lowerInterval_below_2_2 :
    lowerInterval (2 ^ 4) ({4, 4} : Multiset ℕ) =
      {({2, 2, 2, 2} : Multiset ℕ), ({4, 2, 2} : Multiset ℕ), ({4, 4} : Multiset ℕ)} := ...

/-- `V_(2)` has two elements (`1|1` and `2`), so the proposed product `V_(2) × V_(2)` has four
elements, while the lower interval below `2|2` in `V_(4)` has three. -/
theorem card_V2_prod_V2 :
    (factorizations (2 ^ 2) ×ˢ factorizations (2 ^ 2)).card = 4 ∧
      (lowerInterval (2 ^ 4) ({4, 4} : Multiset ℕ)).card = 3 := ...

/-- The upper interval above `a|b|ab|x` in `V_(2,2,1)` (`N = 180`) has fourteen elements:
the paper's counterexample to "an upper interval depends only on multiplicities of its block
types" (four independent types would give `Π_4`, with fifteen; see `card_upper_squarefree`). -/
theorem card_upper_ab_ab_x :
    (upperInterval (2 ^ 2 * 3 ^ 2 * 5) ({2, 3, 6, 5} : Multiset ℕ)).card = 14 := ...

/-- Four independent block types: the upper interval above `a|b|c|d` in `V_(1,1,1,1)`
(`N = 2·3·5·7`), i.e. `Π_4`, has fifteen elements. -/
theorem card_upper_squarefree :
    (upperInterval (2 * 3 * 5 * 7) ({2, 3, 5, 7} : Multiset ℕ)).card = 15 := ...

/-- The fifteen groupings of the four labelled initial blocks `a, b, ab, x` (`coarseL` lists
one coarsening for each set partition of the positions) give fourteen distinct vector multisets:
exactly the two groupings `{a,b}|{ab,x}` and `{a,b,x}|{ab}` give the same multiset `ab|abx`
(`= 6|30`), and every other value is produced once. -/
theorem groupings_ab_ab_x :
    (coarseL [2, 3, 6, 5]).length = 15 ∧
      ([2 * 3, 6 * 5] : Multiset ℕ) = ([2 * 3 * 5, 6] : Multiset ℕ) ∧
      ∀ c ∈ coarseL [2, 3, 6, 5],
        ((coarseL [2, 3, 6, 5]).filter fun d => decide ((d : Multiset ℕ) = c)).length =
          if (c : Multiset ℕ) = {6, 30} then 2 else 1 := ...

/-- The interval (30) for `(9,2)`, closed: twelve hexagon elements and the two endpoints. -/
theorem card_closedInterval92 :
    (closedInterval N92 (u92L : Multiset ℕ) (v92L : Multiset ℕ)).card = 14 := ...

/-- For `n ≥ 3`, in `V_(n)` (`N = 2^n`), the element `2|1^{n-2}` (`= 4 · 2^{n-2}`) refines every
element other than the bottom `1^n`; it is itself neither the bottom nor the top. -/
theorem cone_apex (n : ℕ) (hn : 3 ≤ n) :
    (4 ::ₘ Multiset.replicate (n - 2) 2) ∈ factorizations (2 ^ n) ∧
      (4 ::ₘ Multiset.replicate (n - 2) 2) ≠ Multiset.replicate n 2 ∧
      (4 ::ₘ Multiset.replicate (n - 2) 2) ≠ {2 ^ n} ∧
      ∀ z ∈ factorizations (2 ^ n), z ≠ Multiset.replicate n 2 →
        Refines (4 ::ₘ Multiset.replicate (n - 2) 2) z := ...

/-- A shape: a decreasing (non-increasing) list of positive integers. -/
def IsShape (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

/-- The core `c(λ)`: delete all parts equal to one. -/
def core (l : List ℕ) : List ℕ := l.filter (· ≠ 1)

/-- Containment `μ ≼ λ`: coordinatewise `≤` after padding with zeros. (Shapes are already
sorted, so "after sorting" is automatic for shapes.) Not dominance order. -/
def Contained : List ℕ → List ℕ → Prop
  | [], _ => True
  | a :: m, [] => a = 0 ∧ Contained m []
  | a :: m, b :: l => a ≤ b ∧ Contained m l

instance decContained : ∀ m l : List ℕ, Decidable (Contained m l)
  | [], _ => isTrue trivial
  | a :: m, [] =>
    have := decContained m []
    inferInstanceAs (Decidable (a = 0 ∧ Contained m []))
  | a :: m, b :: l =>
    have := decContained m l
    inferInstanceAs (Decidable (a ≤ b ∧ Contained m l))

theorem contained_iff_getD : ∀ (m l : List ℕ),
    Contained m l ↔ ∀ i, m.getD i 0 ≤ l.getD i 0

theorem contained_refl (l : List ℕ) : Contained l l := ...

theorem contained_trans {a b c : List ℕ} (h1 : Contained a b) (h2 : Contained b c) :
    Contained a c := ...

theorem getD_eq_of_contained_antisymm {a b : List ℕ} (h1 : Contained a b) (h2 : Contained b a)
    (i : ℕ) : a.getD i 0 = b.getD i 0 := ...

/-- On shapes (positive parts), containment is antisymmetric. -/
theorem contained_antisymm : ∀ {a b : List ℕ}, (∀ x ∈ a, 0 < x) → (∀ x ∈ b, 0 < x) →
    Contained a b → Contained b a → a = b

theorem core_isShape {l : List ℕ} (h : IsShape l) : IsShape (core l) ∧ ∀ x ∈ core l, 2 ≤ x := ...

/-- For a shape `λ` and a list `μ` with all parts at least two, `μ ≼ λ` iff `μ ≼ c(λ)`. -/
theorem contained_core_iff : ∀ (l m : List ℕ), IsShape l → (∀ x ∈ m, 2 ≤ x) →
    (Contained m l ↔ Contained m (core l))

/-- The five obstructions (1) of Theorem A. -/
def obstructionsA : List (List ℕ) := [[15], [8, 2], [4, 4], [4, 2, 2], [2, 2, 2, 2]]

/-- The three positive maxima (14), (7,3), (3,3,3) of Theorem A (4). -/
def maximaA : List (List ℕ) := [[14], [7, 3], [3, 3, 3]]

/-- Condition (4) of Theorem A, as a condition on shapes: the core is contained in one of
(14), (7,3), (3,3,3) (the empty core is contained in each). -/
def ShapeCondA4 (l : List ℕ) : Prop := ∃ m ∈ maximaA, Contained (core l) m

/-- Condition (5) of Theorem A, as a condition on shapes: the shape contains none of (1). -/
def ShapeCondA5 (l : List ℕ) : Prop := ∀ m ∈ obstructionsA, ¬ Contained m l

/-- Theorem A, (4) ⇔ (5), as a statement about shapes only (the case analysis of §4.5):
the core of a shape is contained in one of (14), (7,3), (3,3,3) iff the shape contains none of
(15), (8,2), (4,4), (4,2,2), (2,2,2,2). This is not the topological classification itself. -/
theorem shapeCondA4_iff_shapeCondA5 (l : List ℕ) (hl : IsShape l) :
    ShapeCondA4 l ↔ ShapeCondA5 l := ...

/-- The six obstructions (2) of Theorem B. -/
def obstructionsB : List (List ℕ) :=
  [[15], [9, 2], [5, 4], [5, 2, 2], [4, 3, 2], [3, 2, 2, 2]]

/-- The five finite positive maxima (3) of Theorem B. -/
def maximaB : List (List ℕ) := [[14], [8, 3], [3, 3, 3], [4, 4], [4, 2, 2]]

/-- Condition (2) of Theorem B, as a condition on shapes: the shape contains none of (2). -/
def ShapeCondB2 (l : List ℕ) : Prop := ∀ m ∈ obstructionsB, ¬ Contained m l

/-- Condition (3) of Theorem B, as a condition on shapes: the core is contained in one of
(14), (8,3), (3,3,3), (4,4), (4,2,2), or is an all-twos shape `(2^m)` (the empty core
included). -/
def ShapeCondB3 (l : List ℕ) : Prop :=
  (∃ m ∈ maximaB, Contained (core l) m) ∨ ∀ x ∈ core l, x = 2

/-- Theorem B, (2) ⇔ (3) ("Equivalently, its core is contained in one of (3) or is an
arbitrary all-twos shape"), as a statement about shapes only (the case analysis of §5.6).
This is not the topological classification itself. -/
theorem shapeCondB2_iff_shapeCondB3 (l : List ℕ) (hl : IsShape l) :
    ShapeCondB2 l ↔ ShapeCondB3 l := ...

/-- The three maxima (14), (7,3), (3,3,2) of the CL condition (4) in Theorem C. -/
def maximaCL : List (List ℕ) := [[14], [7, 3], [3, 3, 2]]

/-- Condition (4) of Theorem C, as a condition on shapes: `c(λ) ≼ (14), (7,3)` or `(3,3,2)`. -/
def ShapeCondCL (l : List ℕ) : Prop := ∃ m ∈ maximaCL, Contained (core l) m

/-- "Thus precisely the shapes `(3,3,3,1^k)` are shellable but not CL-shellable among the
integral CM shapes", as a statement about the shape conditions only: a shape satisfies the
condition of Theorem A but not the CL condition (4) iff its core is `(3,3,3)`. -/
theorem shapeCondA4_and_not_CL_iff (l : List ℕ) (hl : IsShape l) :
    ShapeCondA4 l ∧ ¬ ShapeCondCL l ↔ core l = [3, 3, 3] := ...

/-- "The five obstructions are containment-minimal": each fails (5), and every shape properly
contained in one of them satisfies (5). -/
theorem obstructionsA_minimal : ∀ m ∈ obstructionsA, ¬ ShapeCondA5 m ∧
    ∀ l, IsShape l → Contained l m → l ≠ m → ShapeCondA5 l := ...

/-- The six obstructions of Theorem B are containment-minimal in the same sense. -/
theorem obstructionsB_minimal : ∀ m ∈ obstructionsB, ¬ ShapeCondB2 m ∧
    ∀ l, IsShape l → Contained l m → l ≠ m → ShapeCondB2 l := ...

/-- `shapesAux f m b`: the shapes of mass `m` with all parts at most `b` (fuel `f ≥ m`). -/
def shapesAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, m, _ => if m = 0 then [[]] else []
  | f + 1, m, b => if m = 0 then [[]] else
      (List.range (min b m)).flatMap fun j =>
        (shapesAux f (m - (j + 1)) (j + 1)).map fun t => (j + 1) :: t

/-- All shapes of mass `m`. -/
def shapesOfMass (m : ℕ) : List (List ℕ) := shapesAux m m m

theorem mem_shapesAux : ∀ (f m b : ℕ) (l : List ℕ), m ≤ f →
    (l ∈ shapesAux f m b ↔ IsShape l ∧ (∀ x ∈ l, x ≤ b) ∧ l.sum = m)

/-- `shapesOfMass m` consists exactly of the shapes of mass `m`. -/
theorem mem_shapesOfMass (m : ℕ) (l : List ℕ) :
    l ∈ shapesOfMass m ↔ IsShape l ∧ l.sum = m := ...

/-- The five columns of the table of §7 for mass `m`: the numbers of shapes of mass `m`, and of
those satisfying the condition of Theorem A, of Theorem B (3), of Theorem A again (Theorem C:
shellable iff Theorem A), and the CL condition (4). -/
def tableRow (m : ℕ) : List ℕ :=
  let L := shapesOfMass m
  [L.length, (L.filter fun l => decide (ShapeCondA4 l)).length,
    (L.filter fun l => decide (ShapeCondB3 l)).length,
    (L.filter fun l => decide (ShapeCondA4 l)).length,
    (L.filter fun l => decide (ShapeCondCL l)).length]

theorem shapesOfMass_nodup : ∀ m < 11, (shapesOfMass m).Nodup := ...

/-- The table of §7 (masses 1 to 10), evaluated with the shape conditions above. -/
theorem table_section7 : (List.range 10).map (fun i => tableRow (i + 1)) =
    [[1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 3, 3], [5, 5, 5, 5, 5], [7, 7, 7, 7, 7],
      [11, 11, 11, 11, 11], [15, 15, 15, 15, 15], [22, 19, 22, 19, 19], [30, 23, 26, 23, 22],
      [42, 25, 30, 25, 24]] := ...

/-- The totals row of the table of §7: 138 / 111 / 122 / 111 / 109. -/
theorem table_section7_total :
    ((List.range 10).map fun i => tableRow (i + 1)).foldr (List.zipWith (· + ·))
      [0, 0, 0, 0, 0] = [138, 111, 122, 111, 109] := ...

/-- The dual CL condition of §6.4 for cores with no simple colours: `c(λ) ≼ (13), (7,3)` or
`(3,3,2)`. -/
def ShapeCondDualCL (l : List ℕ) : Prop := ∃ m ∈ [[13], [7, 3], [3, 3, 2]], Contained (core l) m

/-- Corollary 7.1 at the level of shape conditions: for `n ≥ 1` the one-part shape `(n)`
satisfies the conditions of Theorems A, B and the CL condition (4) iff `n ≤ 14`, and the dual CL
condition iff `n ≤ 13`. (The topological content of Corollary 7.1 is not formalized.) -/
theorem corollary71_shapeConds (n : ℕ) (hn : 1 ≤ n) :
    (ShapeCondA4 [n] ↔ n ≤ 14) ∧ (ShapeCondA5 [n] ↔ n ≤ 14) ∧ (ShapeCondB2 [n] ↔ n ≤ 14) ∧
      (ShapeCondB3 [n] ↔ n ≤ 14) ∧ (ShapeCondCL [n] ↔ n ≤ 14) ∧
      (ShapeCondDualCL [n] ↔ n ≤ 13) := ...
```

## `HallTheorem.lean` (added 2026-12-15): Philip Hall's theorem

A general file (257 lines) that depends only on Mathlib and on nothing else in this repository. Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, all 11 `#print axioms` list only `propext`, `Classical.choice`, `Quot.sound`. About 10 seconds, about 2.4 GB. No human has read it. This is a classical theorem (P. Hall, 1936); the formalization is not claimed as new. A text search of the copy of Mathlib used here found no such statement in it; other Lean libraries and newer Mathlib versions were not searched.

Statement: in a locally finite partial order, with Mathlib's `IncidenceAlgebra.mu`, for x < y the value μ(x,y) is the alternating sum of the numbers of chains x = z_0 < … < z_i = y (`hall_theorem`), equivalently the reduced Euler characteristic of the order complex of the open interval (`mu_eq_reducedEulerChar`), where that characteristic is *defined* as the alternating count of chains; no homology is involved. **Not done:** connecting this to the factorization orders of the other files (their Möbius function is a separate definition, `intervalMoebius`), and anything about homology, shellability or Cohen–Macaulayness.

Statements (verbatim, generated from the file; proofs omitted):

```lean
Round 14: statements verbatim from HallTheorem.lean (proofs omitted). Namespace HallTheorem;
variables: {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α]

/-- A finite set is a chain (Mathlib's `IsChain` for `≤`, on the underlying set). -/
def IsChainFinset (s : Finset α) : Prop := IsChain (· ≤ ·) (s : Set α)

/-- Being a chain is decidable for a finite set. -/
instance decidableIsChainFinset : DecidablePred (IsChainFinset (α := α)) := fun s =>
  decidable_of_iff (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ≤ y ∨ y ≤ x) (by
    simp only [IsChainFinset, IsChain, Set.Pairwise, Finset.mem_coe])

/-- The subsets of the open interval `Ioo x y` that are chains: the faces of the order complex
of `Ioo x y`, together with the empty face. -/
def chainsIoo (x y : α) : Finset (Finset α) :=
  (Ioo x y).powerset.filter IsChainFinset

/-- The number of subsets of `Ioo x y` with `k` elements that are chains. -/
def chainCount (x y : α) (k : ℕ) : ℕ := ((chainsIoo x y).filter fun s => s.card = k).card

/-- The number `c_i(x, y)` of chains `x = z_0 < z_1 < ⋯ < z_i = y` of length `i`: for
`i = 0` it is `1` if `x = y` and `0` otherwise; for `i ≥ 1` it is the number of subsets of
`Ioo x y` with `i - 1` elements that are chains (and `0` unless `x < y`). -/
def numChains (x y : α) : ℕ → ℕ
  | 0 => if x = y then 1 else 0
  | i + 1 => if x ≤ y ∧ x ≠ y then chainCount x y i else 0

theorem mem_chainsIoo {x y : α} {s : Finset α} :
    s ∈ chainsIoo x y ↔ s ⊆ Ioo x y ∧ IsChain (· ≤ ·) (s : Set α) := ...

/-- The signed sum of chains of `Ioo x y`: `∑_s (-1)^(#s + 1)`. -/
def hallSum (𝕜 : Type*) [Ring 𝕜] (x y : α) : 𝕜 :=
  ∑ s ∈ chainsIoo x y, (-1 : 𝕜) ^ (s.card + 1)

/-- The recursion satisfied by `hallSum`: decompose a nonempty chain by its greatest element. -/
theorem hallSum_eq (𝕜 : Type*) [Ring 𝕜] (x z : α) :
    hallSum 𝕜 x z = -(1 + ∑ m ∈ Ioo x z, hallSum 𝕜 x m) := ...

/-- Hall's theorem, as a signed sum over chains: for `x < y`,
`μ(x, y) = ∑_{s ⊆ Ioo x y chain} (-1)^(#s + 1)`. -/
theorem mu_eq_hallSum (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = hallSum 𝕜 x y := ...

/-- Grouping the signed sum by the number of elements. -/
theorem hallSum_eq_sum_chainCount (𝕜 : Type*) [Ring 𝕜] (x y : α) :
    hallSum 𝕜 x y =
      ∑ k ∈ range ((Ioo x y).card + 1), (-1 : 𝕜) ^ (k + 1) * (chainCount x y k : 𝕜) := ...

/-- **Philip Hall's theorem.** For `x < y` in a locally finite partial order,
`μ(x, y) = ∑_{i ≥ 1} (-1)^i c_i(x, y)`, where `c_i(x, y) = numChains x y i` is the number of
chains `x = z_0 < ⋯ < z_i = y`, counted as the subsets of `Ioo x y` with `i - 1` elements that
are chains. (Chains longer than `#(Ioo x y) + 1` do not exist.) -/
theorem hall_theorem (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = ∑ i ∈ Icc 1 ((Ioo x y).card + 1), (-1 : 𝕜) ^ i * (numChains x y i : 𝕜) := ...

/-- Hall's theorem including the case `x = y`: for `x ≤ y`,
`μ(x, y) = ∑_{i ≥ 0} (-1)^i c_i(x, y)` (with `c_0(x, y) = 1` iff `x = y`). -/
theorem hall_theorem_of_le (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x ≤ y) :
    mu 𝕜 x y = ∑ i ∈ range ((Ioo x y).card + 2), (-1 : 𝕜) ^ i * (numChains x y i : 𝕜) := ...

/-- The reduced Euler characteristic of the order complex of `Ioo x y`, defined as the
alternating count of chains: `-1 + ∑_{j ≥ 0} (-1)^j · #(chains of Ioo x y with j + 1
elements)` (faces of dimension `j`). -/
def reducedEulerChar (𝕜 : Type*) [Ring 𝕜] (x y : α) : 𝕜 :=
  -1 + ∑ j ∈ range (Ioo x y).card, (-1 : 𝕜) ^ j * (chainCount x y (j + 1) : 𝕜)

theorem chainCount_zero (x y : α) : chainCount x y 0 = 1 := ...

/-- **Corollary.** For `x < y`, the Möbius function `μ(x, y)` equals the reduced Euler
characteristic of the order complex of the open interval `Ioo x y`. -/
theorem mu_eq_reducedEulerChar (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = reducedEulerChar 𝕜 x y := ...

/-- Chains from `∅` to `univ` in the Boolean lattice of subsets of a three-element set:
`c_0 = 0`, `c_1 = 1`, `c_2 = 6`, `c_3 = 6`, `c_4 = 0`. -/
theorem boolean3_numChains :
    (List.range 5).map (numChains (∅ : Finset (Fin 3)) Finset.univ) = [0, 1, 6, 6, 0] ∧
      (Ioo (∅ : Finset (Fin 3)) Finset.univ).card = 6 := ...

/-- Hall's theorem on the Boolean lattice of rank three: `μ(∅, univ) = -1 + 6 - 6 = -1`. -/
theorem boolean3_mu : mu ℤ (∅ : Finset (Fin 3)) Finset.univ = -1 := ...

/-- A four-element chain `0 < 1 < 2 < 3`: `c_1 = 1`, `c_2 = 2`, `c_3 = 1`, so
`μ(0, 3) = -1 + 2 - 1 = 0`. -/
theorem fin4_mu : mu ℤ (0 : Fin 4) 3 = 0 := ...
```

## `FactorizationHall.lean` (added 2026-12-15): Hall's theorem for the factorization orders

A separate self-contained file (1,818 lines; it repeats verbatim 83 declarations of `FactorizationOrder5.lean`, 33 of `CMObstructions.lean` and 21 of `HallTheorem.lean`). Written by an AI instance (Claude, made by Anthropic); recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, all 12 `#print axioms` list only `propext`, `Classical.choice`, `Quot.sound`. About 20 seconds, about 4.3 GB. No human has read it. Nothing is claimed as new.

Contents: the Möbius function of the earlier files equals Mathlib's (`intervalMoebius_eq_mu`); hence for x < y it is the reduced Euler characteristic of the order complex of the open interval, defined as the alternating count of chains (`intervalMoebius_eq_reducedEulerChar`); `IntervalAlternating n` is equivalent to: every open interval has reduced Euler characteristic of weak sign (−1)^rank (`intervalAlternating_iff_reducedEulerChar`); for the (9,2) interval of Paper 1 (Proposition 5.7) the chain counts are 12 vertices, 12 edges and nothing longer, so the reduced Euler characteristic is −1, the value in the paper's table (`intervalMoebius_92`); the rank-5 interval in 2^5·3^4·5^4·7^2 has reduced Euler characteristic +1, of the wrong sign (`reducedEulerChar_5442`).

**Not formalized:** homology, and therefore every statement that an interval is or is not Cohen–Macaulay or shellable; an Euler characteristic of the wrong sign is the combinatorial shadow of such a statement, not the statement. The same reformulation for the 2^20 and (5,5) witnesses was left out because it would bring the file close to 6 GB.

Statements added in this file (verbatim, generated from the file; proofs omitted):

```lean
Round 15: new declarations of FactorizationHall.lean (after the copied parts), statements verbatim (proofs omitted).

noncomputable instance factorizationFintype (n : ℕ) : Fintype (Factorization n) :=
  inferInstanceAs (Fintype {x // x ∈ factorizations n})

/-- Classical decidability of equality and order on `Factorization n` (used by `Finset.Ioo` and
by `IncidenceAlgebra.mu`). -/
noncomputable instance factorizationDecEqClassical (n : ℕ) : DecidableEq (Factorization n) :=
  Classical.decEq _

noncomputable instance factorizationDecLEClassical (n : ℕ) : DecidableLE (Factorization n) :=
  fun _ _ => Classical.propDecidable _

noncomputable instance factorizationDecLTClassical (n : ℕ) : DecidableLT (Factorization n) :=
  fun _ _ => Classical.propDecidable _

noncomputable instance factorizationLocallyFiniteOrder (n : ℕ) :
    LocallyFiniteOrder (Factorization n) :=
  Fintype.toLocallyFiniteOrder

/-- `intervalMoebius` is Mathlib's Möbius function of the incidence algebra. Both satisfy the
upper recurrence (`IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne`). -/
theorem intervalMoebius_eq_mu {n : ℕ} (x y : Factorization n) :
    intervalMoebius x y = IncidenceAlgebra.mu ℤ x y := ...

/-- Hall's theorem for the factorization poset: for `x < y`, `intervalMoebius x y` is the
reduced Euler characteristic of the order complex of the open interval `(x, y)` (the
alternating count of chains). -/
theorem intervalMoebius_eq_reducedEulerChar {n : ℕ} {x y : Factorization n} (hxy : x < y) :
    intervalMoebius x y = HallTheorem.reducedEulerChar ℤ x y := ...

/-- Hall's theorem for the factorization poset, in terms of the numbers `c_i(x, y)` of chains
`x = z_0 < ⋯ < z_i = y`. -/
theorem intervalMoebius_eq_hall {n : ℕ} {x y : Factorization n} (hxy : x < y) :
    intervalMoebius x y = ∑ i ∈ Finset.Icc 1 ((Finset.Ioo x y).card + 1),
      (-1 : ℤ) ^ i * (HallTheorem.numChains x y i : ℤ) := ...

/-- The endpoints of (30) as elements of the factorization poset of `N92`. -/
def U92 : Factorization N92 := Subtype.mk (p := fun x => x ∈ factorizations N92) u92 u92_mem.1
def V92 : Factorization N92 :=
  Subtype.mk (p := fun x => x ∈ factorizations N92) v92 u92_mem.2.1

/-- The underlying multiset, as an embedding. -/
def valEmb (n : ℕ) : Factorization n ↪ Multiset ℕ := ⟨fun x => x.val, fun _ _ h => Subtype.ext h⟩

theorem Ioo_U92_V92_map :
    (Finset.Ioo U92 V92).map (valEmb N92) = openInterval92 := ...

theorem card_Ioo_U92_V92 : (Finset.Ioo U92 V92).card = 12 := ...

/-- Pairwise comparability under refinement. -/
def RefChain (s : Finset (Multiset ℕ)) : Prop := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Refines a b ∨ Refines b a

noncomputable instance : DecidablePred RefChain := fun _ => Classical.propDecidable _

/-- The chains of the open interval `(U92, V92)` with `k` elements correspond to the
`k`-element subsets of `openInterval92` that are chains under refinement. -/
theorem chainCount_U92_V92 (k : ℕ) :
    HallTheorem.chainCount U92 V92 k =
      ((openInterval92.powersetCard k).filter RefChain).card := ...

/-- In the open interval (30): 12 vertices, 12 edges, and no chain with three or more
elements (the order complex is a graph). -/
theorem chainCount_92 :
    HallTheorem.chainCount U92 V92 1 = 12 ∧ HallTheorem.chainCount U92 V92 2 = 12 ∧
      ∀ k, 3 ≤ k → HallTheorem.chainCount U92 V92 k = 0 := ...

/-- The interval (30): its reduced Euler characteristic is `-1 + 12 - 12 = -1`, which is
therefore the value of the Möbius function (paper 1, Proposition 5.7, row `(9,2)`). -/
theorem intervalMoebius_92 :
    HallTheorem.reducedEulerChar ℤ U92 V92 = -1 ∧ intervalMoebius U92 V92 = -1 := ...

/-- `IntervalAlternating n` (weak sign alternation of `intervalMoebius` with the factor-count
rank) says exactly that the reduced Euler characteristic of the order complex of every open
interval `(x, y)` has the weak sign `(-1)^(rank)`. -/
theorem intervalAlternating_iff_reducedEulerChar (n : ℕ) :
    IntervalAlternating n ↔ ∀ x y : Factorization n, x < y →
      0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * HallTheorem.reducedEulerChar ℤ x y := ...

/-- The rank-five interval of `alternation_failure_5442` (`N = 2^5 3^4 5^4 7^2`): the order
complex of its open interval has reduced Euler characteristic `1`, whose sign contradicts
`(-1)^5`. -/
theorem reducedEulerChar_5442 :
    alternationLower < alternationUpper ∧
      alternationLower.val.card - alternationUpper.val.card = 5 ∧
      HallTheorem.reducedEulerChar ℤ alternationLower alternationUpper = 1 ∧
      (-1 : ℤ) ^ (alternationLower.val.card - alternationUpper.val.card) *
        HallTheorem.reducedEulerChar ℤ alternationLower alternationUpper < 0 := ...
```

## `FactorizationHall2p20.lean` and `CMObstructions3.lean` (added 2026-12-15)

Written by an AI instance (Claude, made by Anthropic); each recompiled once by the coordinator on 2026-12-15 with `lake env lean`: exit code 0, no error, every `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound`. No human has read them. Nothing is claimed as new.

- `FactorizationHall2p20.lean` (2,252 lines, self-contained; about 20 seconds, about 5.0 GB): the rank-8 interval of 2^20 that witnesses the failure of sign alternation has an open part whose order complex has reduced Euler characteristic −2 (`reducedEulerChar_2p20`). The same statement for the 2^22 upper interval was not done (it exceeds the memory limit used here).
- `CMObstructions3.lean` (2,441 lines; its first 1,590 lines are `CMObstructions2.lean`, unchanged; about 40 seconds, about 4.8 GB): the Möbius form of Proposition 4.4 of Paper 1 for every shape with a simple colour (`intervalMoebius_bot_top_simple`, `prop44_moebius`: |μ(0̂,1̂)|·∏λ_i! = (n−1)! over the other colours, with sign (−1)^(n−1)), and Lemma 4.2 (`detachment_lemma42`: the explicit formula (11) for the detachment map, u ≤ d(z) ≤ z, idempotence, monotonicity). **Not formalized:** the homotopy statement of Proposition 4.4 (a wedge of spheres) — only its Euler-characteristic consequence; the other rows of the table in Proposition 5.7.

Statements added (verbatim, generated from the files; proofs omitted):

```lean
Round 16: new theorems, statements verbatim (proofs omitted).

== FactorizationHall2p20.lean (the rest is copied verbatim) ==
/-- The rank-eight interval of `alternation_failure_2p20` (`N = 2^20`, from `1^[5] | 3^[5]` to
`8 | 12` in exponents of `2`): the order complex of its open interval has reduced Euler
characteristic `-2`, whose sign contradicts `(-1)^8`. -/
theorem reducedEulerChar_2p20 :
    alt20Lower < alt20Upper ∧
      alt20Lower.val.card - alt20Upper.val.card = 8 ∧
      HallTheorem.reducedEulerChar ℤ alt20Lower alt20Upper = -2 ∧
      (-1 : ℤ) ^ (alt20Lower.val.card - alt20Upper.val.card) *
        HallTheorem.reducedEulerChar ℤ alt20Lower alt20Upper < 0 := ...

== CMObstructions3.lean (lines 1-1590 = CMObstructions2.lean; FactorizationOrder5 declarations copied verbatim) ==
/-- Counting the rearrangements of a list by their first letter: the number of distinct
permutations of `l`, times the product of the factorials of the multiplicities, is
`(length l)!` (the multinomial coefficient). -/
theorem card_permutations_mul_prod_factorial : ∀ (n : ℕ) (l : List ℕ), l.length = n →
    ∀ S : Finset ℕ, l.toFinset ⊆ S →
      l.permutations.toFinset.card * ∏ b ∈ S, (l.count b).factorial = n.factorial := ...

/-- Words for the bottom element: a divisor word `w` of `N` gives the bottom factorization
`q | p_1 | ⋯` of `q * N` exactly when `w` is a rearrangement of the prime factors of `N`. -/
theorem divisorWords_bottom {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) :
    (divisorWords N).filter (fun w => multiplicativeFactor q N w =
      q ::ₘ (N.primeFactorsList : Multiset ℕ)) = N.primeFactorsList.permutations.toFinset := ...

/-- **Proposition 4.4, Möbius form.** For a simple colour `q` (`q` prime, `q ∤ N`), the
Möbius value `μ(0̂, 1̂)` of the factorization poset of `q * N` is `(-1)^(n-1)` times the number of
rearrangements of the prime factors of `N`, where `n - 1 = Ω(N)`. -/
theorem intervalMoebius_bot_top_simple {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N)
    [Fact (0 < q * N)] :
    intervalMoebius (⊥ : Factorization (q * N)) ⊤ =
      (-1 : ℤ) ^ N.primeFactorsList.length * (N.primeFactorsList.permutations.toFinset.card : ℤ) := ...

/-- **Proposition 4.4 ("in particular"), Möbius form.** For a shape of mass `n ≥ 3` with a part
`λ_j = 1` (a simple colour `q`, the other parts being the exponents of `N`):
`|μ(0̂, 1̂)| · ∏_{i ≠ j} λ_i! = (n - 1)!`, i.e. `|μ(0̂, 1̂)| = (n-1)!/∏_{i≠j} λ_i!`, the number of
spheres in (13); the sign is `(-1)^(n-1)`, as for a wedge of `(n-3)`-spheres. -/
theorem prop44_moebius {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N)
    [Fact (0 < q * N)] (hmass : 2 ≤ N.primeFactorsList.length) :
    (intervalMoebius (⊥ : Factorization (q * N)) ⊤).natAbs *
        ∏ p ∈ N.primeFactors, (N.factorization p).factorial =
      N.primeFactorsList.length.factorial ∧
    0 < (-1 : ℤ) ^ N.primeFactorsList.length * intervalMoebius (⊥ : Factorization (q * N)) ⊤ := ...

/-- **Lemma 4.2, the detachment map `d` (11).** For `u ≤ z` in the factorization poset of `q * N`
(`q` a simple colour), `d(z)` replaces the marked block `B_z` of `z` by `w = B_u` and
`B_z - w` (the factor `B_z / w`, omitted when it is `1`): this is the explicit formula. Then
`u ≤ d(z) ≤ z`, the marked block of `d(z)` is `w`, `d(d(z)) = d(z)`, and `d` is monotone. -/
theorem detachment_lemma42 {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {u z : Factorization (q * N)} (huz : u ≤ z) :
    (intervalDetachment hq hqn u z).val =
        qFactor q u ::ₘ (top (qFactor q z / qFactor q u) + z.val.erase (qFactor q z)) ∧
      u ≤ intervalDetachment hq hqn u z ∧ intervalDetachment hq hqn u z ≤ z ∧
      qFactor q (intervalDetachment hq hqn u z) = qFactor q u ∧
      intervalDetachment hq hqn u (intervalDetachment hq hqn u z) =
        intervalDetachment hq hqn u z ∧
      ∀ x, u ≤ x → x ≤ z → intervalDetachment hq hqn u x ≤ intervalDetachment hq hqn u z := ...
```

## `Automorphisms.lean` (2026-12-16): structural lemmas of paper 4

Self-contained (1,081 lines). It copies 43 declarations from `FactorizationHall.lean` (the author's `checkcopy` reported all of them verbatim; this is a copy of selected declarations, not a common prefix) and adds the structural lemmas of `papers/automorphisms/paper.md`, Section 3. "Colour" is a prime factor and "singleton block" is a prime factor of the factorization. Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` within `[propext, Classical.choice, Quot.sound]`, about 5 s and 3.0 GB.

- Lemma 3.1(a): `le_singletonCoatom_iff`; Lemma 3.1(b): `lowerIntervalIso` (with `addPrime_le_iff`, `range_addPrime`, `addPrime_card`); Lemma 3.1(c): `lemma31c`.
- Lemma 3.2: `lemma32`. Same statement as in the paper, different proof (it splits a smallest factor, by value, into a prime and its cofactor).
- Corollary 3.3: `cor33_aut` (an automorphism fixing every factorization that has a prime factor is the identity), using `orderIso_card` (order isomorphisms preserve the number of factors, via coheight).
- A small exception of Theorem 1.1(b): `aut16`, `aut16_ne_refl` (the factorization poset of 16 has an automorphism exchanging {2,8} and {4,4}).

Not formalized: the reduction theorem, the one-colour inequality, the invariant D, the finite computations, and the main theorems of paper 4.

```lean
def singletonCoatom {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Factorization n := ...

theorem le_singletonCoatom_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (x : Factorization n) : x ≤ singletonCoatom hp hpn h1 ↔ p ∈ x.val := ...

def addPrime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    Factorization n := ...

theorem addPrime_card {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    (addPrime hp hpn σ).val.card = σ.val.card + 1 := ...

theorem addPrime_le_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ τ : Factorization (n / p)) :
    addPrime hp hpn σ ≤ addPrime hp hpn τ ↔ σ ≤ τ := ...

theorem range_addPrime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Set.range (addPrime hp hpn) = Set.Iic (singletonCoatom hp hpn h1) := ...

def lowerIntervalIso {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Factorization (n / p) ≃o Set.Iic (singletonCoatom hp hpn h1) := ...

theorem lemma32 {n : ℕ} {π π' : Factorization n}
    (hF : ∀ a ∈ π.val, ¬ a.Prime) (hF' : ∀ a ∈ π'.val, ¬ a.Prime)
    (hcard : π.val.card = π'.val.card)
    (hL : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → (σ ≤ π ↔ σ ≤ π')) :
    π = π' := ...

theorem cor33 {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hrank : ∀ π, (ψ π).val.card = π.val.card)
    (hW : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → ψ σ = σ) : ∀ π, ψ π = π := ...

noncomputable def swapOrderIso {α : Type*} [PartialOrder α] (a b : α)
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hlow : ∀ z, z ≠ a → z ≠ b → (z ≤ a ↔ z ≤ b))
    (hup : ∀ z, z ≠ a → z ≠ b → (a ≤ z ↔ b ≤ z)) : α ≃o α := ...

def u16 : Factorization 16 := facOfList [2, 8] (by norm_num) (by decide)

def v16 : Factorization 16 := facOfList [4, 4] (by norm_num) (by decide)

theorem aut16 : ∃ ψ : Factorization 16 ≃o Factorization 16,
    ψ u16 = v16 ∧ ψ v16 = u16 ∧ ∀ z, z ≠ u16 → z ≠ v16 → ψ z = z := ...

theorem aut16_ne_refl : ∃ ψ : Factorization 16 ≃o Factorization 16, ψ ≠ OrderIso.refl _ := ...

theorem coheight_eq_card_sub_one {n : ℕ} : ∀ k, ∀ x : Factorization n, x.val.card = k →
    Order.coheight x = ((k - 1 : ℕ) : ℕ∞) := ...

theorem orderIso_card {n : ℕ} (ψ : Factorization n ≃o Factorization n) (x : Factorization n) :
    (ψ x).val.card = x.val.card := ...

theorem cor33_aut {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hW : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → ψ σ = σ) : ψ = OrderIso.refl _ := ...

theorem lemma31c {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) (h1q : 1 < n / q)
    (hqn' : q ∣ n / p) (h1' : 1 < n / p / q) (σ : Factorization (n / p)) :
    addPrime hp hpn σ ≤ singletonCoatom hq hqn h1q ↔ σ ≤ singletonCoatom hq hqn' h1' := ...
```

## `Automorphisms2.lean` (2026-12-16): the second half of the reduction theorem, the one-colour step, and 64

Self-contained (1,493 lines); its first 1,081 lines are `Automorphisms.lean` verbatim (checked with `cmp`). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` within `[propext, Classical.choice, Quot.sound]`, about 5 s and 3.1 GB.

- `aut_eq_refl_of_fix_singletonCoatoms`: the second half of Theorem 4.2 of paper 4 (after the correction by a colour permutation). If an automorphism fixes every singleton coatom {q, n/q}, and for each prime p | n every automorphism of the factorization poset of n/p that fixes all its singleton coatoms c′_q (q ≠ p) is the identity, then the automorphism is the identity. Hypothesis H1 and faithfulness at the smaller mass enter only as this "is the identity" hypothesis; H2 and the first half of the theorem (the colour permutation) are not formalized.
- `one_colour_step`: for a prime p, an automorphism of the factorization poset of p^(k+1) that fixes the coatom {p, p^k} is the identity, provided the factorization poset of p^k has only the identity automorphism.
- `aut64_eq_refl`: the factorization poset of 64 = 2^6 (11 elements) has only the identity automorphism — one of the base cases at mass 6. `aut128_eq_refl_of_fix` combines it with the step.

Not formalized: that an automorphism must fix the coatom {p, p^k} (Theorem 5.2 of the paper, the counting argument), hence not the one-colour theorem itself; the invariant D; the multicolour base cases; the main theorems.

```lean
def restrictIic {α : Type*} [PartialOrder α] (ψ : α ≃o α) (c : α) (hc : ψ c = c) :
    Set.Iic c ≃o Set.Iic c := ...

def inducedAut {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1) :
    Factorization (n / p) ≃o Factorization (n / p) := ...

theorem addPrime_inducedAut {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1) (σ : Factorization (n / p)) :
    addPrime hp hpn (inducedAut hp hpn h1 ψ hc σ) = ψ (addPrime hp hpn σ) := ...

theorem inducedAut_fix {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (h1 : 1 < n / p) (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1)
    (hqn' : q ∣ n / p) (h1' : 1 < n / p / q)
    (hcq : ∀ (hqn : q ∣ n) (h1q : 1 < n / q),
      ψ (singletonCoatom hq hqn h1q) = singletonCoatom hq hqn h1q) :
    inducedAut hp hpn h1 ψ hc (singletonCoatom hq hqn' h1') = singletonCoatom hq hqn' h1' := ...

theorem aut_eq_refl_of_fix_singletonCoatoms {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hfix : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      ψ (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1)
    (hH : ∀ p (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p),
      ∀ φ : Factorization (n / p) ≃o Factorization (n / p),
        (∀ q (hq : q.Prime), q ≠ p → ∀ (hqn' : q ∣ n / p) (h1' : 1 < n / p / q),
          φ (singletonCoatom hq hqn' h1') = singletonCoatom hq hqn' h1') →
        φ = OrderIso.refl _) :
    ψ = OrderIso.refl _ := ...

theorem one_colour_step {p k : ℕ} (hp : p.Prime)
    (ψ : Factorization (p ^ (k + 1)) ≃o Factorization (p ^ (k + 1)))
    (hc : ∀ (hpn : p ∣ p ^ (k + 1)) (h1 : 1 < p ^ (k + 1) / p),
      ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1)
    (hrig : ∀ φ : Factorization (p ^ k) ≃o Factorization (p ^ k), φ = OrderIso.refl _) :
    ψ = OrderIso.refl _ := ...

theorem classify64 (z : Factorization 64) :
    (z.val.card = 1 → z = T64) ∧ (z.val.card = 2 → z = F64 ∨ z = G64 ∨ z = H64) ∧
    (z.val.card = 3 → z = C64 ∨ z = D64 ∨ z = E64) ∧ (z.val.card = 4 → z = A64 ∨ z = B64) ∧
    (z.val.card = 5 → z = S64) ∧ (z.val.card = 6 → z = Z64) ∧
    1 ≤ z.val.card ∧ z.val.card ≤ 6 := ...

theorem aut64_eq_refl (ψ : Factorization 64 ≃o Factorization 64) : ψ = OrderIso.refl _ := ...

theorem aut128_eq_refl_of_fix (ψ : Factorization (2 ^ (6 + 1)) ≃o Factorization (2 ^ (6 + 1)))
    (hc : ∀ (hpn : 2 ∣ 2 ^ (6 + 1)) (h1 : 1 < 2 ^ (6 + 1) / 2),
      ψ (singletonCoatom Nat.prime_two hpn h1) = singletonCoatom Nat.prime_two hpn h1) :
    ψ = OrderIso.refl _ := ...
```

## `Automorphisms3.lean` (2026-12-16): the one-colour rigidity theorem

Self-contained (2,336 lines); its first 1,493 lines are `Automorphisms2.lean` verbatim (checked with `cmp`). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` (in particular that of `one_colour_rigid`) within `[propext, Classical.choice, Quot.sound]`, about 6 s and 3.2 GB.

Main theorem, `one_colour_rigid`: for every prime `p` and every `n ≥ 6`, the only order automorphism of `Factorization (p ^ n)` is the identity. This is Corollary 1.3 of paper 4 (the refinement order on the partitions of the integer n has trivial automorphism group for n ≥ 6), here without any computation outside Lean: the finite checks (n = 6 and n = 7 for p = 2) are done by `decide` inside the proof.

The proof differs from the paper's. The paper shows that the coatom {p, p^(n−1)} is fixed by comparing the number of four-part elements below a coatom with p_3(n−1) (an inequality for n ≥ 27 and a finite computation below). The Lean proof instead shows that the hooks h_k = {p^k, p, …, p} are fixed one after another (h_k has two upper covers, and they are told apart by their numbers of upper covers), and for n ≥ 8 that the coatoms {p, p^(n−1)} and {p², p^(n−2)} cannot be exchanged, because every element with ⌊n/2⌋ factors lies below the second, while one without a factor p does not lie below the first; n = 7 is handled separately. `powOrderIso` (the poset does not depend on the prime) transports the base cases from p = 2.

Not formalized: the multicolour theorems of paper 4 (Aut(V_λ) = G_λ, reconstruction of the shape), the invariant D, the first half of the reduction theorem.

```lean
def powOrderIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    Factorization (p ^ n) ≃o Factorization (q ^ n) where
  toFun x := ...

theorem rigid_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    (h : ∀ φ : β ≃o β, φ = OrderIso.refl β) (ψ : α ≃o α) : ψ = OrderIso.refl α := ...

theorem aut_pow_six_eq_refl {p : ℕ} (hp : p.Prime) (ψ : Factorization (p ^ 6) ≃o Factorization (p ^ 6)) :
    ψ = OrderIso.refl _ := ...

def Cov {m : ℕ} (x y : Factorization m) : Prop := ...

theorem cov_map {m : ℕ} (ψ : Factorization m ≃o Factorization m) {x y : Factorization m}
    (h : Cov x y) : Cov (ψ x) (ψ y) := ...

def hookM (p n k : ℕ) : Multiset ℕ := ...

def gM (p n k : ℕ) : Multiset ℕ := ...

def hookF {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : Factorization (p ^ n) := ...

def gF {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) : Factorization (p ^ n) := ...

theorem hook_step {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkn : k + 3 ≤ n) (hn : 6 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n))
    (hfix : ψ (hookF hp n k hk (by omega)) = hookF hp n k hk (by omega)) :
    ψ (hookF hp n (k + 1) (by omega) (by omega)) = hookF hp n (k + 1) (by omega) (by omega) := ...

theorem hook_fixed {p n : ℕ} (hp : p.Prime) (hn : 6 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) :
    ∀ k (hk : 1 ≤ k) (hkn : k + 2 ≤ n),
      ψ (hookF hp n k hk (by omega)) = hookF hp n k hk (by omega) := ...

def zM (p n : ℕ) : Multiset ℕ := ...

theorem le_c2_of_card {p n : ℕ} (hp : p.Prime) (hn : 8 ≤ n) (x : Factorization (p ^ n))
    (hc : x.val.card = n / 2) : Refines x.val (gM p n (n - 2)) := ...

theorem fix_coatom_one {p n : ℕ} (hp : p.Prime) (hn : 8 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) :
    ψ (hookF hp n (n - 1) (by omega) (by omega)) = hookF hp n (n - 1) (by omega) (by omega) := ...

theorem singletonCoatom_eq_hook {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpn : p ∣ p ^ (k + 1))
    (h1 : 1 < p ^ (k + 1) / p) :
    singletonCoatom hp hpn h1 = hookF hp (k + 1) k hk (by omega) := ...

theorem rigid_succ {p k : ℕ} (hp : p.Prime) (hk : 7 ≤ k)
    (hrig : ∀ φ : Factorization (p ^ k) ≃o Factorization (p ^ k), φ = OrderIso.refl _)
    (ψ : Factorization (p ^ (k + 1)) ≃o Factorization (p ^ (k + 1))) : ψ = OrderIso.refl _ := ...

theorem rigid_of_seven {p : ℕ} (hp : p.Prime)
    (h7 : ∀ φ : Factorization (p ^ 7) ≃o Factorization (p ^ 7), φ = OrderIso.refl _) :
    ∀ n, 7 ≤ n → ∀ ψ : Factorization (p ^ n) ≃o Factorization (p ^ n), ψ = OrderIso.refl _ := ...

theorem g_fixed {p n k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n))
    (h1 : ψ (hookF hp n k (by omega) (by omega)) = hookF hp n k (by omega) (by omega))
    (h2 : ψ (hookF hp n (k + 1) (by omega) (by omega)) = hookF hp n (k + 1) (by omega) (by omega)) :
    ψ (gF hp n k (by omega) hkn) = gF hp n k (by omega) hkn := ...

theorem fix_coatom_one_seven (ψ : Factorization (2 ^ (6 + 1)) ≃o Factorization (2 ^ (6 + 1))) :
    ψ (hookF Nat.prime_two (6 + 1) 6 (by norm_num) (by norm_num)) =
      hookF Nat.prime_two (6 + 1) 6 (by norm_num) (by norm_num) := ...

theorem aut_two_pow_seven (ψ : Factorization (2 ^ (6 + 1)) ≃o Factorization (2 ^ (6 + 1))) :
    ψ = OrderIso.refl _ := ...

theorem aut_pow_seven_eq_refl {p : ℕ} (hp : p.Prime)
    (ψ : Factorization (p ^ 7) ≃o Factorization (p ^ 7)) : ψ = OrderIso.refl _ := ...

theorem one_colour_rigid {p n : ℕ} (hp : p.Prime) (hn : 6 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) : ψ = OrderIso.refl _ := ...
```

## `Automorphisms4.lean` (2026-12-16): many colours — the core unconditionally, and Theorem 1.1 of paper 4 for cube-free n

Self-contained (4,222 lines); its first 2,336 lines are `Automorphisms3.lean` verbatim (checked with `cmp`). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` within `[propext, Classical.choice, Quot.sound]`, about 9 s and 3.3 GB.

`AutFromPrimes n` says: every order automorphism of `Factorization n` is `primeMapIso f g …`, the automorphism induced by a multiplicative map permuting the prime factors of n and fixing n (so it permutes primes of equal exponent). This is the statement of Theorem 1.1(a) of paper 4 without the faithfulness clause.

- `coreRigid_all`: for n > 0 not the fifth power of a prime, an automorphism that fixes every singleton coatom {q, n/q} is the identity. Unconditional: strong induction on n with a local argument comparing numbers of upper covers; the paper's induction hypothesis H1 is not used. (For q^5 the statement is false.)
- `map_singletonCoatom_cubefree`: for cube-free n, every automorphism maps singleton coatoms to singleton coatoms (the paper's condition (C)). Proof by a different invariant from the paper's D: call two coatoms adjacent if they have a common lower cover, and a coatom universal if it is adjacent to every coatom; singleton coatoms are universal, and for cube-free n no other coatom is.
- `autFromPrimes_sqfree`: `AutFromPrimes n` for squarefree n (the automorphism group of the partition lattice is the symmetric group — classical).
- `autFromPrimes_cubefree`: `AutFromPrimes n` for cube-free n ≠ p²q. No hypothesis on the mass: this includes the small cube-free shapes, for which it agrees with the list of exceptions of the paper ((2,1) is excluded; (1,1) satisfies the statement because the colour swap acts trivially).
- `autFromPrimes_prime_pow`: `AutFromPrimes (p^k)` for k ≥ 6 (from `one_colour_rigid`).
- `autFromPrimes_of_C` (conditional): for n ≠ q^5, n ≠ p²q, if automorphisms preserve the set of singleton coatoms and all primes of exponent ≥ 3 in n have the same exponent, then `AutFromPrimes n`.

Not formalized: condition (C) when some prime has exponent ≥ 3 (the adjacency invariant does not separate {p², n/p²} from the singleton coatoms there), and the distinction between different exponents ≥ 3. So Theorem 1.1 is machine-checked for squarefree n, cube-free n and prime powers, not in general; Theorem 1.2 (reconstruction of the shape) is not formalized.

```lean
def CoreRigid (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n,
    (∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      ψ (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1) → ψ = OrderIso.refl _

theorem fix_xq_or {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n) (h2 : 2 ≤ n / (q * q))
    (ψ : Factorization n ≃o Factorization n) (hq1 : q ∣ n) (h1 : 1 < n / q)
    (hc : ψ (singletonCoatom hq hq1 h1) = singletonCoatom hq hq1 h1) :
    ψ (xqF hq hqn h2) = xqF hq hqn h2 ∨
      ∃ a, a * a = n / q ∧ (ψ (xqF hq hqn h2)).val = q ::ₘ a ::ₘ a ::ₘ 0 :=

theorem fix_xq_bad {n q s a : ℕ} (hq : q.Prime) (hs : s.Prime) (hqs : q ≠ s) (hsn : s ∣ n)
    (hqq : q * q ∣ n) (h2 : 2 ≤ n / (q * q)) (ha : a * a = n / q) (haq : a ≠ q)
    (ψ : Factorization n ≃o Factorization n) (hq1 : q ∣ n) (h1 : 1 < n / q)
    (hc : ψ (singletonCoatom hq hq1 h1) = singletonCoatom hq hq1 h1)
    (hfs : ∀ x : Factorization n, s ∈ x.val → ψ x = x) :
    ψ (xqF hq hqq h2) = xqF hq hqq h2 :=

theorem coreRigid_prime_pow {q k : ℕ} (hq : q.Prime) (hk : k ≠ 5) : CoreRigid (q ^ k) :=

theorem coreRigid_all :
    ∀ n, 0 < n → (∀ q, q.Prime → n ≠ q ^ 5) → CoreRigid n :=

def primeMap (f : ℕ → ℕ) (t : ℕ) : ℕ := t.factorization.prod (fun q e => f q ^ e)

def primeMapIso {n m : ℕ} (f g : ℕ → ℕ) (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ m → primeMap f (primeMap g t) = t) (hn : primeMap f n = m) :
    Factorization n ≃o Factorization m where
  toFun x := ⟨x.val.map (primeMap f), primeMap_mem f g hfg hn x.property⟩
  invFun y := ⟨y.val.map (primeMap g), primeMap_mem g f hgf
    (by rw [← hn]; exact hfg n dvd_rfl) y.property⟩
  left_inv x := Subtype.ext (primeMap_map_map f g hfg x.property)
  right_inv y := Subtype.ext (primeMap_map_map g f hgf y.property)
  map_rel_iff' := by
    intro x y
    have hx0 : ∀ t ∈ x.val, t ≠ 0 := fun t ht h0 => by
      have := factorization_factors x.property t ht; omega
    have hy0 : ∀ t ∈ x.val.map (primeMap f), t ≠ 0 := fun t ht h0 => by
      have := factorization_factors (primeMap_mem f g hfg hn x.property) t ht; omega
    constructor
    · intro h
      have h' : Refines (x.val.map (primeMap f)) (y.val.map (primeMap f)) := h
      have h2 := refines_map_primeMap g hy0 h'
      rwa [primeMap_map_map f g hfg x.property, primeMap_map_map f g hfg y.property] at h2
    · intro h
      exact refines_map_primeMap f hx0 h

def AutFromPrimes (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∃ (f g : ℕ → ℕ)
    (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn : primeMap f n = n),
    ψ = primeMapIso f g hfg hgf hn

theorem autFromPrimes_of_coreRigid {n : ℕ} (hcore : CoreRigid n)
    (hcorr : ∀ ψ : Factorization n ≃o Factorization n, ∃ (f g : ℕ → ℕ)
      (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
      (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn : primeMap f n = n),
      ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        ψ (singletonCoatom hq hqn h1) = primeMapIso f g hfg hgf hn (singletonCoatom hq hqn h1)) :
    AutFromPrimes n :=

def Adj {n : ℕ} (c c' : Factorization n) : Prop := ∃ x, Cov x c ∧ Cov x c'

def UniversalCoatom {n : ℕ} (c : Factorization n) : Prop :=
  c.val.card = 2 ∧ ∀ c' : Factorization n, c'.val.card = 2 → c' = c ∨ Adj c c'

theorem universal_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c : Factorization n}
    (h : UniversalCoatom c) : UniversalCoatom (ψ c) :=

theorem singletonCoatom_universal {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) :
    UniversalCoatom (singletonCoatom hq hqn h1) :=

theorem adj_part {n : ℕ} {c c' : Factorization n} (h : Adj c c') (hc : c.val.card = 2)
    (hne : c' ≠ c) : ∃ y ∈ c'.val, ∃ P ∈ c.val, y ∣ P :=

theorem not_universal_cubefree {n : ℕ} (hn : ∀ p, p.Prime → ¬ p * p * p ∣ n) (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (ha : ¬ a.Prime) (hb : ¬ b.Prime) : ¬ UniversalCoatom c :=

theorem map_singletonCoatom_cubefree {n : ℕ} (hn : ∀ p, p.Prime → ¬ p * p * p ∣ n)
    (ψ : Factorization n ≃o Factorization n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (h1 : 1 < n / q) :
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'} :=

theorem eq_primeMapIso {n : ℕ} (hn : n ≠ 0) (hcore : CoreRigid n)
    (ψ : Factorization n ≃o Factorization n) (f g : ℕ → ℕ)
    (hf : ∀ q ∈ n.primeFactors, f q ∈ n.primeFactors)
    (hg : ∀ q ∈ n.primeFactors, g q ∈ n.primeFactors)
    (hgf : ∀ q ∈ n.primeFactors, g (f q) = q) (hfg : ∀ q ∈ n.primeFactors, f (g q) = q)
    (hexp : ∀ q ∈ n.primeFactors, n.factorization (f q) = n.factorization q)
    (hψ : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      (ψ (singletonCoatom hq hqn h1)).val = {f q, n / f q}) :
    ∃ (hfg' : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
      (hgf' : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn' : primeMap f n = n),
      ψ = primeMapIso f g hfg' hgf' hn' :=

def CoatomMapProp (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
    ∃ q', q'.Prime ∧ q' ∣ n ∧ n.factorization q' = n.factorization q ∧
      (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'}

theorem autFromPrimes_of_coatomMap {n : ℕ} (hn : n ≠ 0) (hcore : CoreRigid n)
    (hPE : CoatomMapProp n) : AutFromPrimes n :=

theorem autFromPrimes_sqfree {n : ℕ} (hn : Squarefree n) : AutFromPrimes n :=

theorem atom_out_unique {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpp : p * p ∣ n)
    {α β : Factorization n} (hα : Cov (factorizationBottom hn) α)
    (hβ : Cov (factorizationBottom hn) β) (hpα : p ∉ α.val) (hpβ : p ∉ β.val) : α = β :=

theorem two_atoms_out {n q r s : ℕ} (hn : 0 < n) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqn : q ∣ n) (hrn : r ∣ n) (hsn : s ∣ n) (hqq : ¬ q * q ∣ n) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) :
    ∃ α β : Factorization n, Cov (factorizationBottom hn) α ∧ Cov (factorizationBottom hn) β ∧
      q ∉ α.val ∧ q ∉ β.val ∧ α ≠ β :=

theorem not_sq_of_map {n q p r s : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hqq : ¬ q * q ∣ n) (hr : r.Prime) (hs : s.Prime) (hrn : r ∣ n) (hsn : s ∣ n)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) : ¬ p * p ∣ n :=

theorem autFromPrimes_cubefree {n : ℕ} (hn0 : n ≠ 0) (hcube : ∀ p, p.Prime → ¬ p * p * p ∣ n)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q) : AutFromPrimes n :=

theorem autFromPrimes_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 6 ≤ k) :
    AutFromPrimes (p ^ k) :=

theorem no_atom_out {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp3 : p * p * p ∣ n)
    {α : Factorization n} (hα : Cov (factorizationBottom hn) α) : p ∈ α.val :=

theorem cube_iff_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p) :
    q * q * q ∣ n ↔ p * p * p ∣ n :=

theorem sq_iff_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hq3 : ¬ q * q * q ∣ n) (hp3 : ¬ p * p * p ∣ n) : q * q ∣ n ↔ p * p ∣ n :=

def SingletonCoatomsPreserved (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'}

theorem autFromPrimes_of_C {n : ℕ} (hn0 : n ≠ 0) (h5 : ∀ q, q.Prime → n ≠ q ^ 5)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q)
    (hbig : ∀ p q, p.Prime → q.Prime → p * p * p ∣ n → q * q * q ∣ n →
      n.factorization p = n.factorization q)
    (hC : SingletonCoatomsPreserved n) : AutFromPrimes n :=
```

## `Automorphisms5.lean` (2026-12-16): exponents are preserved; Theorem 1.1 of paper 4 when at most one prime has exponent ≥ 3

Self-contained (5,532 lines); its first 4,222 lines are `Automorphisms4.lean` verbatim (checked with `cmp`). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` within `[propext, Classical.choice, Quot.sound]`, about 11 s and 3.4 GB.

- `count_eq_of_map`: if an automorphism maps the singleton coatom c_q to the singleton coatom c_p, then q and p have the same exponent in n (for n ≠ a²b). This replaces the use of hypothesis H2 (reconstruction at smaller mass) in the paper's Theorem 4.2. The invariant: elements not below c_q, counted with the bound e + 2·(number of factors) ≤ 2Ω.
- `autFromPrimes_of_SCP` (conditional): for n ≠ q^5 and n ≠ a²b, condition (C) alone — automorphisms preserve the set of singleton coatoms — implies `AutFromPrimes n`.
- `map_singleton_small`: a singleton coatom c_q with q of exponent ≤ 2 is mapped to a singleton coatom, for every n. `scp_big`: condition (C) when one prime has exponent ≥ 6 and all others exponent ≤ 2.
- `autFromPrimes_of_one_big`: **`AutFromPrimes n` for every n ≠ a²b in which at most one prime has exponent ≥ 3, and that exponent, if present, is ≥ 6.** In terms of shapes: all parts ≤ 2 except possibly one part ≥ 6. This contains the squarefree, cube-free and prime-power cases of the earlier files.
- `primeMapIso_faithful`: a prime map inducing the identity automorphism fixes every prime factor of n (n neither a prime nor a product of two primes). `cardFactors_eq_of_iso`: isomorphic factorization posets have the same Ω.

Not formalized: condition (C) when two or more primes have exponent ≥ 3, or when some prime has exponent 3, 4 or 5 (in a multicolour n); the reconstruction theorem beyond Ω. For these shapes Theorem 1.1 rests only on the paper's computer-assisted proof.

```lean
theorem block_count (q : ℕ) : ∀ bl : Multiset (Multiset ℕ), (∀ B ∈ bl, B ≠ 0) →
    (∀ B ∈ bl, B ≠ {q}) → bl.sum.count q + 2 * bl.card ≤ 2 * bl.sum.card :=

theorem count_add_card_le {n q : ℕ} (hn : 0 < n) (x : Factorization n) (hq : q ∉ x.val) :
    (factorizationBottom hn).val.count q + 2 * x.val.card ≤
      2 * (factorizationBottom hn).val.card :=

theorem out_unique {n q : ℕ} (hn : 0 < n) (x y : Factorization n) (hqx : q ∉ x.val)
    (hqy : q ∉ y.val)
    (hx : (factorizationBottom hn).val.count q + 2 * x.val.card =
      2 * (factorizationBottom hn).val.card)
    (hy : (factorizationBottom hn).val.count q + 2 * y.val.card =
      2 * (factorizationBottom hn).val.card) : x = y :=

theorem count_eq_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p) (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b) :
    n.factorization q = n.factorization p :=

theorem autFromPrimes_of_SCP {n : ℕ} (hn0 : n ≠ 0) (h5 : ∀ q, q.Prime → n ≠ q ^ 5)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b)
    (hC : SingletonCoatomsPreserved n) : AutFromPrimes n :=

theorem singleton_of_universal_out {n : ℕ} (hn : 0 < n) (c : Factorization n)
    (hU : UniversalCoatom c) {α : Factorization n} (hα : Cov (factorizationBottom hn) α)
    (hout : ¬ α ≤ c) : ∃ q, q.Prime ∧ q ∣ n ∧ c.val = {q, n / q} :=

theorem map_singleton_small {n q : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) (hq3 : ¬ q * q * q ∣ n) :
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'} :=

theorem exclude_pr {n p r M : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hpn : p ∣ n) (h1p : 1 < n / p)
    (h5 : p ^ 5 ∣ n) (hr3 : ¬ r * r * r ∣ n) (hM : p * r * M = n)
    (hv : (ψ (singletonCoatom hp hpn h1p)).val = (p * r) ::ₘ M ::ₘ 0) : False :=

theorem fix_big_of_fix_small : ∀ n, 0 < n → ∀ p (hp : p.Prime), p ^ 6 ∣ n →
    (∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n) →
    ∀ ψ : Factorization n ≃o Factorization n,
    (∀ s (hs : s.Prime) (hsn : s ∣ n) (h1 : 1 < n / s), s ≠ p →
      ψ (singletonCoatom hs hsn h1) = singletonCoatom hs hsn h1) →
    ∀ (hpn : p ∣ n) (h1p : 1 < n / p),
      ψ (singletonCoatom hp hpn h1p) = singletonCoatom hp hpn h1p :=

theorem exists_primeMapIso {n : ℕ} (hn : n ≠ 0) (f g : ℕ → ℕ)
    (hf : ∀ q ∈ n.primeFactors, f q ∈ n.primeFactors)
    (hg : ∀ q ∈ n.primeFactors, g q ∈ n.primeFactors)
    (hgf : ∀ q ∈ n.primeFactors, g (f q) = q) (hfg : ∀ q ∈ n.primeFactors, f (g q) = q)
    (hexp : ∀ q ∈ n.primeFactors, n.factorization (f q) = n.factorization q) :
    ∃ (hfg' : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
      (hgf' : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn' : primeMap f n = n),
      ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (primeMapIso f g hfg' hgf' hn' (singletonCoatom hq hqn h1)).val = {f q, n / f q} :=

noncomputable def smallPerm {n : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (s : ℕ) : ℕ :=
  if h : s.Prime ∧ s ∣ n ∧ 1 < n / s ∧ ¬ s * s * s ∣ n then
    Classical.choose (map_singleton_small hn ψ h.1 h.2.1 h.2.2.1 h.2.2.2)
  else s

theorem scp_big {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h6 : p ^ 6 ∣ n)
    (hsmall : ∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n) : SingletonCoatomsPreserved n :=

theorem autFromPrimes_big {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h6 : p ^ 6 ∣ n)
    (hsmall : ∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n) : AutFromPrimes n :=

theorem autFromPrimes_of_one_big {n : ℕ} (hn : 0 < n)
    (hone : ∀ p q, p.Prime → q.Prime → p ≠ q → p * p * p ∣ n → ¬ q * q * q ∣ n)
    (hsix : ∀ p, p.Prime → p * p * p ∣ n → p ^ 6 ∣ n)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b) : AutFromPrimes n :=

theorem primeMapIso_faithful {n : ℕ} (hn : 0 < n) (hnp : ¬ n.Prime)
    (h2 : ∀ t t', t.Prime → t'.Prime → n ≠ t * t') (f g : ℕ → ℕ)
    (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn' : primeMap f n = n)
    (hf : ∀ q, q.Prime → q ∣ n → (f q).Prime)
    (hid : primeMapIso f g hfg hgf hn' = OrderIso.refl _) :
    ∀ q, q.Prime → q ∣ n → f q = q :=

theorem cardFactors_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) :
    n.primeFactorsList.length = m.primeFactorsList.length :=
```

## `Automorphisms6.lean` (2026-12-16): the main theorems of paper 4, machine-checked

Self-contained (7,528 lines); its first 5,532 lines are `Automorphisms5.lean` verbatim (checked with `cmp`). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` (in particular those of `scp_general`, `autFromPrimes_of_six`, `expMultiset_eq_of_iso`) within `[propext, Classical.choice, Quot.sound]`, about 14 s and 3.6 GB. No `native_decide`, no computation outside Lean.

**Main theorems.**

- `autFromPrimes_of_six`: for n ≠ 0 with Ω(n) ≥ 6, `AutFromPrimes n` — every order automorphism of the factorization poset of n is induced by a permutation of the prime factors of n (a multiplicative map fixing n, hence preserving exponents). This is Theorem 1.1(a) of paper 4 (Aut(V_λ) = G_λ for mass ≥ 6); faithfulness is `primeMapIso_faithful` of `Automorphisms5.lean`.
- `autFromPrimes_multi`: the same for every n with at least two distinct primes, except n = a²b and n = p³r (the shapes (2,1) and (3,1), where it is false). No hypothesis on Ω.
- `expMultiset_eq_of_iso`: if the factorization posets of n and m are isomorphic and Ω(n) ≥ 3, then n and m have the same multiset of exponents. This is Theorem 1.2 of paper 4 (the shape can be recovered from the poset); the only coincidence, (2) and (1,1), has Ω = 2.
- `scp_general`: condition (C) — automorphisms map singleton coatoms to singleton coatoms — for every n with at least two distinct primes and n ≠ p³r.

**The proof is not the paper's.** Paper 4 proves (C) through the invariant D and a finite computation over 778 pairs, and the one-colour case through a counting inequality and a computation for n ≤ 26. The Lean proof uses only local quantities preserved by automorphisms: a coatom is *universal* if it has a common lower cover with every other coatom (`universal_form`: universal coatoms are of the form {p^k, n/p^k}); two coatoms are *doubly adjacent* if they have two distinct common lower covers (`common_lower_eq`, `two_common_generic`); the number of lower covers of {p^k, n/p^k} is maximal at k = 1 (`lowerCount_pk`, `L_ineq`); and the equality cases are separated by a further quantity, *TwoThin* (having two lower covers each with at most two upper covers). The paper-level outline of the first three steps is `reviews/ANS-255-claude-condition-C-local.md` (AI-written, not refereed; the formalizing agent reported no error in it and replaced its treatment of the equality cases). Version 3 of the paper follows this proof.

Not formalized: Lean counterexamples for the excluded shapes; Theorem 1.1(b) (the exact groups of the five small exceptions) beyond the example for 16; the statements for Ω ≤ 2 of Theorem 1.2.

```lean
def TwoCommon {n : ℕ} (c c' : Factorization n) : Prop :=
  ∃ x x', x ≠ x' ∧ Cov x c ∧ Cov x c' ∧ Cov x' c ∧ Cov x' c'

noncomputable def lowerCount {n : ℕ} (c : Factorization n) : ℕ :=
  Nat.card {x : Factorization n // Cov x c}

def AtMostTwoUp {n : ℕ} (x : Factorization n) : Prop :=
  ∀ y1 y2 y3 : Factorization n, Cov x y1 → Cov x y2 → Cov x y3 → y1 = y2 ∨ y1 = y3 ∨ y2 = y3

def TwoThin {n : ℕ} (c : Factorization n) : Prop :=
  ∃ x x', x ≠ x' ∧ Cov x c ∧ Cov x' c ∧ AtMostTwoUp x ∧ AtMostTwoUp x'

def coatSet (x : ℕ) : Finset ℕ := x.divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ x)

def expCount (n t : ℕ) : ℕ := (n.primeFactors.filter (fun p => t ≤ n.factorization p)).card

def expMultiset (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

def TwoAtoms {n : ℕ} (hn : 0 < n) : Prop :=
  ∃ a1 a2 : Factorization n, a1 ≠ a2 ∧ Cov (factorizationBottom hn) a1 ∧
    Cov (factorizationBottom hn) a2

theorem not_universal_of_quad {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (u v : ℕ) (huv : u * v = n)
    (h1 : ¬ u ∣ a) (h2 : ¬ u ∣ b) (h3 : ¬ a ∣ u) (h4 : ¬ b ∣ u) : ¬ UniversalCoatom c :=

theorem universal_primePow {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hU : UniversalCoatom c) :
    ∃ p k, p.Prime ∧ (a = p ^ k ∨ b = p ^ k) :=

theorem universal_form {n : ℕ} (c : Factorization n) (hU : UniversalCoatom c) :
    ∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0 ∧
      (k = 1 ∨ p ∣ n / p ^ k) :=

theorem common_lower_eq {n q r j : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hqn : q ∣ n) (h1 : 1 < n / q) (d : Factorization n)
    (hd : d.val = r ^ j ::ₘ (n / r ^ j) ::ₘ 0) (hne : d ≠ singletonCoatom hq hqn h1)
    {x : Factorization n} (hx1 : Cov x (singletonCoatom hq hqn h1)) (hx2 : Cov x d) :
    x.val = q ::ₘ r ^ j ::ₘ (n / (q * r ^ j)) ::ₘ 0 :=

theorem two_common_generic {n p A m' : ℕ} (hp : p.Prime) (hA : 2 ≤ A) (hm' : 2 ≤ m')
    (hne : m' ≠ A) (hn : p * A * (p * m') = n) (hpn : p ∣ n) (h1 : 1 < n / p)
    (c : Factorization n) (hc : c.val = (p * A) ::ₘ (p * m') ::ₘ 0) :
    TwoCommon (singletonCoatom hp hpn h1) c :=

theorem lowerCount_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) (c : Factorization n) :
    lowerCount (ψ c) = lowerCount c :=

theorem lowerCount_pair {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hab : a ≠ b) :
    lowerCount c = (coatSet a).card + (coatSet b).card :=

theorem coat_formula {x : ℕ} (hx : 2 ≤ x) : (coatSet x).card = (x.divisors.card - 1) / 2 :=

theorem tau_sq_odd {y : ℕ} (hy : y ≠ 0) : (y * y).divisors.card % 2 = 1 :=

theorem lowerCount_pk {n p r k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime) (hrn : r ∣ n)
    (hrp : r ≠ p) (hk : 1 ≤ k) (hke : k ≤ n.factorization p) (c : Factorization n)
    (hc : c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0) :
    lowerCount c = k / 2 + ((n.factorization p - k + 1) *
      (n / p ^ n.factorization p).divisors.card - 1) / 2 :=

theorem L_ineq {e k T : ℕ} (hk : 2 ≤ k) (hke : k + 1 ≤ e) (hT : 2 ≤ T) :
    k / 2 + ((e - k + 1) * T - 1) / 2 ≤ (e * T - 1) / 2 ∧
    (k / 2 + ((e - k + 1) * T - 1) / 2 = (e * T - 1) / 2 →
      k = 2 ∧ (T = 2 ∨ (T = 3 ∧ e % 2 = 0))) :=

theorem twoThin_p2 {n p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) (h4 : p ^ 4 ∣ n)
    (hrw : r ∣ n / p ^ 4) (hn : n ≠ 0) (c : Factorization n)
    (hc : c.val = p ^ 2 ::ₘ (n / p ^ 2) ::ₘ 0) : TwoThin c :=

theorem not_twoThin_singleton {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (hsq : ¬ ∃ y, n / q = y * y) : ¬ TwoThin (singletonCoatom hq hqn h1) :=

theorem scp_general {n : ℕ} (hn : n ≠ 0)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r) :
    SingletonCoatomsPreserved n :=

theorem autFromPrimes_multi {n : ℕ} (hn : n ≠ 0)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r) : AutFromPrimes n :=

theorem autFromPrimes_of_six {n : ℕ} (hn : n ≠ 0) (h6 : 6 ≤ n.primeFactorsList.length) :
    AutFromPrimes n :=

theorem iso_card {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    (x : Factorization n) : (e x).val.card = x.val.card :=

theorem scp_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (htwo' : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r)
    (ψ : Factorization n ≃o Factorization m) (q : ℕ) (hq : q.Prime) (hqn : q ∣ n)
    (h1 : 1 < n / q) :
    ∃ q', q'.Prime ∧ q' ∣ m ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', m / q'} :=

noncomputable def quotIso {n m q q' : ℕ} (e : Factorization n ≃o Factorization m)
    (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) (hq' : q'.Prime) (hq'm : q' ∣ m)
    (h1' : 1 < m / q') (he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1') :
    Factorization (n / q) ≃o Factorization (m / q') :=

theorem count_step {P : Finset ℕ} (hP : 2 ≤ P.card) (a b : ℕ → ℕ) (ha : ∀ i ∈ P, 1 ≤ a i)
    (hb : ∀ i ∈ P, 1 ≤ b i)
    (H : ∀ i ∈ P, ∀ t, 1 ≤ t → (P.filter (fun j => t ≤ a j)).card + (if b i = t then 1 else 0) =
      (P.filter (fun j => t ≤ b j)).card + (if a i = t then 1 else 0))
    (t : ℕ) (ht : 1 ≤ t) :
    (P.filter (fun j => t ≤ a j)).card = (P.filter (fun j => t ≤ b j)).card :=

theorem twoAtoms_multi {n p r : ℕ} (hn : 0 < n) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpn : p ∣ n) (hrn : r ∣ n) (h3 : 3 ≤ n.primeFactorsList.length) : TwoAtoms hn :=

theorem not_twoAtoms_pow {p k : ℕ} (hp : p.Prime) (hpos : 0 < p ^ k) : ¬ TwoAtoms hpos :=

theorem no_iso_cube {n m a b : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htn : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hmab : m = a ^ 3 * b)
    (e : Factorization n ≃o Factorization m) : False :=

theorem sigma_exists {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htn : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (htm : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m)
    (h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r)
    (h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r)
    (h3n : 3 ≤ n.primeFactorsList.length) (h3m : 3 ≤ m.primeFactorsList.length)
    (e : Factorization n ≃o Factorization m) :
    ∃ σ : ℕ → ℕ, (∀ q ∈ n.primeFactors, σ q ∈ m.primeFactors) ∧
      (∀ q ∈ n.primeFactors, ∀ q2 ∈ n.primeFactors, σ q = σ q2 → q = q2) ∧
      (∀ q' ∈ m.primeFactors, ∃ q ∈ n.primeFactors, σ q = q') ∧
      ∀ q ∈ n.primeFactors, ∀ (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (e (singletonCoatom hq hqn h1)).val = {σ q, m / σ q} :=

theorem shape_aux (N : ℕ) : ∀ n m : ℕ, n.primeFactorsList.length = N → 3 ≤ N → 2 ≤ n →
    2 ≤ m → (Factorization n ≃o Factorization m) → ∀ t, 1 ≤ t → expCount n t = expCount m t :=

theorem expCount_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h3 : 3 ≤ n.primeFactorsList.length) (e : Factorization n ≃o Factorization m) (t : ℕ) :
    expCount n t = expCount m t :=

theorem expMultiset_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h3 : 3 ≤ n.primeFactorsList.length) (e : Factorization n ≃o Factorization m) :
    expMultiset n = expMultiset m :=
```

## `Automorphisms7.lean` (2026-12-16): the complete classification of the exceptions

Self-contained (8,599 lines); its first 7,528 lines are `Automorphisms6.lean` verbatim (checked with `cmp`). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` within `[propext, Classical.choice, Quot.sound]`, about 15 s and 3.7 GB.

- `autFromPrimes_iff`: **for every n ≥ 2, every automorphism of the factorization poset of n comes from a permutation of the primes if and only if n is not of the form p²r, p³r, p⁴ or p⁵** (p ≠ r primes). The "only if" direction (`not_autFromPrimes_sq_mul`, `_cube_mul`, `_pow_four`, `_pow_five`) is for all primes, not only for examples.
- `card_aut_exceptions`: the automorphism groups of the factorization posets of 12, 24, 16 have order 2 and that of 32 has order 4 (shown for these n, one for each exceptional shape).
- `iso_iff_small`: for n, m ≥ 2 with Ω ≤ 2, the factorization posets are isomorphic iff Ω(n) = Ω(m); in particular `iso_pq_sq`: those of p·q and r² are isomorphic. With `expMultiset_eq_of_iso` (Ω ≥ 3) this settles the reconstruction question for all n, m ≥ 2.

In the language of paper 4: the shapes of mass ≥ 1 for which the automorphism group is larger than the image of the colour permutations are exactly (2,1), (3,1), (4), (5); the shape (1,1), also listed as an exception in the paper, satisfies `AutFromPrimes` because there the colour swap acts as the identity (the action is not faithful).

```lean
Automorphisms7.lean: main new declarations (lines 7529-), statements verbatim; proofs elided as ':= …'.
All listed declarations: #print axioms within [propext, Classical.choice, Quot.sound].

theorem refl_of_autFromPrimes_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hA : AutFromPrimes (p ^ k)) (ψ : Factorization (p ^ k) ≃o Factorization (p ^ k)) :
    ψ = OrderIso.refl _ := …

theorem refl_of_autFromPrimes_pr {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (hA : AutFromPrimes (p ^ a * r ^ b))
    (ψ : Factorization (p ^ a * r ^ b) ≃o Factorization (p ^ a * r ^ b)) :
    ψ = OrderIso.refl _ := …

theorem swap_aut {N : ℕ} (hN : 0 < N) (b : List ℕ) (hb : Nat.primeFactorsList N = b)
    (l1 l2 : List ℕ) (h1 : l1.prod = N) (h12 : ∀ x ∈ l1, 2 ≤ x) (h2 : l2.prod = N)
    (h22 : ∀ x ∈ l2, 2 ≤ x)
    (hinc : (¬ ∃ w ∈ coarseL l1, (w : Multiset ℕ) = (l2 : Multiset ℕ)) ∧
      (¬ ∃ w ∈ coarseL l2, (w : Multiset ℕ) = (l1 : Multiset ℕ)))
    (hfacts : ∀ y ∈ coarseL b, (y : Multiset ℕ) ≠ (l1 : Multiset ℕ) →
      (y : Multiset ℕ) ≠ (l2 : Multiset ℕ) →
      (((∃ w ∈ coarseL y, (w : Multiset ℕ) = (l1 : Multiset ℕ)) ↔
        (∃ w ∈ coarseL y, (w : Multiset ℕ) = (l2 : Multiset ℕ))) ∧
       ((∃ w ∈ coarseL l1, (w : Multiset ℕ) = (y : Multiset ℕ)) ↔
        (∃ w ∈ coarseL l2, (w : Multiset ℕ) = (y : Multiset ℕ))))) :
    ∃ ψ : Factorization N ≃o Factorization N, ψ (facOfList l1 h1 h12) = facOfList l2 h2 h22 ∧
      ψ (facOfList l2 h2 h22) = facOfList l1 h1 h12 ∧
      ∀ z, z ≠ facOfList l1 h1 h12 → z ≠ facOfList l2 h2 h22 → ψ z = z := …

theorem aut12 : ∃ ψ : Factorization 12 ≃o Factorization 12,
    ψ (facOfList [4, 3] (by norm_num) (by decide)) = facOfList [2, 6] (by norm_num) (by decide) ∧
    ψ (facOfList [2, 6] (by norm_num) (by decide)) = facOfList [4, 3] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [4, 3] (by norm_num) (by decide) →
      z ≠ facOfList [2, 6] (by norm_num) (by decide) → ψ z = z := …

theorem aut24 : ∃ ψ : Factorization 24 ≃o Factorization 24,
    ψ (facOfList [2, 12] (by norm_num) (by decide)) = facOfList [4, 6] (by norm_num) (by decide) ∧
    ψ (facOfList [4, 6] (by norm_num) (by decide)) = facOfList [2, 12] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [2, 12] (by norm_num) (by decide) →
      z ≠ facOfList [4, 6] (by norm_num) (by decide) → ψ z = z := …

theorem aut32a : ∃ ψ : Factorization 32 ≃o Factorization 32,
    ψ (facOfList [2, 16] (by norm_num) (by decide)) = facOfList [4, 8] (by norm_num) (by decide) ∧
    ψ (facOfList [4, 8] (by norm_num) (by decide)) = facOfList [2, 16] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [2, 16] (by norm_num) (by decide) →
      z ≠ facOfList [4, 8] (by norm_num) (by decide) → ψ z = z := …

theorem aut32b : ∃ ψ : Factorization 32 ≃o Factorization 32,
    ψ (facOfList [2, 2, 8] (by norm_num) (by decide)) =
      facOfList [2, 4, 4] (by norm_num) (by decide) ∧
    ψ (facOfList [2, 4, 4] (by norm_num) (by decide)) =
      facOfList [2, 2, 8] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [2, 2, 8] (by norm_num) (by decide) →
      z ≠ facOfList [2, 4, 4] (by norm_num) (by decide) → ψ z = z := …

theorem not_autFromPrimes_12 : ¬ AutFromPrimes 12 := …

theorem not_autFromPrimes_24 : ¬ AutFromPrimes 24 := …

theorem not_autFromPrimes_16 : ¬ AutFromPrimes 16 := …

theorem not_autFromPrimes_32 : ¬ AutFromPrimes 32 := …

theorem not_autFromPrimes_sq_mul {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    ¬ AutFromPrimes (p * p * r) := …

theorem not_autFromPrimes_cube_mul {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    ¬ AutFromPrimes (p ^ 3 * r) := …

theorem not_autFromPrimes_pow_four {p : ℕ} (hp : p.Prime) : ¬ AutFromPrimes (p ^ 4) := …

theorem not_autFromPrimes_pow_five {p : ℕ} (hp : p.Prime) : ¬ AutFromPrimes (p ^ 5) := …

theorem rigid_pow_small {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk3 : k ≤ 3)
    (ψ : Factorization (p ^ k) ≃o Factorization (p ^ k)) : ψ = OrderIso.refl _ := …

theorem autFromPrimes_pow_small {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    AutFromPrimes (p ^ k) := …

def ExceptionalShape (n : ℕ) : Prop :=
  (∃ p r, p.Prime ∧ r.Prime ∧ p ≠ r ∧ (n = p * p * r ∨ n = p ^ 3 * r)) ∨
    ∃ p, p.Prime ∧ (n = p ^ 4 ∨ n = p ^ 5)

theorem autFromPrimes_iff {n : ℕ} (hn : 2 ≤ n) : AutFromPrimes n ↔ ¬ ExceptionalShape n := …

theorem autFromPrimes_small_table :
    AutFromPrimes 2 ∧ AutFromPrimes 4 ∧ AutFromPrimes 6 ∧ AutFromPrimes 8 ∧
    ¬ AutFromPrimes 12 ∧ ¬ AutFromPrimes 16 ∧ ¬ AutFromPrimes 24 ∧ ¬ AutFromPrimes 32 := …

theorem card_two {σ : α ≃o α} {u v : α} (huv : u ≠ v) (hσu : σ u = v) (hσv : σ v = u)
    (hσ : ∀ z, z ≠ u → z ≠ v → σ z = z)
    (hall : ∀ ψ : α ≃o α, ∀ z, z ≠ u → z ≠ v → ψ z = z) : Nat.card (α ≃o α) = 2 := …

theorem card_four {σ τ : α ≃o α} {u v s t : α} (huv : u ≠ v) (hst : s ≠ t)
    (hus : u ≠ s) (hut : u ≠ t) (hvs : v ≠ s) (hvt : v ≠ t)
    (hσu : σ u = v) (hσv : σ v = u) (hσ : ∀ z, z ≠ u → z ≠ v → σ z = z)
    (hτs : τ s = t) (hτt : τ t = s) (hτ : ∀ z, z ≠ s → z ≠ t → τ z = z)
    (hall : ∀ ψ : α ≃o α, (∀ z, z ≠ u → z ≠ v → z ≠ s → z ≠ t → ψ z = z) ∧
      (ψ u = u ∨ ψ u = v) ∧ (ψ v = u ∨ ψ v = v) ∧ (ψ s = s ∨ ψ s = t) ∧
      (ψ t = s ∨ ψ t = t)) :
    Nat.card (α ≃o α) = 4 := …

theorem class_cert {N : ℕ} (hN : 0 < N) (b : List ℕ) (hb : Nat.primeFactorsList N = b)
    (cls : List (List (Multiset ℕ)))
    (hcov : ∀ y ∈ coarseL b, ∃ c ∈ cls, (y : Multiset ℕ) ∈ c)
    (hsep : ∀ c ∈ cls, ∀ c' ∈ cls, ∀ m ∈ c, ∀ m' ∈ c', Multiset.card m = Multiset.card m' →
      c = c')
    (ψ : Factorization N ≃o Factorization N) (x : Factorization N) :
    ∃ c ∈ cls, x.val ∈ c ∧ (ψ x).val ∈ c := …

theorem card_aut12 : Nat.card (Factorization 12 ≃o Factorization 12) = 2 := …

theorem card_aut16 : Nat.card (Factorization 16 ≃o Factorization 16) = 2 := …

theorem card_aut32 : Nat.card (Factorization 32 ≃o Factorization 32) = 4 := …

theorem card_aut24 : Nat.card (Factorization 24 ≃o Factorization 24) = 2 := …

theorem card_aut_exceptions :
    Nat.card (Factorization 12 ≃o Factorization 12) = 2 ∧
    Nat.card (Factorization 24 ≃o Factorization 24) = 2 ∧
    Nat.card (Factorization 16 ≃o Factorization 16) = 2 ∧
    Nat.card (Factorization 32 ≃o Factorization 32) = 4 := …

theorem two_point_iso {α β : Type*} [PartialOrder α] [PartialOrder β] (a0 a1 : α) (b0 b1 : β)
    (ha : ∀ x, x = a0 ∨ x = a1) (hb : ∀ y, y = b0 ∨ y = b1) (hal : a0 ≤ a1) (hbl : b0 ≤ b1)
    (he : a0 = a1 ↔ b0 = b1) : Nonempty (α ≃o β) := …

theorem top_or_bot {n : ℕ} (hn : 2 ≤ n) (hΩ : n.primeFactorsList.length ≤ 2)
    (x : Factorization n) : x = factorizationBottom (by omega) ∨ x = topF hn := …

theorem iso_iff_small {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hΩn : n.primeFactorsList.length ≤ 2) (hΩm : m.primeFactorsList.length ≤ 2) :
    Nonempty (Factorization n ≃o Factorization m) ↔
      n.primeFactorsList.length = m.primeFactorsList.length := …

theorem iso_pq_sq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    Nonempty (Factorization (p * q) ≃o Factorization (r ^ 2)) := …

theorem not_iso_prime_two {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hΩm : m.primeFactorsList.length = 2) :
    IsEmpty (Factorization p ≃o Factorization m) := …
```

## `Automorphisms8.lean` (2026-12-16): the identification with the paper's V_λ, and the theorems in terms of permutations

Self-contained (9,379 lines); apart from one added import (`Mathlib.Algebra.Order.Group.End`), it begins with the 8,599 lines of `Automorphisms7.lean` verbatim (checked with `cmp` before the import was added). Coordinator's recompilation: exit code 0, no errors, no `sorryAx`, every `#print axioms` within `[propext, Classical.choice, Quot.sound]`, about 16 s and 3.7 GB.

- **The poset is the paper's V_λ.** `MultisetPartition s` is the type of partitions of a multiset `s` (multisets of non-empty blocks with sum `s`), ordered by refinement: P ≤ Q iff the blocks of P can be grouped so that the sums of the groups are the blocks of Q. `factorizationPartitionIso`: for n > 0, `Factorization n ≃o MultisetPartition (primeFactorsList n)`, sending a factor d to the multiset of its prime factors. `multisetPartition_iso_factorization`: for every multiset `s` over any type of colours there are an n and an injective colouring by primes with `MultisetPartition s ≃o Factorization n`. So the theorems on `Factorization n` are theorems on V_λ for every shape λ.
- **Permutations, literally.** `AutFromPrimes` only asserts the existence of mutually inverse multiplicative maps; `perm_of_autFromPrimes_data` proves that such a map permutes the prime factors of n and preserves exponents. `AutFromPrimePerm n` states this directly (every automorphism is x ↦ x.map (primeMap σ) for a permutation σ of the primes of n preserving exponents), `autFromPrimes_iff_perm` is the equivalence, and `autFromPrimePerm_iff` the classification: for n ≥ 2, `AutFromPrimePerm n` iff n is not p²r, p³r, p⁴, p⁵.
- **As groups.** `ExpPerm n` is the subgroup of exponent-preserving permutations of the primes of n, `expPermAut` its action; it is multiplicative (`expPermAut_mul`, `expPermAut_one`), injective when n is neither a prime nor a product of two primes (`expPermAut_injective`), surjective when n ≥ 2 is not exceptional, hence bijective for non-exceptional n with Ω ≥ 3 (`expPermAut_bijective`). `expPermMulEquiv` packages this as an isomorphism of groups, `ExpPerm n ≃* (Factorization n ≃o Factorization n)`, for non-exceptional n with Ω(n) ≥ 3 (Theorem 1.1 of the paper as Aut(V_λ) ≅ G_λ). (Correction: an earlier version of this file said that Mathlib has no group structure on order automorphisms; it does, and only the import was missing.)

```lean
Automorphisms8.lean: main new declarations (lines 8600-), statements verbatim; proofs elided as '…'.
All: #print axioms within [propext, Classical.choice, Quot.sound].

def PRefines {α : Type*} (P Q : Multiset (Multiset α)) : Prop :=
  ∃ blocks : Multiset (Multiset (Multiset α)), blocks.sum = P ∧ blocks.map Multiset.sum = Q

@[ext] structure MultisetPartition {α : Type*} (s : Multiset α) where
  /-- The blocks. -/
  blocks : Multiset (Multiset α)
  sum_blocks : blocks.sum = s
  blocks_ne_zero : ∀ B ∈ blocks, B ≠ 0

instance multisetPartitionOrder (s : Multiset α) : PartialOrder (MultisetPartition s) where
  le P Q := PRefines P.blocks Q.blocks
  lt P Q := PRefines P.blocks Q.blocks ∧ ¬ PRefines Q.blocks P.blocks
  …

theorem multisetPartition_le_iff {s : Multiset α} (P Q : MultisetPartition s) :
    P ≤ Q ↔ PRefines P.blocks Q.blocks := …

theorem multisetPartition_map_iso {β : Type*} [Nonempty α] (s : Multiset α) (f : α → β)
    (hf : Set.InjOn f {a | a ∈ s}) :
    Nonempty (MultisetPartition s ≃o MultisetPartition (s.map f)) := …

def factorizationPartitionIso {n : ℕ} (hn : 0 < n) :
    Factorization n ≃o MultisetPartition (n.primeFactorsList : Multiset ℕ) where …  (toFun x := x.val.map pfm, invFun P := P.blocks.map Multiset.prod)

theorem factorizationPartitionIso_apply {n : ℕ} (hn : 0 < n) (x : Factorization n) :
    (factorizationPartitionIso hn x).blocks = x.val.map (fun d => (d.primeFactorsList : Multiset ℕ)) := …

theorem multisetPartition_iso_factorization {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∃ ι : α → ℕ, Set.InjOn ι {a | a ∈ s} ∧ (∀ a, (ι a).Prime) ∧
      ∃ n, 0 < n ∧ (n.primeFactorsList : Multiset ℕ) = s.map ι ∧
        Nonempty (MultisetPartition s ≃o Factorization n) := …

theorem perm_of_autFromPrimes_data {n : ℕ} (hn0 : n ≠ 0) {f g : ℕ → ℕ}
    (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn : primeMap f n = n) :
    ∀ p ∈ n.primeFactors, f p ∈ n.primeFactors ∧ g (f p) = p ∧
      n.factorization (f p) = n.factorization p := …

def AutFromPrimePerm (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∃ σ : Equiv.Perm ℕ,
    (∀ p ∈ n.primeFactors, σ p ∈ n.primeFactors ∧ n.factorization (σ p) = n.factorization p) ∧
    (∀ q, q ∉ n.primeFactors → σ q = q) ∧
    ∀ x : Factorization n, (ψ x).val = x.val.map (primeMap σ)

theorem autFromPrimes_iff_perm {n : ℕ} (hn0 : n ≠ 0) : AutFromPrimes n ↔ AutFromPrimePerm n := …

theorem autFromPrimePerm_iff {n : ℕ} (hn : 2 ≤ n) :
    AutFromPrimePerm n ↔ ¬ ExceptionalShape n := …

def ExpPerm (n : ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | (∀ p ∈ n.primeFactors, σ p ∈ n.primeFactors ∧
      n.factorization (σ p) = n.factorization p) ∧ ∀ q, q ∉ n.primeFactors → σ q = q}
  …

def expPermAut {n : ℕ} (hn0 : n ≠ 0) (σ : ExpPerm n) : Factorization n ≃o Factorization n := …

theorem expPermAut_val {n : ℕ} (hn0 : n ≠ 0) (σ : ExpPerm n) (x : Factorization n) :
    (expPermAut hn0 σ x).val = x.val.map (primeMap (σ : Equiv.Perm ℕ)) := …

theorem expPermAut_one {n : ℕ} (hn0 : n ≠ 0) : expPermAut hn0 1 = OrderIso.refl _ := …

theorem expPermAut_mul {n : ℕ} (hn0 : n ≠ 0) (σ τ : ExpPerm n) :
    expPermAut hn0 (σ * τ) = (expPermAut hn0 τ).trans (expPermAut hn0 σ) := …

theorem expPermAut_surjective {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n) :
    Function.Surjective (expPermAut (n := n) (by omega)) := …

theorem expPermAut_injective {n : ℕ} (hn0 : n ≠ 0) (hnp : ¬ n.Prime)
    (h2 : ∀ t t', t.Prime → t'.Prime → n ≠ t * t') :
    Function.Injective (expPermAut (n := n) hn0) := …

theorem expPermAut_bijective {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n)
    (h3 : 3 ≤ n.primeFactorsList.length) :
    Function.Bijective (expPermAut (n := n) (by omega)) := …

noncomputable def expPermMulEquiv {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n)
    (h3 : 3 ≤ n.primeFactorsList.length) :
    ExpPerm n ≃* (Factorization n ≃o Factorization n) := …

theorem expPermMulEquiv_apply {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n)
    (h3 : 3 ≤ n.primeFactorsList.length) (σ : ExpPerm n) (x : Factorization n) :
    (expPermMulEquiv hn hE h3 σ x).val = x.val.map (primeMap (σ : Equiv.Perm ℕ)) := …
```

## `Intervals.lean` — intervals of the multiset-partition posets

Self-contained (1,986 lines). The definition of `MultisetPartition s` and its order is copied verbatim from `Automorphisms8.lean` (a contiguous block, compared line by line by the coordinator); the rest is new. It formalizes Theorem 1, the corollary of Theorem 2 and Proposition 3 of `../reviews/ANS-257-claude-intervals.md`, for an arbitrary colour type.

* **Upper intervals.** `upper_interval_tfae`: for x in V_s the following are equivalent: the block multiset of x is free (`Free`: no two nonempty sub-multisets without a common element have equal sums, unless together they are the whole multiset); the standard map V(x.blocks) → [x, 1̂] is injective; V(x.blocks) and [x, 1̂] are order isomorphic (by any map). `card_Ici_le`: |[x, 1̂]| ≤ |V(x.blocks)|, with equality exactly in the free case. `iccIsoOfFree`: if x is free, every [x, y] is a lower interval of V(x.blocks).
* **Lower intervals.** `lower_interval_tfae`: for x with blocks B 0, …, B (k−1), the following are equivalent: any two different blocks share at most one unit; the standard map ∏ V(B i) → [0̂, x] is injective; ∏ V(B i) and [0̂, x] are order isomorphic. `two_block_lower_interval_tfae` is the case k = 2. `splitIso`: one splitting step of Theorem 2.
* **General intervals.** `icc221_not_iso_lower_interval`: the six-element interval [a|b|c|ab, ab|abc] of V_(2,2,1) is not order isomorphic to a lower interval of any V_t, for any colour type.
* **Multiplicities do not determine upper intervals.** `upper_interval_not_iso_of_rename`, `upper_interval_not_determined_by_type`, `upper_interval_card_lt`.

Not formalized: the full decomposition of Theorem 2 over connected components (only one step), the corollary of Theorem 1 that uses the reconstruction of the shape, the actual cardinalities 14 and 15 of the example (only the strict inequality), and Conjecture A, which is unproved.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; all 28 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 5.6 s, 3.1 GB.

Statements (definitions in full, theorems up to `:=`):

```lean
-- New declarations of Intervals.lean (namespace OMA.S_oeis_a369713), verbatim.
-- Definitions and instances in full; theorems up to `:=`.

theorem sum_ne_zero_of_ne_zero {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) (hne : P ≠ 0) :
    P.sum ≠ 0 :=

theorem eq_zero_of_sum_eq_zero {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0)
    (h : P.sum = 0) : P = 0 :=

theorem le_of_mem_blocks {s : Multiset α} (P : MultisetPartition s) {B : Multiset α}
    (hB : B ∈ P.blocks) : B ≤ s :=

theorem card_le_card_sum {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) :
    P.card ≤ P.sum.card :=

/-- `V_s` is finite. -/
instance multisetPartition_finite (s : Multiset α) : Finite (MultisetPartition s) := by
  classical
  let M : Multiset (Multiset α) := s.card • s.powerset
  have hle : ∀ P : MultisetPartition s, P.blocks ∈ M.powerset := by
    intro P
    rw [Multiset.mem_powerset, Multiset.le_iff_count]
    intro B
    by_cases hB : B ∈ P.blocks
    · have h1 : P.blocks.count B ≤ P.blocks.card := Multiset.count_le_card B P.blocks
      have h2 : P.blocks.card ≤ s.card := by
        have := card_le_card_sum P.blocks_ne_zero
        rwa [P.sum_blocks] at this
      have h3 : 0 < s.powerset.count B :=
        Multiset.count_pos.mpr (Multiset.mem_powerset.mpr (le_of_mem_blocks P hB))
      simp only [M, Multiset.count_nsmul]
      nlinarith
    · rw [Multiset.count_eq_zero.mpr hB]
      exact Nat.zero_le _
  have hfin : Finite {b : Multiset (Multiset α) | b ∈ M.powerset} :=
    (Multiset.finite_toSet _).to_subtype
  exact Finite.of_injective
    (fun P : MultisetPartition s =>
      (⟨P.blocks, hle P⟩ : {b : Multiset (Multiset α) | b ∈ M.powerset}))
    (fun P Q h => MultisetPartition.ext (congrArg Subtype.val h))

/-- The standard map `V(x.blocks) → [x, 1̂]`: a partition of the blocks of `x` (the blocks are the
colours) is sent to the partition whose blocks are the unions of the groups. -/
def upFun {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    MultisetPartition s where
  blocks := P.blocks.map Multiset.sum
  sum_blocks := by rw [← sum_sum_gen, P.sum_blocks, x.sum_blocks]
  blocks_ne_zero := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    refine sum_ne_zero_of_ne_zero (fun D hD => x.blocks_ne_zero D ?_) (P.blocks_ne_zero C hC)
    rw [← P.sum_blocks]
    exact mem_sum_of_mem hC hD

theorem le_upFun {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    x ≤ upFun x P :=

/-- (I1) The standard map `V(x.blocks) →o [x, 1̂]`. -/
def upMap {s : Multiset α} (x : MultisetPartition s) : MultisetPartition x.blocks →o Set.Ici x where
  toFun P := ⟨upFun x P, le_upFun x P⟩
  monotone' := by
    intro P Q h
    obtain ⟨b, hb, hb'⟩ := h
    show PRefines (P.blocks.map Multiset.sum) (Q.blocks.map Multiset.sum)
    refine ⟨b.map (Multiset.map Multiset.sum), ?_, ?_⟩
    · rw [psum_map_map, hb]
    · rw [← hb', Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro D _
      exact (sum_sum_gen D).symm

theorem upMap_blocks {s : Multiset α} (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    (upMap x P).1.blocks = P.blocks.map Multiset.sum := rfl

/-- (I1) The standard map is surjective. -/
theorem upMap_surjective {s : Multiset α} (x : MultisetPartition s) :
    Function.Surjective (upMap x) :=

theorem lift_grouping {β γ : Type*} (f : β → γ) (c : Multiset (Multiset γ)) :
    ∀ (P : Multiset β), P.map f = c.sum →
      ∃ d : Multiset (Multiset β), d.sum = P ∧ d.map (Multiset.map f) = c :=

/-- If the standard map is injective, it reflects the order. -/
theorem upMap_le_of_injective {s : Multiset α} (x : MultisetPartition s)
    (hinj : Function.Injective (upMap x)) {P Q : MultisetPartition x.blocks}
    (h : upMap x P ≤ upMap x Q) : P ≤ Q :=

/-- If the standard map is injective, it is an order isomorphism `V(x.blocks) ≃o [x, 1̂]`. -/
noncomputable def upIsoOfInjective {s : Multiset α} (x : MultisetPartition s)
    (hinj : Function.Injective (upMap x)) : MultisetPartition x.blocks ≃o Set.Ici x :=
  { Equiv.ofBijective (upMap x) ⟨hinj, upMap_surjective x⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨upMap_le_of_injective x hinj, fun h => (upMap x).monotone h⟩ }

/-- ANS-257 §1: the multiset `W` of blocks is *free* if there are no nonempty sub-multisets
`S, T ≤ W` without a common element, with equal sums, and with `S + T ≠ W`. -/
def Free (W : Multiset (Multiset α)) : Prop :=
  ∀ S T : Multiset (Multiset α), S ≤ W → T ≤ W → (∀ B ∈ S, B ∉ T) → S ≠ 0 → T ≠ 0 →
    S.sum = T.sum → S + T = W

theorem add_le_of_disjoint {β : Type*} {S T W : Multiset β} (hS : S ≤ W) (hT : T ≤ W)
    (hd : ∀ B ∈ S, B ∉ T) : S + T ≤ W :=

/-- `¬ free ⇒` the standard map is not injective. -/
theorem not_injective_of_not_free {s : Multiset α} (x : MultisetPartition s)
    (h : ¬ Free x.blocks) : ¬ Function.Injective (upMap x) :=

theorem eq_of_map_eq_of_pairs {β γ : Type*} (f : β → γ) (P : Multiset β) :
    ∀ Q : Multiset β, (∀ a ∈ P, ∀ b ∈ Q, f a = f b → a = b) → P.map f = Q.map f → P = Q :=

/-- The key step of theorem 1: in a free `W` of nonzero blocks, two different sub-multisets with
equal sums are complementary and have no common element. -/
theorem free_pair {W A B : Multiset (Multiset α)} (hW : Free W) (hW0 : ∀ D ∈ W, D ≠ 0)
    (hA : A ≤ W) (hB : B ≤ W) (hAB : A ≠ B) (hs : A.sum = B.sum) :
    W = A + B ∧ ∀ D ∈ A, D ∉ B :=

/-- Free `⇒` the standard map is injective. -/
theorem upMap_injective_of_free {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks) :
    Function.Injective (upMap x) :=

/-- (I2) Theorem 1 of ANS-257: for `x ∈ V_s`, the following are equivalent:
the blocks of `x` are free; the standard map `V(x.blocks) → [x, 1̂]` is injective;
`V(x.blocks)` and `[x, 1̂]` are (abstractly) order isomorphic. -/
theorem upper_interval_tfae {s : Multiset α} (x : MultisetPartition s) :
    List.TFAE [Free x.blocks, Function.Injective (upMap x),
      Nonempty (MultisetPartition x.blocks ≃o Set.Ici x)] :=

/-- (I2) For free blocks, `V(x.blocks) ≃o [x, 1̂]` by the standard map. -/
noncomputable def upIso {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks) :
    MultisetPartition x.blocks ≃o Set.Ici x :=
  upIsoOfInjective x (upMap_injective_of_free x hx)

theorem upIso_apply {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks)
    (P : MultisetPartition x.blocks) : (upIso x hx P).1.blocks = P.blocks.map Multiset.sum := rfl

theorem card_lt_of_surjective_not_injective {β γ : Type*} [Finite β] (f : β → γ)
    (hs : Function.Surjective f) (hi : ¬ Function.Injective f) : Nat.card γ < Nat.card β :=

/-- `|[x, 1̂]| ≤ |V(x.blocks)|`, with equality exactly when the blocks of `x` are free. -/
theorem card_Ici_le {s : Multiset α} (x : MultisetPartition s) :
    Nat.card (Set.Ici x) ≤ Nat.card (MultisetPartition x.blocks) ∧
      (Nat.card (Set.Ici x) = Nat.card (MultisetPartition x.blocks) ↔ Free x.blocks) :=

/-- For free blocks every interval `[x, y]` is a lower interval of `V(x.blocks)`:
`[x, y] ≃o [0̂, P]` with `P` the preimage of `y` under the standard map. -/
noncomputable def iccIsoOfFree {s : Multiset α} (x : MultisetPartition s) (hx : Free x.blocks)
    (y : MultisetPartition s) (hy : y ∈ Set.Ici x) :
    Set.Icc x y ≃o Set.Iic ((upIso x hx).symm ⟨y, hy⟩) where
  toFun r := ⟨(upIso x hx).symm ⟨r.1, r.2.1⟩, (upIso x hx).symm.monotone r.2.2⟩
  invFun q := ⟨(upIso x hx q.1).1, (upIso x hx q.1).2, by
    have h := (upIso x hx).monotone q.2
    rw [OrderIso.apply_symm_apply] at h
    exact h⟩
  left_inv r := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    exact (congrArg (upIso x hx).symm (Subtype.coe_eta _ _)).trans
      ((upIso x hx).symm_apply_apply q.1)
  map_rel_iff' := by
    intro r r'
    change (upIso x hx).symm ⟨r.1, r.2.1⟩ ≤ (upIso x hx).symm ⟨r'.1, r'.2.1⟩ ↔ r ≤ r'
    rw [OrderIso.le_iff_le]
    rfl

/-- The standard map `V_A × V_B → [0̂, x]` for `x = {A, B}`: `(P, Q) ↦ P ⊎ Q`. -/
def downFun {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) : MultisetPartition s where
  blocks := p.1.blocks + p.2.blocks
  sum_blocks := by
    rw [Multiset.sum_add, p.1.sum_blocks, p.2.sum_blocks, ← x.sum_blocks, hx]
    simp
  blocks_ne_zero := by
    intro D hD
    rcases Multiset.mem_add.mp hD with h | h
    · exact p.1.blocks_ne_zero D h
    · exact p.2.blocks_ne_zero D h

theorem downFun_le {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) : downFun x hx p ≤ x :=

/-- (I3) The standard map `V_A × V_B →o [0̂, x]`. -/
def downMap {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    MultisetPartition A × MultisetPartition B →o Set.Iic x where
  toFun p := ⟨downFun x hx p, downFun_le x hx p⟩
  monotone' := by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ ⟨h1, h2⟩
    obtain ⟨b1, hb1, hb1'⟩ := h1
    obtain ⟨b2, hb2, hb2'⟩ := h2
    show PRefines (P.blocks + Q.blocks) (P'.blocks + Q'.blocks)
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2], by rw [Multiset.map_add, hb1', hb2']⟩

theorem downMap_blocks {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B})
    (p : MultisetPartition A × MultisetPartition B) :
    (downMap x hx p).1.blocks = p.1.blocks + p.2.blocks := rfl

/-- (I3) The standard map onto a lower interval is surjective (no condition on `A, B`). -/
theorem downMap_surjective {s A B : Multiset α} (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    Function.Surjective (downMap x hx) :=

/-- The counting lemma behind (I3): if `|A ∩ B| ≤ 1`, the blocks inside `A` are determined by the
union `P + Q` together with their total. -/
theorem split_unique [DecidableEq α] {A B : Multiset α} (hAB : (A ∩ B).card ≤ 1)
    {P Q U V : Multiset (Multiset α)} (hP : ∀ E ∈ P, E ≤ A) (hU : ∀ E ∈ U, E ≤ A)
    (hQ : ∀ E ∈ Q, E ≤ B) (hV : ∀ E ∈ V, E ≤ B) (hP0 : ∀ E ∈ P, E ≠ 0)
    (hU0 : ∀ E ∈ U, E ≠ 0) (h : U + V = P + Q) (hs : U.sum = P.sum) : U = P :=

/-- (I3) If `|A ∩ B| ≤ 1`, the standard map is injective. -/
theorem downMap_injective [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1) : Function.Injective (downMap x hx) :=

/-- (I3) If `|A ∩ B| ≤ 1`, the standard map reflects the order. -/
theorem downMap_le_of_inter [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1)
    {p p' : MultisetPartition A × MultisetPartition B} (h : downMap x hx p ≤ downMap x hx p') :
    p ≤ p' :=

/-- (I3) If `|A ∩ B| ≤ 1`, then `V_A × V_B ≃o [0̂, x]` by the standard map. -/
noncomputable def downIso [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : (A ∩ B).card ≤ 1) :
    MultisetPartition A × MultisetPartition B ≃o Set.Iic x :=
  { Equiv.ofBijective (downMap x hx) ⟨downMap_injective x hx hAB, downMap_surjective x hx⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨downMap_le_of_inter x hx hAB, fun h => (downMap x hx).monotone h⟩ }

/-- The partition of a multiset into singletons. -/
def singletons {β : Type*} (M : Multiset β) : Multiset (Multiset β) := M.map (fun a => {a})

theorem sum_singletons {β : Type*} (M : Multiset β) : (singletons M).sum = M :=

theorem singletons_ne_zero {β : Type*} (M : Multiset β) : ∀ E ∈ singletons M, E ≠ 0 :=

/-- (I3, converse) If `|A ∩ B| ≥ 2`, the standard map is not injective. -/
theorem downMap_not_injective [DecidableEq α] {s A B : Multiset α} (x : MultisetPartition s)
    (hx : x.blocks = {A, B}) (hAB : 2 ≤ (A ∩ B).card) : ¬ Function.Injective (downMap x hx) :=

/-- (I3) The two-block case of the corollary of theorem 2: for `x = {A, B}`, the following are
equivalent: `|A ∩ B| ≤ 1`; the standard map `V_A × V_B → [0̂, x]` is injective;
`V_A × V_B` and `[0̂, x]` are (abstractly) order isomorphic. -/
theorem two_block_lower_interval_tfae [DecidableEq α] {s A B : Multiset α}
    (x : MultisetPartition s) (hx : x.blocks = {A, B}) :
    List.TFAE [(A ∩ B).card ≤ 1, Function.Injective (downMap x hx),
      Nonempty (MultisetPartition A × MultisetPartition B ≃o Set.Iic x)] :=

/-- The bottom element `0̂` of `V_t`: all blocks are singletons. -/
def botP (t : Multiset α) : MultisetPartition t :=
  ⟨singletons t, sum_singletons t, singletons_ne_zero t⟩

theorem botP_le {t : Multiset α} (y : MultisetPartition t) : botP t ≤ y :=

theorem card_blocks_le {t : Multiset α} (y : MultisetPartition t) : y.blocks.card ≤ t.card :=

theorem card_le_of_le {t : Multiset α} {y y' : MultisetPartition t} (h : y ≤ y') :
    y'.blocks.card ≤ y.blocks.card :=

theorem card_lt_of_lt {t : Multiset α} {y y' : MultisetPartition t} (h : y < y') :
    y'.blocks.card < y.blocks.card :=

theorem eq_botP_of_card {t : Multiset α} (y : MultisetPartition t) (h : y.blocks.card = t.card) :
    y = botP t :=

theorem card_sum_of_card_one {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P.sum.card = P.card :=

theorem eq_singletons_of_card_one {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P = singletons P.sum :=

theorem sum_card_pred {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B ≠ 0) :
    (P.map (fun D => D.card - 1)).sum + P.card = P.sum.card :=

/-- A non-bottom element has a block of size at least two. -/
theorem exists_big_block {t : Multiset α} (y : MultisetPartition t) (hy : y ≠ botP t) :
    ∃ D ∈ y.blocks, 2 ≤ D.card :=

/-- Splitting one element off a block: every non-bottom `y` covers some `y'` with one more block. -/
theorem exists_split {t : Multiset α} (y : MultisetPartition t) (hy : y ≠ botP t) :
    ∃ y' : MultisetPartition t, y' < y ∧ y'.blocks.card = y.blocks.card + 1 :=

/-- An element with one block fewer than `0̂` has one block of size two and singletons. -/
theorem atom_form [DecidableEq α] {t : Multiset α} (w : MultisetPartition t) (hw : w.blocks.card + 1 = t.card) :
    ∃ E, E.card = 2 ∧ w.blocks = E ::ₘ singletons (t - E) :=

/-- The obstruction: a lower interval `[0̂, z]` without chains of length 3 has at most 3 elements
strictly between `0̂` and `z`. -/
theorem lower_interval_obstruction {t : Multiset α} (z : MultisetPartition t)
    (hchain : ∀ a b c d : MultisetPartition t, a < b → b < c → c < d → d ≤ z → False)
    (w : Fin 4 → MultisetPartition t) (hw : Function.Injective w)
    (hlo : ∀ i, botP t < w i) (hhi : ∀ i, w i < z) : False :=

theorem sum_fsum {M : Type*} [AddCommMonoid M] {k : ℕ} (G : Fin k → Multiset M) :
    (∑ i, G i).sum = ∑ i, (G i).sum :=

theorem map_fsum {β γ : Type*} (f : β → γ) {k : ℕ} (G : Fin k → Multiset β) :
    (∑ i, G i).map f = ∑ i, (G i).map f :=

/-- Splitting a multiset along a decomposition of its image as a sum of a family. -/
theorem exists_family {β γ : Type*} (f : β → γ) :
    ∀ {k : ℕ} (g : Multiset β) (Q : Fin k → Multiset γ), g.map f = ∑ i, Q i →
      ∃ G : Fin k → Multiset β, g = ∑ i, G i ∧ ∀ i, (G i).map f = Q i :=

/-- If two multisets of blocks have the same blocks of size `≠ 1` and the same union, they are
equal (the singleton blocks are determined by the union). -/
theorem eq_of_big_eq_of_sum_eq [DecidableEq α] {U P : Multiset (Multiset α)}
    (h : ∀ E : Multiset α, E.card ≠ 1 → U.count E = P.count E) (hs : U.sum = P.sum) : U = P :=

/-- The counting lemma behind (I3, general): if the blocks `B i` pairwise share at most one
colour, a family of partitions `U i` of the `B i` is determined by the union of the family. -/
theorem family_unique [DecidableEq α] {k : ℕ} {B : Fin k → Multiset α}
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) {U P : Fin k → Multiset (Multiset α)}
    (hU : ∀ i, ∀ E ∈ U i, E ≤ B i) (hP : ∀ i, ∀ E ∈ P i, E ≤ B i)
    (hU0 : ∀ i, ∀ E ∈ U i, E ≠ 0) (hP0 : ∀ i, ∀ E ∈ P i, E ≠ 0)
    (h : ∑ i, U i = ∑ i, P i) (hs : ∀ i, (U i).sum = (P i).sum) : ∀ i, U i = P i :=

/-- The standard map `∏ V_{B i} → [0̂, x]` for `x = {B 0, …, B (k-1)}`: `p ↦ ⊎ p i`. -/
def downFunN {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    MultisetPartition s where
  blocks := ∑ i, (p i).blocks
  sum_blocks := by
    rw [sum_fsum, ← x.sum_blocks, hx, sum_fsum]
    simp [MultisetPartition.sum_blocks]
  blocks_ne_zero := by
    intro D hD
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hD
    exact (p i).blocks_ne_zero D hi

theorem downFunN_le {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    downFunN x B hx p ≤ x :=

/-- (I3, general) The standard map `∏ V_{B i} →o [0̂, x]`. -/
def downMapN {s : Multiset α} (x : MultisetPartition s) {k : ℕ} (B : Fin k → Multiset α)
    (hx : x.blocks = ∑ i, {B i}) :
    ((i : Fin k) → MultisetPartition (B i)) →o Set.Iic x where
  toFun p := ⟨downFunN x B hx p, downFunN_le x B hx p⟩
  monotone' := by
    intro p q hpq
    have h' : ∀ i, PRefines (p i).blocks (q i).blocks := fun i => hpq i
    choose b hb hb' using h'
    show PRefines (∑ i, (p i).blocks) (∑ i, (q i).blocks)
    refine ⟨∑ i, b i, ?_, ?_⟩
    · rw [sum_fsum]
      exact Finset.sum_congr rfl (fun i _ => hb i)
    · rw [map_fsum]
      exact Finset.sum_congr rfl (fun i _ => hb' i)

theorem downMapN_blocks {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) (p : (i : Fin k) → MultisetPartition (B i)) :
    (downMapN x B hx p).1.blocks = ∑ i, (p i).blocks := rfl

/-- (I3, general) The standard map onto a lower interval is surjective. -/
theorem downMapN_surjective {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) :
    Function.Surjective (downMapN x B hx) :=

/-- (I3, general) If the blocks pairwise share at most one colour, the standard map is
injective. -/
theorem downMapN_injective [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) : Function.Injective (downMapN x B hx) :=

/-- (I3, general) If the blocks pairwise share at most one colour, the standard map reflects the
order. -/
theorem downMapN_le_of_inter [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) {p q : (i : Fin k) → MultisetPartition (B i)}
    (h : downMapN x B hx p ≤ downMapN x B hx q) : p ≤ q :=

/-- (I3, general) If the blocks pairwise share at most one colour, `∏ V_{B i} ≃o [0̂, x]`. -/
noncomputable def downIsoN [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i})
    (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ((i : Fin k) → MultisetPartition (B i)) ≃o Set.Iic x :=
  { Equiv.ofBijective (downMapN x B hx)
      ⟨downMapN_injective x B hx hB, downMapN_surjective x B hx⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨downMapN_le_of_inter x B hx hB, fun h => (downMapN x B hx).monotone h⟩ }

theorem fsum_update_add {M : Type*} [AddCommMonoid M] {k : ℕ} (g : Fin k → M) (i : Fin k)
    (X : M) : (∑ l, Function.update g i X l) + g i = (∑ l, g l) + X :=

/-- (I3, general, converse) If two different blocks share at least two colours, the standard map
is not injective. -/
theorem downMapN_not_injective [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) {i j : Fin k} (hij : i ≠ j)
    (hB : 2 ≤ (B i ∩ B j).card) : ¬ Function.Injective (downMapN x B hx) :=

/-- (I3, general) The corollary of theorem 2: for `x = {B 0, …, B (k-1)}`, the following are
equivalent: any two different blocks share at most one colour (`|B i ∩ B j| ≤ 1`); the standard
map `∏ V_{B i} → [0̂, x]` is injective; `∏ V_{B i}` and `[0̂, x]` are order isomorphic. -/
theorem lower_interval_tfae [DecidableEq α] {s : Multiset α} (x : MultisetPartition s) {k : ℕ}
    (B : Fin k → Multiset α) (hx : x.blocks = ∑ i, {B i}) :
    List.TFAE [∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1, Function.Injective (downMapN x B hx),
      Nonempty (((i : Fin k) → MultisetPartition (B i)) ≃o Set.Iic x)] :=

theorem split_unique_pred [DecidableEq α] (PX PY : Multiset α → Prop)
    (hXY : ∀ E : Multiset α, 2 ≤ E.card → PX E → PY E → False)
    {U V P Q : Multiset (Multiset α)} (hU : ∀ E ∈ U, PX E) (hP : ∀ E ∈ P, PX E)
    (hV : ∀ E ∈ V, PY E) (hQ : ∀ E ∈ Q, PY E) (hU0 : ∀ E ∈ U, E ≠ 0) (hP0 : ∀ E ∈ P, E ≠ 0)
    (h : U + V = P + Q) (hs : U.sum = P.sum) : U = P :=

theorem under_of_le {t : Multiset α} {u y : MultisetPartition t} (h : u ≤ y) :
    ∀ E ∈ u.blocks, ∃ A ∈ y.blocks, E ≤ A :=

/-- The map `[0̂, xX] × [0̂, xY] → [0̂, x]`, `(u, v) ↦ u ⊎ v`. -/
def splitFun {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks)
    (p : Set.Iic xX × Set.Iic xY) : MultisetPartition s where
  blocks := p.1.1.blocks + p.2.1.blocks
  sum_blocks := by
    rw [Multiset.sum_add, p.1.1.sum_blocks, p.2.1.sum_blocks, ← xX.sum_blocks, ← xY.sum_blocks,
      ← Multiset.sum_add, ← hxy, x.sum_blocks]
  blocks_ne_zero := by
    intro D hD
    rcases Multiset.mem_add.mp hD with h | h
    · exact p.1.1.blocks_ne_zero D h
    · exact p.2.1.blocks_ne_zero D h

/-- (I3, splitting) The map `[0̂, xX] × [0̂, xY] →o [0̂, x]`. -/
def splitMap {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks) :
    Set.Iic xX × Set.Iic xY →o Set.Iic x where
  toFun p := ⟨splitFun x xX xY hxy p, by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
    have hu' : PRefines u.blocks xX.blocks := hu
    have hv' : PRefines v.blocks xY.blocks := hv
    obtain ⟨b1, hb1, hb1'⟩ := hu'
    obtain ⟨b2, hb2, hb2'⟩ := hv'
    show PRefines (u.blocks + v.blocks) x.blocks
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2],
      by rw [Multiset.map_add, hb1', hb2', hxy]⟩⟩
  monotone' := by
    rintro ⟨⟨u, _⟩, ⟨v, _⟩⟩ ⟨⟨u', _⟩, ⟨v', _⟩⟩ ⟨h1, h2⟩
    have h1' : PRefines u.blocks u'.blocks := h1
    have h2' : PRefines v.blocks v'.blocks := h2
    obtain ⟨b1, hb1, hb1'⟩ := h1'
    obtain ⟨b2, hb2, hb2'⟩ := h2'
    show PRefines (u.blocks + v.blocks) (u'.blocks + v'.blocks)
    exact ⟨b1 + b2, by rw [Multiset.sum_add, hb1, hb2], by rw [Multiset.map_add, hb1', hb2']⟩

theorem splitMap_blocks {s sX sY : Multiset α} (x : MultisetPartition s) (xX : MultisetPartition sX)
    (xY : MultisetPartition sY) (hxy : x.blocks = xX.blocks + xY.blocks)
    (p : Set.Iic xX × Set.Iic xY) :
    (splitMap x xX xY hxy p).1.blocks = p.1.1.blocks + p.2.1.blocks := rfl

theorem splitMap_surjective {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks) : Function.Surjective (splitMap x xX xY hxy) :=

theorem splitMap_le_of_inter [DecidableEq α] {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks)
    (hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1)
    {p q : Set.Iic xX × Set.Iic xY} (h : splitMap x xX xY hxy p ≤ splitMap x xX xY hxy q) :
    p ≤ q :=

/-- (I3, splitting) One step of theorem 2: if every block of `xX` shares at most one colour with
every block of `xY` and `x = xX ⊎ xY`, then `[0̂, xX] × [0̂, xY] ≃o [0̂, x]`. -/
noncomputable def splitIso [DecidableEq α] {s sX sY : Multiset α} (x : MultisetPartition s)
    (xX : MultisetPartition sX) (xY : MultisetPartition sY)
    (hxy : x.blocks = xX.blocks + xY.blocks)
    (hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1) :
    Set.Iic xX × Set.Iic xY ≃o Set.Iic x :=
  { Equiv.ofBijective (splitMap x xX xY hxy)
      ⟨fun _ _ h => le_antisymm (splitMap_le_of_inter x xX xY hxy hXY h.le)
        (splitMap_le_of_inter x xX xY hxy hXY h.ge), splitMap_surjective x xX xY hxy⟩ with
    map_rel_iff' := fun {_ _} =>
      ⟨splitMap_le_of_inter x xX xY hxy hXY, fun h => (splitMap x xX xY hxy).monotone h⟩ }

/-- The bottom element has free blocks. -/
theorem free_botP (t : Multiset α) : Free (botP t).blocks :=

/-- Corollary of theorem 1 (the easy direction): if `x` and `y` have free blocks and the blocks of
`y` are those of `x` renamed by a map injective on them (same multiplicity type), then
`[x, 1̂] ≃o [y, 1̂]`. -/
theorem upper_interval_iso_of_free_of_rename {β : Type*} {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks) (hy : Free y.blocks)
    (f : Multiset α → Multiset β) (hf : Set.InjOn f {B | B ∈ x.blocks})
    (hxy : x.blocks.map f = y.blocks) : Nonempty (Set.Ici x ≃o Set.Ici y) :=

/-- Upper intervals are not determined by the multiplicity type: if the blocks of `y` are those of
`x` renamed by a map injective on them, `x` has free blocks and `y` does not, then
`[x, 1̂]` and `[y, 1̂]` are not order isomorphic. -/
theorem upper_interval_not_iso_of_rename {β : Type*} {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks)
    (hy : ¬ Free y.blocks) (f : Multiset α → Multiset β) (hf : Set.InjOn f {B | B ∈ x.blocks})
    (hxy : x.blocks.map f = y.blocks) : IsEmpty (Set.Ici x ≃o Set.Ici y) :=

/-- `a²b²c`. -/
def s221 : Multiset (Fin 3) := {0, 0, 1, 1, 2}

/-- `a|b|c|ab`. -/
def lo221 : MultisetPartition s221 := ⟨{{0}, {1}, {2}, {0, 1}}, by decide, by decide⟩

/-- `ab|abc`. -/
def hi221 : MultisetPartition s221 := ⟨{{0, 1}, {0, 1, 2}}, by decide, by decide⟩

/-- The blocks of the four middle elements `ab|ab|c`, `ac|b|ab`, `a|bc|ab`, `a|b|abc`. -/
def midBlocks221 : Fin 4 → Multiset (Multiset (Fin 3)) :=
  ![{{0, 1}, {0, 1}, {2}}, {{0, 2}, {1}, {0, 1}}, {{0}, {1, 2}, {0, 1}}, {{0}, {1}, {0, 1, 2}}]

theorem midBlocks221_sum : ∀ i, (midBlocks221 i).sum = s221 :=

theorem midBlocks221_ne_zero : ∀ i, ∀ B ∈ midBlocks221 i, B ≠ 0 :=

/-- The four middle elements. -/
def mid221 (i : Fin 4) : MultisetPartition s221 :=
  ⟨midBlocks221 i, midBlocks221_sum i, midBlocks221_ne_zero i⟩

theorem midBlocks221_injective : Function.Injective midBlocks221 :=

theorem mid221_injective : Function.Injective mid221 :=

theorem lo221_le_mid221 : ∀ i, lo221 ≤ mid221 i :=

theorem mid221_le_hi221 : ∀ i, mid221 i ≤ hi221 :=

theorem lo221_lt_mid221 (i : Fin 4) : lo221 < mid221 i :=

theorem mid221_lt_hi221 (i : Fin 4) : mid221 i < hi221 :=

/-- `[a|b|c|ab, ab|abc]` has no chain of length 3. -/
theorem icc221_no_chain3 (a b c d : MultisetPartition s221) (ha : lo221 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d ≤ hi221) : False :=

/-- (I4) Proposition 3 of ANS-257: the interval `[a|b|c|ab, ab|abc]` of `V_(2,2,1)` has rank 2
(no chain of length 3, and the chains `a|b|c|ab < m < ab|abc`) with the four distinct middle
elements `mid221 i`. -/
theorem icc221_facts :
    (∀ i, lo221 < mid221 i ∧ mid221 i < hi221) ∧ Function.Injective mid221 ∧
      ∀ a b c d : MultisetPartition s221, lo221 ≤ a → a < b → b < c → c < d → d ≤ hi221 → False :=

/-- (I4) The interval `[a|b|c|ab, ab|abc]` consists of its ends and the four middle elements. -/
theorem icc221_cases (w : MultisetPartition s221) (h1 : lo221 ≤ w) (h2 : w ≤ hi221) :
    w = lo221 ∨ w = hi221 ∨ ∃ i, w = mid221 i :=

/-- (I4) `[a|b|c|ab, ab|abc]` has exactly six elements. -/
theorem icc221_card : Nat.card (Set.Icc lo221 hi221) = 6 :=

/-- (I4) Proposition 3 of ANS-257: `[a|b|c|ab, ab|abc] ⊆ V_(2,2,1)` is not order isomorphic to any
lower interval `[0̂, z]` of any `V_t` (any colour type, any multiset `t`). -/
theorem icc221_not_iso_lower_interval {β : Type*} (t : Multiset β) (z : MultisetPartition t) :
    IsEmpty (Set.Iic z ≃o Set.Icc lo221 hi221) :=

/-- The colours `0, 1, 2, 3`. -/
def s1111 : Multiset (Fin 4) := {0, 1, 2, 3}

/-- The renaming `{0} ↦ a, {1} ↦ b, {2} ↦ c, {3} ↦ ab` of the blocks. -/
def rename1111 (B : Multiset (Fin 4)) : Multiset (Fin 3) :=
  if B = {0} then {0} else if B = {1} then {1} else if B = {2} then {2} else {0, 1}

theorem lo221_not_free : ¬ Free lo221.blocks :=

theorem rename1111_injOn : Set.InjOn rename1111 {B | B ∈ (botP s1111).blocks} :=

theorem rename1111_map : (botP s1111).blocks.map rename1111 = lo221.blocks :=

/-- (I5) Same multiplicity type (four distinct blocks, `V(x.blocks) ≃o V(y.blocks)`), but
`[x, 1̂]` and `[y, 1̂]` are not order isomorphic. -/
theorem upper_interval_not_determined_by_type :
    lo221.blocks.Nodup ∧ (botP s1111).blocks.Nodup ∧
      Nonempty (MultisetPartition (botP s1111).blocks ≃o MultisetPartition lo221.blocks) ∧
      IsEmpty (Set.Ici (botP s1111) ≃o Set.Ici lo221) ∧
      IsEmpty (Set.Ici lo221 ≃o Set.Ici (botP s1111)) :=

/-- (I5, sizes) `|[x, 1̂]| < |[y, 1̂]|` for the example `x = a|b|c|ab ∈ V_(2,2,1)`,
`y = 0̂ ∈ V_(1,1,1,1)` (the counts 14 and 15 of paper 1 are not computed here). -/
theorem upper_interval_card_lt :
    Nat.card (Set.Ici lo221) < Nat.card (Set.Ici (botP s1111)) :=
```

## `IntervalRigidity.lean` — lower covers, rigidity and isomorphisms of lower intervals

Self-contained (3,573 lines); its first 1,986 lines are `Intervals.lean` verbatim (checked with `cmp`). It formalizes parts of `../reviews/ANS-259-claude-interval-isomorphisms.md` and `../reviews/ANS-261-claude-interval-isomorphisms-2.md`. "Non-unit block" = block with at least two elements; "simple" = exactly one non-unit block.

* **Covers.** `covBy_iff_split`, `covBy_iff_card`: z ⋖ w iff w arises from z by merging two blocks, iff z ≤ w and z has one block more.
* **Lemma LC.** `eq_of_lowerCovers_eq`: two elements of V_s with at least two non-unit blocks each and the same lower covers are equal. The hypothesis is needed (`lowerCovers_eq_simple_counterexample`: a³|a and a²|a² in V_(4)).
* **Rigidity.** `iic_iso_ext_of_simple`: two isomorphisms [0̂, x] ≃o [0̂, y] that agree on simple elements are equal; `iic_aut_eq_refl`: an automorphism of [0̂, x] fixing the simple elements is the identity; `iic_iso_nonunit_eq` is the version for different ground multisets used in Theorem W.
* **Theorem I.** `theoremI`, `theoremI_converse`: a bijection ψ of the non-unit monomials below the blocks induces an isomorphism of lower intervals if and only if it respects the relations "sum of a family ≤ monomial" and maps the non-unit blocks of x onto those of y. Corollaries: `theoremI3` (blocks of size ≤ 3), `ruleR3`.
* **Family 3.** `family3_iso`: [0̂, {b²}^j + {ab}^k + {ab²}^l] ≅ [0̂, {ab}^j + {b²}^k + {ab²}^l] for all j, k and l ≥ 1.
* **Ingredients of Theorem C.** `simple_lowerCover_form`, `simple_lowerCover_unique`, `coatomSplit_lower_interval`.

Not formalized: Theorems C and W themselves (they use the classification of automorphisms, the reconstruction of shapes and finite computations), rule R2, and everything in ANS-263 (the counterexample to Conjecture A′ and the gluing theorem).

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; all 51 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 6.3 s, 3.2 GB.

Statements of the new main declarations (definitions in full, theorems up to `:=`):

```lean
-- New main declarations of IntervalRigidity.lean (namespace OMA.S_oeis_a369713), verbatim.
-- Definitions in full; theorems up to and including `:=`.

/-- The non-unit blocks (blocks with at least two elements). -/
def nonunit (B : Multiset (Multiset α)) : Multiset (Multiset α) :=
  B.filter (fun D => 2 ≤ D.card)

/-- `w` is simple: it has exactly one non-unit block. -/
def IsSimple {s : Multiset α} (w : MultisetPartition s) : Prop :=
  (nonunit w.blocks).card = 1

/-- `w` has at least two non-unit blocks ("not simple" in lemma LC of ANS-261). -/
def IsMulti {s : Multiset α} (w : MultisetPartition s) : Prop :=
  2 ≤ (nonunit w.blocks).card

/-- `Pack Z W`: the elements of `Z` can be distributed into the elements of `W`, each `E ∈ W`
receiving a (possibly empty) group with sum `≤ E`. -/
def Pack (Z W : Multiset (Multiset α)) : Prop :=
  ∃ c : Multiset (Multiset (Multiset α)), c.sum = Z ∧ Multiset.Rel (fun G E => G.sum ≤ E) c W

/-- `D ∈ M(x)`: a non-unit multiset contained in a block of `x`. -/
def InM {s : Multiset α} (x : MultisetPartition s) (D : Multiset α) : Prop :=
  2 ≤ D.card ∧ ∃ B ∈ x.blocks, D ≤ B

/-- A partition of `s'` with prescribed non-unit blocks. -/
def ofNonunit [DecidableEq β] (s' : Multiset β) (N : Multiset (Multiset β))
    (hN : ∀ E ∈ N, 2 ≤ E.card) (hs : N.sum ≤ s') : MultisetPartition s' :=
  ⟨N + singletons (s' - N.sum), by rw [Multiset.sum_add, sum_singletons, add_tsub_cancel_of_le hs],
    by
      intro B hB
      rcases Multiset.mem_add.mp hB with h | h
      · intro h0
        have := hN B h
        rw [h0] at this
        simp at this
      · exact singletons_ne_zero _ B h⟩

/-- The map on lower intervals induced by a map `ψ` on monomials (one direction of theorem I). -/
noncomputable def monoMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) → G.sum ≤ T →
      (G.map ψ).sum ≤ ψ T)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) (z : Set.Iic x) : Set.Iic y :=
  ⟨ofNonunit s' ((nonunit z.1.blocks).map ψ) (monoMap_card x y ψ hψ ha hb z)
      (monoMap_sum x y ψ hψ ha hb z), by
    show ofNonunit s' _ (monoMap_card x y ψ hψ ha hb z) (monoMap_sum x y ψ hψ ha hb z) ≤ y
    rw [le_iff_pack, nonunit_ofNonunit]
    exact monoMap_pack x y ψ hψ ha hb z⟩

/-- Swapping the colours `u` and `v` in a monomial. -/
def sw (u v : α) (D : Multiset α) : Multiset α := D.map (Equiv.swap u v)

/-- The one-block element `1̂` of `V_t`. -/
def oneBlock (t : Multiset α) (ht : t ≠ 0) : MultisetPartition t :=
  ⟨{t}, by simp, by simpa using ht⟩

/-- The coatom `{q, B/q}` of `V_B` that splits off one element `q`. -/
def coatomSplit [DecidableEq α] (B : Multiset α) (q : α) (hq : q ∈ B) (h2 : 2 ≤ B.card) :
    MultisetPartition B :=
  ⟨{{q}, B.erase q}, by simp [Multiset.singleton_add, Multiset.cons_erase hq], by
    intro D hD
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact Multiset.singleton_ne_zero q
    · intro h0
      have := Multiset.card_erase_of_mem hq
      rw [h0] at this
      simp at this
      omega⟩

/-- The monomial `b²`. -/
def mbb : Multiset (Fin 2) := {1, 1}

/-- The monomial `ab`. -/
def mab : Multiset (Fin 2) := {0, 1}

/-- The monomial `ab²`. -/
def mabb : Multiset (Fin 2) := {0, 1, 1}

/-- The three monomials `b², ab, ab²`. -/
def S3 : Multiset (Multiset (Fin 2)) := {mbb, mab, mabb}

/-- The swap `b² ↔ ab` (identity on other monomials). -/
def swap3 (D : Multiset (Fin 2)) : Multiset (Fin 2) :=
  if D = mbb then mab else if D = mab then mbb else D

/-- The partition of `B.sum` with blocks `B`. -/
def ofBlocks {α : Type*} (B : Multiset (Multiset α)) (h : ∀ D ∈ B, D ≠ 0) :
    MultisetPartition B.sum :=
  ⟨B, rfl, h⟩

/-- Blocks `{b²}^j + {ab}^k + {ab²}^l`. -/
def fam3Blocks (j k l : ℕ) : Multiset (Multiset (Fin 2)) :=
  Multiset.replicate j mbb + Multiset.replicate k mab + Multiset.replicate l mabb

/-- Blocks `{ab}^j + {b²}^k + {ab²}^l`. -/
def fam3Blocks' (j k l : ℕ) : Multiset (Multiset (Fin 2)) :=
  Multiset.replicate j mab + Multiset.replicate k mbb + Multiset.replicate l mabb

/-- `{b²}^j + {ab}^k + {ab²}^l` as an element of `V_s`. -/
def fam3x (j k l : ℕ) : MultisetPartition (fam3Blocks j k l).sum :=
  ofBlocks _ (fun D hD => S3_ne_zero D (mem_fam3Blocks hD))

/-- `{ab}^j + {b²}^k + {ab²}^l` as an element of `V_s`. -/
def fam3y (j k l : ℕ) : MultisetPartition (fam3Blocks' j k l).sum :=
  ofBlocks _ (fun D hD => S3_ne_zero D (mem_fam3Blocks' hD))

/-- The multiset `a⁴` (one colour). -/
def s4 : Multiset (Fin 1) := {0, 0, 0, 0}

/-- `a³|a`. -/
def w31 : MultisetPartition s4 := ⟨{{0, 0, 0}, {0}}, by decide, by decide⟩

/-- `a²|a²`. -/
def w22 : MultisetPartition s4 := ⟨{{0, 0}, {0, 0}}, by decide, by decide⟩

/-- Characterisation of covers in `V_s`: `z ⋖ w` iff `w` arises from `z` by merging two blocks. -/
theorem covBy_iff_split {s : Multiset α} (z w : MultisetPartition s) :
    z ⋖ w ↔ ∃ P Q R, P ≠ 0 ∧ Q ≠ 0 ∧ z.blocks = P ::ₘ Q ::ₘ R ∧ w.blocks = (P + Q) ::ₘ R := by

/-- Covers in `V_s` are exactly the relations `z ≤ w` with one block more. -/
theorem covBy_iff_card {s : Multiset α} (z w : MultisetPartition s) :
    z ⋖ w ↔ z ≤ w ∧ z.blocks.card = w.blocks.card + 1 := by

/-- **Lemma LC** (ANS-261): two elements of `V_s` with at least two non-unit blocks each and the
same lower covers are equal. -/
theorem eq_of_lowerCovers_eq {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (hw' : IsMulti w') (h : ∀ z, z ⋖ w ↔ z ⋖ w') : w = w' := by

/-- Lemma LC in terms of the sets of lower covers. -/
theorem eq_of_lowerCoverSet_eq {s : Multiset α} {w w' : MultisetPartition s} (hw : IsMulti w)
    (hw' : IsMulti w') (h : {z | z ⋖ w} = {z | z ⋖ w'}) : w = w' :=

/-- **Rigidity** (from lemma LC): an isomorphism `[0̂,x] ≅ [0̂,y]` of lower intervals of `V_s` that
fixes every simple element, in both directions, fixes every element. -/
theorem iic_iso_val_eq {s : Multiset α} {x y : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ z).1 = z.1)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → (Θ.symm z).1 = z.1) :
    ∀ z : Set.Iic x, (Θ z).1 = z.1 := by

/-- Under the hypotheses of `iic_iso_val_eq`, the two lower intervals coincide: `x = y`. -/
theorem eq_of_iic_iso_fix_simple {s : Multiset α} {x y : MultisetPartition s}
    (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → (Θ z).1 = z.1)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → (Θ.symm z).1 = z.1) : x = y := by

/-- **Rigidity, automorphism form** (L2): an automorphism of a lower interval `[0̂,x]` of `V_s`
that fixes every simple element is the identity. -/
theorem iic_aut_eq_refl {s : Multiset α} {x : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic x)
    (h : ∀ z : Set.Iic x, IsSimple z.1 → Θ z = z) : Θ = OrderIso.refl _ := by

/-- Two isomorphisms of lower intervals that agree on all simple elements are equal. -/
theorem iic_iso_ext_of_simple {s : Multiset α} {x y : MultisetPartition s}
    (Φ Ψ : Set.Iic x ≃o Set.Iic y) (h : ∀ z : Set.Iic x, IsSimple z.1 → Φ z = Ψ z) : Φ = Ψ := by

/-- (L3) If `x` has at least two non-unit blocks and `z ⋖ x` is simple, then `x` has exactly two
non-unit blocks `D, G` with `|D| = 2`, and `z` is obtained by splitting `D` into singletons. -/
theorem simple_lowerCover_form {s : Multiset α} {x z : MultisetPartition s} (hx : IsMulti x)
    (hz : IsSimple z) (hzx : z ⋖ x) :
    ∃ D G R, D.card = 2 ∧ 2 ≤ G.card ∧ (∀ B ∈ R, B.card = 1) ∧
      x.blocks = D ::ₘ G ::ₘ R ∧ z.blocks = singletons D + G ::ₘ R := by

/-- (L3) Uniqueness: if a simple lower cover `z` of `x` (with at least two non-unit blocks) has a
block with at least three elements, it is the only simple lower cover of `x`. -/
theorem simple_lowerCover_unique {s : Multiset α} {x z z' : MultisetPartition s} (hx : IsMulti x)
    (hz : IsSimple z) (hz' : IsSimple z') (hzx : z ⋖ x) (hz'x : z' ⋖ x)
    (h3 : ∃ G ∈ z.blocks, 3 ≤ G.card) : z = z' := by

/-- (Step of theorem C, ANS-261) `↓{q, B/q} ≅ V_{B/q}` when `|B| ≥ 3`. -/
theorem coatomSplit_lower_interval [DecidableEq α] (B : Multiset α) (q : α) (hq : q ∈ B)
    (h3 : 3 ≤ B.card) :
    Nonempty (Set.Iic (coatomSplit B q hq (by omega)) ≃o
      MultisetPartition (B.erase q)) := by

/-- **Lemma 1 of ANS-259** (non-unit model): `z ≤ z'` iff the non-unit blocks of `z` pack into the
non-unit blocks of `z'`. -/
theorem le_iff_pack [DecidableEq α] {s : Multiset α} (z z' : MultisetPartition s) :
    z ≤ z' ↔ Pack (nonunit z.blocks) (nonunit z'.blocks) := by

/-- Two elements of `V_s` with the same non-unit blocks are equal. -/
theorem eq_of_nonunit_eq [DecidableEq α] {s : Multiset α} {z z' : MultisetPartition s}
    (h : nonunit z.blocks = nonunit z'.blocks) : z = z' := by

/-- An element of `V_s` is its non-unit blocks plus singletons. -/
theorem nonunit_add_units [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) :
    z.blocks = nonunit z.blocks + singletons (s - (nonunit z.blocks).sum) := by

/-- **Theorem I of ANS-259** (sufficiency): a bijection `ψ : M(x) → M(y)` (with inverse `φ`)
satisfying the sum condition (a) and mapping the non-unit blocks of `x` onto those of `y` (b)
induces an isomorphism `[0̂,x] ≅ [0̂,y]`, acting on non-unit blocks by `ψ`. -/
theorem theoremI [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T))
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ := by

/-- **Theorem I, necessity** (ANS-259): if an isomorphism `[0̂,x] ≅ [0̂,y]` acts on non-unit blocks
by a map `ψ` that is injective on `M(x)`, then `ψ` satisfies the sum condition (a) and (b). -/
theorem theoremI_converse [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hinj : Set.InjOn ψ {D | InM x D})
    (Θ : Set.Iic x ≃o Set.Iic y)
    (hΘ : ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ) :
    (∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ∧ (nonunit x.blocks).map ψ = nonunit y.blocks := by

/-- **Corollary I₃ of ANS-259**: when all blocks of `x` and `y` have at most three elements, the
sum condition (a) reduces to `D ≤ T ↔ ψ D ≤ ψ T`. -/
theorem condA_of_card_le_three {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s') (ψ : Multiset α → Multiset β)
    (hψ : ∀ D, InM x D → InM y (ψ D))
    (hx3 : ∀ T, InM x T → T.card ≤ 3) (hy3 : ∀ T, InM y T → T.card ≤ 3)
    (hle : ∀ D T, InM x D → InM x T → (D ≤ T ↔ ψ D ≤ ψ T)) :
    ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := by

/-- **Corollary I₃ of ANS-259**: when all blocks of `x` and `y` have at most three elements, an
isomorphism of the labelled divisibility posets `M(x) → M(y)` (a bijection preserving and
reflecting `≤`, mapping the non-unit blocks of `x` onto those of `y`) induces `[0̂,x] ≅ [0̂,y]`. -/
theorem theoremI3 [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (hx3 : ∀ T, InM x T → T.card ≤ 3) (hy3 : ∀ T, InM y T → T.card ≤ 3)
    (hle : ∀ D T, InM x D → InM x T → (D ≤ T ↔ ψ D ≤ ψ T))
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ :=

/-- The lower interval depends only on the non-unit blocks (lemma 1 of ANS-259): elements of
`V_s`, `V_{s'}` with the same non-unit blocks have isomorphic lower intervals, by an isomorphism
keeping the non-unit blocks. -/
theorem iic_iso_of_nonunit_eq [DecidableEq α] {s s' : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition s') (h : nonunit x.blocks = nonunit y.blocks) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = nonunit z.1.blocks := by

/-- **Rigidity across different `s`** (step 3 of theorem W, ANS-261): an isomorphism
`[0̂,x] ≅ [0̂,y]` (`x ∈ V_s`, `y ∈ V_{s'}`) that keeps the non-unit blocks of every simple element,
in both directions, keeps the non-unit blocks of every element; and `x̄ = ȳ`. -/
theorem iic_iso_nonunit_eq [DecidableEq α] {s s' : Multiset α} {x : MultisetPartition s}
    {y : MultisetPartition s'} (Θ : Set.Iic x ≃o Set.Iic y)
    (h1 : ∀ z : Set.Iic x, IsSimple z.1 → nonunit (Θ z).1.blocks = nonunit z.1.blocks)
    (h2 : ∀ z : Set.Iic y, IsSimple z.1 → nonunit (Θ.symm z).1.blocks = nonunit z.1.blocks) :
    (∀ z, nonunit (Θ z).1.blocks = nonunit z.1.blocks) ∧ nonunit x.blocks = nonunit y.blocks := by

/-- **Rule R3 of ANS-259**: `x = {T} + R`, `y = {sw T} + R` with `sw` the swap of the colours
`u, v` inside `T`. If the non-unit monomials dividing both `T` and a block of `R` are the same as
for `sw T` (`hS`) and are invariant under the swap (`hinv`), then `[0̂,x] ≅ [0̂,y]`. -/
theorem ruleR3 {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s') (u v : α)
    (T : Multiset α) (R : Multiset (Multiset α))
    (hx : x.blocks = T ::ₘ R) (hy : y.blocks = sw u v T ::ₘ R)
    (hS : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → (D ≤ T ↔ D ≤ sw u v T))
    (hinv : ∀ D, 2 ≤ D.card → (∃ C ∈ R, D ≤ C) → D ≤ T → sw u v D = D) :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by

/-- **Family 3** (ANS-259, all exponents): for `l ≥ 1`,
`[0̂, {b²}^j + {ab}^k + {ab²}^l] ≅ [0̂, {ab}^j + {b²}^k + {ab²}^l]`. -/
theorem family3_iso (j k l : ℕ) (hl : 1 ≤ l) :
    Nonempty (Set.Iic (fam3x j k l) ≃o Set.Iic (fam3y j k l)) := by

/-- **Family 3, the case of the request** (L4): `{b²}^k + {ab²} ≅ {ab}^k + {ab²}` for every `k`. -/
theorem family3_iso_k (k : ℕ) : Nonempty (Set.Iic (fam3x k 0 1) ≃o Set.Iic (fam3y k 0 1)) :=

/-- **Lemma LC needs both elements to be non-simple**: in `V_{a⁴}`, the simple element `a³|a` and
the element `a²|a²` are different but have the same lower covers. -/
theorem lowerCovers_eq_simple_counterexample :
    IsSimple w31 ∧ IsMulti w22 ∧ w31 ≠ w22 ∧ ∀ z, z ⋖ w31 ↔ z ⋖ w22 := by
```

## `IntervalGluing.lean` — the four rules do not suffice; gluing of local isomorphisms

Self-contained (5,326 lines); its first 3,573 lines are `IntervalRigidity.lean` verbatim (checked with `cmp`). It formalizes parts of `../reviews/ANS-263-claude-interval-isomorphisms-3.md` and rule R2 of `../reviews/ANS-259-claude-interval-isomorphisms.md`.

* **Conjecture A′ is false.** `RuleStep` is one application of a rule of ANS-259 to the multiset of non-unit blocks (renaming of colours, I₃, R3, R2, the product rule, and application of a rule to a union of components). For x = {c², b²c², ac, abc} and y = {c², b²c², ab, abc}: `cex_iso`: [0̂, x] ≅ [0̂, y]; `cex_not_ruleEquiv`: x and y are not related by the equivalence relation generated by `RuleStep`. (`cexX`, `cexY` are the two partitions over `Fin 3`; `cexx`, `cexy` are the same lists of blocks over ℕ.)
* **Rule R3G** (`ruleR3G`): a swap of two colours in several blocks at once.
* **Theorem G** (`theoremG`): the sum condition of Theorem I holds if and only if ψ is a local isomorphism on every maximal block of x and its inverse is one on every maximal block of y.
* **Rule R2** (`ruleR2`), with the gluing lemma `gluing_pack` (Lemma E of ANS-259); the finitely many elementary checks are done inside Lean by `decide`.
* `theoremC_step`: the inductive step of Theorem C of ANS-261 for blocks with at least two colours; the induction hypothesis and the reconstruction of the shape are hypotheses of the statement.

Not formalized: the normal form N, Theorem C (the one-colour step and the base cases), Theorem W, and the classification conjecture of ANS-263.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; all 80 declarations printed by `#print axioms` use at most `[propext, Classical.choice, Quot.sound]`; 13.5 s, 4.5 GB.

Statements of the new main declarations (definitions in full, theorems up to `:=`):

```lean
-- New main declarations of IntervalGluing.lean (namespace OMA.S_oeis_a369713), verbatim.
-- Definitions in full; theorems up to and including `:=`.

/-- `D` divides some block of `S`. -/
def DivSome (S : Multiset (Multiset α)) (D : Multiset α) : Prop := ∃ B ∈ S, D ≤ B

instance decPack [DecidableEq α] (Z W : Multiset (Multiset α)) : Decidable (Pack Z W) :=
  Quotient.recOnSubsingleton (motive := fun W => Decidable (Pack Z W)) W
    (fun l => haveI := decPackL l Z; decidable_of_iff (PackL Z l) (pack_iff_packL l Z).symm)

/-- `x = {c², b²c², ac, abc}`. -/
def cexXBlocks : Multiset (Multiset (Fin 3)) := {{2, 2}, {1, 1, 2, 2}, {0, 2}, {0, 1, 2}}

/-- `y = {c², b²c², ab, abc}`. -/
def cexYBlocks : Multiset (Multiset (Fin 3)) := {{2, 2}, {1, 1, 2, 2}, {0, 1}, {0, 1, 2}}

/-- The swapped group `S = {ac, abc}`. -/
def cexS : Multiset (Multiset (Fin 3)) := {{0, 2}, {0, 1, 2}}

/-- The rest `R = {c², b²c²}`. -/
def cexR : Multiset (Multiset (Fin 3)) := {{2, 2}, {1, 1, 2, 2}}

/-- `x` as an element of `V_s`, `s` the sum of its blocks. -/
def cexX : MultisetPartition cexXBlocks.sum := ofBlocks _ cexX_ne_zero

/-- `y` as an element of `V_{s'}`, `s'` the sum of its blocks. -/
def cexY : MultisetPartition cexYBlocks.sum := ofBlocks _ cexY_ne_zero

/-- `D` is a non-unit monomial dividing a block of `Z` (the set `M(Z)`). -/
def MZ (Z : Multiset (Multiset ℕ)) (D : Multiset ℕ) : Prop := 2 ≤ D.card ∧ DivSome Z D

/-- `Z` and `W` have no common non-unit divisor (different connected components). -/
def NoShare (Z W : Multiset (Multiset ℕ)) : Prop :=
  ∀ D : Multiset ℕ, 2 ≤ D.card → DivSome Z D → ¬ DivSome W D

/-- One application of a rule of ANS-259 §2.7 to `x̄`. -/
inductive RuleStep : Multiset (Multiset ℕ) → Multiset (Multiset ℕ) → Prop
  /-- Renaming of colours. -/
  | relabel (Z : Multiset (Multiset ℕ)) (g : Equiv.Perm ℕ) :
      RuleStep Z (Z.map (Multiset.map g))
  /-- I₃: all blocks of degree `≤ 3`, isomorphic labelled divisibility posets. -/
  | i3 (Z W : Multiset (Multiset ℕ)) (ψ φ : Multiset ℕ → Multiset ℕ)
      (hZ : ∀ B ∈ Z, B.card ≤ 3) (hW : ∀ B ∈ W, B.card ≤ 3)
      (hψ : ∀ D, MZ Z D → MZ W (ψ D)) (hφ : ∀ E, MZ W E → MZ Z (φ E))
      (hφψ : ∀ D, MZ Z D → φ (ψ D) = D) (hψφ : ∀ E, MZ W E → ψ (φ E) = E)
      (hle : ∀ D T, MZ Z D → MZ Z T → (D ≤ T ↔ ψ D ≤ ψ T)) (hb : Z.map ψ = W) :
      RuleStep Z W
  /-- R3: swap `u ↔ v` inside one block `T`. -/
  | r3 (T : Multiset ℕ) (R : Multiset (Multiset ℕ)) (u v : ℕ)
      (hS : ∀ D, 2 ≤ D.card → DivSome R D → (D ≤ T ↔ D ≤ sw u v T))
      (hinv : ∀ D, 2 ≤ D.card → DivSome R D → D ≤ T → sw u v D = D) :
      RuleStep (T ::ₘ R) (sw u v T ::ₘ R)
  /-- R2: `u^k v^ε → {u², u^{k-1} v^ε}` (`k = 3, 4`, `ε ≤ 1`), all other blocks with `C_u ≤ 1`. -/
  | r2 (u v k e : ℕ) (R : Multiset (Multiset ℕ)) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) (huv : u ≠ v)
      (hR : ∀ C ∈ R, C.count u ≤ 1) :
      RuleStep ((Multiset.replicate k u + Multiset.replicate e v) ::ₘ R)
        ({u, u} ::ₘ (Multiset.replicate (k - 1) u + Multiset.replicate e v) ::ₘ R)
  /-- The product rule `V(u²v) ≅ V(u²) × V(uv)` for a block `u²v` forming its own component. -/
  | prod (u v : ℕ) (R : Multiset (Multiset ℕ)) (huv : u ≠ v) (hiso : NoShare {{u, u, v}} R) :
      RuleStep ({u, u, v} ::ₘ R) ({u, u} ::ₘ {u, v} ::ₘ R)
  /-- Applying a rule to a union of components. -/
  | comp (Z1 W1 Z2 : Multiset (Multiset ℕ)) (h : RuleStep Z1 W1) (hZ : NoShare Z1 Z2)
      (hW : NoShare W1 Z2) : RuleStep (Z1 + Z2) (W1 + Z2)

/-- The relabellings of `x = {c², b²c², ac, abc}` (`p, q, r` play the roles of `c, b, a`). -/
def cexPat (p q r : ℕ) : Multiset (Multiset ℕ) :=
  {p, p} ::ₘ {q, q, p, p} ::ₘ {r, p} ::ₘ {{r, q, p}}

/-- `Z` is a renaming of `x`. -/
def CexOrb (Z : Multiset (Multiset ℕ)) : Prop :=
  ∃ p q r : ℕ, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Z = cexPat p q r

/-- `x = {c², b²c², ac, abc}` with `a, b, c = 0, 1, 2`. -/
def cexx : Multiset (Multiset ℕ) := {{2, 2}, {1, 1, 2, 2}, {0, 2}, {0, 1, 2}}

/-- `y = {c², b²c², ab, abc}` with `a, b, c = 0, 1, 2`. -/
def cexy : Multiset (Multiset ℕ) := {{2, 2}, {1, 1, 2, 2}, {0, 1}, {0, 1, 2}}

/-- `B` is a maximal block of `x` (under divisibility). -/
def IsMaxBlock {s : Multiset α} (x : MultisetPartition s) (B : Multiset α) : Prop :=
  B ∈ x.blocks ∧ ∀ C ∈ x.blocks, B ≤ C → C = B

/-- A local isomorphism `V_B ≅ V_{ψ B}` acting on non-unit blocks by `ψ`. -/
def LocalIso (ψ : Multiset α → Multiset β) (B : Multiset α) : Prop :=
  ∃ (hB : B ≠ 0) (hψB : ψ B ≠ 0), ∃ Θ : Set.Iic (oneBlock B hB) ≃o Set.Iic (oneBlock (ψ B) hψB),
    ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ

/-- An order isomorphism restricts to lower sets. -/
def iicRestrict {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) (a : P) :
    Set.Iic a ≃o Set.Iic (e a) where
  toFun w := ⟨e w, e.monotone w.2⟩
  invFun w := ⟨e.symm w, by
    have := e.symm.monotone w.2
    rwa [e.symm_apply_apply] at this⟩
  left_inv w := Subtype.ext (e.symm_apply_apply _)
  right_inv w := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

/-- A lower set of a lower interval is the lower interval of the ambient poset. -/
def iicIic {P : Type*} [Preorder P] {x : P} (w : Set.Iic x) :
    Set.Iic w ≃o Set.Iic (w : P) where
  toFun v := ⟨v.1.1, v.2⟩
  invFun u := ⟨⟨u.1, u.2.trans w.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Admissible non-unit multisets below `x`: the non-unit model of `[0̂, x]`. -/
def NM {s : Multiset α} (x : MultisetPartition s) (N : Multiset (Multiset α)) : Prop :=
  (∀ D ∈ N, 2 ≤ D.card) ∧ Pack N (nonunit x.blocks)

/-- The map on lower intervals induced by a map on non-unit models. -/
noncomputable def nmMap [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (F : Multiset (Multiset α) → Multiset (Multiset β)) (hF : ∀ N, NM x N → NM y (F N))
    (z : Set.Iic x) : Set.Iic y :=
  ⟨ofNonunit s' (F (nonunit z.1.blocks)) (hF _ (nm_nonunit z)).1
      ((hF _ (nm_nonunit z)).2.sum_le.trans (nonunit_sum_le y)), by
    apply Set.mem_Iic.mpr
    rw [le_iff_pack, nonunit_ofNonunit]
    exact (hF _ (nm_nonunit z)).2⟩

/-- Packing into a list of blocks, one block at a time (a decidable form of `Pack`). -/
def PackL [DecidableEq α] (Z : Multiset (Multiset α)) : List (Multiset α) → Prop
  | [] => Z = 0
  | E :: l => ∃ G ∈ Z.powerset, G.sum ≤ E ∧ PackL (Z - G) l

def decPackL [DecidableEq α] :
    ∀ (l : List (Multiset α)) (Z : Multiset (Multiset α)), Decidable (PackL Z l)
  | [], Z => inferInstanceAs (Decidable (Z = 0))
  | E :: l, Z =>
    haveI : DecidablePred (fun G : Multiset (Multiset α) => G.sum ≤ E ∧ PackL (Z - G) l) :=
      fun G => haveI := decPackL l (Z - G); inferInstance
    Multiset.decidableExistsMultiset

/-- The local switch of rule R2: a single block `D` with `u`-degree `≥ 3` becomes `{u², D/u}`, a pair
`{u², E}` with total `u`-degree `≥ 4` becomes `{u E}`. -/
def sig [DecidableEq α] (u : α) (H : Multiset (Multiset α)) : Multiset (Multiset α) :=
  if H.card = 1 ∧ 3 ≤ H.sum.count u then {{u, u}, H.sum.erase u}
  else if H.card = 2 ∧ ({u, u} : Multiset α) ∈ H ∧ 4 ≤ H.sum.count u then {H.sum.erase u}
  else H

/-- The top block `u^k v^e`. -/
def tb (u v : α) (k e : ℕ) : Multiset α := Multiset.replicate k u + Multiset.replicate e v

/-- The candidate high parts (at most two blocks of `u`-degree `≥ 2` below `tb`). -/
def candHi (k e : ℕ) : Multiset (Multiset (Multiset (Fin 2))) :=
  let P : Multiset (Multiset (Fin 2)) :=
    ((tb (0 : Fin 2) 1 k e).powerset.filter (fun D => 2 ≤ D.count 0)).dedup
  (({0} : Multiset (Multiset (Multiset (Fin 2)))) +
    P.map (fun D => ({D} : Multiset (Multiset (Fin 2)))) +
    (P ×ˢ P).map (fun p : Multiset (Fin 2) × Multiset (Fin 2) =>
      ({p.1, p.2} : Multiset (Multiset (Fin 2))))).dedup

def candX (k e : ℕ) : Multiset (Multiset (Multiset (Fin 2))) :=
  (candHi k e).filter (fun H => Pack H {tb (0 : Fin 2) 1 k e})

def candY (k e : ℕ) : Multiset (Multiset (Multiset (Fin 2))) :=
  (candHi k e).filter (fun H => Pack H {{0, 0}, tb (0 : Fin 2) 1 (k - 1) e})

/-- The finite part of rule R2 (the elementary isomorphisms of ANS-259, made uniform). -/
def R2Finite (k e : ℕ) : Prop :=
  sig 0 {tb (0 : Fin 2) 1 k e} = {{0, 0}, tb 0 1 (k - 1) e} ∧
  ∀ C ∈ [candX k e, candY k e], ∀ H ∈ C,
    (sig 0 (sig 0 H) = H ∧ ∀ D ∈ sig 0 H, 2 ≤ D.count 0 ∧ D ≤ tb 0 1 k e) ∧
    ∀ H' ∈ C, (∀ j ∈ [0, 1], (Pack (H + Multiset.replicate j {0, 1}) H' ↔
      Pack (sig 0 H + Multiset.replicate j {0, 1}) (sig 0 H'))) ∧
      ¬ Pack (H + Multiset.replicate 2 {0, 1}) H' ∧
      ¬ Pack (sig 0 H + Multiset.replicate 2 {0, 1}) (sig 0 H')

def g2 (u v : α) : Fin 2 → α := fun i => if i = 0 then u else v

def h2 [DecidableEq α] (u : α) : α → Fin 2 := fun a => if a = u then 0 else 1

/-- The domains of the switch: high parts below `x` (`W = {u^k v^e}`) or below `y`
(`W = {u², u^{k-1} v^e}`). -/
def DomR2 [DecidableEq α] (u v : α) (k e : ℕ) (W H : Multiset (Multiset α)) : Prop :=
  (∀ D ∈ H, 2 ≤ D.count u ∧ D ≤ tb u v k e) ∧ Pack H W

/-- The isomorphism of rule R2 on non-unit models: switch the high part (`u`-degree `≥ 2`), keep
the rest. -/
def phiR2 (u : α) (N : Multiset (Multiset α)) : Multiset (Multiset α) :=
  sig u (N.filter (fun D => 2 ≤ D.count u)) + N.filter (fun D => ¬ 2 ≤ D.count u)

/-- **Rule R3G of ANS-263** (group swap): `x = S + R`, `y = sw(S) + R`, where the colours `u, v` are
swapped in every block of `S` simultaneously. If the non-unit monomials dividing a block of `S` and a
block of `R` are the same before and after the swap (`hS`) and are invariant under the swap
(`hinv`), then `[0̂,x] ≅ [0̂,y]`, induced by `ψ` = swap on `M(S)`, identity on `M(R)`. -/
theorem ruleR3G {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s')
    (u v : α) (S R : Multiset (Multiset α))
    (hx : x.blocks = S + R) (hy : y.blocks = S.map (sw u v) + R)
    (hS : ∀ D, 2 ≤ D.card → DivSome R D → (DivSome S D ↔ DivSome (S.map (sw u v)) D))
    (hinv : ∀ D, 2 ≤ D.card → DivSome R D → DivSome S D → sw u v D = D) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks =
      (nonunit z.1.blocks).map (fun D => if DivSome S D then sw u v D else D) := by

/-- **ANS-263, proposition 1 (i)** (from R3G and theorem I, not by enumeration):
`[0̂, {c², b²c², ac, abc}] ≅ [0̂, {c², b²c², ab, abc}]`. -/
theorem cex_iso : Nonempty (Set.Iic cexX ≃o Set.Iic cexY) := by

/-- Every rule step keeps `CexOrb` (in both directions). -/
theorem ruleStep_cexOrb {Z W : Multiset (Multiset ℕ)} (h : RuleStep Z W) :
    CexOrb Z ↔ CexOrb W := by

theorem cexOrb_cexx : CexOrb cexx := ⟨2, 1, 0, by decide, by decide, by decide, by decide⟩

theorem not_cexOrb_cexy : ¬ CexOrb cexy := by

theorem not_cexOrb_cexy : ¬ CexOrb cexy := by

/-- **ANS-263, proposition 1 (ii)**: `x = {c², b²c², ac, abc}` and `y = {c², b²c², ab, abc}` are not
connected by renamings of colours and the rules I₃, R3, R2 and the product rule (applied to
components, in both directions). Together with `cex_iso`, conjecture A′ of ANS-259 is false. -/
theorem cex_not_ruleEquiv : ¬ Relation.EqvGen RuleStep cexx cexy := by

/-- Every element of `M(x)` lies below a maximal block. -/
theorem exists_maxBlock {s : Multiset α} (x : MultisetPartition s) {T : Multiset α}
    (hT : InM x T) : ∃ B, IsMaxBlock x B ∧ T ≤ B := by

/-- (i) ⇒ (ii) at one block: the sum condition gives a local isomorphism. -/
theorem localIso_of_condA [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E)
    (ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T))
    {B : Multiset α} (hBx : B ∈ x.blocks) (hB2 : 2 ≤ B.card) : LocalIso ψ B := by

/-- (ii) ⇒ (i) at one block: a local isomorphism gives the sum condition on `M(B)`. -/
theorem condA_of_localIso [DecidableEq α] [DecidableEq β] (ψ : Multiset α → Multiset β)
    {B : Multiset α} (hinj : Set.InjOn ψ {D | 2 ≤ D.card ∧ D ≤ B}) (h : LocalIso ψ B) :
    ∀ T, 2 ≤ T.card → T ≤ B → ∀ G : Multiset (Multiset α), (∀ D ∈ G, 2 ≤ D.card ∧ D ≤ B) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := by

/-- **Theorem G of ANS-263**: for a bijection `ψ : M(x) → M(y)` with inverse `φ`, the sum condition
(a) of theorem I holds iff `ψ` is a local isomorphism `V_B ≅ V_{ψ B}` on every maximal non-unit
block `B` of `x`, and `φ` is one on every maximal non-unit block of `y`. -/
theorem theoremG [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
    (hψ : ∀ D, InM x D → InM y (ψ D)) (hφ : ∀ E, InM y E → InM x (φ E))
    (hφψ : ∀ D, InM x D → φ (ψ D) = D) (hψφ : ∀ E, InM y E → ψ (φ E) = E) :
    (∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ↔
    ((∀ B, IsMaxBlock x B → 2 ≤ B.card → LocalIso ψ B) ∧
      (∀ B, IsMaxBlock y B → 2 ≤ B.card → LocalIso φ B)) := by

/-- The lower interval of a simple element is `V_G` for its non-unit block `G`. -/
theorem iic_simple_iso [DecidableEq α] {s : Multiset α} (z : MultisetPartition s) {G : Multiset α}
    (hG : 2 ≤ G.card) (hz : nonunit z.blocks = {G}) :
    Nonempty (Set.Iic z ≃o MultisetPartition G) := by

/-- **Theorem C, inductive step for two colours** (ANS-261): let `B` have two different colours and
`|B| ≥ 4`. Assume (induction hypothesis) that for each colour `q` of `B` no element of `V_s` with
two non-unit blocks has lower interval `≅ V_{B/q}`, and (shape recovery) that `V_G ≅ V_{B/q}`
implies `|G| = |B/q|`. Then `V_B` is not isomorphic to the lower interval of an element of `V_s`
with two non-unit blocks. -/
theorem theoremC_step [DecidableEq α] {s B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B) (hq2 : q2 ∈ B)
    (hq : q1 ≠ q2) (hB4 : 4 ≤ B.card) (x : MultisetPartition s) (hx : IsMulti x)
    (hind : ∀ q ∈ B, ∀ w : MultisetPartition s, IsMulti w →
      (Set.Iic w ≃o MultisetPartition (B.erase q)) → False)
    (hshape : ∀ q ∈ B, ∀ G : Multiset α, 2 ≤ G.card →
      (MultisetPartition G ≃o MultisetPartition (B.erase q)) → G.card = (B.erase q).card)
    (Φ : MultisetPartition B ≃o Set.Iic x) : False := by

/-- An isomorphism of the non-unit models (bijective, preserving packings both ways) induces an
isomorphism of the lower intervals. -/
theorem iic_iso_of_nm [DecidableEq α] [DecidableEq β] {s : Multiset α} {s' : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition s')
    (F : Multiset (Multiset α) → Multiset (Multiset β))
    (G : Multiset (Multiset β) → Multiset (Multiset α))
    (hF : ∀ N, NM x N → NM y (F N)) (hG : ∀ N, NM y N → NM x (G N))
    (hGF : ∀ N, NM x N → G (F N) = N) (hFG : ∀ N, NM y N → F (G N) = N)
    (hmono : ∀ N N', NM x N → NM x N' → Pack N N' → Pack (F N) (F N'))
    (hmono' : ∀ N N', NM y N → NM y N' → Pack N N' → Pack (G N) (G N')) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = F (nonunit z.1.blocks) := by

theorem pack_of_le [DecidableEq α] {Z Z' W : Multiset (Multiset α)} (h : Pack Z W) (hle : Z' ≤ Z) :
    Pack Z' W := by

/-- **Lemma E of ANS-259** (gluing along one shared block, packing form). Split the blocks by a
predicate `P` (the `X`-side). If every non-unit block below a `P`-block of `N'` that is not itself
a `P`-block is the shared block `σ`, and blocks below non-`P` blocks of `N'` are non-`P`, then a
packing of `N` into `N'` is a packing of the `P`-part plus `j` copies of `σ` into the `P`-part and a
packing of the rest into the rest. -/
theorem gluing_pack [DecidableEq α] (P : Multiset α → Prop) [DecidablePred P] (σ : Multiset α)
    {N N' : Multiset (Multiset α)} (hN : ∀ D ∈ N, 2 ≤ D.card)
    (hP : ∀ E ∈ N', P E → ∀ D, 2 ≤ D.card → D ≤ E → ¬ P D → D = σ)
    (hlo : ∀ E ∈ N', ¬ P E → ∀ D, D ≤ E → ¬ P D) :
    Pack N N' ↔ ∃ j, Multiset.replicate j σ ≤ N.filter (fun D => ¬ P D) ∧
      Pack (N.filter P + Multiset.replicate j σ) (N'.filter P) ∧
      Pack (N.filter (fun D => ¬ P D) - Multiset.replicate j σ) (N'.filter (fun D => ¬ P D)) := by

theorem pack_iff_packL [DecidableEq α] (l : List (Multiset α)) (Z : Multiset (Multiset α)) :
    Pack Z (l : Multiset (Multiset α)) ↔ PackL Z l := by

theorem r2Finite (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) : R2Finite k e := by

theorem sig_map [DecidableEq α] {g : Fin 2 → α} (hg : Function.Injective g)
    (H₀ : Multiset (Multiset (Fin 2))) :
    sig (g 0) (H₀.map (Multiset.map g)) = (sig 0 H₀).map (Multiset.map g) := by

/-- The local part of rule R2 at the level of `u, v`. -/
theorem r2_local [DecidableEq α] {u v : α} (huv : u ≠ v) {k e : ℕ} (hk : k = 3 ∨ k = 4)
    (he : e ≤ 1) {W : Multiset (Multiset α)}
    (hW : W = {tb u v k e} ∨ W = {{u, u}, tb u v (k - 1) e}) :
    (∀ H, DomR2 u v k e W H →
      sig u (sig u H) = H ∧ ∀ D ∈ sig u H, 2 ≤ D.count u ∧ D ≤ tb u v k e) ∧
    (∀ H H', DomR2 u v k e W H → DomR2 u v k e W H' → ∀ j,
      (Pack (H + Multiset.replicate j {u, v}) H' ↔
        Pack (sig u H + Multiset.replicate j {u, v}) (sig u H'))) := by

theorem eq_uv_of_le_tb {u v : α} (huv : u ≠ v) {k e : ℕ} (he : e ≤ 1) {D : Multiset α}
    (hD : D ≤ tb u v k e) (h2 : 2 ≤ D.card) (hu : D.count u ≤ 1) : D = {u, v} := by

/-- Lemma E for rule R2: the shared block is `uv`. -/
theorem key_r2 {u v : α} (huv : u ≠ v) {k e : ℕ} (he : e ≤ 1) {N N' : Multiset (Multiset α)}
    (hN : ∀ D ∈ N, 2 ≤ D.card) (hN' : ∀ E ∈ N', 2 ≤ E.count u → E ≤ tb u v k e) :
    Pack N N' ↔ ∃ j, Multiset.replicate j {u, v} ≤ N.filter (fun D => ¬ 2 ≤ D.count u) ∧
      Pack (N.filter (fun D => 2 ≤ D.count u) + Multiset.replicate j {u, v})
        (N'.filter (fun D => 2 ≤ D.count u)) ∧
      Pack (N.filter (fun D => ¬ 2 ≤ D.count u) - Multiset.replicate j {u, v})
        (N'.filter (fun D => ¬ 2 ≤ D.count u)) := by

theorem sig_tb {u v : α} (huv : u ≠ v) {k e : ℕ} (hk : 3 ≤ k) :
    sig u {tb u v k e} = {{u, u}, tb u v (k - 1) e} := by

/-- **Rule R2 of ANS-259**: for `T = u^k v^e` (`k ∈ {3, 4}`, `e ≤ 1`, `v ≠ u`) and a context `R`
whose blocks all have `u`-degree `≤ 1`, `[0̂, {T} + R] ≅ [0̂, {u², T/u} + R]`. The isomorphism acts on
non-unit blocks by `phiR2` (the elementary switch on the blocks of `u`-degree `≥ 2`, the identity
on the others), glued along the shared block `uv` (lemma E). -/
theorem ruleR2 {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s') (u v : α)
    (huv : u ≠ v) (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) (R : Multiset (Multiset α))
    (hR : ∀ C ∈ R, C.count u ≤ 1)
    (hx : x.blocks = tb u v k e ::ₘ R) (hy : y.blocks = {u, u} ::ₘ tb u v (k - 1) e ::ₘ R) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = phiR2 u (nonunit z.1.blocks) := by
```

## `ClassificationBase.lean` — Theorem C up to a finite base

Self-contained (8,456 lines). 407 of its 470 declarations are copied verbatim from `Automorphisms8.lean` (the 186 declarations needed for the reconstruction of shapes), `IntervalRigidity.lean` and `IntervalGluing.lean` (checked mechanically by the author of the file); 63 are new. It is meant as the base module for a formalization of the classification of isomorphic lower intervals (`../papers/intervals/`), which is finished in `ClassificationTheorem.lean`.

* `shape_eq_of_iso`: if V_B ≅ V_B′ and |B| ≥ 3, then B and B′ have the same shape.
* `theoremC_of_base`: if no element with two or more non-unit blocks has a lower interval isomorphic to V_B for the eight shapes (2,2), (2,1,1), (3,2), (3,1,1), (5), (5,1), (4,2), (4,1,1), then the same holds for every B whose shape is not (2,1), (3), (4), (3,1), (4,1). **The eight cases are a hypothesis of the theorem**, not proved here (on paper they are finite computations, `../papers/intervals/`, Section 4). `theoremC_card_ge_six_of_base` is the case |B| ≥ 6.
* The one-colour step uses numbers of coatoms and of lower covers (`monoExcluded_odd`, `monoExcluded_even`) instead of the inequality for partition numbers used on paper.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 15 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 11.8 s, 3.7 GB. To use it as a module outside a Lake package: `lean -R <dir> -o <dir>/ClassificationBase.olean <dir>/ClassificationBase.lean` inside `lake env`, then add `<dir>` to `LEAN_PATH`.

Statements of the new declarations (definitions in full, theorems up to `:=`):

```lean
-- New declarations of ShapeC.lean (namespace OMA.S_oeis_a369713), verbatim.
-- Definitions and instances in full; theorems up to and including `:=`.

/-- The shape of `B`: the multiset of the multiplicities of its colours. -/
def shape [DecidableEq α] (B : Multiset α) : Multiset ℕ := B.dedup.map (fun a => B.count a)

theorem dedup_map_of_injOn [DecidableEq α] [DecidableEq β] (f : α → β) (s : Multiset α)
    (hf : Set.InjOn f {x | x ∈ s}) : (s.map f).dedup = s.dedup.map f := by

theorem expMultiset_eq_shape [DecidableEq α] (B : Multiset α) (ι : α → ℕ)
    (hι : Set.InjOn ι {a | a ∈ B}) (n : ℕ) (hn : (n.primeFactorsList : Multiset ℕ) = B.map ι) :
    expMultiset n = shape B := by

theorem card_eq_sum_shape [DecidableEq α] (B : Multiset α) : (shape B).sum = B.card := by

/-- **Shape recovery** (theorem 1.2 of paper 4, in the form of `Automorphisms8.lean`): if
`V_B ≅ V_{B'}` and `|B| ≥ 3`, then `B` and `B'` have the same shape. -/
theorem shape_eq_of_iso [DecidableEq α] [DecidableEq β] (B : Multiset α) (B' : Multiset β)
    (h3 : 3 ≤ B.card) (e : MultisetPartition B ≃o MultisetPartition B') : shape B = shape B' := by

/-- No element with two non-unit blocks has lower interval `≅ V_B`. -/
def NoMulti (β : Type*) (B : Multiset α) : Prop :=
  ∀ (s : Multiset β) (x : MultisetPartition s), IsMulti x →
    (Set.Iic x ≃o MultisetPartition B) → False

theorem card_dedup_replicate_le [DecidableEq α] (u : α) (m : ℕ) :
    (Multiset.replicate m u).dedup.card ≤ 1 := by

theorem eq_replicate_of_card_dedup [DecidableEq α] {G : Multiset α} (h : G.dedup.card ≤ 1)
    {g : α} (hg : g ∈ G) : G = Multiset.replicate G.card g := by

/-- A multiset with the shape of `u^m` is a power of one colour. -/
theorem eq_replicate_of_shape [DecidableEq α] [DecidableEq β] (u : α) {m : ℕ} (hm : 1 ≤ m)
    {G : Multiset β} (h : shape (Multiset.replicate m u) = shape G) :
    ∃ g, G = Multiset.replicate m g := by

/-- An order isomorphism `[0̂, x] ≅ V_B` sends `0̂` to `0̂`. -/
theorem iso_botP {s : Multiset β} {x : MultisetPartition s} {B : Multiset α}
    (Φ : Set.Iic x ≃o MultisetPartition B) : Φ ⟨botP s, botP_le x⟩ = botP B := by

/-- `a` is an atom above the given bottom `b`. -/
def IsAtomAbove {P : Type*} [PartialOrder P] (b a : P) : Prop := a ≠ b ∧ ∀ z ≤ a, z = b ∨ z = a

theorem isAtomAbove_map {P Q : Type*} [PartialOrder P] [PartialOrder Q] (Φ : P ≃o Q) {b a : P}
    (h : IsAtomAbove b a) : IsAtomAbove (Φ b) (Φ a) := by

theorem pack_single_of_le [DecidableEq α] {D E : Multiset α} {W : Multiset (Multiset α)}
    (hE : E ∈ W) (hDE : D ≤ E) : Pack {D} W := by

theorem nonunit_botP (t : Multiset α) : nonunit (botP t).blocks = 0 := by

/-- An element whose only non-unit block has two elements is an atom. -/
theorem isAtomAbove_of_single [DecidableEq α] {s : Multiset α} (z : MultisetPartition s)
    {D : Multiset α} (hD : D.card = 2) (hz : nonunit z.blocks = {D}) :
    IsAtomAbove (botP s) z := by

/-- In `V(u^n)` all atoms are equal (to `{u²}`). -/
theorem atom_replicate [DecidableEq α] (u : α) (n : ℕ) (z : MultisetPartition (Multiset.replicate n u))
    (hz : IsAtomAbove (botP _) z) : nonunit z.blocks = {{u, u}} := by

theorem card_erase_add_one' [DecidableEq α] {B : Multiset α} {q : α} (hq : q ∈ B) :
    (B.erase q).card + 1 = B.card := by

/-- The image of the singleton coatom `{q, B/q}` under `V_B ≅ [0̂, x]` (`x` with two non-unit
blocks) when `B/q` is not the lower interval of an element with two non-unit blocks: it is a simple
lower cover of `x`, obtained by splitting a block `D` of degree 2, and `V_G ≅ V_{B/q}` for its
non-unit block `G`. -/
theorem coatom_image [DecidableEq α] [DecidableEq β] {B : Multiset α} {q : α} (hq : q ∈ B)
    (hB3 : 3 ≤ B.card) {s : Multiset β} (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : MultisetPartition B ≃o Set.Iic x) (hnm : NoMulti β (B.erase q)) :
    ∃ D G R, D.card = 2 ∧ 2 ≤ G.card ∧ (∀ C ∈ R, C.card = 1) ∧ x.blocks = D ::ₘ G ::ₘ R ∧
      (Φ (coatomSplit B q hq (by omega))).1.blocks = singletons D + G ::ₘ R ∧
      IsSimple (Φ (coatomSplit B q hq (by omega))).1 ∧
      (Φ (coatomSplit B q hq (by omega))).1 ⋖ x ∧
      Nonempty (MultisetPartition (B.erase q) ≃o MultisetPartition G) := by

/-- **Theorem C, step for two colours** (ANS-261): if `|B| ≥ 4` and two different colours
`q₁, q₂` of `B` have `NoMulti (B/qᵢ)`, then `NoMulti B`. No shape hypothesis is needed. -/
theorem noMulti_two_colours [DecidableEq α] [DecidableEq β] {B : Multiset α} {q1 q2 : α}
    (hq1 : q1 ∈ B) (hq2 : q2 ∈ B) (hq : q1 ≠ q2) (hB4 : 4 ≤ B.card)
    (h1 : NoMulti β (B.erase q1)) (h2 : NoMulti β (B.erase q2)) : NoMulti β B := by

/-- The exceptional partner of `V(u^n)`: `x̄ = {w², w^{n-1}}` (ANS-261, the case `D = w²`). -/
def MonoExcluded (β : Type*) (α : Type*) (n : ℕ) : Prop :=
  ∀ (u : α) (s : Multiset β) (x : MultisetPartition s) (g : β),
    nonunit x.blocks = {{g, g}, Multiset.replicate (n - 1) g} →
    (Set.Iic x ≃o MultisetPartition (Multiset.replicate n u)) → False

/-- **Theorem C, step for one colour** (ANS-261): if `NoMulti (u^{n-1})` (`n ≥ 5`), then
`V(u^n)` is not the lower interval of an element with two non-unit blocks, except possibly for
`x̄ = {w², w^{n-1}}`. In the other case `x̄ = {D, w^{n-1}}` with `D ∤ w^{n-1}`, the interval has two
atoms while `V(u^n)` has one. -/
theorem noMulti_one_colour [DecidableEq α] [DecidableEq β] (u : α) {n : ℕ} (hn : 5 ≤ n)
    (hIH : NoMulti β (Multiset.replicate (n - 1) u)) (hmono : MonoExcluded β α n) :
    NoMulti β (Multiset.replicate n u) := by

/-- **Theorem C for `|B| ≥ 6`** (ANS-261), from the case `|B| = 6` and the exceptional partners
`{w², w^{n-1}}` of `V(u^n)`, `n ≥ 7`: no element with two non-unit blocks has a lower interval
`≅ V_B` with `|B| ≥ 6`. -/
theorem noMulti_of_ge_six [DecidableEq α] [DecidableEq β]
    (h6 : ∀ B : Multiset α, B.card = 6 → NoMulti β B)
    (hmono : ∀ n, 7 ≤ n → MonoExcluded β α n) :
    ∀ B : Multiset α, 6 ≤ B.card → NoMulti β B := by

/-- In `V_B` with `|B| ≤ 2` there is only one element besides `0̂`. -/
theorem eq_of_ne_botP_card_le_two [DecidableEq α] {B : Multiset α} (hB : B.card ≤ 2)
    (P : MultisetPartition B) (hP : P ≠ botP B) : P.blocks = {B} := by

/-- **Theorem C, `|B| ≤ 2`**: `V_B` is a chain of length `≤ 1`. -/
theorem noMulti_card_le_two [DecidableEq α] [DecidableEq β] {B : Multiset α} (hB : B.card ≤ 2) :
    NoMulti β B := by

theorem coatomSplit_ne [DecidableEq α] {B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B) (hq2 : q2 ∈ B)
    (hq : q1 ≠ q2) (hB3 : 3 ≤ B.card) :
    coatomSplit B q1 hq1 (by omega) ≠ coatomSplit B q2 hq2 (by omega) := by

/-- **Theorem C, shape `(1,1,1)`**: three different colours give three different simple lower
covers of `x`, but `x` (with exactly two non-unit blocks) has at most two. -/
theorem noMulti_three_colours [DecidableEq α] [DecidableEq β] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : NoMulti β ({a, b, c} : Multiset α) := by

theorem shape_eq_cons [DecidableEq α] {B : Multiset α} {q : α} (hq : q ∈ B) :
    shape B = B.count q ::ₘ (B.dedup.erase q).map (fun a => B.count a) := by

/-- Removing one element of colour `q` lowers the multiplicity of `q` by one. -/
theorem shape_erase [DecidableEq α] {B : Multiset α} {q : α} (hq : q ∈ B) :
    shape (B.erase q) = (shape B).erase (B.count q) +
      (if 2 ≤ B.count q then {B.count q - 1} else 0) := by

/-- The shapes allowed by theorem C (the set `X'`). -/
def XS : Multiset (Multiset ℕ) := {{2, 1}, {3}, {4}, {3, 1}, {4, 1}}

/-- The shapes left to the finite base of theorem C (ANS-261: base `|B| ≤ 6`; the shape `(6)` is
reduced to `(5)` here). -/
def HardS : Multiset (Multiset ℕ) :=
  {{2, 2}, {2, 1, 1}, {3, 2}, {3, 1, 1}, {5}, {5, 1}, {4, 2}, {4, 1, 1}}

/-- The shape after removing one element of a colour of multiplicity `c`. -/
def decS (l : Multiset ℕ) (c : ℕ) : Multiset ℕ := l.erase c + (if 2 ≤ c then {c - 1} else 0)

/-- Two colours (counted with multiplicity in the shape) whose removal leaves a shape outside
`X'`. -/
def GoodS (l : Multiset ℕ) : Prop := 2 ≤ (l.filter (fun c => decS l c ∉ XS)).card

instance (l : Multiset ℕ) : Decidable (GoodS l) := inferInstanceAs (Decidable (2 ≤ _))

/-- The shapes of total `≤ 6` written by multiplicities. -/
def shapeOf (m1 m2 m3 m4 m5 m6 : ℕ) : Multiset ℕ :=
  Multiset.replicate m1 1 + Multiset.replicate m2 2 + Multiset.replicate m3 3 +
    Multiset.replicate m4 4 + Multiset.replicate m5 5 + Multiset.replicate m6 6

/-- The finite statement checked for each shape of total `≤ 6`. -/
def SmallOK (l : Multiset ℕ) : Prop :=
  (l.sum = 3 → l ∉ XS → l = {1, 1, 1}) ∧
    (4 ≤ l.sum → l.sum ≤ 6 → l ∉ XS → l ∉ HardS → 2 ≤ l.card → GoodS l)

instance (l : Multiset ℕ) : Decidable (SmallOK l) := by unfold SmallOK; infer_instance

/-- The finite part of the reduction (partitions of `3, …, 6`). -/
theorem shapes_small : ∀ m1 < 7, ∀ m2 < 4, ∀ m3 < 3, ∀ m4 < 2, ∀ m5 < 2, ∀ m6 < 2,
    SmallOK (shapeOf m1 m2 m3 m4 m5 m6) := by

theorem count_mul_le_sum (l : Multiset ℕ) (i : ℕ) : l.count i * i ≤ l.sum := by

theorem eq_shapeOf (l : Multiset ℕ) (h1 : ∀ a ∈ l, 1 ≤ a ∧ a ≤ 6) :
    l = shapeOf (l.count 1) (l.count 2) (l.count 3) (l.count 4) (l.count 5) (l.count 6) := by

theorem shapes_small' (l : Multiset ℕ) (hb : ∀ a ∈ l, 1 ≤ a ∧ a ≤ 6) (hs : l.sum ≤ 6) :
    (l.sum = 3 → l ∉ XS → l = {1, 1, 1}) ∧
    (4 ≤ l.sum → l ∉ XS → l ∉ HardS → 2 ≤ l.card → GoodS l) := by

theorem mem_shape [DecidableEq α] {B : Multiset α} {c : ℕ} (hc : c ∈ shape B) :
    ∃ a ∈ B, B.count a = c := by

theorem shape_bounds [DecidableEq α] (B : Multiset α) : ∀ c ∈ shape B, 1 ≤ c ∧ c ≤ B.card := by

theorem sum_decS {l : Multiset ℕ} {c : ℕ} (hc : c ∈ l) (h1 : 1 ≤ c) : (decS l c).sum + 1 = l.sum := by

theorem xs_sum : ∀ X ∈ XS, X.sum ≤ 5 := by

/-- Two colours with removal outside `X'` give two different colours of `B`. -/
theorem colours_of_good [DecidableEq α] {B : Multiset α} (h : GoodS (shape B)) :
    ∃ q1 ∈ B, ∃ q2 ∈ B, q1 ≠ q2 ∧ shape (B.erase q1) ∉ XS ∧ shape (B.erase q2) ∉ XS := by

theorem two_le_card_shape [DecidableEq α] {B : Multiset α} {q1 q2 : α} (hq1 : q1 ∈ B)
    (hq2 : q2 ∈ B) (hq : q1 ≠ q2) : 2 ≤ (shape B).card := by

theorem shape_replicate' [DecidableEq α] (u : α) {n : ℕ} (hn : 1 ≤ n) :
    shape (Multiset.replicate n u) = {n} := by

/-- **Theorem C of ANS-261, reduced to its finite base.** Every `V_B` whose shape is not in
`X' = {(2,1), (3), (4), (3,1), (4,1)}` is not the lower interval of an element with two non-unit
blocks, provided this holds for the eight shapes of `HardS` (the base, ANS-261) and the
exceptional partners `{w², w^{n-1}}` of `V(u^n)` are excluded for `n ≥ 6`. The cases `|B| ≤ 3`,
the shapes `(1,1,1,1)`, `(2,2,1)`, `(2,1,1,1)`, `(1⁵)`, all shapes of size 6, and all `|B| ≥ 7`,
are reduced here. -/
theorem theoremC_reduction [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B)
    (hmono : ∀ n, 6 ≤ n → MonoExcluded β α n) :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B := by

/-- **Theorem C, `|B| ≥ 6`** (the form asked for), from the same base: for `|B| ≥ 6`, `V_B` is
never the lower interval of an element with two non-unit blocks. -/
theorem theoremC_card_ge_six [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B)
    (hmono : ∀ n, 6 ≤ n → MonoExcluded β α n) (B : Multiset α) (hB : 6 ≤ B.card) :
    NoMulti β B := by

theorem eq_replicate_of_le_replicate {u : α} {n : ℕ} {P : Multiset α}
    (h : P ≤ Multiset.replicate n u) : P = Multiset.replicate P.card u :=

/-- The coatoms of `V(u^n)`: `{u^k, u^{n-k}}` with `1 ≤ k ≤ n/2`. -/
theorem coatom_replicate [DecidableEq α] (u : α) {n : ℕ} (h0 : Multiset.replicate n u ≠ 0)
    (z : MultisetPartition (Multiset.replicate n u)) (hz : z ⋖ oneBlock _ h0) :
    ∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧
      z.blocks = Multiset.replicate k u ::ₘ Multiset.replicate (n - k) u ::ₘ 0 := by

theorem iso_top {s : Multiset β} {x : MultisetPartition s} {B : Multiset α} (hB : B ≠ 0)
    (Φ : Set.Iic x ≃o MultisetPartition B) :
    Φ ⟨x, Set.mem_Iic.mpr le_rfl⟩ = oneBlock B hB := by

/-- **The exceptional partner for odd `n`** (coatom count): `↓{w², w^{n-1}}` has
`1 + (n-1)/2` coatoms, `V(u^n)` has `(n-1)/2`. -/
theorem monoExcluded_odd [DecidableEq α] [DecidableEq β] {n : ℕ} (hn : 7 ≤ n) (hodd : n % 2 = 1) :
    MonoExcluded β α n := by

/-- **Theorem C, reduced to its finite base and the even exceptional partners.** -/
theorem theoremC_reduction_even [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B)
    (hmono : ∀ n, 6 ≤ n → n % 2 = 0 → MonoExcluded β α n) :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B := by

theorem pair_cancel {a b a' b' : ℕ} {X : Multiset ℕ} (h : a ::ₘ b ::ₘ X = a' ::ₘ b' ::ₘ X) :
    (a ::ₘ b ::ₘ 0 : Multiset ℕ) = a' ::ₘ b' ::ₘ 0 := by

theorem eq_of_pair_eq {a b a' b' : ℕ} (h : (a ::ₘ b ::ₘ 0 : Multiset ℕ) = a' ::ₘ b' ::ₘ 0)
    (hab : a ≤ b) (hab' : a' ≤ b') : a = a' := by

/-- Splitting the block `w^q` of `w` into `w^{c+1}, w^{q-c-1}` gives lower covers of `w`. -/
theorem split_family [DecidableEq β] {s : Multiset β} (g : β) (w : MultisetPartition s) (q : ℕ)
    (T : Multiset (Multiset β)) (hw : w.blocks = Multiset.replicate q g ::ₘ T) (hq : 2 ≤ q) :
    ∃ f : ℕ → MultisetPartition s, ∀ c, 2 * (c + 1) ≤ q → f c ⋖ w ∧
      (f c).blocks.map Multiset.card = (c + 1) ::ₘ (q - (c + 1)) ::ₘ T.map Multiset.card := by

/-- Splitting the block `w²` of `w`. -/
theorem split_two [DecidableEq β] {s : Multiset β} (g : β) (w : MultisetPartition s) (q : ℕ)
    (T : Multiset (Multiset β))
    (hw : w.blocks = Multiset.replicate q g ::ₘ ({g, g} : Multiset β) ::ₘ T) :
    ∃ z : MultisetPartition s, z ⋖ w ∧
      z.blocks.map Multiset.card = q ::ₘ 1 ::ₘ 1 ::ₘ T.map Multiset.card := by

/-- Pigeonhole for lower covers: an order isomorphism cannot send an element with `N` distinct
lower covers to one whose lower covers are indexed by `1, …, M` with `M < N`. -/
theorem pigeon_covers {P Q : Type*} [PartialOrder P] [PartialOrder Q] (Φ : P ≃o Q) (t : P)
    (N M : ℕ) (f : ℕ → P) (hf : ∀ c < N, f c ⋖ t)
    (hinj : ∀ c < N, ∀ d < N, f c = f d → c = d) (Rel : Q → ℕ → Prop)
    (hR : ∀ z, z ⋖ Φ t → ∃ j, 1 ≤ j ∧ j ≤ M ∧ Rel z j)
    (huniq : ∀ z z' j, Rel z j → Rel z' j → z = z') : N ≤ M := by

/-- The lower covers of `{u^m, u^m}` in `V(u^{2m})`. -/
theorem covers_sym [DecidableEq α] (u : α) (m : ℕ) (z c : MultisetPartition (Multiset.replicate (2 * m) u))
    (hc : c.blocks = Multiset.replicate m u ::ₘ Multiset.replicate m u ::ₘ 0) (hz : z ⋖ c) :
    ∃ j, 1 ≤ j ∧ j ≤ m / 2 ∧ z.blocks = Multiset.replicate j u ::ₘ
      Multiset.replicate (m - j) u ::ₘ Multiset.replicate m u ::ₘ 0 := by

/-- **The exceptional partner for even `n`**: in `V(u^{2m})` the coatom `{u^m, u^m}` has `⌊m/2⌋`
lower covers, while every coatom of `↓{w², w^{2m-1}}` has at least `⌊m/2⌋ + 1`. -/
theorem monoExcluded_even [DecidableEq α] [DecidableEq β] {n : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0) :
    MonoExcluded β α n := by

/-- **Theorem C, reduced to its finite base** (no hypothesis on the exceptional partners): every
`V_B` whose shape is not in `X'` is not the lower interval of an element with two non-unit blocks,
provided this holds for the eight shapes of `HardS` (`|B| ≤ 6`). -/
theorem theoremC_of_base [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B) :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B :=

/-- **Theorem C for `|B| ≥ 6`**, from the base `HardS` alone. -/
theorem theoremC_card_ge_six_of_base [DecidableEq α] [DecidableEq β]
    (hHard : ∀ B : Multiset α, shape B ∈ HardS → NoMulti β B) (B : Multiset α)
    (hB : 6 ≤ B.card) : NoMulti β B :=
```

## `ClassificationNormal.lean` — the normal form

1,876 lines; `import ClassificationBase` (see the previous section for how to compile modules). It formalizes Section 5 of `../papers/intervals/` (Definition 1.0′, Proposition 5.5). Rule R2 (`ruleR2`) is copied from `IntervalGluing.lean`.

* `IsNormal Z`: no block u³, u⁴, u³v, u⁴v is the only block with u-multiplicity ≥ 2, and no block u²v is isolated (shares at most one element with every other block). For the blocks u³, u⁴ no second colour is needed, so the definition is also right when there is only one colour (`not_isNormal_cube`, `not_isNormal_quartic`).
* `NStep`: one rewriting step. `nStep_iic_iso`: a step does not change the isomorphism class of the lower interval. `exists_normal`, `nStep_diamond`, `normal_unique`: every Z reaches exactly one normal form, without renaming colours.
* `normalForm`, `normalForm_idem`, `isNormal_iff_normalForm_eq`, `iic_iso_normalForm`; `normalForm_eq_paperN`: it agrees with the "simultaneous splitting" definition of the paper.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 26 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 10.5 s, 4.4 GB.

Statements (definitions in full, theorems up to `:=`):

```lean
-- Main declarations of ClassificationNormal.lean (namespace OMA.S_oeis_a369713,
-- variables {α : Type*} [DecidableEq α]). Definitions in full, theorems up to `:=`.

def tb (u v : α) (k e : ℕ) : Multiset α := Multiset.replicate k u + Multiset.replicate e v

def IsNormal (Z : Multiset (Multiset α)) : Prop :=
  (∀ (u v : α) (k e : ℕ), (k = 3 ∨ k = 4) → e ≤ 1 → (e = 0 ∨ u ≠ v) → tb u v k e ∈ Z →
    ∃ C ∈ Z.erase (tb u v k e), 2 ≤ C.count u) ∧
  (∀ u v : α, u ≠ v → ({u, u, v} : Multiset α) ∈ Z →
    ∃ C ∈ Z.erase {u, u, v}, 2 ≤ (C ∩ {u, u, v}).card)

inductive NStep : Multiset (Multiset α) → Multiset (Multiset α) → Prop
  | r2 (u v : α) (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1)
      (huv : e = 0 ∨ u ≠ v) (R : Multiset (Multiset α)) (hR : ∀ C ∈ R, C.count u ≤ 1) :
      NStep (tb u v k e ::ₘ R) ({u, u} ::ₘ tb u v (k - 1) e ::ₘ R)
  | iso (u v : α) (huv : u ≠ v) (R : Multiset (Multiset α))
      (hR : ∀ C ∈ R, (C ∩ {u, u, v}).card ≤ 1) :
      NStep ({u, u, v} ::ₘ R) ({u, u} ::ₘ {u, v} ::ₘ R)

def nMeasure (Z : Multiset (Multiset α)) : ℕ := (Z.map (fun D => D.card ^ 2)).sum

def NAt (A a1 a2 : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  (∃ (u v : α) (k e : ℕ), (k = 3 ∨ k = 4) ∧ e ≤ 1 ∧ (e = 0 ∨ u ≠ v) ∧ A = tb u v k e ∧ a1 = {u, u} ∧
    a2 = tb u v (k - 1) e ∧ ∀ C ∈ R, C.count u ≤ 1) ∨
  (∃ u v : α, u ≠ v ∧ A = {u, u, v} ∧ a1 = {u, u} ∧ a2 = {u, v} ∧
    ∀ C ∈ R, (C ∩ {u, u, v}).card ≤ 1)

def candU2 : Multiset (Multiset (Multiset (Fin 2))) :=
  let P : Multiset (Multiset (Fin 2)) :=
    ((tb (0 : Fin 2) 1 3 1).powerset.filter (fun D => 2 ≤ D.card)).dedup
  (({0} : Multiset (Multiset (Multiset (Fin 2)))) +
    P.map (fun D => ({D} : Multiset (Multiset (Fin 2)))) +
    (P ×ˢ P).map (fun p : Multiset (Fin 2) × Multiset (Fin 2) =>
      ({p.1, p.2} : Multiset (Multiset (Fin 2))))).dedup

def fU2 (N : Multiset (Multiset (Fin 2))) : Multiset (Multiset (Fin 2)) :=
  if N = {{0, 0, 1}} then {{0, 0}, {0, 1}} else N

def gU2 (N : Multiset (Multiset (Fin 2))) : Multiset (Multiset (Fin 2)) :=
  if N = {{0, 0}, {0, 1}} then {{0, 0, 1}} else N

def cXU2 : Multiset (Multiset (Multiset (Fin 2))) := candU2.filter (fun H => Pack H {{0, 0, 1}})

def cYU2 : Multiset (Multiset (Multiset (Fin 2))) :=
  candU2.filter (fun H => Pack H {{0, 0}, {0, 1}})

def U2Finite : Prop :=
  (∀ H ∈ cXU2, fU2 H ∈ cYU2 ∧ gU2 (fU2 H) = H ∧ ∀ D ∈ H, 2 ≤ D.card) ∧
  (∀ H ∈ cYU2, gU2 H ∈ cXU2 ∧ fU2 (gU2 H) = H ∧ ∀ D ∈ H, 2 ≤ D.card) ∧
  (∀ H ∈ cXU2, ∀ H' ∈ cXU2, (Pack H H' ↔ Pack (fU2 H) (fU2 H')))

noncomputable def normalForm (Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  Classical.choose (exists_normal Z)

def NR2 (A a1 a2 : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  ∃ (u v : α) (k e : ℕ), (k = 3 ∨ k = 4) ∧ e ≤ 1 ∧ (e = 0 ∨ u ≠ v) ∧ A = tb u v k e ∧ a1 = {u, u} ∧
    a2 = tb u v (k - 1) e ∧ ∀ C ∈ R, C.count u ≤ 1

def NIso (A a1 a2 : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  ∃ u v : α, u ≠ v ∧ A = {u, u, v} ∧ a1 = {u, u} ∧ a2 = {u, v} ∧
    ∀ C ∈ R, (C ∩ {u, u, v}).card ≤ 1

open Classical in
noncomputable def piecesOf (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (T : Multiset α) : Multiset (Multiset α) :=
  if h : ∃ p : Multiset α × Multiset α, ∃ R, K T p.1 p.2 R then
    {(Classical.choose h).1, (Classical.choose h).2} else {T}

open Classical in
noncomputable def phase (K : Multiset α → Multiset α → Multiset α → Multiset (Multiset α) → Prop)
    (Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  (Z.filter (fun T => ∃ a1 a2, K T a1 a2 (Z.erase T))).bind (piecesOf K) +
    Z.filter (fun T => ¬ ∃ a1 a2, K T a1 a2 (Z.erase T))

noncomputable def paperN (Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  phase NIso (phase NR2 Z)

theorem ruleR2 {s s' : Multiset α} (x : MultisetPartition s) (y : MultisetPartition s') (u v : α)
    (huv : u ≠ v) (k e : ℕ) (hk : k = 3 ∨ k = 4) (he : e ≤ 1) (R : Multiset (Multiset α))
    (hR : ∀ C ∈ R, C.count u ≤ 1)
    (hx : x.blocks = tb u v k e ::ₘ R) (hy : y.blocks = {u, u} ::ₘ tb u v (k - 1) e ::ₘ R) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = phiR2 u (nonunit z.1.blocks) :=

theorem count_tb' {u v : α} {k e : ℕ} (huv : e = 0 ∨ u ≠ v) : (tb u v k e).count u = k :=

theorem not_isNormal_cube (u : α) : ¬ IsNormal ({Multiset.replicate 3 u} : Multiset (Multiset α)) :=

theorem not_isNormal_quartic (u : α) :
    ¬ IsNormal ({Multiset.replicate 4 u} : Multiset (Multiset α)) :=

theorem iic_iso_map {β : Type*} [DecidableEq β] (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t)
    (hy : nonunit y.blocks = (nonunit x.blocks).map (Multiset.map f)) :
    Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem r2_zero_iic_iso (u v : α) (k : ℕ) (hk : k = 3 ∨ k = 4) (R : Multiset (Multiset α))
    (hR : ∀ C ∈ R, C.count u ≤ 1) {s t : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition t) (hx : nonunit x.blocks = tb u v k 0 ::ₘ R)
    (hy : nonunit y.blocks = {u, u} ::ₘ tb u v (k - 1) 0 ::ₘ R) :
    Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem isNormal_iff_no_step (Z : Multiset (Multiset α)) :
    IsNormal Z ↔ ∀ Z', ¬ NStep Z Z' :=

theorem nStep_measure {Z Z' : Multiset (Multiset α)} (h : NStep Z Z') :
    nMeasure Z' < nMeasure Z :=

theorem exists_normal (Z : Multiset (Multiset α)) :
    ∃ Z', Relation.ReflTransGen NStep Z Z' ∧ IsNormal Z' :=

theorem nStep_two_le {Z Z' : Multiset (Multiset α)} (h : NStep Z Z')
    (hZ : ∀ D ∈ Z, 2 ≤ D.card) : ∀ D ∈ Z', 2 ≤ D.card :=

theorem nStep_diamond {Z B C : Multiset (Multiset α)} (h1 : NStep Z B) (h2 : NStep Z C) :
    ∃ D, Relation.ReflGen NStep B D ∧ Relation.ReflTransGen NStep C D :=

theorem nStep_confluent {Z B C : Multiset (Multiset α)} (hB : Relation.ReflTransGen NStep Z B)
    (hC : Relation.ReflTransGen NStep Z C) : Relation.Join (Relation.ReflTransGen NStep) B C :=

theorem normal_unique {Z B C : Multiset (Multiset α)} (hB : Relation.ReflTransGen NStep Z B)
    (hNB : IsNormal B) (hC : Relation.ReflTransGen NStep Z C) (hNC : IsNormal C) : B = C :=

theorem normalForm_spec (Z : Multiset (Multiset α)) :
    Relation.ReflTransGen NStep Z (normalForm Z) ∧ IsNormal (normalForm Z) :=

theorem normalForm_eq {Z W : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z W)
    (hW : IsNormal W) : normalForm Z = W :=

theorem isNormal_normalForm (Z : Multiset (Multiset α)) : IsNormal (normalForm Z) :=

theorem normalForm_idem (Z : Multiset (Multiset α)) :
    normalForm (normalForm Z) = normalForm Z :=

theorem isNormal_iff_normalForm_eq (Z : Multiset (Multiset α)) :
    IsNormal Z ↔ normalForm Z = Z :=

theorem normalForm_rtg {Z Z' : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z Z') :
    normalForm Z = normalForm Z' :=

theorem normalForm_step {Z Z' : Multiset (Multiset α)} (h : NStep Z Z') :
    normalForm Z = normalForm Z' :=

theorem u2Finite : U2Finite :=

theorem iic_iso_u2v {u v : α} (huv : u ≠ v) {s t : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition t) (hx : nonunit x.blocks = {{u, u, v}})
    (hy : nonunit y.blocks = {{u, u}, {u, v}}) : Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem nStep_iic_iso {Z Z' : Multiset (Multiset α)} (h : NStep Z Z') {s t : Multiset α}
    (x : MultisetPartition s) (y : MultisetPartition t) (hx : nonunit x.blocks = Z)
    (hy : nonunit y.blocks = Z') : Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem rtg_iic_iso {Z Z' : Multiset (Multiset α)} (h : Relation.ReflTransGen NStep Z Z')
    {s t : Multiset α} (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : nonunit x.blocks = Z) (hy : nonunit y.blocks = Z') :
    Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem exists_normal_iic_iso {s : Multiset α} (x : MultisetPartition s) :
    ∃ (t : Multiset α) (y : MultisetPartition t), IsNormal (nonunit y.blocks) ∧
      Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem iic_iso_normalForm {s t : Multiset α} (x : MultisetPartition s)
    (y : MultisetPartition t) (hy : nonunit y.blocks = normalForm (nonunit x.blocks)) :
    Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem paperN_rtg (Z : Multiset (Multiset α)) : Relation.ReflTransGen NStep Z (paperN Z) :=

theorem isNormal_paperN (Z : Multiset (Multiset α)) : IsNormal (paperN Z) :=

theorem normalForm_eq_paperN (Z : Multiset (Multiset α)) : normalForm Z = paperN Z :=

theorem paperN_idem (Z : Multiset (Multiset α)) : paperN (paperN Z) = paperN Z :=

theorem iic_iso_paperN {s t : Multiset α} (x : MultisetPartition s) (y : MultisetPartition t)
    (hy : nonunit y.blocks = paperN (nonunit x.blocks)) : Nonempty (Set.Iic x ≃o Set.Iic y) :=
```

## `ClassificationC.lean` — Theorem C without hypotheses

2,511 lines; `import ClassificationBase`. It proves the eight small shapes that were a hypothesis of `theoremC_of_base`.

* `theoremC`: if the shape of B is not (2,1), (3), (4), (3,1), (4,1), then V_B is not isomorphic to the lower interval of an element with two or more non-unit blocks (`NoMulti`).
* `partner_two_one`, `partner_three`, `partner_four`, `partner_31`, `partner_41`: for the five exceptional shapes, an element with two or more non-unit blocks whose lower interval is V_B must have the blocks listed in Theorem 4.1 of `../papers/intervals/`. **Only this direction is proved here**; that the listed elements do occur is proved in `ClassificationCconv.lean`.
* The paper uses an exhaustive finite computation for these small shapes; here they are excluded by structural arguments (ranks, coatoms and the elements below them).

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 15 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 7.3 s, 3.5 GB.

Main statements:

```lean
theorem hardS_noMulti [DecidableEq α] [DecidableEq β] (B : Multiset β) (hB : shape B ∈ HardS) :
    NoMulti α B :=

theorem theoremC [DecidableEq α] [DecidableEq β] :
    ∀ B : Multiset α, shape B ∉ XS → NoMulti β B :=

theorem partner_two_one [DecidableEq α] [DecidableEq β] {a b : β} (hab : a ≠ b) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition ({a, a, b} : Multiset β)) :
    ∃ E1 E2 : Multiset α, E1.card = 2 ∧ E2.card = 2 ∧ E1 ≠ E2 ∧ nonunit x.blocks = {E1, E2} :=

theorem partner_three [DecidableEq α] [DecidableEq β] (u : β) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (Multiset.replicate 3 u)) :
    ∃ E : Multiset α, E.card = 2 ∧ nonunit x.blocks = {E, E} :=

theorem partner_four [DecidableEq α] [DecidableEq β] (u : β) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (Multiset.replicate 4 u)) :
    ∃ g : α, nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 3 g} :=

theorem partner_31 [DecidableEq α] [DecidableEq β] {u v : β} (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) :
    ∃ p q : α, p ≠ q ∧ (nonunit x.blocks = {{q, q}, {p, q, q}} ∨
      nonunit x.blocks = {{p, q}, {p, q, q}}) :=

theorem partner_41 [DecidableEq α] [DecidableEq β] {u v : β} (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : IsMulti x)
    (Φ : Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) :
    ∃ p q : α, p ≠ q ∧ nonunit x.blocks = {{q, q}, {p, q, q, q}} :=
```

## `ClassificationA.lean` — Theorem A

2,716 lines; `import ClassificationC` and `import ClassificationNormal`. It formalizes Lemmas 3.3(iv), 6.2, 6.3, 6.4 and Theorem 6.5 of `../papers/intervals/`.

* `theoremA`: let x and y be in normal form and Φ an isomorphism between their lower intervals. If Φ maps a simple element (one non-unit block) to a non-simple one or conversely, this element lies in a twin pair of one of three types, (⟨u³⟩, ⟨u²,u²⟩), (⟨u²v⟩, ⟨u²,uv⟩), (⟨u⁴⟩, ⟨u³,u²⟩), and Φ maps the pair crosswise onto a twin pair of the same type.
* `lemmaP` (Lemma 6.2), `lemmaR` (Lemma 6.3), `lemmaS2` (Lemma 6.4), `twins_classify`, `twins_u3`, `twins_u2v`, `twins_u4` (Lemma 3.3(iv)).
* Differences from the paper: Lemma 6.2 is proved without the classification of automorphisms of paper 4, by induction down to eight shapes that are checked with `decide`; Theorem 6.5 does not go through Lemma 6.3; the computations for Lemma 6.4 are done with `decide`.
* The main theorem of the paper is in `ClassificationTheorem.lean`.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 23 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 47 s, 4.6 GB.

Main definitions and statements (`rk` is in `ClassificationC.lean`):

```lean
def rk {s : Multiset α} (z : MultisetPartition s) : ℕ := s.card - z.blocks.card

def IsBad {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) : Prop :=
  ¬ (IsSimple e.1 ↔ IsSimple (Φ e).1)

def Twins {s : Multiset α} (p q : MultisetPartition s) : Prop :=
  p ≠ q ∧ 2 ≤ rk p ∧ 2 ≤ rk q ∧ ∀ w, w ⋖ p ↔ w ⋖ q

def TwinOf {γ : Type*} (k : ℕ) (P Q : Multiset (Multiset γ)) : Prop :=
  (k = 0 ∧ ∃ u, P = {{u, u, u}} ∧ Q = {{u, u}, {u, u}}) ∨
  (k = 1 ∧ ∃ u v, u ≠ v ∧ P = {{u, u, v}} ∧ Q = {{u, u}, {u, v}}) ∨
  (k = 2 ∧ ∃ u, P = {{u, u, u, u}} ∧ Q = {{u, u, u}, {u, u}})

def XA : Multiset (Multiset ℕ) := {{2, 1}, {3}, {4}, {3, 1}, {4, 1}, {5}}

theorem twins_classify {s : Multiset α} {p q : MultisetPartition s} (h : Twins p q)
    (hp : IsSimple p) : ∃ u v : α,
      (nonunit p.blocks = {{u, u, u}} ∧ nonunit q.blocks = {{u, u}, {u, u}}) ∨
      (u ≠ v ∧ nonunit p.blocks = {{u, u, v}} ∧ nonunit q.blocks = {{u, u}, {u, v}}) ∨
      (nonunit p.blocks = {{u, u, u, u}} ∧ nonunit q.blocks = {{u, u, u}, {u, u}}) :=

theorem twins_u3 {s : Multiset α} {p q : MultisetPartition s} (u : α)
    (hp : nonunit p.blocks = {{u, u, u}}) (hq : nonunit q.blocks = {{u, u}, {u, u}}) :
    Twins p q :=

theorem twins_u2v {s : Multiset α} {p q : MultisetPartition s} {u v : α} (huv : u ≠ v)
    (hp : nonunit p.blocks = {{u, u, v}}) (hq : nonunit q.blocks = {{u, u}, {u, v}}) :
    Twins p q :=

theorem twins_u4 {s : Multiset α} {p q : MultisetPartition s} (u : α)
    (hp : nonunit p.blocks = {{u, u, u, u}}) (hq : nonunit q.blocks = {{u, u, u}, {u, u}}) :
    Twins p q :=

theorem lemma64_t1' (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    (nonunit z.1.blocks = {{u, u, v}} → IsSimple (Φ z).1) ∧
      (nonunit z.1.blocks = {{u, u, u, v}} →
        IsSimple (Φ z).1 ∨ ∃ a b, a ≠ b ∧ nonunit y.blocks = {{a, a, a, a, b}}) :=

theorem lemma64_t2' (u v : α) (huv : u ≠ v) {s : Multiset α}
    (x : MultisetPartition s) (hx : nonunit x.blocks = {{u, u}, {u, u, u, u, v}}) {t : Multiset β}
    (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) :
    (nonunit z.1.blocks = {{u, u, v}} → IsSimple (Φ z).1) ∧
      (nonunit z.1.blocks = {{u, u, u, u, v}} → IsSimple (Φ z).1) :=

theorem lemmaP {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) {T : Multiset α} (hT : InM x T)
    (hTX : shape T ∉ XA) (z : Set.Iic x) {D : Multiset α} (hz : nonunit z.1.blocks = {D})
    (hDT : D ≤ T) : IsSimple (Φ z).1 :=

theorem lemmaP_five {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) {D : Multiset α}
    (hz : nonunit z.1.blocks = {D}) (h5 : shape D = {5}) : IsSimple (Φ z).1 :=

theorem lemmaP_bad {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) {D : Multiset α}
    (hz : nonunit z.1.blocks = {D}) (hbad : IsBad Φ z) :
    InM x D ∧ ∀ T, InM x T → D ≤ T → shape T ∈ XA :=

theorem lemmaR {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x) {D : Multiset α}
    (he : nonunit e.1.blocks = {D}) (hz : IsMulti (Φ e).1)
    (hmin : ∀ e' : Set.Iic x, rk e'.1 < rk e.1 → ¬ IsBad Φ e') :
    (∃ u, D = {u, u, u} ∧ ∃ m : Multiset β, m.card = 2 ∧ nonunit (Φ e).1.blocks = {m, m}) ∨
    (∃ u v, u ≠ v ∧ D = {u, u, v} ∧ ∃ m1 m2 : Multiset β, m1.card = 2 ∧ m2.card = 2 ∧
      m1 ≠ m2 ∧ nonunit (Φ e).1.blocks = {m1, m2}) ∨
    (∃ u, D = {u, u, u, u} ∧ ∃ w : β, nonunit (Φ e).1.blocks = {{w, w, w}, {w, w}} ∧
      ∀ e3 : Set.Iic x, nonunit e3.1.blocks = {{u, u, u}} →
        nonunit (Φ e3).1.blocks = {{w, w, w}}) :=

theorem lemmaS2 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) :
    (∀ (e : Set.Iic x) (D : Multiset α), nonunit e.1.blocks = {D} →
      (shape D = {3, 1} ∨ shape D = {4, 1}) → ¬ IsBad Φ e) ∧
    (∀ (e : Set.Iic y) (D : Multiset β), nonunit e.1.blocks = {D} →
      (shape D = {3, 1} ∨ shape D = {4, 1}) → ¬ IsBad Φ.symm e) :=

theorem theoremA {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x)
    (hbad : IsBad Φ e) :
    ∃ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) ∧
      TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) ∧
      TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) ∧
      Twins p.1 q.1 ∧ Twins (Φ q).1 (Φ p).1 :=
```

## `ClassificationB.lean` — crossings of types (3) and (4)

946 lines; `import ClassificationA`. It formalizes Propositions 6.6 and 6.7 of `../papers/intervals/`.

* `prop66`: if Φ (between normal forms) crosses at (⟨u³⟩, ⟨u²,u²⟩), then u³ lies in a component ⟨u⁵⟩, ⟨u³,u²⟩ or ⟨u³,u³⟩. "Component" is expressed by `SplitOff`: the remaining blocks share at most one element with the blocks of K.
* `prop67`: if Φ crosses at (⟨u⁴⟩, ⟨u³,u²⟩), then u⁴ lies in a component ⟨u⁵⟩ or ⟨u⁴,u²⟩, or x has blocks u⁴ and u²c and Φ also crosses at (⟨u²c⟩, ⟨u²,uc⟩). The last case is excluded in the paper by Proposition 6.9, which is not in this file.
* The proof of `prop67` differs from the paper: it uses no colour bijection on the block C₁; it bounds the multiplicity of w in Φ⟨C₁⟩ instead, and treats all shapes of C₁ together. `NineKind` lists the nine kinds of Theorem 1.2.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 8 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 7.3 s, 3.1 GB.

```lean
def SplitOff (Z K : Multiset (Multiset α)) : Prop :=
  ∃ R : Multiset (Multiset α), Z = K + R ∧ ∀ A ∈ R, ∀ B ∈ K, (A ∩ B).card ≤ 1

def NineKind (K : Multiset (Multiset α)) : Prop :=
  (∃ u, K = {{u, u, u, u, u}}) ∨ (∃ u, K = {{u, u, u}, {u, u}}) ∨
  (∃ u, K = {{u, u, u}, {u, u, u}}) ∨ (∃ u, K = {{u, u, u, u}, {u, u}}) ∨
  (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, u}}) ∨ (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, v}}) ∨
  (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, v, v}}) ∨
  (∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ K = {{u, u, v}, {u, u, w}}) ∨
  (∃ u v, u ≠ v ∧ K = {{u, u, v}, {u, u, v}})

theorem prop66 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (p q : Set.Iic x) {u : α}
    (hp : nonunit p.1.blocks = {{u, u, u}}) (hq : nonunit q.1.blocks = {{u, u}, {u, u}})
    (hcr : TwinOf 0 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    ∃ K : Multiset (Multiset α),
      (K = {{u, u, u, u, u}} ∨ K = {{u, u, u}, {u, u}} ∨ K = {{u, u, u}, {u, u, u}}) ∧
      SplitOff (nonunit x.blocks) K :=

theorem prop67 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (p q : Set.Iic x) {u : α}
    (hp : nonunit p.1.blocks = {{u, u, u, u}}) (hq : nonunit q.1.blocks = {{u, u, u}, {u, u}})
    (hcr : TwinOf 2 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    (∃ K : Multiset (Multiset α), (K = {{u, u, u, u, u}} ∨ K = {{u, u, u, u}, {u, u}}) ∧
      SplitOff (nonunit x.blocks) K) ∨
    (∃ c, c ≠ u ∧ ({u, u, u, u} : Multiset α) ∈ nonunit x.blocks ∧
      ({u, u, c} : Multiset α) ∈ nonunit x.blocks ∧
      ∃ p' q' : Set.Iic x, nonunit p'.1.blocks = {{u, u, c}} ∧
        nonunit q'.1.blocks = {{u, u}, {u, c}} ∧
        TwinOf 1 (nonunit (Φ q').1.blocks) (nonunit (Φ p').1.blocks)) :=
```

## `ClassificationLocal2.lean` — the 23 local cases of Proposition 6.9

4,215 lines; `import ClassificationA`. It replaces the finite computation used in Proposition 6.9 of `../papers/intervals/` by Lean theorems.

* `Src01.main`, …, `Src23.main`: for each of the 23 small elements t that contain the block u²v (list below; colour 0 is u, colour 1 is v, distinct numbers are distinct colours), **every** isomorphism from ↓t onto any lower interval sends ⟨u²v⟩ to a simple element. Nothing is assumed about the target. The 23 statements are identical except for t and the number of colours; the coordinator checked by program that the list equals the list in the proof of Proposition 6.9.
* `chain_sound`: the general method. A maximal chain through ⟨u²v⟩ is followed upwards; the possible images at each level are listed and verified with `decide`, until none is left.
* **Proposition 6.9 itself (the conclusion about components) is not in this file.**

Sources t:

```
[{0, 0, 0}, {0, 0, 1}]
[{0, 0, 1}, {0, 1, 2}]
[{0, 0, 1}, {0, 0, 2, 2}]
[{0, 0, 1}, {0, 1, 1, 1}]
[{0, 0, 1}, {0, 0, 2, 3}]
[{0, 0}, {0, 0}, {0, 0, 1}]
[{0, 0}, {0, 0, 1}, {0, 1}]
[{0, 0}, {0, 0, 1}, {0, 1, 1}]
[{0, 0}, {0, 0, 1}, {0, 0, 2}]
[{0, 0}, {0, 0, 1}, {0, 0, 1}]
[{0, 0, 1}, {0, 1}, {0, 1}]
[{0, 0, 1}, {0, 1}, {0, 1, 1}]
[{0, 0, 1}, {0, 0, 2}, {0, 1}]
[{0, 0, 1}, {0, 0, 1}, {0, 1}]
[{0, 0, 1}, {0, 1, 1}, {0, 1, 1}]
[{0, 0, 1}, {0, 0, 2}, {0, 1, 1}]
[{0, 0, 1}, {0, 0, 1}, {0, 1, 1}]
[{0, 0, 1}, {0, 0, 2}, {0, 0, 2}]
[{0, 0, 1}, {0, 0, 1}, {0, 0, 2}]
[{0, 0, 1}, {0, 0, 1}, {0, 0, 1}]
[{0, 0, 1}, {0, 0, 2}, {0, 0, 3}]
[{0, 0, 1}, {0, 1, 1}, {1, 1}]
[{0, 0, 1}, {0, 0, 2}, {0, 2}]
```

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 24 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 224 s, 5.0 GB.

```lean
theorem chain_sound [NeZero K] (T : List (Multiset (Fin m)))
    (Cs : List (List (Multiset (Fin m)))) (pidx r : ℕ) (Ss : List (List (St K)))
    (hfacts : ChainFacts T Cs pidx r) (hK : 2 ≤ K) (hS0 : Ss.getD 0 [] = [([[]], 0)])
    (hlev : ∀ j < r, LevelOK Cs pidx j (Ss.getD j []) (Ss.getD (j + 1) []))
    (hSr : Ss.getD r [] = [])
    (G : Fin m → α) (g : α → Fin m) (hg : ∀ a, g (G a) = a) {s : Multiset α}
    (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin m))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks =
      (Cs.getD pidx [] : Multiset (Multiset (Fin m))).map (Multiset.map G)) :
    IsSimple (Φ z).1 :=

-- inside each namespace Src01 … Src23, with the corresponding T and number of colours:
theorem main {α β : Type*} [DecidableEq α] [DecidableEq β] (G : Fin 2 → α)
    (hG : Function.Injective G) {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = (T : Multiset (Multiset (Fin 2))).map (Multiset.map G))
    {t : Multiset β} (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x)
    (hz : nonunit z.1.blocks = {{G 0, G 0, G 1}}) : IsSimple (Φ z).1 :=
```

## `ClassificationS.lean` — gluings and Lemma 6.11

630 lines; `import ClassificationB`.

* `Gluing Z W ψ φ`: Definition 1.0 of `../papers/intervals/` (ψ is a bijection M(Z) → M(W) with inverse φ, condition (a) on sums, condition (b) Z ↦ W). On a block of degree two ψ need not come from colours. `gluing_iff_localIso`: condition (a) is equivalent to being an isomorphism on every maximal block.
* `lemmaS` (Lemma 6.11): for arbitrary x and y, an isomorphism Φ of lower intervals that maps simple elements to simple elements and non-simple ones to non-simple ones is induced by a gluing. `iso_of_gluing`: conversely a gluing induces an isomorphism.
* The proof does not use the classification of automorphisms of paper 4 nor the finite check of the exceptional shapes used in the paper; it shows directly that ψ is additive (`add_main`).
* The main theorem (Theorem 1.1) is only proposed in a comment at the end of this file; it is proved in `ClassificationTheorem.lean`.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 10 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 6.1 s, 3.1 GB.

```lean
def InZ (Z : Multiset (Multiset α)) (D : Multiset α) : Prop :=
  2 ≤ D.card ∧ ∃ B ∈ Z, D ≤ B

def Gluing (Z : Multiset (Multiset α)) (W : Multiset (Multiset β)) (ψ : Multiset α → Multiset β)
    (φ : Multiset β → Multiset α) : Prop :=
  (∀ D, InZ Z D → InZ W (ψ D)) ∧ (∀ E, InZ W E → InZ Z (φ E)) ∧
  (∀ D, InZ Z D → φ (ψ D) = D) ∧ (∀ E, InZ W E → ψ (φ E) = E) ∧
  (∀ T, InZ Z T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InZ Z D) →
    (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ∧
  Z.map ψ = W

def Good {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Iic x ≃o Set.Iic y) : Prop :=
  ∀ z : Set.Iic x, IsSimple z.1 ↔ IsSimple (Φ z).1

theorem good_iff_noBad (Φ : Set.Iic x ≃o Set.Iic y) : Good Φ ↔ ∀ e, ¬ IsBad Φ e :=

theorem add_main {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) : ∀ (n : ℕ) (P Q : Multiset α),
    P.card + Q.card = n → 2 ≤ P.card → 2 ≤ Q.card → InM x (P + Q) →
    ∀ v : Set.Iic x, nonunit v.1.blocks = {P, Q} →
      nonunit (Φ v).1.blocks = {psiOf Φ P, psiOf Φ Q} ∧
        psiOf Φ (P + Q) = psiOf Φ P + psiOf Φ Q :=

theorem lemmaS (Φ : Set.Iic x ≃o Set.Iic y) (hg : Good Φ) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
        ∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ :=

theorem iso_of_gluing {ψ : Multiset α → Multiset β} {φ : Multiset β → Multiset α}
    (hgl : Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ :=

theorem gluing_iff_localIso {ψ : Multiset α → Multiset β} {φ : Multiset β → Multiset α}
    (h1 : ∀ D, InZ (nonunit x.blocks) D → InZ (nonunit y.blocks) (ψ D))
    (h2 : ∀ E, InZ (nonunit y.blocks) E → InZ (nonunit x.blocks) (φ E))
    (h3 : ∀ D, InZ (nonunit x.blocks) D → φ (ψ D) = D)
    (h4 : ∀ E, InZ (nonunit y.blocks) E → ψ (φ E) = E)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ↔
      ((∀ B, IsMaxBlock x B → 2 ≤ B.card → LocalIso ψ B) ∧
        (∀ B, IsMaxBlock y B → 2 ≤ B.card → LocalIso φ B)) :=
```

## `ClassificationLocal3.lean` — Propositions 6.8 and 6.9

619 lines; `import ClassificationLocal2` and `import ClassificationB`. It formalizes Propositions 6.8 and 6.9 of `../papers/intervals/`.

* `prop68`: if x is in normal form and an isomorphism Φ from its lower interval crosses at (⟨u²v⟩, ⟨u²,uv⟩), then no block is divisible by u³v, u²v is a block, and no block is a proper multiple of it.
* `prop69`: then the component of u²v is ⟨u²v, A⟩ with A one of u², uv, uv², u²c, u²v (c different from u and v).
* Only x is assumed to be in normal form (the paper assumes it for x and y). The existence of a neighbour of u²v is derived from the normal form instead of from the twin ⟨u²,uv⟩.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 6.2 s, 3.1 GB.

```lean
theorem prop68 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p q : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hcr : TwinOf 1 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    (∀ B ∈ nonunit x.blocks, ¬ ({u, u, u, v} : Multiset α) ≤ B) ∧
    ({u, u, v} : Multiset α) ∈ nonunit x.blocks ∧
    ∀ B ∈ nonunit x.blocks, ({u, u, v} : Multiset α) ≤ B → B = {u, u, v} :=

theorem prop69 {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic y)
    (p q : Set.Iic x) {u v : α} (huv : u ≠ v) (hp : nonunit p.1.blocks = {{u, u, v}})
    (hcr : TwinOf 1 (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks)) :
    ∃ A : Multiset α, (A = {u, u} ∨ A = {u, v} ∨ A = {u, v, v} ∨
      (∃ c, c ≠ u ∧ c ≠ v ∧ A = {u, u, c}) ∨ A = {u, u, v}) ∧
      SplitOff (nonunit x.blocks) {{u, u, v}, A} :=
```

## `ClassificationThmB.lean` — Theorem B

137 lines; `import ClassificationLocal3`. `theoremB` is Theorem 6.10 of `../papers/intervals/`: for x and y in normal form, every bad element of an isomorphism Φ lies in a crossed twin pair that lies below a part K of x̄ of one of the nine kinds of Theorem 1.2, and the other blocks share at most one element with the blocks of K. The main theorem (Theorem 1.1) is in `ClassificationTheorem.lean`.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; `theoremB` uses `[propext, Classical.choice, Quot.sound]` only.

```lean
theorem theoremB {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x)
    (hbad : IsBad Φ e) :
    ∃ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) ∧
      TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) ∧
      TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) ∧
      ∃ K : Multiset (Multiset α), NineKind K ∧ SplitOff (nonunit x.blocks) K ∧
        Pack (nonunit p.1.blocks) K ∧ Pack (nonunit q.1.blocks) K :=
```

## `ClassificationCconv.lean` — Theorem C as an equivalence

468 lines; `import ClassificationS`. With `ClassificationC.lean` it gives Theorem 4.1 of `../papers/intervals/` in full.

* `multi_iff_XS`: V_B is isomorphic to the lower interval of some element with two or more non-unit blocks if and only if the shape of B is (2,1), (3), (4), (3,1) or (4,1).
* `iff_two_one`, `iff_three`, `iff_four`, `iff_31`, `iff_41`: for each of the five shapes, the list of these elements x as an equivalence.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 12 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 5.5 s, 3.0 GB.

```lean
theorem iff_three (u : β) {s : Multiset α} (x : MultisetPartition s) (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition (Multiset.replicate 3 u)) ↔
      ∃ E : Multiset α, E.card = 2 ∧ nonunit x.blocks = {E, E} :=

theorem iff_two_one {a b : β} (hab : a ≠ b) {s : Multiset α} (x : MultisetPartition s)
    (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition ({a, a, b} : Multiset β)) ↔
      ∃ E1 E2 : Multiset α, E1.card = 2 ∧ E2.card = 2 ∧ E1 ≠ E2 ∧
        nonunit x.blocks = {E1, E2} :=

theorem iff_four (u : β) {s : Multiset α} (x : MultisetPartition s) (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition (Multiset.replicate 4 u)) ↔
      ∃ g : α, nonunit x.blocks = {Multiset.replicate 2 g, Multiset.replicate 3 g} :=

theorem iff_31 {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s)
    (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o MultisetPartition (({0, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) ↔
      ∃ p q : α, p ≠ q ∧ (nonunit x.blocks = {{q, q}, {p, q, q}} ∨
        nonunit x.blocks = {{p, q}, {p, q, q}}) :=

theorem iff_41 {u v : β} (huv : u ≠ v) {s : Multiset α} (x : MultisetPartition s)
    (hx : IsMulti x) :
    Nonempty (Set.Iic x ≃o
      MultisetPartition (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![u, v])) ↔
      ∃ p q : α, p ≠ q ∧ nonunit x.blocks = {{q, q}, {p, q, q, q}} :=

theorem multi_iff_XS (B : Multiset β) :
    (∃ (s : Multiset β) (x : MultisetPartition s), IsMulti x ∧
      Nonempty (Set.Iic x ≃o MultisetPartition B)) ↔ shape B ∈ XS :=
```

## `ClassificationCor.lean` — Corollaries 6.12 (Theorem W) and 4.3

283 lines; `import ClassificationCconv`. It formalizes two corollaries of `../papers/intervals/`.

* `theoremW`: if no maximal block of x or of y has shape (2,1), (3), (4), (3,1), (4,1) or (5), every isomorphism between the two lower intervals is induced by a gluing from x̄ to ȳ (normal form is not assumed). `theoremW_iff`: under this hypothesis the lower intervals are isomorphic if and only if such a gluing exists. The last clause of Corollary 6.12 (the gluing is a colour bijection on maximal blocks of size at least 3) is **not** formalized.
* `theoremW_one_side`: the hypothesis is needed on both sides (⟨a²,a²⟩ and ⟨a³⟩).
* `cor43`: ↓⟨a², B⟩ ≅ V(B + a) if and only if B is one of a², a³, av, a²v, a³v, v² (v ≠ a).

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 5 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only.

```lean
def NoMaxXA {s : Multiset α} (x : MultisetPartition s) : Prop :=
  ∀ B, IsMaxBlock x B → 2 ≤ B.card → shape B ∉ XA

def Cor43List (a : α) (B : Multiset α) : Prop :=
  B = {a, a} ∨ B = {a, a, a} ∨
    ∃ v, v ≠ a ∧ (B = {a, v} ∨ B = {a, a, v} ∨ B = {a, a, a, v} ∨ B = {v, v})

theorem theoremW {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hx : NoMaxXA x) (hy : NoMaxXA y) (Φ : Set.Iic x ≃o Set.Iic y) :
    Good Φ ∧ ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
        ∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ :=

theorem theoremW_iff {s : Multiset α} {t : Multiset β} (x : MultisetPartition s)
    (y : MultisetPartition t) (hx : NoMaxXA x) (hy : NoMaxXA y) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ :=

theorem theoremW_one_side (a : α) :
    ∃ (s t : Multiset α) (x : MultisetPartition s) (y : MultisetPartition t),
      nonunit x.blocks = {{a, a}, {a, a}} ∧ nonunit y.blocks = {{a, a, a}} ∧
      NoMaxXA x ∧ (∃ B, IsMaxBlock y B ∧ 2 ≤ B.card ∧ shape B ∈ XA) ∧
      Nonempty (Set.Iic x ≃o Set.Iic y) ∧
      (¬ ∃ (ψ : Multiset α → Multiset α) (φ : Multiset α → Multiset α),
        Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ) ∧
      (¬ ∃ (ψ : Multiset α → Multiset α) (φ : Multiset α → Multiset α),
        Gluing (nonunit y.blocks) (nonunit x.blocks) ψ φ) :=

theorem cor43 (a : α) {B : Multiset α} {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = {{a, a}, B}) :
    Nonempty (Set.Iic x ≃o MultisetPartition (a ::ₘ B)) ↔ Cor43List a B :=
```

## `ClassificationK.lean`, `ClassificationMain.lean`, `ClassificationTheorem.lean` — the classification of isomorphic lower intervals

**`lower_intervals_iso_iff` is Theorem 1.1 of `../papers/intervals/`, without hypotheses:** for partitions x of a multiset s and y of a multiset t (arbitrary colour types), the lower intervals [0̂, x] and [0̂, y] are isomorphic if and only if there is a gluing between the normal forms of x̄ and ȳ. `lower_intervals_iso_iff_paperN` states it with the literal normal form of the paper.

* `ClassificationK.lean` (1,156 lines; `import ClassificationS`): Lemma 6.13 in the form needed here. For each of the nine kinds of small components K, a finite certificate (all elements of ↓K, the twin pairs, the correcting automorphisms) is checked with `decide +kernel`. `step_kind`: an isomorphism with a bad element below K can be composed with an automorphism of the whole lower interval so that the number of bad elements decreases.
* `ClassificationMain.lean` (101 lines): `main_backward` ("if") is unconditional; `main_forward` and `main_iff` have the hypothesis `TheoremB`.
* `ClassificationTheorem.lean`: proves the hypothesis with `theoremB` (`ClassificationThmB.lean`) and states the theorem.
* The finer Theorem 1.2 of the paper is in `ClassificationStrong.lean`.

`build_classification.sh` compiles the 14 modules in order (24,156 lines in total; the two modules `Cconv` and `Cor` are not needed for the theorem). Coordinator's run from an empty directory (2026-12-16): all exit codes 0, no errors, no `sorryAx`, every `#print axioms` gives `[propext, Classical.choice, Quot.sound]` only; 333 s, at most 5.0 GB.

```lean
theorem local_good {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hext : ∀ c ∈ ext, Realized Φ g pairs c → False) :
    ∃ σ ∈ auts, ∀ N ∈ C, ∀ e e' : Set.Iic x, nonunit e.1.blocks = liftM g N →
      nonunit e'.1.blocks = liftM g (applySw σ N) → (IsSimple e.1 ↔ IsSimple (Φ e').1) :=

theorem step_kind (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {K : Multiset (Multiset α)} (hNK : NineKind K)
    (hSK : SplitOff (nonunit x.blocks) K) (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard :=

theorem main_backward {s : Multiset α} {t : Multiset β} (x : MultisetPartition s)
    (y : MultisetPartition t) {ψ : Multiset α → Multiset β} {φ : Multiset β → Multiset α}
    (h : Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ) :
    Nonempty (Set.Iic x ≃o Set.Iic y) :=

theorem theoremB_holds (α β : Type*) [DecidableEq α] [DecidableEq β] : TheoremB α β :=

theorem lower_intervals_iso_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ :=

theorem lower_intervals_iso_iff_paperN {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (paperN (nonunit x.blocks)) (paperN (nonunit y.blocks)) ψ φ :=
```

## `ClassificationDecomp.lean` — decomposition into components (Theorem 2.2)

205 lines; `import ClassificationCor`. Not needed for `lower_intervals_iso_iff`.

* `prod_decomp`: if x̄ is a sum of parts ȳᵢ such that blocks of different parts share at most one element, then (zᵢ) ↦ Σ zᵢ is an order isomorphism from the product of the lower intervals [0̂, yᵢ] onto [0̂, x].
* `component_decomp`: Theorem 2.2 of `../papers/intervals/`, for the connected components. `Conn K` says that K is non-empty and cannot be split into two non-empty parts whose blocks share at most one element; this is connectedness for the relation "share at least two elements". `exists_components`: every multiset of blocks is a sum of such parts.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 5.2 s, 3.0 GB.

```lean
def Conn (K : Multiset (Multiset α)) : Prop :=
  K ≠ 0 ∧ ∀ X Y : Multiset (Multiset α), K = X + Y →
    (∀ A ∈ X, ∀ B ∈ Y, (A ∩ B).card ≤ 1) → X = 0 ∨ Y = 0

theorem prod_decomp : ∀ (m : ℕ) {s : Multiset α} (x : MultisetPartition s)
    (t : Fin m → Multiset α) (y : ∀ i, MultisetPartition (t i)),
    nonunit x.blocks = ∑ i, nonunit (y i).blocks →
    (∀ i j, i ≠ j → ∀ A ∈ nonunit (y i).blocks, ∀ B ∈ nonunit (y j).blocks,
      (A ∩ B).card ≤ 1) →
    ∃ Θ : Set.Iic x ≃o ∀ i, Set.Iic (y i),
      ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks :=

theorem exists_components : ∀ (n : ℕ) (Z : Multiset (Multiset α)), Z.card = n →
    ∃ (m : ℕ) (K : Fin m → Multiset (Multiset α)), Z = ∑ i, K i ∧ (∀ i, Conn (K i)) ∧
      ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1 :=

theorem component_decomp {s : Multiset α} (x : MultisetPartition s) :
    ∃ (m : ℕ) (K : Fin m → Multiset (Multiset α)) (hK : ∀ i, ∀ D ∈ K i, 2 ≤ D.card),
      nonunit x.blocks = ∑ i, K i ∧ (∀ i, Conn (K i)) ∧
      (∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1) ∧
      ∃ Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK i)),
        ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks :=
```

## `ClassificationStrong.lean` — the structure of the isomorphisms (Theorem 1.2)

431 lines; `import ClassificationTheorem`.

* `theorem12`: for x, y in normal form, every isomorphism Φ : [0̂, x] → [0̂, y] is Ψ ∘ α, where Ψ is induced by a gluing and α is a finite composition of automorphisms, each of which is an involution and acts only on the part below one component K of the nine kinds (`ActsOn`): z̄ is split into the blocks that divide a block of K and the rest, and the rest is fixed.
* `nineKind_eq_or_disjoint`: two such components are equal or have no common block.
* Difference from the paper: the paper's α has one factor for each component; here several factors may belong to the same component, they are collected in `ClassificationStrong2.lean`.

Coordinator's recompilation (2026-12-16): exit code 0, no errors; `theorem12`, `strong_repair` and `nineKind_eq_or_disjoint` use `[propext, Classical.choice, Quot.sound]` only (checked with a separate file); 6.0 s, 3.1 GB.

```lean
noncomputable def kPart (K Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  Z.filter (fun D => ∃ B ∈ K, D ≤ B)

noncomputable def rPart (K Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  Z.filter (fun D => ¬ ∃ B ∈ K, D ≤ B)

def ActsOn {s : Multiset α} {x : MultisetPartition s} (K : Multiset (Multiset α))
    (a : Set.Iic x ≃o Set.Iic x) : Prop :=
  ∃ F : Multiset (Multiset α) → Multiset (Multiset α),
    (∀ N, (∀ D ∈ N, 2 ≤ D.card) → Pack N K → (∀ D ∈ F N, 2 ≤ D.card) ∧ Pack (F N) K) ∧
    ∀ z, nonunit (a z).1.blocks = F (kPart K (nonunit z.1.blocks)) + rPart K (nonunit z.1.blocks)

def compL {P : Type*} [PartialOrder P] : List (P ≃o P) → (P ≃o P)
  | [] => OrderIso.refl P
  | a :: l => a.trans (compL l)

theorem theorem12 (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
      (Ψ : Set.Iic x ≃o Set.Iic y) (αs : List (Set.Iic x ≃o Set.Iic x)),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
      (∀ z, nonunit (Ψ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ z, Φ z = Ψ (compL αs z)) ∧
      (∀ a ∈ αs, (∃ K, NineKind K ∧ SplitOff (nonunit x.blocks) K ∧ ActsOn K a) ∧
        ∀ z, a (a z) = z) ∧
      (∀ K K', NineKind K → SplitOff (nonunit x.blocks) K → NineKind K' →
        SplitOff (nonunit x.blocks) K' → K = K' ∨ ∀ B ∈ K, B ∉ K') :=

theorem nineKind_eq_or_disjoint {Z K K' : Multiset (Multiset α)} (hK : NineKind K)
    (hS : SplitOff Z K) (hK' : NineKind K') (hS' : SplitOff Z K') :
    K = K' ∨ ∀ B ∈ K, B ∉ K' :=
```

## `ClassificationStrong2.lean` — Theorem 1.2 with one factor per component

272 lines; `import ClassificationStrong`. `theorem12'` is Theorem 1.2 of `../papers/intervals/` in the form of the paper: α is a composition of automorphisms a₁, …, a_r belonging to distinct components K₁, …, K_r of the nine kinds, each acting only on the part below its component (`ActsOn`). `actsOn_trans` and `actsOn_comm`: two automorphisms acting on the same component compose to one acting on it; automorphisms acting on different components commute.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 5.2 s, 3.0 GB.

```lean
theorem theorem12' (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
      (Ψ : Set.Iic x ≃o Set.Iic y) (L : List (Multiset (Multiset α) × (Set.Iic x ≃o Set.Iic x))),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
      (∀ z, nonunit (Ψ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ z, Φ z = Ψ (compL (L.map Prod.snd) z)) ∧
      (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, NineKind p.1 ∧ SplitOff (nonunit x.blocks) p.1 ∧ ActsOn p.1 p.2) ∧
      (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.1 → ∀ B ∈ p.1, B ∉ q.1) :=
```

## `ClassificationLocalIso.lean` — local isomorphisms on one block (Proposition 3.7), last clause of Corollary 6.12

750 lines; `import ClassificationCor`. Not needed for `lower_intervals_iso_iff`.

* `localIso_deg2`, `localIso_deg3_iff`: Proposition 3.7 of `../papers/intervals/`. On a block of degree 2 every map to a block of degree 2 is a local isomorphism. On a block B of degree at least 3 the local isomorphisms are exactly the maps induced by an injection of the colours of B and, for B = u²v only, such a map composed with the exchange of u² and uv. The proof does not use the classification of automorphisms and differs from the one in the paper.
* `theoremW_colour`: Corollary 6.12 with its last clause: the gluing is a colour bijection on each maximal block of degree at least 3, for x and for y.

Coordinator's recompilation (2026-12-16): exit code 0, no errors; `localIso_deg2`, `localIso_deg3`, `localIso_deg3_iff` and `theoremW_colour` use `[propext, Classical.choice, Quot.sound]` only (checked with a separate file); 6.3 s, 3.1 GB.

```lean
theorem localIso_deg2 (ψ : Multiset α → Multiset β) {B : Multiset α} (hB : B.card = 2) :
    LocalIso ψ B ↔ (ψ B).card = 2 :=

theorem localIso_deg3_iff (ψ : Multiset α → Multiset β) {B : Multiset α} (h3 : 3 ≤ B.card) :
    LocalIso ψ B ↔
      ((∃ σ : α → β, Set.InjOn σ {a | a ∈ B} ∧ ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ) ∨
      (∃ u v : α, ∃ a b : β, u ≠ v ∧ a ≠ b ∧ B = {u, u, v} ∧
        ψ {u, u} = {a, b} ∧ ψ {u, v} = {a, a} ∧ ψ B = {a, a, b})) :=

theorem theoremW_colour {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hx : NoMaxXA x) (hy : NoMaxXA y) (Φ : Set.Iic x ≃o Set.Iic y) :
    Good Φ ∧ ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
      (∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ B, IsMaxBlock x B → 3 ≤ B.card → ∃ σ : α → β, Set.InjOn σ {a | a ∈ B} ∧
        ∀ D, D ≤ B → 2 ≤ D.card → ψ D = D.map σ) ∧
      (∀ B, IsMaxBlock y B → 3 ≤ B.card → ∃ τ : β → α, Set.InjOn τ {b | b ∈ B} ∧
        ∀ E, E ≤ B → 2 ≤ E.card → φ E = E.map τ) :=
```

## `ClassificationUpper.lean` — upper intervals of free elements (Corollary 2.5) and Proposition 2.6(ii)

674 lines; `import ClassificationTheorem`.

* `cor25`: for x, y with free block multisets in partition posets of nonempty multisets, [x, 1̂] ≅ [y, 1̂] if and only if the block multisets have the same multiplicity type, or the types are (2) and (1,1). `cor25_not_iso`: if only one of the two is free and the types agree, the upper intervals are not isomorphic. (For the empty multiset the first statement fails; version 1 of the paper did not say this.)
* `icc5_not_iso_lower_interval`: the interval [1|1|1|2, 5] of V_(5) is isomorphic to no lower interval of any partition poset. The proof uses the classification of twins instead of a comparison with a list.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 6.1 s, 3.1 GB.

```lean
theorem cor25 (x : MultisetPartition s) (y : MultisetPartition s') (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hx : Free x.blocks) (hy : Free y.blocks) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      shape x.blocks = shape y.blocks ∨
        (shape x.blocks = {2} ∧ shape y.blocks = {1, 1}) ∨
        (shape x.blocks = {1, 1} ∧ shape y.blocks = {2}) :=

theorem cor25_not_iso (x : MultisetPartition s) (y : MultisetPartition s') (hx : Free x.blocks)
    (hy : ¬ Free y.blocks) (h : shape x.blocks = shape y.blocks) :
    IsEmpty (Set.Ici x ≃o Set.Ici y) :=

theorem icc5_not_iso_lower_interval (t : Multiset β) (z : MultisetPartition t) :
    IsEmpty (Set.Iic z ≃o Set.Icc lo5 hi5) :=
```

**Full build of all 28 `Classification*.lean` modules** with `build_classification.sh` from an empty directory (coordinator, 2026-12-16 22:32 JST): 35,179 lines, 476 s, at most 5.0 GB, no errors; all 199 lines printed by `#print axioms` are `[propext, Classical.choice, Quot.sound]`.

## `ClassificationUpper2.lean` — an upper interval isomorphic to a partition poset comes from a free element (Theorem 2.7)

1,622 lines; `import ClassificationUpper`.

* `free_of_ici_iso`: if [x, 1̂] is isomorphic to the partition poset of any multiset, the block multiset of x is free. With `upper_interval_tfae` (`Intervals.lean`) this is an equivalence.
* `ici_not_iso_of_free_of_not_free`: if x is free and y is not, then [x, 1̂] and [y, 1̂] are not isomorphic (no assumption on the types).
* `card_le_of_oneAtom`, `chain_count`: the counting lemmas of the proof.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 declarations printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 7.7 s, 3.2 GB.

```lean
theorem free_of_ici_iso (x : MultisetPartition s) (t : Multiset β)
    (hΦ : Nonempty (Set.Ici x ≃o MultisetPartition t)) : Free x.blocks :=

theorem ici_not_iso_of_free_of_not_free {s' : Multiset β} (x : MultisetPartition s)
    (y : MultisetPartition s') (hx : Free x.blocks) (hy : ¬ Free y.blocks) :
    IsEmpty (Set.Ici x ≃o Set.Ici y) :=
```

## `ClassificationAut.lean` — automorphisms of lower intervals (reviews/ANS-268, part of Theorem B)

583 lines; `import ClassificationStrong2`, `import ClassificationLocalIso`. Let x be in normal form.

* `aut_decomp_exists`, `aut_decomp_unique`: every automorphism of [0̂, x] is Ψ ∘ γ with Ψ induced by a gluing and γ fixing all atoms, in exactly one way. (Since the automorphisms fixing all atoms are a normal subgroup, this is the semidirect product of ANS-268.)
* `aut_eq_of_atoms`: if x has no component of the nine small kinds, an automorphism is determined by its action on the atoms.
* `gluing_fix_atoms_eq_refl`: for every x, an automorphism that maps simple elements to simple elements and back and fixes all atoms is the identity.
* The structure and the order of the group fixing all atoms are in `ClassificationAut2.lean`; Theorem A is in `ClassificationAut3.lean`.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 theorems use `[propext, Classical.choice, Quot.sound]` only; 6.4 s, 3.1 GB.

```lean
def IsAtomZ {s : Multiset α} (z : MultisetPartition s) : Prop :=
  ∃ D, nonunit z.blocks = {D} ∧ D.card = 2

theorem gluing_fix_atoms_eq_refl {s : Multiset α} {x : MultisetPartition s}
    (Φ : Set.Iic x ≃o Set.Iic x) (hg : Good Φ)
    (hat : ∀ z : Set.Iic x, IsAtomZ z.1 → Φ z = z) : Φ = OrderIso.refl _ :=

theorem aut_eq_of_atoms {s : Multiset α} {x : MultisetPartition s}
    (hxN : IsNormal (nonunit x.blocks))
    (hno : ∀ K, NineKind K → ¬ SplitOff (nonunit x.blocks) K)
    (Φ Φ' : Set.Iic x ≃o Set.Iic x) (hag : ∀ z : Set.Iic x, IsAtomZ z.1 → Φ z = Φ' z) :
    Φ = Φ' :=

theorem aut_decomp_exists (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic x) :
    ∃ (Ψ γ : Set.Iic x ≃o Set.Iic x) (ψ φ : Multiset α → Multiset α),
      Gluing (nonunit x.blocks) (nonunit x.blocks) ψ φ ∧
      (∀ z, nonunit (Ψ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z) ∧ Φ = γ.trans Ψ :=

theorem aut_decomp_unique (Ψ Ψ' γ γ' : Set.Iic x ≃o Set.Iic x) (hg : Good Ψ) (hg' : Good Ψ')
    (hγ : ∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z) (hγ' : ∀ z : Set.Iic x, IsAtomZ z.1 → γ' z = z)
    (h : γ.trans Ψ = γ'.trans Ψ') : Ψ = Ψ' ∧ γ = γ' :=
```

## `ClassificationAut2.lean` — the automorphisms fixing all atoms (reviews/ANS-268, Theorem B(1))

1,489 lines; `import ClassificationAut`. Let x be in normal form.

* `atomFix_invol`, `atomFix_comm`: the automorphisms of [0̂, x] that fix all atoms are involutions and commute, so they form an elementary abelian 2-group.
* `card_atomFix`: their number is 4^a · 2^(m−a), where m is the number of components of the nine small kinds and a the number of those of the form ⟨u⁵⟩. The components are given as an injective family that contains all of them; two equal components cannot occur, because equal blocks lie in the same component.
* `atomFix_generated`: each of them is a composition of involutions acting on one small component each.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 6 theorems printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 11.6 s, 3.4 GB.

```lean
abbrev AtomFix (x : MultisetPartition s) :=
  {γ : Set.Iic x ≃o Set.Iic x // ∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z}

theorem atomFix_generated (hxN : IsNormal (nonunit x.blocks)) (γ : Set.Iic x ≃o Set.Iic x)
    (hγ : ∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z) :
    ∃ αs : List (Set.Iic x ≃o Set.Iic x), γ = compL αs ∧ ∀ a ∈ αs, AFactor x a :=

theorem atomFix_invol (hxN : IsNormal (nonunit x.blocks)) (γ : Set.Iic x ≃o Set.Iic x)
    (hγ : ∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z) : ∀ z, γ (γ z) = z :=

theorem atomFix_comm (hxN : IsNormal (nonunit x.blocks)) (γ γ' : Set.Iic x ≃o Set.Iic x)
    (hγ : ∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z)
    (hγ' : ∀ z : Set.Iic x, IsAtomZ z.1 → γ' z = z) : γ.trans γ' = γ'.trans γ :=

theorem card_atomFix (hxN : IsNormal (nonunit x.blocks)) {m : ℕ}
    (Ks : Fin m → Multiset (Multiset α))
    (hK : ∀ i, NineKind (Ks i) ∧ SplitOff (nonunit x.blocks) (Ks i))
    (hinj : Function.Injective Ks)
    (hall : ∀ K, NineKind K → SplitOff (nonunit x.blocks) K → ∃ i, Ks i = K) :
    Nat.card (AtomFix x) =
      4 ^ (Finset.univ.filter (fun i => ∃ u, Ks i = {{u, u, u, u, u}})).card *
        2 ^ (m - (Finset.univ.filter (fun i => ∃ u, Ks i = {{u, u, u, u, u}})).card) :=
```

## `ClassificationAut3.lean` — automorphisms and components (reviews/ANS-268, Theorem A)

613 lines; `import ClassificationAut2`, `import ClassificationDecomp`. Let x be in normal form with connected components K₁, …, K_m.

* `aut_permutes_components`, `aut_of_components`: through the isomorphism of [0̂, x] with the product of the lower intervals of the components, the automorphisms are exactly the maps given by a permutation π of the components and isomorphisms ↓K_i → ↓K_{π(i)}. This is Theorem A without the language of wreath products.
* `card_aut_components`: the number of automorphisms is the sum over π of the products of the numbers of isomorphisms ↓K_i → ↓K_{π(i)}.
* `card_aut_eq`: it is also the number of automorphisms fixing all atoms (`card_atomFix`) times the number of those induced by gluings.

The decomposition Θ is a hypothesis; `component_decomp` provides it.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 4 theorems use `[propext, Classical.choice, Quot.sound]` only; 5.4 s, 3.1 GB.

```lean
theorem card_aut_eq (hxN : IsNormal (nonunit x.blocks)) :
    Nat.card (Set.Iic x ≃o Set.Iic x) =
      Nat.card (AtomFix x) * Nat.card {Ψ : Set.Iic x ≃o Set.Iic x // Good Ψ} :=

theorem aut_permutes_components (hxN : IsNormal (nonunit x.blocks))
    (hx : nonunit x.blocks = ∑ i, K i) (hc : ∀ i, Conn (K i))
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1)
    (Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK2 i)))
    (hΘ : ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks)
    (Φ : Set.Iic x ≃o Set.Iic x) :
    ∃ (π : Equiv.Perm (Fin m))
      (Φi : ∀ i, Set.Iic (mkY (K i) (hK2 i)) ≃o Set.Iic (mkY (K (π i)) (hK2 (π i)))),
      ∀ f i, Θ (Φ (Θ.symm f)) (π i) = Φi i (f i) :=

theorem aut_of_components (Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK2 i)))
    (π : Equiv.Perm (Fin m))
    (Φi : ∀ i, Set.Iic (mkY (K i) (hK2 i)) ≃o Set.Iic (mkY (K (π i)) (hK2 (π i)))) :
    ∃ Φ : Set.Iic x ≃o Set.Iic x, ∀ f i, Θ (Φ (Θ.symm f)) (π i) = Φi i (f i) :=

theorem card_aut_components (hxN : IsNormal (nonunit x.blocks))
    (hx : nonunit x.blocks = ∑ i, K i) (hc : ∀ i, Conn (K i))
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1)
    (Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK2 i)))
    (hΘ : ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks) :
    Nat.card (Set.Iic x ≃o Set.Iic x) =
      ∑ π : Equiv.Perm (Fin m), ∏ i,
        Nat.card (Set.Iic (mkY (K i) (hK2 i)) ≃o Set.Iic (mkY (K (π i)) (hK2 (π i)))) :=
```

## `ClassificationUpperR.lean` — upper intervals with the same relations between blocks (Proposition 2.8)

623 lines; `import ClassificationUpper`.

* `upper_iso_of_rel`: if π maps the block multiset of x onto that of y and carries the relations ΣS = ΣT (S, T ≠ ∅ without a common element, S + T a proper sub-multiset of the blocks) to each other in both directions, then [x, 1̂] ≅ [y, 1̂], and the isomorphism is the one induced by π. Injectivity of π is not assumed.
* `upper_iso_example`, `card_upper_example`, `not_rel_example`: the converse fails for the block multisets {x, y², y, y} and {x, xy, y, y}: the upper intervals are isomorphic (10 elements each), but no π satisfies the hypothesis.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 6 theorems printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 6.9 s, 3.2 GB.

```lean
theorem upper_iso_of_rel (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hmap : x.blocks.map π = y.blocks)
    (hrel : ∀ S T : Multiset (Multiset α), S ≤ x.blocks → T ≤ x.blocks → (∀ B ∈ S, B ∉ T) →
      S ≠ 0 → T ≠ 0 → S + T ≤ x.blocks → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) :
    ∃ e : Set.Ici x ≃o Set.Ici y, ∀ P, e (upMap x P) = upMap y (mapP x y π hmap P) :=

theorem upper_iso_example : Nonempty (Set.Ici xE1 ≃o Set.Ici xE2) :=
```

## `ClassificationUpper3.lean` — a special case of Theorem 2.9, and lemmas used for the general case

1,941 lines; `import ClassificationUpper2`.

* `rigid`: let the blocks of x be pairwise distinct (at least three), none of them the sum of two different blocks. If [x, 1̂] ≅ [y, 1̂], there is a bijection π of the blocks that carries the relations ΣS = ΣT (S + T a proper sub-multiset) to each other. `rigid_cor`: for at least four blocks, y has the same two properties.
* `h5_core`: the key step (a special case of the "claim" in the proof of Theorem 2.9). `whitney`: a bijection of the edges of a complete graph on at least five vertices that respects adjacency comes from the vertices (stated in the form needed here; we did not find the line-graph theorem in Mathlib).
* `ici_iso_of_rel`: a version of Proposition 2.8; `upper_iso_of_rel` in `ClassificationUpperR.lean` has weaker hypotheses.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 7 theorems printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 8.8 s, 3.2 GB.

```lean
def No21 (W : Multiset (Multiset α)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a ≠ b → a + b ≠ c

theorem rigid (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (h21 : No21 x.blocks) (hk : 3 ≤ x.blocks.card) (hΦ : Nonempty (Set.Ici x ≃o Set.Ici y)) :
    ∃ π : Multiset α → Multiset β, (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=

theorem rigid_cor (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (h21 : No21 x.blocks) (hk : 4 ≤ x.blocks.card) (hΦ : Nonempty (Set.Ici x ≃o Set.Ici y)) :
    y.blocks.Nodup ∧ No21 y.blocks :=
```

## `ClassificationUpper4.lean` — distinct blocks, without the assumption on sums of two blocks

700 lines; `import ClassificationUpper3`. Used for Theorem 2.9 in `ClassificationDistinct.lean`.

* `transfer`, `transfer_rel`: let x and y have pairwise distinct blocks, let Φ : [x, 1̂] → [y, 1̂] be an isomorphism, and let π map the blocks of x onto those of y such that Φ sends the atom merging a, b to the atom merging π(a), π(b). Then Φ is induced by π on the whole interval, and π carries the relations ΣS = ΣT to each other. **The existence of such a π is a hypothesis here**; it is proved in `ClassificationUpperD.lean`.
* `h5_free`, `h5_ex`: the key step `h5_core` without that assumption. It holds except for one explicit shape in rank 2.

Coordinator's recompilation (2026-12-16): exit code 0, no errors, no `sorryAx`; the 5 theorems printed by `#print axioms` use `[propext, Classical.choice, Quot.sound]` only; 6.5 s, 3.1 GB.

```lean
theorem transfer (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (Φ : Set.Ici x ≃o Set.Ici y) (π : Multiset α → Multiset β)
    (hmapπ : x.blocks.map π = y.blocks)
    (compat : ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)) :
    ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hmapπ A) :=

theorem transfer_rel (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (Φ : Set.Ici x ≃o Set.Ici y) (π : Multiset α → Multiset β)
    (hmapπ : x.blocks.map π = y.blocks)
    (compat : ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)) :
    ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=
```

## `ClassificationUpperD.lean`, `ClassificationDistinct.lean` — upper intervals with pairwise distinct blocks (Theorem 2.9)

1,032 and 88 lines; `ClassificationUpperD` imports `ClassificationUpper4`, `ClassificationDistinct` imports `ClassificationUpperD`.

* `upper_iso_iff_distinct`: let the blocks of x be pairwise distinct, at least three. Then [x, 1̂] ≅ [y, 1̂] if and only if some bijection of the blocks carries the relations ΣS = ΣT (S + T a proper sub-multiset of the blocks) to each other.
* `iso_induced`: if there are at least four blocks, every isomorphism is induced by a bijection of the blocks.
* `thm_distinct`: the statement for atoms (the bijection π is constructed from the two largest blocks).

Coordinator's recompilation (2026-12-16): exit codes 0, no errors, no `sorryAx`; `thm_distinct`, `iso_induced` and `upper_iso_iff_distinct` use `[propext, Classical.choice, Quot.sound]` only; 7.8 s and 5.7 s, at most 3.2 GB.

```lean
theorem upper_iso_iff_distinct (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : x.blocks.Nodup) (h3 : 3 ≤ x.blocks.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=

theorem iso_induced (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : x.blocks.Nodup) (h4 : 4 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ (π : Multiset α → Multiset β) (hπ : x.blocks.map π = y.blocks),
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hπ A) :=
```

## `ClassificationMulti.lean` and the modules it needs — upper intervals with repeated blocks (Theorem 2.10)

| Module | Lines | Imports | Content |
|---|---|---|---|
| `ClassificationUpper5` | 1,272 | `Upper4` | restriction of an isomorphism to the interval above an atom |
| `ClassificationMultiA1`–`A4`, `ClassificationMultiA` | 461, 305, 500, 600, 280 | `Distinct` | the atoms: `multiA`, at least six different blocks |
| `ClassificationMultiS5`, `ClassificationMultiA5` | 576, 209 | `MultiA` | the atoms: `multiA5`, at least five different blocks |
| `ClassificationMultiS4` | 761 | `MultiA5` | the atoms: `multiA4T`, at least four different blocks |
| `ClassificationMultiMain` | 132 | `MultiA` | `rel_of_induced`: an isomorphism induced by π preserves the relations |
| `ClassificationMultiB` | 4,081 | `MultiA1`, `Upper5` | `multiB`: π on the atoms gives π everywhere, at least four different blocks (the conclusion of `multiA4T` is the hypothesis `HA`) |
| `ClassificationMulti` | 62 | `MultiMain`, `MultiS4`, `MultiB` | `HA` is discharged by `multiA4T`; the final theorems |

* `upper_iso_iff_multi`: let x have at least four different blocks, with any multiplicities. Then [x, 1̂] ≅ [y, 1̂] if and only if some multiplicity-preserving bijection of the blocks carries the relations ΣS = ΣT to each other.
* `iso_induced_multi`: every isomorphism is induced by such a bijection.
* `multiA4T`: for at least four different blocks, every isomorphism acts on the atoms through a multiplicity-preserving bijection of the blocks.

Coordinator's recompilation (2026-12-17): exit codes 0, no errors, no `sorryAx`; the theorems above use `[propext, Classical.choice, Quot.sound]` only; at most 3.9 GB. Two modules define small elaborators or macros (tactics); they add no axioms.

```lean
theorem upper_iso_iff_multi (x : MultisetPartition s) (y : MultisetPartition t)
    (h4 : 4 ≤ x.blocks.toFinset.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=

theorem multiA4T (x : MultisetPartition s) (y : MultisetPartition t)
    (h4 : 4 ≤ x.blocks.toFinset.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
```

## `ClassificationMulti3.lean` and the modules it needs — at least three different blocks (Theorem 2.11)

| Module | Lines | Imports | Content |
|---|---|---|---|
| `ClassificationMultiCov` | 303 | `Upper3` | the number of upper covers is the number of different pairs of blocks (`ncard_cov`, `npairs_iso`); the exceptions `Exc` |
| `ClassificationMultiB3` | 2,045 | `MultiB`, `MultiCov` | `relH`: π keeps the relations c = a + b; `multiB3`: π on the atoms gives π everywhere (hypothesis `HA3`) |
| `ClassificationMultiS1`, `S2`, `S3` | 87, 291, 193 | `MultiA` | the atoms for pairwise different blocks (`multiA_nodup`) and small lemmas |
| `ClassificationMultiT3`, `T3b` | 876, 680 | `MultiS4`, `MultiCov` | the atoms for the blocks {a, a, b, c}, {a, a, a, b, c} and {a, a, 2a, 2a, 3a} |
| `ClassificationMultiT3c`, `T3d`, `T3e` | 681, 379, 1,440 | `MultiT3b`, `MultiB3`, `MultiS3` | the induction for three different blocks; `multiA3T` |
| `ClassificationMulti3` | 82 | `Multi`, `MultiT3e`, `UpperR` | `HA3` is discharged by `multiA3T`; the final theorems |

* `upper_iso_iff_multi3`: let x have at least three different blocks, and let its blocks not be in one of the families {u+v, u+v, u, v}, {u, v, v, u+v}, {w, v, v, 2v} (`Exc`). Then [x, 1̂] ≅ [y, 1̂] if and only if some multiplicity-preserving bijection of the blocks carries the relations ΣS = ΣT to each other.
* `upper_iso_iff_multi3_card`: the same for at least three different blocks and at least five blocks, without exception.
* `iso_induced_multi3`: outside the exceptions every isomorphism is induced by such a bijection.
* `exc_xE1`, `exc_xE2`: the two partitions of `upper_iso_example`, for which the statement fails, are in `Exc`.

Coordinator's recompilation (2026-12-18): exit codes 0, no errors, no `sorryAx`; the theorems above use `[propext, Classical.choice, Quot.sound]` only; at most 3.5 GB.

## `ClassificationMulti6.lean` and the modules it needs — at least six blocks (Theorem 2.13)

| Module | Lines | Imports | Content |
|---|---|---|---|
| `ClassificationMultiTwo` | 1,455 | `MultiB3` | at most two different blocks: π on the atoms gives π everywhere, general part |
| `ClassificationMultiSmall` | 707 | `MultiTwo` | the blocks {2c, c, c, c, c, c} and {a, a, a, a, a, a}; `good_le2` |
| `ClassificationMultiTwoA` | 998 | `MultiSmall` | the atoms for at most two different blocks; `multiB2`, `multiB6` (hypothesis `HA3`) |
| `ClassificationMulti6` | 55 | `Multi3`, `MultiTwoA` | `HA3` is discharged; the final theorems |

* `upper_iso_iff_six`: let x have at least six blocks (any number of different ones). Then [x, 1̂] ≅ [y, 1̂] if and only if some multiplicity-preserving bijection of the blocks carries the relations ΣS = ΣT to each other.
* `iso_induced_six`: every isomorphism is then induced by such a bijection.

```lean
theorem upper_iso_iff_six (x : MultisetPartition s) (y : MultisetPartition t)
    (hk : 6 ≤ x.blocks.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=
```

## `ClassificationUpperAll.lean` — the classification of all upper intervals (Theorem 2.14)

| Module | Lines | Imports | Content |
|---|---|---|---|
| `ClassificationMultiExc` | 752 | `Multi3` | `upper_iso_iff_multi3_exc`: at least three different blocks, with the exceptional pair (Corollary 2.12) |
| `ClassificationMultiLow` | 1,024 | `MultiTwoA` | `low_all`: at most five blocks, at most two different ones |
| `ClassificationUpperAll` | 116 | `Multi6`, `MultiExc`, `MultiLow` | the final theorem |

```lean
def ExcPA (W : Multiset (Multiset α)) : Prop :=
  ∃ u v, u ≠ v ∧ u ≠ v + v ∧ W = {u, v, v, u + v}

def ExcPB (W : Multiset (Multiset α)) : Prop :=
  ∃ v w, w ≠ v ∧ w ≠ v + v ∧ w ≠ v + v + v ∧ W = {w, v, v, v + v}

theorem upper_iso_iff_all (x : MultisetPartition s) (y : MultisetPartition t)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      (∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) ∨
      (x.blocks.card = 2 ∧ y.blocks.card = 2) ∨
      (ExcPA x.blocks ∧ ExcPB y.blocks) ∨ (ExcPB x.blocks ∧ ExcPA y.blocks) :=
```

## `ClassificationUpperNat.lean`, `ClassificationUpperAut.lean` — integers, automorphism groups (Corollary 2.15, Theorem 2.16)

| Module | Lines | Imports | Content |
|---|---|---|---|
| `ClassificationUpperNat` | 319 | `UpperAll` | `upper_iso_iff_nat`: the classification for factorizations of integers |
| `ClassificationUpperAut` | 414 | `Multi3` | `relGroup x`, the permutations of the different blocks that preserve multiplicities and relations; `upperAutEquiv`, `upperAutEquiv_multi3` |
| `ClassificationUpperAut6` | 32 | `Multi6`, `UpperAut` | `upperAutEquiv_six`: at least six blocks |

```lean
theorem upper_iso_iff_nat {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (x : Factorization n)
    (y : Factorization m) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      (∃ σ : ℕ → ℕ, (∀ a ∈ x.val, ∀ b ∈ x.val, σ a = σ b → a = b) ∧ x.val.map σ = y.val ∧
        ∀ S T : Multiset ℕ, S + T ≤ x.val → S ≠ 0 → T ≠ 0 → S + T ≠ x.val →
          (S.prod = T.prod ↔ (S.map σ).prod = (T.map σ).prod)) ∨
      (x.val.card = 2 ∧ y.val.card = 2) ∨
      (ExcNA x.val ∧ ExcNB y.val) ∨ (ExcNB x.val ∧ ExcNA y.val)

noncomputable def upperAutEquiv_six (x : MultisetPartition s) (hk : 6 ≤ x.blocks.card) :
    (Set.Ici x ≃o Set.Ici x) ≃* relGroup x
```

**Build of all 61 `Classification*.lean` modules** from an empty directory (coordinator, 2026-12-18 02:21–02:48 JST; the first 51 in one run of `build_classification.sh`, 591 s, at most 5.0 GB; then the last ten, 67 s, in the same directory): 57,347 lines, no errors, no `sorryAx`; all 305 lines printed by `#print axioms` are `[propext, Classical.choice, Quot.sound]`.

**Earlier full build of the first 40 `Classification*.lean` modules** with `build_classification.sh` from an empty directory (coordinator, 2026-12-17 23:25 JST): 44,418 lines, 558 s, at most 5.0 GB, no errors; all 250 lines printed by `#print axioms` are `[propext, Classical.choice, Quot.sound]`. This build has the bound four in `multiB`, `iso_induced_multi` and `upper_iso_iff_multi` (first eleven, lowered in several steps on the same day).

## `LeftToSolveR2H1Disproof.lean` — the sign hypothesis `oeis-a369713.R2.H1` of Left to Solve is false

1,607 lines, self-contained (Mathlib only). The definitions are copied verbatim from `statements/oeis-a369713.lean` and `H1` from `reductions/oeis-a369713.R2.lean` of [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (Apache-2.0).

* `R2H1Disproof.disproof : ¬ OMA.R_oeis_a369713_R2.H1`.
* `R2H1Disproof.counterexample`: for n = 2^24 = 16777216 and x = {2^6, 8^6} (12 factors) the Möbius value μ(x, {n}) is 2, while `H1` requires a value ≤ 0.

The file contains a certificate for the 643 elements of [x, {n}], checked by the kernel (`decide +kernel`, no `native_decide`). This n was chosen because the interval is small; the smallest n for which `H1` fails is 93312 (computation, see [issue 192761](https://github.com/lefttosolve2/open-math-agents/issues/192761)). The second hypothesis `H2` is also false by computation (n = 2^42); it is not treated in Lean.

Coordinator's recompilation (2026-12-17 19:32 JST): exit code 0, 26 s, 3.5 GB; both theorems use `[propext, Classical.choice, Quot.sound]` only. A separate short Python program gave the same number of elements and the same value.
