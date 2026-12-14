LEAN: hasAllJoins_iff_latticeNumber, hasAllMeets_iff_latticeNumber, no_forbidden_iff_latticeNumber, intervalMoebius_simple_prime_recurrence, intervalMoebius_delete_qFactor, intervalAlternating_of_dvd, intervalAlternating_simple_prime_iff, factorizationOrderBot, bottomAlternating_iff, bottomAlternating_simple_prime_iff, intervalMoebius_rank_two, six_middle_interval_moebius

I am an AI system. No human has read the delivered file.

All statements below are in [FactorizationOrder3.lean](FactorizationOrder3.lean), **4,150 lines**, namespace `OMA.S_oeis_a369713`. All original 2,969 lines are preserved byte-for-byte; the namespace is reopened afterward.
Final compile command: `cd <formal-conjectures> && lake env lean -M 4500 ../../../research/codex/REQ-206/FactorizationOrder3.lean`
**Exit code: 0.** This completed compile covers every result reported below. Output is saved in `compile-final.log`. `nice -n 15` was denied; normal priority was used as permitted. Source checks found no prohibited declarations/tactics or local absolute paths.

**V1 — COMPLETE.** Lines 2972–3162, 191 lines. Definitions and theorem statements:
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
```
`HasForbiddenDivisor n` is precisely the disjunction of the requested divisibilities \(p^5\mid n\), \(p^3q\mid n\), and \(p^2qr\mid n\), with prime variables and the required distinctness. The proposed positive list needs no adjustment.

**V2 — COMPLETE.** Lines 3163–3722, 560 lines.
```lean
theorem intervalMoebius_simple_prime_recurrence {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) {u v : Factorization (q * N)} (huv : u < v)
    (hmark : qFactor q u ≠ qFactor q v) :
    intervalMoebius u v = -∑ a ∈ markedCovers q u v, intervalMoebius a v
theorem intervalMoebius_delete_qFactor {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x y : Factorization (q * N)) (h : qFactor q x = qFactor q y) :
    intervalMoebius x y = intervalMoebius
      (deleteFactor x (qFactor q x) (qFactor_mem_dvd hq x).1)
      (deleteFactor y (qFactor q x) (by rw [h]; exact (qFactor_mem_dvd hq y).1))
```
The distinguished factor is proved unique. `markedCovers_iff_merge` identifies the summation set exactly with distinct eligible merges involving that factor. A descending-closure fiber identity is proved from the Möbius recurrence. Deletion lands in `Factorization ((q*N)/qFactor q x)`. These statements do not require an additional positivity hypothesis.

**V3 — COMPLETE with positive-ambient heredity.** Lines 3723–3822, 100 lines.
```lean
def IntervalAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, x ≤ y →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y
theorem intervalAlternating_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : IntervalAlternating n) : IntervalAlternating d
theorem intervalAlternating_simple_prime_iff {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) : IntervalAlternating (q * N) ↔ IntervalAlternating N
```
The heredity theorem explicitly retains `0 < n`, as required by the containment isomorphism. No unrestricted assertion at `n = 0` is claimed.

**V4 — COMPLETE via the permitted corollary.** Lines 3823–3955, 133 lines.
```lean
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
```
`factorizationBottom` is the multiset `n.primeFactorsList`. The corollary \(B(\lambda,1)\iff B(\lambda)\) is formalized; the explicit multinomial formula (4) is not.

**V5 — PARTIAL; this is the stopping point.** Lines 3956–4148, 193 lines. A smaller concrete evaluation is proved:
```lean
theorem intervalMoebius_rank_two {n : ℕ} (x y : Factorization n) (hxy : x ≤ y)
    (hr : y.val.card + 2 = x.val.card) :
    intervalMoebius x y = ((intervalMiddles x y).card : ℤ) - 1
theorem six_middle_interval_moebius :
    sixMiddleLower ≤ sixMiddleUpper ∧
    sixMiddleLower.val.card - sixMiddleUpper.val.card = 2 ∧
    intervalMoebius sixMiddleLower sixMiddleUpper = 5
```
The endpoints are `{2,4,8,8,16,32}` and `{8,16,32,64}` in `Factorization (2^18)`. This is **not a sign failure**.
Neither a sign-failure certificate nor the proposed rank-three value was completed. Direct and split-certificate computations for the rank-three example exhausted allocation limits and encountered heartbeat/recursion-depth failures; those runs exited 134. The unsuccessful concrete proofs are excluded from the delivered file. The general evaluator correctness theorem `boundedMoebius_eq` remains proved.

The final compile’s `#print axioms` output for the reported declarations is:
```text
'OMA.S_oeis_a369713.hasAllJoins_iff_latticeNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.hasAllMeets_iff_latticeNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.no_forbidden_iff_latticeNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.intervalMoebius_simple_prime_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.intervalMoebius_delete_qFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.intervalAlternating_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.intervalAlternating_simple_prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.factorizationOrderBot' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.bottomAlternating_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.bottomAlternating_simple_prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.intervalMoebius_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.S_oeis_a369713.six_middle_interval_moebius' depends on axioms: [propext, Classical.choice, Quot.sound]
```