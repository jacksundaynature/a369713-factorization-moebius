import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Finset.NatDivisors

-- Declarations below, up to the section "Section 6", are copied verbatim from RankNumbers4.lean.

namespace OMA.S_oeis_a369713

def factorizations (n : ℕ) : Finset (Multiset ℕ) :=
  (((Finset.range (n + 1)).biUnion fun k =>
    ((Finset.Icc 2 n).sym k).image Sym.toMultiset).filter fun f => f.prod = n)

def Refines (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y

theorem refines_refl (x : Multiset ℕ) : Refines x x := by
  refine ⟨x.map (fun a => ({a} : Multiset ℕ)), ?_, ?_⟩
  · exact Multiset.sum_map_singleton x
  · simp

theorem refines_singleton (x : Multiset ℕ) : Refines x {x.prod} := by
  exact ⟨{x}, by simp, by simp⟩

private theorem map_split {α β : Type*} (f : α → β) (s : Multiset α)
    (u v : Multiset β) (h : s.map f = u + v) :
    ∃ a b, s = a + b ∧ a.map f = u ∧ b.map f = v := by
  classical
  induction u using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, s, by simp, by simp, by simpa using h⟩
  | cons c u ih =>
    have hc : c ∈ s.map f := by rw [h]; simp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ht : t.map f = u + v := by simpa using h
    obtain ⟨a', b, rfl, ha', hb⟩ := ih t ht
    exact ⟨a ::ₘ a', b, by simp, by simp [ha'], hb⟩

private theorem prod_sum (s : Multiset (Multiset ℕ)) :
    s.sum.prod = (s.map Multiset.prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem refines_group (c b : Multiset (Multiset ℕ))
    (h : b.map Multiset.prod = c.sum) : Refines b.sum (c.map Multiset.prod) := by
  induction c using Multiset.induction_on generalizing b with
  | empty =>
    have hb : b = 0 := by simpa using h
    subst b
    exact ⟨0, by simp, by simp⟩
  | cons a c ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split Multiset.prod b a c.sum (by simpa using h)
    obtain ⟨d, hd, he⟩ := ih v hv
    refine ⟨u.sum ::ₘ d, ?_, ?_⟩
    · simp [hd]
    · simp [he, prod_sum, hu]

theorem refines_trans {x y z : Multiset ℕ} (hxy : Refines x y)
    (hyz : Refines y z) : Refines x z := by
  obtain ⟨b, rfl, hb⟩ := hxy
  obtain ⟨c, hc, rfl⟩ := hyz
  exact refines_group c b (hb.trans hc.symm)

theorem factorization_factors {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ factorizations n) : ∀ a ∈ x, 2 ≤ a := by
  obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  intro a ha
  exact (Finset.mem_Icc.mp (Finset.mem_sym_iff.mp hs a ha)).1

private theorem blocks_card (b : Multiset (Multiset ℕ))
    (hb : ∀ s ∈ b, s ≠ 0) :
    b.card ≤ b.sum.card ∧ (b.card = b.sum.card → b.map Multiset.prod = b.sum) := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons s b ih =>
    have hs : s ≠ 0 := hb s (by simp)
    have hsc : 0 < s.card := Multiset.card_pos.mpr hs
    obtain ⟨hle, heq⟩ := ih (fun t ht => hb t (by simp [ht]))
    constructor
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
      omega
    · intro he
      have hsc1 : s.card = 1 := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add] at he
        omega
      have hbc : b.card = b.sum.card := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add] at he
        omega
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hsc1
      simp [heq hbc]

theorem refines_card {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (h : Refines x y) :
    y.card ≤ x.card ∧ (y.card = x.card → x = y) := by
  obtain ⟨b, rfl, rfl⟩ := h
  have hb : ∀ s ∈ b, s ≠ 0 := by
    intro s hs he
    have hp := factorization_factors hy s.prod (Multiset.mem_map_of_mem _ hs)
    simp [he] at hp
  simpa using (blocks_card b hb).imp_right (fun h he => (h he).symm)

theorem refines_antisymm {n : ℕ} {x y : Multiset ℕ}
    (hx : x ∈ factorizations n) (hy : y ∈ factorizations n)
    (hxy : Refines x y) (hyx : Refines y x) : x = y := by
  obtain ⟨hle, he⟩ := refines_card hy hxy
  exact he (Nat.le_antisymm hle (refines_card hx hyx).1)

def top (n : ℕ) : Multiset ℕ := if n = 1 then 0 else {n}

theorem factorization_prod {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ factorizations n) : x.prod = n := (Finset.mem_filter.mp hx).2

theorem factorization_one {x : Multiset ℕ} (hx : x ∈ factorizations 1) : x = 0 := by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro a ha
  have hd : a ∣ 1 := by simpa [factorization_prod hx] using Multiset.dvd_prod ha
  have ha1 : a = 1 := Nat.dvd_one.mp hd
  have ha2 := factorization_factors hx a ha
  omega

theorem refines_top {n : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    Refines x (top n) := by
  by_cases hn : n = 1
  · subst n
    simpa [top, factorization_one hx] using refines_refl (0 : Multiset ℕ)
  · simpa [top, hn, factorization_prod hx] using refines_singleton x

theorem mem_factorizations_of {n : ℕ} {x : Multiset ℕ}
    (hc : x.card ≤ n) (hf : ∀ a ∈ x, 2 ≤ a ∧ a ≤ n) (hp : x.prod = n) :
    x ∈ factorizations n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨x.card, Finset.mem_range.mpr (by omega), ?_⟩, hp⟩
  apply Finset.mem_image.mpr
  exact ⟨Sym.mk x rfl, Finset.mem_sym_iff.mpr (fun a ha => Finset.mem_Icc.mpr (hf a ha)), rfl⟩

theorem top_mem {n : ℕ} (hn : 0 < n) : top n ∈ factorizations n := by
  by_cases h : n = 1
  · subst n
    apply mem_factorizations_of
    · simp [top]
    · simp [top]
    · simp [top]
  · apply mem_factorizations_of
    · simp [top, h]; omega
    · intro a ha
      have ha' : a = n := by simpa [top, h] using ha
      subst a
      omega
    · simp [top, h]

def Factorization (n : ℕ) := {x // x ∈ factorizations n}

instance factorizationPartialOrder (n : ℕ) : PartialOrder (Factorization n) where
  le x y := Refines x.val y.val
  lt x y := Refines x.val y.val ∧ ¬ Refines y.val x.val
  le_refl x := refines_refl x.val
  le_trans _ _ _ := refines_trans
  le_antisymm x y hxy hyx := Subtype.ext (refines_antisymm x.property y.property hxy hyx)

open Classical in

instance factorizationOrderTop (n : ℕ) [Fact (0 < n)] : OrderTop (Factorization n) where
  top := ⟨top n, top_mem (Fact.out : 0 < n)⟩
  le_top x := refines_top x.property

private theorem good_prod_pos {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : 0 < x.prod :=
  Multiset.prod_pos (fun t ht => lt_of_lt_of_le (by omega : 0 < 2) (hx t ht))

private theorem good_card_le_prod {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : x.card ≤ x.prod := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons t x ih =>
    have ht : 2 ≤ t := hx t (by simp)
    have hx' : ∀ a ∈ x, 2 ≤ a := fun a ha => hx a (by simp [ha])
    have hi := ih hx'
    have hp := good_prod_pos hx'
    simp only [Multiset.card_cons, Multiset.prod_cons]
    nlinarith

theorem mem_factorizations_iff {n : ℕ} {x : Multiset ℕ} : x ∈ factorizations n ↔ x.prod = n ∧ ∀ t ∈ x, 2 ≤ t := by
  constructor
  · intro hx
    exact ⟨factorization_prod hx, factorization_factors hx⟩
  · rintro ⟨hp, hf⟩
    apply mem_factorizations_of
    · simpa [hp] using good_card_le_prod hf
    · intro t ht
      exact ⟨hf t ht, hp ▸ Nat.le_of_dvd (good_prod_pos hf) (Multiset.dvd_prod ht)⟩
    · exact hp

def IntegerPartitions (k : ℕ) := {s : Multiset ℕ // s.sum = k ∧ ∀ b ∈ s, 0 < b}

private theorem power_product (p : ℕ) (s : Multiset ℕ) : (s.map (fun b => p ^ b)).prod = p ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private theorem partition_power_mem {p k : ℕ} (hp : p.Prime) (s : IntegerPartitions k) :
    s.val.map (fun b => p ^ b) ∈ factorizations (p ^ k) := by
  apply mem_factorizations_iff.mpr
  refine ⟨by rw [power_product, s.property.1], ?_⟩
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ht
  have hbpos := s.property.2 b hb
  have hpow : p ^ 1 ≤ p ^ b := Nat.pow_le_pow_right hp.pos hbpos
  simpa using hp.two_le.trans (by simpa using hpow)

lemma refines_add {x y u v : Multiset ℕ} (hxy : Refines x y) (huv : Refines u v) :
    Refines (x + u) (y + v) := by
  obtain ⟨b, rfl, rfl⟩ := hxy
  obtain ⟨c, rfl, rfl⟩ := huv
  exact ⟨b + c, by simp, by simp⟩

/-- The number of unordered factorizations with exactly `k` factors. -/
def factorizationCount (n k : ℕ) : ℕ :=
  ((factorizations n).filter (fun x => x.card = k)).card

attribute [local irreducible] factorizations

private theorem pure_power_split {p k : ℕ} (hp : p.Prime) {x : Multiset ℕ}
    (hx : ∀ t ∈ x, 2 ≤ t) (hprod : x.prod = p ^ k) :
    ∃ l : Multiset ℕ, x = l.map (fun b => p ^ b) ∧ l.sum = k ∧ ∀ b ∈ l, 0 < b := by
  induction x using Multiset.induction_on generalizing k with
  | empty =>
    have hk : k = 0 := Nat.pow_right_injective hp.two_le (by simpa using hprod.symm)
    subst k
    exact ⟨0, by simp, by simp, by simp⟩
  | cons t s ih =>
    have ht : 2 ≤ t := hx t (by simp)
    have hs : ∀ a ∈ s, 2 ≤ a := fun a ha => hx a (by simp [ha])
    have htd : t ∣ p ^ k := by rw [← hprod]; exact Multiset.dvd_prod (by simp)
    obtain ⟨b, hbk, rfl⟩ := (Nat.dvd_prime_pow hp).mp htd
    have hb : 0 < b := by
      by_contra hh
      have hb0 : b = 0 := by omega
      simp [hb0] at ht
    have hsprod : s.prod = p ^ (k - b) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ b from pow_pos hp.pos b)
      simpa [← pow_add, Nat.add_sub_of_le hbk] using hprod
    obtain ⟨l, rfl, hl, hpos⟩ := ih hs hsprod
    refine ⟨b ::ₘ l, by simp, ?_, ?_⟩
    · simp only [Multiset.sum_cons, hl]; omega
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact hpos a ha

private def positivePartitions (k : ℕ) : Finset (Multiset ℕ) :=
  (((Finset.range (k + 1)).biUnion fun j =>
    ((Finset.Icc 1 k).sym j).image Sym.toMultiset).filter fun s => s.sum = k)

private lemma positive_partition_mem {s : Multiset ℕ} {k : ℕ}
    (hs : s.sum = k) (hg : ∀ a ∈ s, 0 < a) : s ∈ positivePartitions k := by
  have hc : s.card ≤ s.sum := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hg a (by simp)
      have hh := ih (fun b hb => hg b (by simp [hb]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr (by omega), ?_⟩, hs⟩
  apply Finset.mem_image.mpr
  refine ⟨Sym.mk s rfl, Finset.mem_sym_iff.mpr ?_, rfl⟩
  intro a ha
  have hle : a ≤ s.sum := Multiset.le_sum_of_mem ha
  exact Finset.mem_Icc.mpr ⟨hg a ha, by omega⟩

open Classical

open Classical

open Classical

private theorem mem_positivePartitions {a : ℕ} {s : Multiset ℕ} :
    s ∈ positivePartitions a ↔ s.sum = a ∧ ∀ b ∈ s, 0 < b := by
  constructor
  · intro h
    obtain ⟨h, hs⟩ := Finset.mem_filter.mp h
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hs, fun b hb => (Finset.mem_Icc.mp (Finset.mem_sym_iff.mp ht b hb)).1⟩
  · rintro ⟨hs, hg⟩
    exact positive_partition_mem hs hg

/-- The number of unordered partitions of `a` into exactly `k` positive parts. -/
def integerPartitionCount (a k : ℕ) : ℕ :=
  ((positivePartitions a).filter (fun s => s.card = k)).card

theorem prime_power_factorizationCount {p a k : ℕ} (hp : p.Prime) :
    factorizationCount (p ^ a) k = integerPartitionCount a k := by
  classical
  unfold factorizationCount integerPartitionCount
  symm
  apply Finset.card_bij (fun s _ => s.map (fun b => p ^ b))
  · intro s hs
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsa, hg⟩ := mem_positivePartitions.mp hs
    exact Finset.mem_filter.mpr ⟨partition_power_mem hp ⟨s, hsa, hg⟩, by simpa using hc⟩
  · intro s _ t _ h
    exact Multiset.map_injective (Nat.pow_right_injective hp.two_le) h
  · intro x hx
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨s, hxs, hsa, hg⟩ := pure_power_split hp (factorization_factors hx) (factorization_prod hx)
    refine ⟨s, Finset.mem_filter.mpr ⟨positive_partition_mem hsa hg, ?_⟩, hxs.symm⟩
    simpa [hxs] using hc

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The least factorization consists of all prime factors, with multiplicity. -/
def factorizationBottom {n : ℕ} (hn : 0 < n) : Factorization n :=
  ⟨(n.primeFactorsList : Multiset ℕ), mem_factorizations_iff.mpr
    ⟨Nat.prod_primeFactorsList hn.ne', fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le⟩⟩

private lemma primeFactorsList_refines {s : Multiset ℕ} (hs : ∀ a ∈ s, 2 ≤ a) :
    Refines (s.prod.primeFactorsList : Multiset ℕ) s := by
  induction s using Multiset.induction_on with
  | empty => simpa using refines_refl (0 : Multiset ℕ)
  | cons a s ih =>
    have ha : 2 ≤ a := hs a (by simp)
    have hsg : ∀ b ∈ s, 2 ≤ b := fun b hb => hs b (by simp [hb])
    have hp : ((a * s.prod).primeFactorsList : Multiset ℕ) =
        (a.primeFactorsList : Multiset ℕ) + (s.prod.primeFactorsList : Multiset ℕ) := by
      exact Quot.sound (Nat.perm_primeFactorsList_mul (by omega) (good_prod_pos hsg).ne')
    have hsingle : Refines (a.primeFactorsList : Multiset ℕ) {a} := by
      simpa [Nat.prod_primeFactorsList (by omega : a ≠ 0)] using
        refines_singleton (a.primeFactorsList : Multiset ℕ)
    simpa [Multiset.prod_cons, hp] using refines_add hsingle (ih hsg)

lemma factorizationBottom_le {n : ℕ} (hn : 0 < n) (x : Factorization n) :
    factorizationBottom hn ≤ x := by
  have hh := primeFactorsList_refines (factorization_factors x.property)
  rw [factorization_prod x.property] at hh
  exact hh

instance factorizationOrderBot (n : ℕ) [Fact (0 < n)] : OrderBot (Factorization n) where
  bot := factorizationBottom Fact.out
  bot_le := factorizationBottom_le Fact.out

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The rank number `W_k(n)`: the number of unordered factorizations of `n` into exactly `k`
factors larger than one. -/
def rankNumber (n k : ℕ) : ℕ :=
  ((factorizations n).filter (fun x => x.card = k)).card

theorem rankNumber_eq_factorizationCount (n k : ℕ) :
    rankNumber n k = factorizationCount n k := rfl

private lemma card_le_primeFactorsList_length {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) :
    x.card ≤ x.prod.primeFactorsList.length := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 2 ≤ a := hx a (by simp)
    have hs : ∀ t ∈ s, 2 ≤ t := fun t ht => hx t (by simp [ht])
    have hsp : s.prod ≠ 0 := (good_prod_pos hs).ne'
    have h1 : a.primeFactorsList ≠ [] := by
      rw [Ne, Nat.primeFactorsList_eq_nil]; omega
    have h2 := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) hsp).length_eq
    have h3 : 0 < a.primeFactorsList.length := List.length_pos_iff_ne_nil.mpr h1
    have h4 := ih hs
    simp only [Multiset.card_cons, Multiset.prod_cons, h2, List.length_append]
    omega

/-- There is no factorization with more factors than `Ω(n)`. -/
theorem rankNumber_eq_zero_of_lt {n k : ℕ} (hk : n.primeFactorsList.length < k) :
    rankNumber n k = 0 := by
  rw [rankNumber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hc
  have h := card_le_primeFactorsList_length (factorization_factors hx)
  rw [factorization_prod hx, hc] at h
  omega

theorem rankNumber_one_right_le_one (n : ℕ) : rankNumber n 1 ≤ 1 := by
  rw [rankNumber, Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hx, hcx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hcy⟩ := Finset.mem_filter.mp hy
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcx
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hcy
  have ha := factorization_prod hx
  have hb := factorization_prod hy
  simp only [Multiset.prod_singleton] at ha hb
  rw [ha, hb]

private lemma pair_eq_of_le {u v u' v' : ℕ} (h : ({u, v} : Multiset ℕ) = {u', v'})
    (hu : u ≤ v) (hu' : u' ≤ v') : u = u' ∧ v = v' := by
  have h1 : u' ∈ ({u, v} : Multiset ℕ) := by rw [h]; simp
  have h2 : u ∈ ({u', v'} : Multiset ℕ) := by rw [← h]; simp
  have hs : u + v = u' + v' := by simpa using congrArg Multiset.sum h
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
  omega

/-- Split a three-factor factorization `a ≤ b ≤ c` into the two two-factor factorizations
`{a, b c}` and `{b, a c}`. -/
def tripleSplit (x : Multiset ℕ) : Multiset ℕ × Multiset ℕ :=
  match x.sort with
  | [a, b, c] => ({a, b * c}, {b, a * c})
  | _ => (0, 0)

private lemma sort_three {x : Multiset ℕ} (hc : x.card = 3) :
    ∃ a b c, x.sort = [a, b, c] ∧ x = {a, b, c} ∧ a ≤ b ∧ b ≤ c := by
  have hl : x.sort.length = 3 := by rw [Multiset.length_sort, hc]
  obtain ⟨a, b, c, h⟩ := List.length_eq_three.mp hl
  have hs := Multiset.pairwise_sort (s := x) (r := fun a b : ℕ => a ≤ b)
  rw [h] at hs
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
    and_true] at hs
  refine ⟨a, b, c, h, ?_, hs.1.1, hs.2⟩
  rw [← Multiset.sort_eq (s := x) (r := fun a b : ℕ => a ≤ b), h]
  rfl

/-- `W_3(n) ≤ W_2(n)^2`, by an injection into pairs of two-factor factorizations. -/
theorem rankNumber_three_le_sq (n : ℕ) : rankNumber n 3 ≤ rankNumber n 2 ^ 2 := by
  classical
  rw [sq, rankNumber, rankNumber, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn tripleSplit
  · intro x hx
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨a, b, c, hs, rfl, hab, hbc⟩ := sort_three hc
    have hp := factorization_prod hx
    have hf := factorization_factors hx
    have ha : 2 ≤ a := hf a (by simp)
    have hb : 2 ≤ b := hf b (by simp)
    have hc' : 2 ≤ c := hf c (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hp
    simp only [tripleSplit, hs, Finset.mem_product, Finset.mem_coe, Finset.mem_filter]
    refine ⟨⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩, by simp⟩, ⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩,
      by simp⟩⟩
    · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
      nlinarith [hp]
    · intro t ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> nlinarith
    · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
      nlinarith [hp]
    · intro t ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> nlinarith
  · intro x hx y hy hxy
    obtain ⟨hx, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hcy⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, b, c, hs, rfl, hab, hbc⟩ := sort_three hcx
    obtain ⟨a', b', c', hs', rfl, hab', hbc'⟩ := sort_three hcy
    have ha : 2 ≤ a := factorization_factors hx a (by simp)
    have hc : 2 ≤ c := factorization_factors hx c (by simp)
    have ha' : 2 ≤ a' := factorization_factors hy a' (by simp)
    have hc' : 2 ≤ c' := factorization_factors hy c' (by simp)
    simp only [tripleSplit, hs, hs', Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    obtain ⟨rfl, -⟩ := pair_eq_of_le h1 (by nlinarith) (by nlinarith)
    obtain ⟨rfl, h4⟩ := pair_eq_of_le h2 (by nlinarith) (by nlinarith)
    obtain rfl : c = c' := Nat.eq_of_mul_eq_mul_left (by omega) h4
    rfl

/-- `W_2^2 ≥ W_1 W_3` for every `n`. -/
theorem rankNumber_logConcave_two (n : ℕ) :
    rankNumber n 1 * rankNumber n 3 ≤ rankNumber n 2 ^ 2 :=
  calc rankNumber n 1 * rankNumber n 3 ≤ 1 * rankNumber n 3 :=
        Nat.mul_le_mul_right _ (rankNumber_one_right_le_one n)
    _ ≤ rankNumber n 2 ^ 2 := by rw [one_mul]; exact rankNumber_three_le_sq n

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

private lemma integerPartitionCount_eq_zero_of_lt {a d : ℕ} (h : a < d) :
    integerPartitionCount a d = 0 := by
  rw [← prime_power_factorizationCount Nat.prime_two, ← rankNumber_eq_factorizationCount]
  apply rankNumber_eq_zero_of_lt
  rw [Nat.Prime.primeFactorsList_pow Nat.prime_two, List.length_replicate]
  exact h

end OMA.S_oeis_a369713

/-! ## Section 6: the two ends of every row

Theorem 6.1 (strictness), and the parts of Theorems 6.3 and 6.4 that are proved below. -/

namespace OMA.S_oeis_a369713

private lemma tripleSplit_mem {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ (factorizations n).filter (fun x => x.card = 3)) :
    tripleSplit x ∈ ((factorizations n).filter (fun x => x.card = 2)) ×ˢ
      ((factorizations n).filter (fun x => x.card = 2)) := by
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, b, c, hs, rfl, hab, hbc⟩ := sort_three hc
  have hp := factorization_prod hx
  have hf := factorization_factors hx
  have ha : 2 ≤ a := hf a (by simp)
  have hb : 2 ≤ b := hf b (by simp)
  have hc' : 2 ≤ c := hf c (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hp
  simp only [tripleSplit, hs, Finset.mem_product, Finset.mem_filter]
  refine ⟨⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩, by simp⟩, ⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩,
    by simp⟩⟩
  · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    nlinarith [hp]
  · intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> nlinarith
  · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    nlinarith [hp]
  · intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> nlinarith

private lemma tripleSplit_inj {n : ℕ} {x y : Multiset ℕ}
    (hx : x ∈ (factorizations n).filter (fun x => x.card = 3))
    (hy : y ∈ (factorizations n).filter (fun x => x.card = 3))
    (hxy : tripleSplit x = tripleSplit y) : x = y := by
  obtain ⟨hx, hcx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hcy⟩ := Finset.mem_filter.mp hy
  obtain ⟨a, b, c, hs, rfl, hab, hbc⟩ := sort_three hcx
  obtain ⟨a', b', c', hs', rfl, hab', hbc'⟩ := sort_three hcy
  have ha : 2 ≤ a := factorization_factors hx a (by simp)
  have hc : 2 ≤ c := factorization_factors hx c (by simp)
  have ha' : 2 ≤ a' := factorization_factors hy a' (by simp)
  have hc' : 2 ≤ c' := factorization_factors hy c' (by simp)
  simp only [tripleSplit, hs, hs', Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  obtain ⟨rfl, -⟩ := pair_eq_of_le h1 (by nlinarith) (by nlinarith)
  obtain ⟨rfl, h4⟩ := pair_eq_of_le h2 (by nlinarith) (by nlinarith)
  obtain rfl : c = c' := Nat.eq_of_mul_eq_mul_left (by omega) h4
  rfl

/-- In the image of `tripleSplit`, the first factorization has an element below every element
of the second (namely `a` for `a ≤ b ≤ c`). -/
private lemma tripleSplit_min {n : ℕ} {x : Multiset ℕ}
    (hx : x ∈ (factorizations n).filter (fun x => x.card = 3)) :
    ∃ s ∈ (tripleSplit x).1, ∀ t ∈ (tripleSplit x).2, s ≤ t := by
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, b, c, hs, rfl, hab, hbc⟩ := sort_three hc
  have hc' : 2 ≤ c := factorization_factors hx c (by simp)
  have e : tripleSplit {a, b, c} = ({a, b * c}, {b, a * c}) := by simp only [tripleSplit, hs]
  rw [e]
  refine ⟨a, by simp, ?_⟩
  intro t ht
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact hab
  · nlinarith

/-- A two-factor factorization whose least element is `s` is `{s, n / s}`. -/
private lemma two_factor_of_min {n s : ℕ} {X : Multiset ℕ}
    (hX : X ∈ (factorizations n).filter (fun x => x.card = 2)) (hs : s ∈ X)
    (hmin : ∀ t ∈ X, s ≤ t) : X = {s, n / s} := by
  obtain ⟨hX, hc⟩ := Finset.mem_filter.mp hX
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
  have hp := factorization_prod hX
  have ha : 2 ≤ a := factorization_factors hX a (by simp)
  have hb : 2 ≤ b := factorization_factors hX b (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hp
  have h1 := hmin a (by simp)
  have h2 := hmin b (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · rw [← hp, Nat.mul_div_cancel_left _ (by omega)]
  · rw [← hp, Nat.mul_div_cancel _ (by omega)]
    exact Multiset.pair_comm _ _

/-- **Theorem 6.1**, strictness: for `n = Ω(N) ≥ 3` and `d = ω(N) ≥ 2`, `W_2^2 > W_1 W_3`. -/
theorem rankNumber_logConcave_two_strict {N : ℕ} (hn : 3 ≤ N.primeFactorsList.length)
    (hd : 2 ≤ N.primeFactors.card) :
    rankNumber N 1 * rankNumber N 3 < rankNumber N 2 ^ 2 := by
  classical
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < N.primeFactors.card)
  set S2 := (factorizations N).filter (fun x => x.card = 2) with hS2
  set S3 := (factorizations N).filter (fun x => x.card = 3) with hS3
  have hmem : ∀ r ∈ N.primeFactors, ({r, N / r} : Multiset ℕ) ∈ S2 := by
    intro r hr
    have hrP := Nat.prime_of_mem_primeFactors hr
    have hrN := Nat.dvd_of_mem_primeFactors hr
    have hq2 : 2 ≤ N / r := by
      rcases Nat.lt_or_ge (N / r) 2 with h | h
      · exfalso
        have hNr : N / r * r = N := Nat.div_mul_cancel hrN
        interval_cases h' : N / r
        · rw [zero_mul] at hNr
          exact hN0 hNr.symm
        · rw [one_mul] at hNr
          rw [← hNr, Nat.primeFactorsList_prime hrP] at hn
          simp at hn
      · exact h
    refine Finset.mem_filter.mpr ⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩, by simp⟩
    · simp [Nat.mul_div_cancel' hrN]
    · intro t ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hrP.two_le
      · exact hq2
  set P : Multiset ℕ := {p, N / p}
  set Q : Multiset ℕ := {q, N / q}
  have hPQ : P ≠ Q := by
    intro h
    have hpQ : p ∈ Q := by rw [← h]; simp [P]
    simp only [Q, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hpQ
    rcases hpQ with h' | h'
    · exact hpq h'
    · have hqN := Nat.dvd_of_mem_primeFactors hq
      have hNpq : N = p * q := by rw [h', Nat.div_mul_cancel hqN]
      rw [hNpq, (Nat.perm_primeFactorsList_mul (Nat.prime_of_mem_primeFactors hp).ne_zero
        (Nat.prime_of_mem_primeFactors hq).ne_zero).length_eq, List.length_append,
        Nat.primeFactorsList_prime (Nat.prime_of_mem_primeFactors hp),
        Nat.primeFactorsList_prime (Nat.prime_of_mem_primeFactors hq)] at hn
      simp at hn
  -- a pair of two-factor factorizations outside the image of `tripleSplit`
  have hbad : ∃ B ∈ S2 ×ˢ S2, ¬ ∃ s ∈ B.1, ∀ t ∈ B.2, s ≤ t := by
    by_cases h : ∃ s ∈ P, ∀ t ∈ Q, s ≤ t
    · refine ⟨(Q, P), Finset.mem_product.mpr ⟨hmem q hq, hmem p hp⟩, ?_⟩
      rintro ⟨s', hs', hs'P⟩
      obtain ⟨s, hs, hsQ⟩ := h
      have e1 := hsQ s' hs'
      have e2 := hs'P s hs
      obtain rfl : s = s' := le_antisymm e1 e2
      have hP' := two_factor_of_min (hmem p hp) hs (fun t ht => hs'P t ht)
      have hQ' := two_factor_of_min (hmem q hq) hs' hsQ
      exact hPQ (hP'.trans hQ'.symm)
    · exact ⟨(P, Q), Finset.mem_product.mpr ⟨hmem p hp, hmem q hq⟩, h⟩
  obtain ⟨B, hB, hBn⟩ := hbad
  have h3 : rankNumber N 3 < rankNumber N 2 ^ 2 := by
    rw [sq, rankNumber, rankNumber, ← hS2, ← hS3, ← Finset.card_product]
    calc S3.card ≤ ((S2 ×ˢ S2).erase B).card := by
          apply Finset.card_le_card_of_injOn tripleSplit
          · intro x hx
            have hx' : x ∈ S3 := by simpa using hx
            refine Finset.mem_erase.mpr ⟨?_, tripleSplit_mem hx'⟩
            intro hxB
            exact hBn (hxB ▸ tripleSplit_min hx')
          · intro x hx y hy hxy
            exact tripleSplit_inj (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hxy
      _ < (S2 ×ˢ S2).card := Finset.card_erase_lt_of_mem hB
  calc rankNumber N 1 * rankNumber N 3 ≤ 1 * rankNumber N 3 :=
        Nat.mul_le_mul_right _ (rankNumber_one_right_le_one N)
    _ < rankNumber N 2 ^ 2 := by rw [one_mul]; exact h3


/-! ### Partitions into a given number of parts: the recursion `p(n+1,k+1) = p(n,k) + p(n-k,k+1)` -/

private lemma sum_map_sub_one_add_card (s : Multiset ℕ) (h : ∀ x ∈ s, 1 ≤ x) :
    (s.map fun x => x - 1).sum + Multiset.card s = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma sum_map_add_one (s : Multiset ℕ) :
    (s.map fun x => x + 1).sum = s.sum + Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    ring

/-- `p(n+1, k+1) = p(n, k) + p(n-k, k+1)` (the second term only for `k ≤ n`). -/
theorem integerPartitionCount_succ_succ (n k : ℕ) :
    integerPartitionCount (n + 1) (k + 1) = integerPartitionCount n k +
      if k ≤ n then integerPartitionCount (n - k) (k + 1) else 0 := by
  classical
  unfold integerPartitionCount
  rw [← Finset.card_filter_add_card_filter_not (fun s : Multiset ℕ => 1 ∈ s),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · apply Finset.card_nbij' (fun s => s.erase 1) (fun t => 1 ::ₘ t)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter] at hs ⊢
      obtain ⟨hs, hc, h1⟩ := hs
      obtain ⟨hsum, hpos⟩ := mem_positivePartitions.mp hs
      refine ⟨mem_positivePartitions.mpr ⟨?_, fun b hb => hpos b (Multiset.mem_of_mem_erase hb)⟩,
        ?_⟩
      · have := Multiset.sum_erase h1
        omega
      · rw [Multiset.card_erase_of_mem h1, hc]
        rfl
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter] at ht ⊢
      obtain ⟨ht, hc⟩ := ht
      obtain ⟨hsum, hpos⟩ := mem_positivePartitions.mp ht
      refine ⟨mem_positivePartitions.mpr ⟨?_, ?_⟩, by simp [hc], by simp⟩
      · simp [hsum, add_comm]
      · intro b hb
        rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact Nat.one_pos
        · exact hpos b hb
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter] at hs
      exact Multiset.cons_erase hs.2.2
    · intro t _
      exact Multiset.erase_cons_head 1 t
  · split_ifs with hkn
    · apply Finset.card_nbij' (fun s => s.map fun x => x - 1) (fun t => t.map fun x => x + 1)
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter] at hs ⊢
        obtain ⟨hs, hc, h1⟩ := hs
        obtain ⟨hsum, hpos⟩ := mem_positivePartitions.mp hs
        have h2 : ∀ x ∈ s, 2 ≤ x := fun x hx => by
          have := hpos x hx
          rcases Nat.lt_or_ge x 2 with h | h
          · exact absurd (show x = 1 by omega ▸ hx) h1
          · exact h
        have e := sum_map_sub_one_add_card s (fun x hx => hpos x hx)
        refine ⟨mem_positivePartitions.mpr ⟨by omega, ?_⟩, by simp [hc]⟩
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hb
        have := h2 x hx
        omega
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter] at ht ⊢
        obtain ⟨ht, hc⟩ := ht
        obtain ⟨hsum, hpos⟩ := mem_positivePartitions.mp ht
        refine ⟨mem_positivePartitions.mpr ⟨?_, ?_⟩, by simp [hc], ?_⟩
        · rw [sum_map_add_one, hsum, hc]
          omega
        · intro b hb
          obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hb
          omega
        · intro h1
          obtain ⟨x, hx, hx1⟩ := Multiset.mem_map.mp h1
          have := hpos x hx
          omega
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter] at hs
        obtain ⟨hs, -, -⟩ := hs
        obtain ⟨-, hpos⟩ := mem_positivePartitions.mp hs
        simp only [Multiset.map_map, Function.comp_def]
        conv_rhs => rw [← Multiset.map_id s]
        apply Multiset.map_congr rfl
        intro x hx
        have := hpos x hx
        simp only [id]
        omega
      · intro t _
        simp only [Multiset.map_map, Function.comp_def, Nat.add_sub_cancel, Multiset.map_id']
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hc1
      obtain ⟨hc, h1⟩ := hc1
      obtain ⟨hsum, hpos⟩ := mem_positivePartitions.mp hs
      have h2 : ∀ x ∈ s, 2 ≤ x := fun x hx => by
        have := hpos x hx
        rcases Nat.lt_or_ge x 2 with h | h
        · exact absurd (show x = 1 by omega ▸ hx) h1
        · exact h
      have := Multiset.card_nsmul_le_sum h2
      rw [hc, hsum, smul_eq_mul] at this
      omega

/-- A structurally recursive evaluator for `p(n, k)` (the first argument is fuel). -/
def partitionCountAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, 0 => 1
  | _ + 1, 0, _ + 1 => 0
  | _ + 1, _ + 1, 0 => 0
  | f + 1, n + 1, k + 1 =>
    partitionCountAux f n k + if k ≤ n then partitionCountAux f (n - k) (k + 1) else 0

private lemma integerPartitionCount_zero_zero : integerPartitionCount 0 0 = 1 := by
  decide +kernel

private lemma integerPartitionCount_succ_zero (n : ℕ) : integerPartitionCount (n + 1) 0 = 0 := by
  unfold integerPartitionCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hc
  rw [Multiset.card_eq_zero] at hc
  subst hc
  have := (mem_positivePartitions.mp hs).1
  simp at this

theorem integerPartitionCount_eq_aux (f n k : ℕ) (h : n < f) :
    integerPartitionCount n k = partitionCountAux f n k := by
  induction f generalizing n k with
  | zero => omega
  | succ f ih =>
    rcases n with _ | n <;> rcases k with _ | k
    · exact integerPartitionCount_zero_zero
    · exact integerPartitionCount_eq_zero_of_lt (by omega)
    · exact integerPartitionCount_succ_zero n
    · rw [integerPartitionCount_succ_succ, partitionCountAux, ih n k (by omega)]
      split_ifs
      · rw [ih (n - k) (k + 1) (by omega)]
      · rfl

/-- `W_k(p^n) = p(n, k)`, evaluated by `partitionCountAux`. -/
theorem rankNumber_prime_pow_eq_aux {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    rankNumber (p ^ n) k = partitionCountAux (n + 1) n k := by
  rw [rankNumber_eq_factorizationCount, prime_power_factorizationCount hp,
    integerPartitionCount_eq_aux (n + 1) n k (by omega)]

/-- `p(2m + j, m + j) = p(2m, m)`. -/
theorem integerPartitionCount_top (m j : ℕ) :
    integerPartitionCount (2 * m + j) (m + j) = integerPartitionCount (2 * m) m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * m + (j + 1) = (2 * m + j) + 1 by ring, show m + (j + 1) = (m + j) + 1 by ring,
      integerPartitionCount_succ_succ, ih, if_pos (by omega),
      integerPartitionCount_eq_zero_of_lt (a := 2 * m + j - (m + j)) (d := m + j + 1) (by omega),
      add_zero]

/-- **Theorem 6.4**, the exceptions: log-concavity at `k` fails for the one-colour shapes
`(4)` (`k = 3`), `(5)` (`k = 4`), `(6), (8)` (`k = 5`) and `(7), (9), (11), (13)` (`k = 6`). -/
theorem rankNumber_bottom_exceptions {p : ℕ} (hp : p.Prime) :
    rankNumber (p ^ 4) 3 ^ 2 < rankNumber (p ^ 4) 2 * rankNumber (p ^ 4) 4 ∧
    rankNumber (p ^ 5) 4 ^ 2 < rankNumber (p ^ 5) 3 * rankNumber (p ^ 5) 5 ∧
    rankNumber (p ^ 6) 5 ^ 2 < rankNumber (p ^ 6) 4 * rankNumber (p ^ 6) 6 ∧
    rankNumber (p ^ 8) 5 ^ 2 < rankNumber (p ^ 8) 4 * rankNumber (p ^ 8) 6 ∧
    rankNumber (p ^ 7) 6 ^ 2 < rankNumber (p ^ 7) 5 * rankNumber (p ^ 7) 7 ∧
    rankNumber (p ^ 9) 6 ^ 2 < rankNumber (p ^ 9) 5 * rankNumber (p ^ 9) 7 ∧
    rankNumber (p ^ 11) 6 ^ 2 < rankNumber (p ^ 11) 5 * rankNumber (p ^ 11) 7 ∧
    rankNumber (p ^ 13) 6 ^ 2 < rankNumber (p ^ 13) 5 * rankNumber (p ^ 13) 7 := by
  simp only [rankNumber_prime_pow_eq_aux hp]
  decide

/-- **Theorem 6.3, part 2, the case `d = 1`**: for one colour (`ω(N) = 1`, mass `n = Ω(N)`),
`W_{n-3}^2 ≥ W_{n-2} W_{n-4}` holds exactly when `n ≤ 7`. -/
theorem rankNumber_top_sub_three_one_colour {N : ℕ} (hN : N.primeFactors.card = 1) :
    rankNumber N (N.primeFactorsList.length - 2) * rankNumber N (N.primeFactorsList.length - 4) ≤
        rankNumber N (N.primeFactorsList.length - 3) ^ 2 ↔
      N.primeFactorsList.length ≤ 7 := by
  obtain ⟨p, hpN⟩ := Finset.card_eq_one.mp hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hpN
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpN]; exact Finset.mem_singleton_self p)
  have hNp : N = p ^ N.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hN0
    (fun {d} hd hdN => by
      have : d ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdN, hN0⟩
      rw [hpN] at this
      exact Finset.mem_singleton.mp this)
  set n := N.primeFactorsList.length
  rw [hNp]
  clear_value n
  rcases Nat.lt_or_ge n 8 with h | h
  · simp only [rankNumber_prime_pow_eq_aux hp]
    interval_cases n <;> decide
  · simp only [rankNumber_eq_factorizationCount, prime_power_factorizationCount hp]
    obtain ⟨j, rfl⟩ : ∃ j, n = 8 + j := ⟨n - 8, by omega⟩
    have e2 : integerPartitionCount (8 + j) (8 + j - 2) = 2 := by
      have := integerPartitionCount_top 2 (j + 4)
      rw [show 2 * 2 + (j + 4) = 8 + j by ring, show 2 + (j + 4) = 8 + j - 2 by omega] at this
      rw [this, integerPartitionCount_eq_aux 5 _ _ (by norm_num)]
      decide
    have e3 : integerPartitionCount (8 + j) (8 + j - 3) = 3 := by
      have := integerPartitionCount_top 3 (j + 2)
      rw [show 2 * 3 + (j + 2) = 8 + j by ring, show 3 + (j + 2) = 8 + j - 3 by omega] at this
      rw [this, integerPartitionCount_eq_aux 7 _ _ (by norm_num)]
      decide
    have e4 : integerPartitionCount (8 + j) (8 + j - 4) = 5 := by
      have := integerPartitionCount_top 4 j
      rw [show 2 * 4 + j = 8 + j by ring, show 4 + j = 8 + j - 4 by omega] at this
      rw [this, integerPartitionCount_eq_aux 9 _ _ (by norm_num)]
      decide
    rw [e2, e3, e4]
    constructor
    · intro h'
      norm_num at h'
    · intro h'
      omega

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.rankNumber_logConcave_two_strict
#print axioms OMA.S_oeis_a369713.integerPartitionCount_succ_succ
#print axioms OMA.S_oeis_a369713.partitionCountAux
#print axioms OMA.S_oeis_a369713.integerPartitionCount_eq_aux
#print axioms OMA.S_oeis_a369713.rankNumber_prime_pow_eq_aux
#print axioms OMA.S_oeis_a369713.integerPartitionCount_top
#print axioms OMA.S_oeis_a369713.rankNumber_bottom_exceptions
#print axioms OMA.S_oeis_a369713.rankNumber_top_sub_three_one_colour
