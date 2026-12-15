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

-- Declarations below, up to the rank-number section, are copied verbatim from FactorizationOrder5.lean.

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

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (x : Multiset ℕ)
    (hx : q ∣ x.prod) : ∃ t ∈ x, q ∣ t := by
  induction x using Multiset.induction_on with
  | empty => exact (hq.not_dvd_one (by simpa using hx)).elim
  | cons t s ih =>
    rcases hq.dvd_mul.mp (by simpa using hx) with ht | hs
    · exact ⟨t, by simp, ht⟩
    · obtain ⟨u, hu, hqu⟩ := ih hs
      exact ⟨u, by simp [hu], hqu⟩

theorem simple_prime_split {q m : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m)
    {x : Multiset ℕ} (hx : x ∈ factorizations (q * m)) :
    ∃ d s, x = (q * d) ::ₘ s ∧ d * s.prod = m ∧ ∀ t ∈ s, ¬ q ∣ t := by
  have hprod := factorization_prod hx
  have hd : q ∣ x.prod := by rw [hprod]; exact dvd_mul_right q m
  obtain ⟨t, ht, hqt⟩ := prime_mem_of_dvd_prod hq x hd
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ht
  obtain ⟨d, rfl⟩ := hqt
  have hm : d * s.prod = m := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_assoc] using hprod)
  refine ⟨d, s, rfl, hm, ?_⟩
  intro t ht hqt
  apply hqm
  rw [← hm]
  exact dvd_mul_of_dvd_right (hqt.trans (Multiset.dvd_prod ht)) d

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

private lemma divisor_factor_not_dvd {q N d : ℕ} (hqn : ¬ q ∣ N)
    (hd : d ∣ N) {s : Multiset ℕ} (hs : s ∈ factorizations d) :
    ∀ t ∈ s, ¬ q ∣ t := by
  intro t ht hqt
  apply hqn
  apply dvd_trans _ hd
  rw [← factorization_prod hs]
  exact hqt.trans (Multiset.dvd_prod ht)

theorem simple_prime_factorizationCount {q N k : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) (hk : 1 ≤ k) :
    factorizationCount (q * N) k = ∑ d ∈ N.divisors, factorizationCount d (k - 1) := by
  classical
  let S := N.divisors.sigma (fun d => (factorizations d).filter (fun s => s.card = k - 1))
  have hsum : S.card = ∑ d ∈ N.divisors, factorizationCount d (k - 1) :=
    Finset.card_sigma _ _
  rw [← hsum]
  unfold factorizationCount
  symm
  apply Finset.card_bij (fun a _ => (q * (N / a.1)) ::ₘ a.2)
  · intro a ha
    obtain ⟨hd, hs⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
    have hdv := (Nat.mem_divisors.mp hd).1
    have hdp : 0 < a.1 := Nat.pos_of_dvd_of_pos hdv hN
    have hquot : 0 < N / a.1 := Nat.div_pos (Nat.le_of_dvd hN hdv) hdp
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_factorizations_iff.mpr
      constructor
      · simp only [Multiset.prod_cons, factorization_prod hs]
        rw [mul_assoc, Nat.div_mul_cancel hdv]
      · intro t ht
        rcases Multiset.mem_cons.mp ht with rfl | ht
        · nlinarith [hq.two_le]
        · exact factorization_factors hs t ht
    · simp only [Multiset.card_cons, hc]
      omega
  · intro a ha b hb hab
    obtain ⟨had, has⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hbd, hbs⟩ := Finset.mem_sigma.mp hb
    have hag := (Finset.mem_filter.mp has).1
    have hbg := (Finset.mem_filter.mp hbs).1
    have hnot := divisor_factor_not_dvd hqn (Nat.mem_divisors.mp had).1 hag
    rcases Multiset.cons_eq_cons.mp hab with ⟨_, hs⟩ | ⟨_, s, has', _⟩
    · have hd : a.1 = b.1 := by
        rw [← factorization_prod hag, ← factorization_prod hbg, hs]
      exact Sigma.ext hd (heq_of_eq hs)
    · exact (hnot (q * (N / b.1)) (by rw [has']; simp) (dvd_mul_right _ _)).elim
  · intro x hx
    obtain ⟨hxm, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨d, s, hxs, hprod, _⟩ := simple_prime_split hq hqn hxm
    have hsg : ∀ t ∈ s, 2 ≤ t := by
      intro t ht
      exact factorization_factors hxm t (by rw [hxs]; simp [ht])
    have hsp : 0 < s.prod := good_prod_pos hsg
    have hdv : s.prod ∣ N := ⟨d, by simpa [mul_comm] using hprod.symm⟩
    have hquot : N / s.prod = d := by rw [← hprod, Nat.mul_div_left _ hsp]
    refine ⟨⟨s.prod, s⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, hN.ne'⟩,
      Finset.mem_filter.mpr ⟨mem_factorizations_iff.mpr ⟨rfl, hsg⟩, ?_⟩⟩, ?_⟩
    · change s.card = k - 1
      rw [hxs, Multiset.card_cons] at hxc
      omega
    · simpa [hquot] using hxs.symm

attribute [local irreducible] factorizations

private lemma squarefree_good_nodup {s : Multiset ℕ}
    (hs : Squarefree s.prod) (hg : ∀ a ∈ s, 2 ≤ a) : s.Nodup := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsq : Squarefree (a * s.prod) := by simpa using hs
    have ha : a ∉ s := by
      intro hmem
      have hu := hsq a (mul_dvd_mul (dvd_refl a) (Multiset.dvd_prod hmem))
      have he := Nat.isUnit_iff.mp hu
      have := hg a (by simp)
      omega
    exact Multiset.nodup_cons.mpr ⟨ha, ih hsq.of_mul_right (fun b hb => hg b (by simp [hb]))⟩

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

theorem simple_prime_power_factorizationCount {p q a k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hk : 1 ≤ k) :
    factorizationCount (q * p ^ a) k =
      ∑ s ∈ Finset.range (a + 1), integerPartitionCount s (k - 1) := by
  have hqn : ¬ q ∣ p ^ a := fun h => hpq ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one).symm
  rw [simple_prime_factorizationCount hq hqn (pow_pos hp.pos a) hk,
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro s _
  exact prime_power_factorizationCount hp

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

-- Rank numbers: the number of factorizations with a given number of factors.

namespace OMA.S_oeis_a369713

/-! ### Definition and basic properties -/

/-- The rank number `W_k(n)`: the number of unordered factorizations of `n` into exactly `k`
factors larger than one. -/
def rankNumber (n k : ℕ) : ℕ :=
  ((factorizations n).filter (fun x => x.card = k)).card

theorem rankNumber_eq_factorizationCount (n k : ℕ) :
    rankNumber n k = factorizationCount n k := rfl

theorem rankNumber_one_right {n : ℕ} (hn : 1 < n) : rankNumber n 1 = 1 := by
  rw [rankNumber, Finset.card_eq_one]
  refine ⟨{n}, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
    have h := factorization_prod hx
    simp only [Multiset.prod_singleton] at h
    rw [h]
  · rintro rfl
    exact ⟨mem_factorizations_iff.mpr ⟨by simp, by simp; omega⟩, by simp⟩

theorem rankNumber_zero_right (n : ℕ) : rankNumber n 0 = if n = 1 then 1 else 0 := by
  rw [rankNumber]
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Multiset.card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨mem_factorizations_iff.mpr ⟨by simp, by simp⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hc
    rw [Multiset.card_eq_zero] at hc
    subst hc
    exact h (factorization_prod hx).symm

theorem rankNumber_one (k : ℕ) : rankNumber 1 k = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simpa using rankNumber_zero_right 1
  · rw [rankNumber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hc
    rw [factorization_one hx] at hc
    exact h hc.symm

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

/-- The rank numbers add up to the number of all factorizations. -/
theorem sum_rankNumber (n : ℕ) :
    ∑ k ∈ Finset.range (n.primeFactorsList.length + 1), rankNumber n k =
      (factorizations n).card := by
  classical
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  have h := card_le_primeFactorsList_length (factorization_factors hx)
  rw [factorization_prod hx] at h
  exact Finset.mem_range.mpr (by omega)

/-! ### Adjoining one simple prime -/

/-- One simple prime, divisor form (copied result restated): for a prime `q` not dividing `N`,
`W_k(qN) = Σ_{d ∣ N} W_{k-1}(d)`. -/
theorem rankNumber_simple_prime_divisors {q N k : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (hN : 0 < N) (hk : 1 ≤ k) :
    rankNumber (q * N) k = ∑ d ∈ N.divisors, rankNumber d (k - 1) :=
  simple_prime_factorizationCount hq hqn hN hk

private lemma not_dvd_of_mem {q N : ℕ} (hqN : ¬ q ∣ N) {s : Multiset ℕ}
    (hs : s ∈ factorizations N) {t : ℕ} (ht : t ∈ s) : ¬ q ∣ t := fun h =>
  hqN (h.trans ((Multiset.dvd_prod ht).trans (factorization_prod hs).dvd))

/-- One simple prime, element form: the new prime either is a factor by itself or is attached
to one of the distinct factor values of a factorization of `N`. -/
theorem rankNumber_mul_prime {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N) (k : ℕ) :
    rankNumber (q * N) (k + 1) = rankNumber N k +
      ∑ x ∈ (factorizations N).filter (fun x => x.card = k + 1), x.toFinset.card := by
  classical
  have hN0 : N ≠ 0 := by rintro rfl; exact hqN (dvd_zero q)
  have hq2 := hq.two_le
  rw [rankNumber, ← Finset.card_filter_add_card_filter_not (fun x => q ∈ x),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · -- the factor `q` stands alone
    symm
    apply Finset.card_bij (fun s _ => q ::ₘ s)
    · intro s hs
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩, by simp [hc], by simp⟩
      · simp [factorization_prod hs]
      · intro t ht
        rcases Multiset.mem_cons.mp ht with rfl | ht
        · exact hq2
        · exact factorization_factors hs t ht
    · intro s _ t _ h
      exact (Multiset.cons_inj_right q).mp h
    · intro x hx
      obtain ⟨hx, hc, hqx⟩ := Finset.mem_filter.mp hx |>.imp_right id
      refine ⟨x.erase q, Finset.mem_filter.mpr ⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩, ?_⟩,
        Multiset.cons_erase hqx⟩
      · have h := factorization_prod hx
        rw [← Multiset.cons_erase hqx, Multiset.prod_cons] at h
        exact Nat.eq_of_mul_eq_mul_left hq.pos h
      · exact fun t ht => factorization_factors hx t (Multiset.mem_of_mem_erase ht)
      · rw [Multiset.card_erase_of_mem hqx, hc]; rfl
  · -- the prime `q` is attached to a factor `t`
    rw [← Finset.card_sigma]
    symm
    apply Finset.card_bij (fun a _ => (q * a.2) ::ₘ a.1.erase a.2)
    · intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp ha1
      have ht : a.2 ∈ a.1 := Multiset.mem_toFinset.mp ha2
      have ht2 := factorization_factors hs a.2 ht
      refine Finset.mem_filter.mpr ⟨mem_factorizations_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [Multiset.prod_cons, mul_assoc, Multiset.prod_erase ht, factorization_prod hs]
      · intro t htm
        rcases Multiset.mem_cons.mp htm with rfl | htm
        · nlinarith
        · exact factorization_factors hs t (Multiset.mem_of_mem_erase htm)
      · rw [Multiset.card_cons, Multiset.card_erase_of_mem ht, hc]; rfl
      · intro hmem
        rcases Multiset.mem_cons.mp hmem with h | h
        · nlinarith
        · exact not_dvd_of_mem hqN hs (Multiset.mem_of_mem_erase h) (dvd_refl q)
    · intro a ha b hb h
      obtain ⟨ha1, ha2⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_sigma.mp hb
      have hta : a.2 ∈ a.1 := Multiset.mem_toFinset.mp ha2
      have htb : b.2 ∈ b.1 := Multiset.mem_toFinset.mp hb2
      have hsa := (Finset.mem_filter.mp ha1).1
      have hsb := (Finset.mem_filter.mp hb1).1
      have h2 : a.2 = b.2 := by
        by_contra hne
        have hne' : q * a.2 ≠ q * b.2 := fun h' => hne (Nat.eq_of_mul_eq_mul_left hq.pos h')
        have hmem : q * a.2 ∈ (q * b.2) ::ₘ b.1.erase b.2 := by rw [← h]; simp
        rcases Multiset.mem_cons.mp hmem with h' | h'
        · exact hne' h'
        · exact not_dvd_of_mem hqN hsb (Multiset.mem_of_mem_erase h') (dvd_mul_right q _)
      rw [h2] at h
      have h1 : a.1.erase b.2 = b.1.erase b.2 := (Multiset.cons_inj_right _).mp h
      have h1' : a.1 = b.1 :=
        calc a.1 = a.2 ::ₘ a.1.erase a.2 := (Multiset.cons_erase hta).symm
          _ = b.2 ::ₘ b.1.erase b.2 := by rw [h2, h1]
          _ = b.1 := Multiset.cons_erase htb
      exact Sigma.ext h1' (heq_of_eq h2)
    · intro x hx
      obtain ⟨hx, hc, hqx⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, s, rfl, hds, hsq⟩ := simple_prime_split hq hqN hx
      have hd0 : d ≠ 0 := by rintro rfl; simp at hds; exact hN0 hds.symm
      have hd1 : d ≠ 1 := by rintro rfl; exact hqx (by simp)
      have hfs : ∀ t ∈ s, 2 ≤ t := fun t ht => factorization_factors hx t (by simp [ht])
      refine ⟨⟨d ::ₘ s, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_factorizations_iff.mpr ⟨by simpa using hds, ?_⟩, ?_⟩, by simp⟩, by simp⟩
      · intro t ht
        rcases Multiset.mem_cons.mp ht with rfl | ht
        · omega
        · exact hfs t ht
      · simpa using hc

/-- For squarefree `N`, attaching a simple prime gives the Stirling recurrence. -/
theorem rankNumber_mul_prime_squarefree {q N : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N)
    (hN : Squarefree N) (k : ℕ) :
    rankNumber (q * N) (k + 1) = rankNumber N k + (k + 1) * rankNumber N (k + 1) := by
  rw [rankNumber_mul_prime hq hqN k]
  congr 1
  rw [rankNumber, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  have hnd := squarefree_good_nodup (by rwa [factorization_prod hx]) (factorization_factors hx)
  rw [Multiset.toFinset_card_of_nodup hnd, hc]

/-! ### Squarefree numbers: Stirling numbers of the second kind -/

/-- For squarefree `n` with `d` prime factors, `W_k(n) = S(d, k)`. -/
theorem rankNumber_squarefree {n : ℕ} (hn : Squarefree n) (k : ℕ) :
    rankNumber n k = Nat.stirlingSecond n.primeFactors.card k := by
  induction h : n.primeFactors.card generalizing n k with
  | zero =>
    have h1 : n = 1 := by
      rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp h) with h0 | h1
      · subst h0; exact absurd hn (not_squarefree_zero (R := ℕ))
      · exact h1
    subst h1
    rw [rankNumber_one]
    cases k <;> simp
  | succ d ih =>
    obtain ⟨q, hqm⟩ := Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)
    have hq := Nat.prime_of_mem_primeFactors hqm
    obtain ⟨N, rfl⟩ := Nat.dvd_of_mem_primeFactors hqm
    have hN0 : N ≠ 0 := by rintro rfl; simp at hn
    have hqN : ¬ q ∣ N := by
      rintro ⟨r, rfl⟩
      have hu := hn q ⟨r, by ring⟩
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp hu)
    have hNs : Squarefree N := hn.of_mul_right
    have hcard : N.primeFactors.card = d := by
      rw [Nat.primeFactors_mul hq.ne_zero hN0, hq.primeFactors] at h
      rw [Finset.card_union_of_disjoint (by
        simp only [Finset.disjoint_singleton_left]
        exact fun hm => hqN (Nat.dvd_of_mem_primeFactors hm))] at h
      simpa [add_comm] using h
    cases k with
    | zero =>
      rw [rankNumber_zero_right, if_neg (by nlinarith [hq.two_le, Nat.pos_of_ne_zero hN0])]
      rfl
    | succ k =>
      rw [rankNumber_mul_prime_squarefree hq hqN hNs k, ih hNs k hcard, ih hNs (k + 1) hcard,
        Nat.stirlingSecond_succ_succ]
      ring

/-! ### Prime powers: partitions into a given number of parts -/

/-- For a prime power, `W_k(p^m)` is the number of partitions of `m` into exactly `k` parts. -/
theorem rankNumber_prime_pow {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    rankNumber (p ^ m) k =
      (Finset.univ.filter (fun π : Nat.Partition m => π.parts.card = k)).card := by
  classical
  rw [rankNumber_eq_factorizationCount, prime_power_factorizationCount hp, integerPartitionCount]
  apply Finset.card_bij (fun s hs => (⟨s, fun hi => (mem_positivePartitions.mp
      (Finset.mem_filter.mp hs).1).2 _ hi,
      (mem_positivePartitions.mp (Finset.mem_filter.mp hs).1).1⟩ : Nat.Partition m))
  · intro s hs
    simpa using (Finset.mem_filter.mp hs).2
  · intro s _ t _ h
    exact congrArg Nat.Partition.parts h
  · intro π hπ
    refine ⟨π.parts, Finset.mem_filter.mpr ⟨mem_positivePartitions.mpr
      ⟨π.parts_sum, fun b hb => π.parts_pos hb⟩, (Finset.mem_filter.mp hπ).2⟩, rfl⟩


/-! ### Small examples -/

private lemma primeFactorsList_length_prime_mul_pow {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q * p ^ a).primeFactorsList.length = a + 1 := by
  rw [(Nat.perm_primeFactorsList_mul hq.ne_zero (pow_ne_zero a hp.ne_zero)).length_eq,
    List.length_append, Nat.primeFactorsList_prime hq, hp.primeFactorsList_pow]
  simp [add_comm]

private lemma rankNumber_prime_mul_pow {p q a k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    rankNumber (q * p ^ a) (k + 1) =
      ∑ s ∈ Finset.range (a + 1), integerPartitionCount s k := by
  rw [rankNumber_eq_factorizationCount,
    simple_prime_power_factorizationCount hp hq hpq (by omega)]
  rfl

/-- The rank numbers of `24 = 2^3 * 3`: `(W_1, W_2, W_3, W_4) = (1, 3, 2, 1)`, and zero beyond. -/
theorem rankNumber_24 :
    rankNumber 24 1 = 1 ∧ rankNumber 24 2 = 3 ∧ rankNumber 24 3 = 2 ∧ rankNumber 24 4 = 1 ∧
      ∀ k, 4 < k → rankNumber 24 k = 0 := by
  have h : ∀ k, rankNumber 24 (k + 1) = ∑ s ∈ Finset.range 4, integerPartitionCount s k := by
    intro k
    rw [show (24 : ℕ) = 3 * 2 ^ 3 by norm_num]
    exact rankNumber_prime_mul_pow Nat.prime_two Nat.prime_three (by norm_num)
  refine ⟨by rw [h 0]; decide +kernel, by rw [h 1]; decide +kernel, by rw [h 2]; decide +kernel,
    by rw [h 3]; decide +kernel, fun k hk => rankNumber_eq_zero_of_lt ?_⟩
  rw [show (24 : ℕ) = 3 * 2 ^ 3 by norm_num,
    primeFactorsList_length_prime_mul_pow Nat.prime_two Nat.prime_three]
  omega

/-- The rank numbers of a fourth prime power: `(W_1, W_2, W_3, W_4) = (1, 2, 1, 1)`. -/
theorem rankNumber_prime_pow_four {p : ℕ} (hp : p.Prime) :
    rankNumber (p ^ 4) 1 = 1 ∧ rankNumber (p ^ 4) 2 = 2 ∧ rankNumber (p ^ 4) 3 = 1 ∧
      rankNumber (p ^ 4) 4 = 1 := by
  simp only [rankNumber_eq_factorizationCount, prime_power_factorizationCount hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Log-concavity of the rank numbers fails for `p ^ 4` at `k = 3`: `W_3^2 < W_2 W_4`. -/
theorem rankNumber_prime_pow_four_not_logConcave {p : ℕ} (hp : p.Prime) :
    rankNumber (p ^ 4) 3 ^ 2 < rankNumber (p ^ 4) 2 * rankNumber (p ^ 4) 4 := by
  obtain ⟨-, h2, h3, h4⟩ := rankNumber_prime_pow_four hp
  rw [h2, h3, h4]
  norm_num

/-! ### The inequality `W_2^2 ≥ W_1 W_3` -/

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


/-! ### The kernel identity for several simple primes -/

theorem rankNumber_zero_left (k : ℕ) : rankNumber 0 k = 0 := by
  rw [rankNumber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx _
  exact (good_prod_pos (factorization_factors hx)).ne' (factorization_prod hx)

/-- The `k`-th rank numbers as an arithmetic function. -/
def rankFn (k : ℕ) : ArithmeticFunction ℕ := ⟨fun n => rankNumber n k, rankNumber_zero_left k⟩

theorem rankFn_apply (k n : ℕ) : rankFn k n = rankNumber n k := rfl

/-- The kernel `K_N(k, r) = Σ_{d ∣ N} W_{k-r}(d) ζ^r(N/d)` (zero for `r > k`); `ζ^r` is the
`r`-th Dirichlet power of `ζ`. -/
def rankKernel (N k r : ℕ) : ℕ :=
  if r ≤ k then (rankFn (k - r) * ArithmeticFunction.zeta ^ r) N else 0

private lemma sum_divisors_mul_of_coprime {N M : ℕ} (h : N.Coprime M) (f : ℕ → ℕ) :
    ∑ e ∈ (N * M).divisors, f e = ∑ a ∈ N.divisors, ∑ b ∈ M.divisors, f (a * b) := by
  rw [Nat.Coprime.divisors_mul h, Finset.sum_map]
  exact (Finset.sum_attach (N.divisors ×ˢ M.divisors) (fun p => f (p.1 * p.2))).trans
    (Finset.sum_product _ _ _)

private lemma card_primeFactors_prime_mul {q b : ℕ} (hq : q.Prime) (hqb : ¬ q ∣ b) (hb : b ≠ 0) :
    (q * b).primeFactors.card = b.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul hq.ne_zero hb, hq.primeFactors, Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_singleton_left]
    exact fun hm => hqb (Nat.dvd_of_mem_primeFactors hm))]
  simp [add_comm]

private lemma squarefree_split {M : ℕ} (hM : Squarefree M) (h1 : M ≠ 1) :
    ∃ q M', q.Prime ∧ M = q * M' ∧ ¬ q ∣ M' ∧ M' < M ∧ Squarefree M' := by
  have hM0 : M ≠ 0 := by rintro rfl; exact not_squarefree_zero (R := ℕ) hM
  obtain ⟨q, hq, ⟨M', rfl⟩⟩ := Nat.exists_prime_and_dvd h1
  have hM'0 : M' ≠ 0 := by rintro rfl; simp at hM0
  refine ⟨q, M', hq, rfl, ?_, ?_, hM.of_mul_right⟩
  · rintro ⟨r, rfl⟩
    exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hM q ⟨r, by ring⟩))
  · have := hq.two_le
    have := Nat.pos_of_ne_zero hM'0
    nlinarith

/-- `Σ_{b ∣ M} S(ω(b), r) = S(ω(M) + 1, r + 1)` for squarefree `M`. -/
theorem sum_divisors_stirlingSecond {M : ℕ} (hM : Squarefree M) (r : ℕ) :
    ∑ b ∈ M.divisors, Nat.stirlingSecond b.primeFactors.card r =
      Nat.stirlingSecond (M.primeFactors.card + 1) (r + 1) := by
  induction M using Nat.strong_induction_on generalizing r with
  | _ M ih =>
  by_cases h1 : M = 1
  · subst h1
    cases r with
    | zero => simp [Nat.stirlingSecond_self]
    | succ r => simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < r + 2)]
  obtain ⟨q, M', hq, rfl, hqM', hlt, hM'⟩ := squarefree_split hM h1
  have hM'0 : M' ≠ 0 := by rintro rfl; exact not_squarefree_zero (R := ℕ) hM'
  have hcop : q.Coprime M' := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqM'
  have hb : ∀ b ∈ M'.divisors, (q * b).primeFactors.card = b.primeFactors.card + 1 := by
    intro b hbm
    have hbd := Nat.dvd_of_mem_divisors hbm
    exact card_primeFactors_prime_mul hq (fun h => hqM' (h.trans hbd))
      (Nat.pos_of_dvd_of_pos hbd (Nat.pos_of_ne_zero hM'0)).ne'
  have e1 : ∑ b ∈ (q * M').divisors, Nat.stirlingSecond b.primeFactors.card r =
      ∑ b ∈ M'.divisors, Nat.stirlingSecond b.primeFactors.card r +
        ∑ b ∈ M'.divisors, Nat.stirlingSecond (b.primeFactors.card + 1) r := by
    rw [sum_divisors_mul_of_coprime hcop, hq.divisors, Finset.sum_pair hq.one_lt.ne]
    simp only [one_mul]
    congr 1
    exact Finset.sum_congr rfl (fun b hbm => by rw [hb b hbm])
  rw [e1, card_primeFactors_prime_mul hq hqM' hM'0]
  cases r with
  | zero =>
    have h0 : ∀ b ∈ M'.divisors, Nat.stirlingSecond (b.primeFactors.card + 1) 0 = 0 :=
      fun _ _ => rfl
    rw [Finset.sum_eq_zero h0, add_zero, ih M' hlt hM' 0, Nat.stirlingSecond_one_right,
      Nat.stirlingSecond_one_right]
  | succ r =>
    have e2 : ∑ b ∈ M'.divisors, Nat.stirlingSecond (b.primeFactors.card + 1) (r + 1) =
        (r + 1) * ∑ b ∈ M'.divisors, Nat.stirlingSecond b.primeFactors.card (r + 1) +
          ∑ b ∈ M'.divisors, Nat.stirlingSecond b.primeFactors.card r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b _ => Nat.stirlingSecond_succ_succ _ _)
    rw [e2, ih M' hlt hM' r, ih M' hlt hM' (r + 1),
      Nat.stirlingSecond_succ_succ (M'.primeFactors.card + 1) (r + 1)]
    ring

/-- The kernel identity (Theorem 2.4 of the rank-numbers report) in the language of
integers: for squarefree `M` coprime to `N`, with `j = ω(M)`,
`W_k(N M) = Σ_r S(j, r) K_N(k, r)`. -/
theorem rankNumber_kernel_identity {N M : ℕ} (hN : 0 < N) (hM : Squarefree M)
    (hNM : N.Coprime M) (k : ℕ) :
    rankNumber (N * M) k = ∑ r ∈ Finset.range (M.primeFactors.card + 1),
      Nat.stirlingSecond M.primeFactors.card r * rankKernel N k r := by
  induction M using Nat.strong_induction_on generalizing N k with
  | _ M ih =>
  by_cases h1 : M = 1
  · subst h1
    simp only [mul_one, Nat.primeFactors_one, Finset.card_empty, zero_add, Finset.sum_range_one,
      Nat.stirlingSecond_zero, one_mul, rankKernel, if_pos (Nat.zero_le k), Nat.sub_zero,
      pow_zero, rankFn_apply]
  obtain ⟨q, M', hq, rfl, hqM', hlt, hM'⟩ := squarefree_split hM h1
  have hM'0 : M' ≠ 0 := by rintro rfl; exact not_squarefree_zero (R := ℕ) hM'
  have hNq : N.Coprime q := Nat.Coprime.coprime_dvd_right (dvd_mul_right q M') hNM
  have hNM' : N.Coprime M' := Nat.Coprime.coprime_dvd_right (dvd_mul_left M' q) hNM
  have hqN : ¬ q ∣ N := fun h => hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hNq.symm h)
  have hX : ¬ q ∣ N * M' := fun h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hqN h
    · exact hqM' h
  have hX0 : 0 < N * M' := Nat.mul_pos hN (Nat.pos_of_ne_zero hM'0)
  rw [show N * (q * M') = q * (N * M') by ring, card_primeFactors_prime_mul hq hqM' hM'0]
  cases k with
  | zero =>
    rw [rankNumber_zero_right, if_neg (by nlinarith [hq.two_le])]
    symm
    apply Finset.sum_eq_zero
    intro r _
    cases r with
    | zero => simp
    | succ r => simp [rankKernel]
  | succ k =>
    rw [rankNumber_simple_prime_divisors hq hX hX0 (by omega), Nat.add_sub_cancel,
      sum_divisors_mul_of_coprime hNM']
    have step : ∀ a ∈ N.divisors, ∀ b ∈ M'.divisors, rankNumber (a * b) k =
        ∑ r ∈ Finset.range (M'.primeFactors.card + 1),
          Nat.stirlingSecond b.primeFactors.card r * rankKernel a k r := by
      intro a ha b hb
      have had := Nat.dvd_of_mem_divisors ha
      have hbd := Nat.dvd_of_mem_divisors hb
      have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbd (Nat.pos_of_ne_zero hM'0)
      have hblt : b < q * M' := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hM'0) hbd) hlt
      rw [ih b hblt (Nat.pos_of_dvd_of_pos had hN) (Squarefree.squarefree_of_dvd hbd hM')
        (Nat.Coprime.coprime_dvd_right hbd (Nat.Coprime.coprime_dvd_left had hNM')) k]
      have hle : b.primeFactors.card ≤ M'.primeFactors.card :=
        Finset.card_le_card (Nat.primeFactors_mono hbd hM'0)
      apply Finset.sum_subset
      · intro r hr
        simp only [Finset.mem_range] at hr ⊢
        omega
      · intro r _ hr
        simp only [Finset.mem_range, not_lt] at hr
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), zero_mul]
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => step a ha b hb))]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
    have hB : ∀ r, ∑ a ∈ N.divisors, rankKernel a k r = rankKernel N (k + 1) (r + 1) := by
      intro r
      unfold rankKernel
      by_cases hr : r ≤ k
      · rw [if_pos (by omega), Nat.add_sub_add_right]
        simp only [if_pos hr]
        rw [← ArithmeticFunction.mul_zeta_apply, pow_succ, mul_assoc]
      · rw [if_neg (by omega)]
        simp [hr]
    have hterm : ∀ r, ∑ a ∈ N.divisors, ∑ b ∈ M'.divisors,
        Nat.stirlingSecond b.primeFactors.card r * rankKernel a k r =
          Nat.stirlingSecond (M'.primeFactors.card + 1) (r + 1) * rankKernel N (k + 1) (r + 1) := by
      intro r
      rw [← sum_divisors_stirlingSecond hM' r, ← hB r, Finset.sum_mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_range_succ' _ (M'.primeFactors.card + 1)]
    simp

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.rankNumber
#print axioms OMA.S_oeis_a369713.rankNumber_eq_factorizationCount
#print axioms OMA.S_oeis_a369713.rankNumber_one_right
#print axioms OMA.S_oeis_a369713.rankNumber_zero_right
#print axioms OMA.S_oeis_a369713.rankNumber_one
#print axioms OMA.S_oeis_a369713.rankNumber_eq_zero_of_lt
#print axioms OMA.S_oeis_a369713.sum_rankNumber
#print axioms OMA.S_oeis_a369713.rankNumber_simple_prime_divisors
#print axioms OMA.S_oeis_a369713.rankNumber_mul_prime
#print axioms OMA.S_oeis_a369713.rankNumber_mul_prime_squarefree
#print axioms OMA.S_oeis_a369713.rankNumber_squarefree
#print axioms OMA.S_oeis_a369713.rankNumber_prime_pow
#print axioms OMA.S_oeis_a369713.rankNumber_24
#print axioms OMA.S_oeis_a369713.rankNumber_prime_pow_four
#print axioms OMA.S_oeis_a369713.rankNumber_prime_pow_four_not_logConcave
#print axioms OMA.S_oeis_a369713.rankNumber_one_right_le_one
#print axioms OMA.S_oeis_a369713.tripleSplit
#print axioms OMA.S_oeis_a369713.rankNumber_three_le_sq
#print axioms OMA.S_oeis_a369713.rankNumber_logConcave_two
#print axioms OMA.S_oeis_a369713.rankNumber_zero_left
#print axioms OMA.S_oeis_a369713.rankFn
#print axioms OMA.S_oeis_a369713.rankFn_apply
#print axioms OMA.S_oeis_a369713.rankKernel
#print axioms OMA.S_oeis_a369713.sum_divisors_stirlingSecond
#print axioms OMA.S_oeis_a369713.rankNumber_kernel_identity
