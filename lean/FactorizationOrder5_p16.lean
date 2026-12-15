-- Self-contained companion of FactorizationOrder5.lean: the declarations needed for the
-- whole-poset certificate of p^16 are copied verbatim from that file.

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic

-- Official declarations below are copied verbatim from A369713.lean.

namespace OMA.S_oeis_a369713

def factorizations (n : ℕ) : Finset (Multiset ℕ) :=
  (((Finset.range (n + 1)).biUnion fun k =>
    ((Finset.Icc 2 n).sym k).image Sym.toMultiset).filter fun f => f.prod = n)

def Refines (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y

open Classical in
def FollowsMoebius (n : ℕ) (mu : Multiset ℕ → ℤ) : Prop :=
  let top : Multiset ℕ := if n = 1 then 0 else {n}
  mu top = 1 ∧ ∀ x ∈ factorizations n, x ≠ top →
    mu x = -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), mu y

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

theorem refines_card_lt {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (hne : x ≠ y) (h : Refines x y) : y.card < x.card := by
  obtain ⟨hle, he⟩ := refines_card hy h
  exact lt_of_le_of_ne hle (fun h => hne (he h))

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

private theorem good_prod_one {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t)
    (hp : x.prod = 1) : x = 0 := by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro t ht
  have hd : t ∣ 1 := by simpa [hp] using Multiset.dvd_prod ht
  have ht1 := Nat.dvd_one.mp hd
  have ht2 := hx t ht
  omega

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

private theorem empty_or_cons (x : Multiset ℕ) : x = 0 ∨ ∃ t s, x = t ::ₘ s := by
  induction x using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons t s _ => exact Or.inr ⟨t, s, rfl⟩

private theorem good_prod_prime {p : ℕ} (hp : p.Prime) {x : Multiset ℕ}
    (hx : ∀ t ∈ x, 2 ≤ t) (hprod : x.prod = p) : x = {p} := by
  obtain rfl | ⟨t, s, rfl⟩ := empty_or_cons x
  · simp at hprod
    exact (hp.ne_one hprod.symm).elim
  have ht : 2 ≤ t := hx t (by simp)
  have hs : ∀ a ∈ s, 2 ≤ a := fun a ha => hx a (by simp [ha])
  have hd : t ∣ p := by rw [← hprod]; exact Multiset.dvd_prod (by simp)
  have htp : t = p := (hp.eq_one_or_self_of_dvd t hd).resolve_left (by omega)
  subst t
  have hsprod : s.prod = 1 := by
    have h : p * s.prod = p * 1 := by simpa using hprod
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [good_prod_one hs hsprod]
  rfl

open Classical in
noncomputable def pairMerges (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  ((x.powersetCard 2).map (fun s => ({s.prod} : Multiset ℕ) + (x - s))).toFinset

theorem pairMerges_card_le (x : Multiset ℕ) : (pairMerges x).card ≤ x.card.choose 2 := by
  classical
  exact (Multiset.toFinset_card_le _).trans_eq (by simp [Multiset.card_powersetCard])

private theorem pair_merge_properties {n : ℕ} {x z : Multiset ℕ}
    (hx : x ∈ factorizations n) (hz : z ∈ pairMerges x) :
    z ∈ factorizations n ∧ z.card + 1 = x.card ∧ Refines x z := by
  classical
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨hs, hc⟩ := Multiset.mem_powersetCard.mp hs
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
  obtain ⟨t, rfl⟩ := exists_add_of_le hs
  have ha : 2 ≤ a := factorization_factors hx a (by simp)
  have hb : 2 ≤ b := factorization_factors hx b (by simp)
  have ht : ∀ u ∈ t, 2 ≤ u := fun u hu => factorization_factors hx u (by simp [hu])
  have hz_eq : ({({a, b} : Multiset ℕ).prod} : Multiset ℕ) + ({a, b} + t - {a, b}) = (a * b) ::ₘ t := by simp
  rw [hz_eq]
  refine ⟨?_, ?_, ?_⟩
  · apply mem_factorizations_iff.mpr
    constructor
    · simpa [mul_assoc] using factorization_prod hx
    · intro u hu
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · nlinarith
      · exact ht u hu
  · simp
  · refine ⟨({a, b} : Multiset ℕ) ::ₘ t.map (fun u => ({u} : Multiset ℕ)), ?_, ?_⟩
    · simp only [Multiset.sum_cons, Multiset.sum_map_singleton]
    · simp

private theorem card_sum_eq_of_singletons (b : Multiset (Multiset ℕ))
    (h : ∀ c ∈ b, c.card = 1) : b.sum.card = b.card := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons c b ih =>
    have hc := h c (by simp)
    have hb := ih (fun d hd => h d (by simp [hd]))
    simp [hc, hb, Nat.add_comm]

private theorem strict_refines_pair {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (hne : x ≠ y) (hxy : Refines x y) :
    ∃ z ∈ pairMerges x, Refines z y := by
  classical
  obtain ⟨b, rfl, rfl⟩ := hxy
  have hex : ∃ c ∈ b, 2 ≤ c.card := by
    by_contra hh
    push Not at hh
    have hsingle : ∀ c ∈ b, c.card = 1 := by
      intro c hc
      have hlt := hh c hc
      have hc0 : c ≠ 0 := by
        intro he
        have hp := factorization_factors hy c.prod (Multiset.mem_map_of_mem _ hc)
        simp [he] at hp
      have hpos := Multiset.card_pos.mpr hc0
      omega
    have he := (refines_card hy (show Refines b.sum (b.map Multiset.prod) from ⟨b, rfl, rfl⟩)).2
    apply hne
    apply he
    simpa using (card_sum_eq_of_singletons b hsingle).symm
  obtain ⟨c, hc, hc2⟩ := hex
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
  obtain rfl | ⟨a, w, rfl⟩ := empty_or_cons c
  · simp at hc2
  obtain rfl | ⟨d, w, rfl⟩ := empty_or_cons w
  · simp at hc2
  let z : Multiset ℕ := (a * d) ::ₘ (w + v.sum)
  refine ⟨z, ?_, ?_⟩
  · apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_map.mpr
    refine ⟨({a, d} : Multiset ℕ), Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, ?_⟩
    · simp only [Multiset.sum_cons, Multiset.insert_eq_cons, Multiset.cons_add]
      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    · simp [z, Multiset.cons_add]
  · refine ⟨((a * d) ::ₘ w) ::ₘ v, ?_, ?_⟩
    · simp [z]
    · simp [mul_assoc]

theorem factorization_le_iff {n : ℕ} (x y : Factorization n) : x ≤ y ↔ Refines x.val y.val := Iff.rfl

-- Further official declarations copied verbatim from A369713.lean.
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


-- Further official declarations copied verbatim from A369713.lean.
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

-- New order-structure results.

/-- Replacing exactly two factor occurrences by their product. -/
def ElementaryMerge (x y : Multiset ℕ) : Prop :=
  ∃ a b : ℕ, ∃ s : Multiset ℕ, x = a ::ₘ b ::ₘ s ∧ y = (a * b) ::ₘ s

lemma mem_pairMerges_iff {x y : Multiset ℕ} :
    y ∈ pairMerges x ↔ ElementaryMerge x y := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp h)
    obtain ⟨hs, hc⟩ := Multiset.mem_powersetCard.mp hs
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    obtain ⟨t, rfl⟩ := exists_add_of_le hs
    exact ⟨a, b, t, by simp, by simp⟩
  · rintro ⟨a, b, s, rfl, rfl⟩
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_map.mpr
    refine ⟨{a, b}, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, ?_⟩
    · exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    · simp

theorem factorization_covBy_iff_pairMerges {n : ℕ} (x y : Factorization n) :
    x ⋖ y ↔ y.val ∈ pairMerges x.val := by
  constructor
  · intro h
    obtain ⟨z, hz, hzy⟩ := strict_refines_pair y.property
      (fun he => h.ne (Subtype.ext he)) h.le
    obtain ⟨hzmem, hcard, hxz⟩ := pair_merge_properties x.property hz
    let z' : Factorization n := ⟨z, hzmem⟩
    rcases h.eq_or_eq (show x ≤ z' from hxz) (show z' ≤ y from hzy) with he | he
    · have hc := congrArg (fun t : Factorization n => t.val.card) he
      change z.card = x.val.card at hc
      omega
    · have he' : z = y.val := congrArg Subtype.val he
      simpa [he'] using hz
  · intro h
    obtain ⟨_, hc, hxy⟩ := pair_merge_properties x.property h
    have hne : x ≠ y := by
      intro he
      have := congrArg (fun t : Factorization n => t.val.card) he
      omega
    refine ⟨lt_of_le_of_ne hxy hne, ?_⟩
    intro z hxz hzy
    have h1 := refines_card_lt z.property
      (fun he => hxz.ne (Subtype.ext he)) hxz.le
    have h2 := refines_card_lt y.property
      (fun he => hzy.ne (Subtype.ext he)) hzy.le
    omega

theorem factorization_covBy_iff_elementaryMerge {n : ℕ} (x y : Factorization n) :
    x ⋖ y ↔ ElementaryMerge x.val y.val :=
  (factorization_covBy_iff_pairMerges x y).trans mem_pairMerges_iff

theorem factorization_covBy_card {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    y.val.card + 1 = x.val.card :=
  (pair_merge_properties x.property ((factorization_covBy_iff_pairMerges x y).mp h)).2.1

private lemma good_card_le_primeFactorsList {x : Multiset ℕ}
    (hx : ∀ t ∈ x, 2 ≤ t) : x.card ≤ x.prod.primeFactorsList.length := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 2 ≤ a := hx a (by simp)
    have hs : ∀ t ∈ s, 2 ≤ t := fun t ht => hx t (by simp [ht])
    have hp := good_prod_pos hs
    have hlen := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) hp.ne').length_eq
    have han : a.primeFactorsList ≠ [] := by
      intro he
      have hprod := Nat.prod_primeFactorsList (by omega : a ≠ 0)
      simp [he] at hprod
      omega
    have hap : 0 < a.primeFactorsList.length := List.length_pos_iff.mpr han
    have hi := ih hs
    simp only [Multiset.card_cons, Multiset.prod_cons]
    simp only [List.length_append] at hlen
    omega

/-- The number of prime factors with multiplicity minus the number of factors. -/
def factorizationRank {n : ℕ} (x : Factorization n) : ℕ :=
  n.primeFactorsList.length - x.val.card

theorem factorization_card_le_omega {n : ℕ} (x : Factorization n) :
    x.val.card ≤ n.primeFactorsList.length := by
  simpa [factorization_prod x.property] using
    good_card_le_primeFactorsList (factorization_factors x.property)

theorem factorization_covBy_rank {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    factorizationRank y = factorizationRank x + 1 := by
  have hc := factorization_covBy_card h
  have hb := factorization_card_le_omega x
  unfold factorizationRank
  omega

#print axioms factorization_covBy_iff_pairMerges
#print axioms factorization_covBy_iff_elementaryMerge
#print axioms factorization_covBy_card
#print axioms factorization_card_le_omega
#print axioms factorization_covBy_rank

lemma refines_add {x y u v : Multiset ℕ} (hxy : Refines x y) (huv : Refines u v) :
    Refines (x + u) (y + v) := by
  obtain ⟨b, rfl, rfl⟩ := hxy
  obtain ⟨c, rfl, rfl⟩ := huv
  exact ⟨b + c, by simp, by simp⟩

private lemma refines_prime_cons {p : ℕ} (hp : p.Prime) {x y : Multiset ℕ}
    (hx : ∀ t ∈ x, 2 ≤ t) (h : Refines x (p ::ₘ y)) :
    ∃ s, x = p ::ₘ s ∧ Refines s y := by
  obtain ⟨b, hb, he⟩ := h
  have hpm : p ∈ b.map Multiset.prod := by rw [he]; simp
  obtain ⟨c, hc, hcp⟩ := Multiset.mem_map.mp hpm
  have hcg : ∀ t ∈ c, 2 ≤ t := by
    intro t ht
    apply hx t
    rw [← hb]
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    simp [ht]
  have hcs : c = {p} := good_prod_prime hp hcg hcp
  obtain ⟨v, hv⟩ := Multiset.exists_cons_of_mem hc
  rw [hv, hcs] at hb he
  refine ⟨v.sum, ?_, v, rfl, ?_⟩
  · simpa using hb.symm
  · simpa using he

lemma refines_strip_primes (e : Multiset ℕ) (he : ∀ p ∈ e, p.Prime)
    {x y : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) (h : Refines x (y + e)) :
    ∃ z, x = z + e ∧ Refines z y := by
  induction e using Multiset.induction_on generalizing x with
  | empty => exact ⟨x, by simp, by simpa using h⟩
  | cons p e ih =>
    obtain ⟨s, hs, hsy⟩ := refines_prime_cons (he p (by simp)) hx
      (by simpa using h)
    have hsg : ∀ t ∈ s, 2 ≤ t := fun t ht => hx t (by simp [hs, ht])
    obtain ⟨z, hz, hzy⟩ := ih (fun q hq => he q (by simp [hq])) hsg hsy
    exact ⟨z, by simp [hs, hz], hzy⟩

lemma refines_add_primes_iff (e : Multiset ℕ) (he : ∀ p ∈ e, p.Prime)
    {x y : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t) :
    Refines (x + e) (y + e) ↔ Refines x y := by
  constructor
  · intro h
    have hg : ∀ t ∈ x + e, 2 ≤ t := by
      intro t ht
      rcases Multiset.mem_add.mp ht with ht | ht
      · exact hx t ht
      · exact (he t ht).two_le
    obtain ⟨z, hz, hzy⟩ := refines_strip_primes e he hg h
    have hzx : x = z := add_right_cancel hz
    simpa [hzx] using hzy
  · exact fun h => refines_add h (refines_refl e)

/-- Adjoin a prescribed multiset of prime singleton factors. -/
def primeExtension {d n : ℕ} (e : Multiset ℕ) (he : ∀ p ∈ e, p.Prime)
    (hprod : d * e.prod = n) : Factorization d ↪o Factorization n where
  toFun x := ⟨x.val + e, mem_factorizations_iff.mpr ⟨by
    simpa [factorization_prod x.property] using hprod, by
      intro t ht
      rcases Multiset.mem_add.mp ht with ht | ht
      · exact factorization_factors x.property t ht
      · exact (he t ht).two_le⟩⟩
  inj' := by
    intro x y h
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val h))
  map_rel_iff' := by
    intro x y
    exact refines_add_primes_iff e he (factorization_factors x.property)

noncomputable def primeExtensionOrderIso {d n : ℕ} (hd : 0 < d)
    (e : Multiset ℕ) (he : ∀ p ∈ e, p.Prime) (hprod : d * e.prod = n) :
    Factorization d ≃o Set.Iic (primeExtension e he hprod ⟨top d, top_mem hd⟩) := by
  let f := primeExtension e he hprod
  let g : Factorization d → Set.Iic (f ⟨top d, top_mem hd⟩) :=
    fun x => ⟨f x, f.monotone (refines_top x.property)⟩
  refine { Equiv.ofBijective g ⟨?_, ?_⟩ with map_rel_iff' := ?_ }
  · intro x y h
    exact f.injective (congrArg Subtype.val h)
  · intro y
    have hy : Refines y.val.val (top d + e) := y.property
    obtain ⟨z, hz, hzt⟩ := refines_strip_primes e he
      (factorization_factors y.val.property) hy
    have hep : 0 < e.prod := Multiset.prod_pos (fun p hp => (he p hp).pos)
    have hzp : z.prod = d := by
      have hh := factorization_prod y.val.property
      rw [hz, Multiset.prod_add, ← hprod] at hh
      exact Nat.eq_of_mul_eq_mul_right hep hh
    have hzg : ∀ t ∈ z, 2 ≤ t := by
      intro t ht
      exact factorization_factors y.val.property t (by rw [hz]; simp [ht])
    refine ⟨⟨z, mem_factorizations_iff.mpr ⟨hzp, hzg⟩⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hz.symm
  · intro x y
    exact f.map_rel_iff

/-- The surplus singleton factors for a divisibility containment. -/
def containmentPrimes (d n : ℕ) : Multiset ℕ := (n / d).primeFactorsList

lemma containmentPrimes_prime (d n : ℕ) : ∀ p ∈ containmentPrimes d n, p.Prime := by
  intro p hp
  exact Nat.prime_of_mem_primeFactorsList hp

lemma containmentPrimes_prod {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    d * (containmentPrimes d n).prod = n := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hquot : n / d ≠ 0 := by
    have h := Nat.mul_div_cancel' hd
    intro he
    rw [he, mul_zero] at h
    omega
  simpa [containmentPrimes, Nat.prod_primeFactorsList hquot] using Nat.mul_div_cancel' hd

def containmentEmbedding {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    Factorization d ↪o Factorization n :=
  primeExtension (containmentPrimes d n) (containmentPrimes_prime d n)
    (containmentPrimes_prod hd hn)

def containmentTop {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) : Factorization n :=
  containmentEmbedding hd hn ⟨top d, top_mem (Nat.pos_of_dvd_of_pos hd hn)⟩

noncomputable def containmentOrderIso {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    Factorization d ≃o Set.Iic (containmentTop hd hn) :=
  primeExtensionOrderIso (Nat.pos_of_dvd_of_pos hd hn)
    (containmentPrimes d n) (containmentPrimes_prime d n) (containmentPrimes_prod hd hn)

theorem containmentOrderIso_apply {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (x : Factorization d) :
    (containmentOrderIso hd hn x).val.val = x.val + containmentPrimes d n := rfl

theorem containmentTop_val {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    (containmentTop hd hn).val = (if d = 1 then 0 else {d}) + containmentPrimes d n := rfl

theorem containmentOrderIso_one {n : ℕ} (hn : 0 < n) (x : Factorization 1) :
    (containmentOrderIso (one_dvd n) hn x).val.val = (n.primeFactorsList : Multiset ℕ) := by
  rw [containmentOrderIso_apply, factorization_one x.property]
  simp [containmentPrimes]

#print axioms refines_add_primes_iff
#print axioms containmentOrderIso
#print axioms containmentOrderIso_apply
#print axioms containmentTop_val
#print axioms containmentOrderIso_one

lemma elementaryMerge_diamond {x y z : Multiset ℕ}
    (hxy : ElementaryMerge x y) (hxz : ElementaryMerge x z) (hyz : y ≠ z) :
    ∃ w, ElementaryMerge y w ∧ ElementaryMerge z w := by
  obtain ⟨a, b, s, hxs, rfl⟩ := hxy
  obtain ⟨c, d, t, hxt, rfl⟩ := hxz
  have h : a ::ₘ b ::ₘ s = c ::ₘ d ::ₘ t := hxs.symm.trans hxt
  rcases Multiset.cons_eq_cons.mp h with ⟨hac, hst⟩ | ⟨_, u, h1, h2⟩
  · subst c
    rcases Multiset.cons_eq_cons.mp hst with ⟨hbd, hst⟩ | ⟨_, u, hs, ht⟩
    · subst d; subst t
      exact (hyz rfl).elim
    · subst s; subst t
      refine ⟨(a * b * d) ::ₘ u, ⟨a * b, d, u, rfl, rfl⟩, ?_⟩
      exact ⟨a * d, b, u, rfl, by simp [mul_comm, mul_left_comm]⟩
  · rcases Multiset.cons_eq_cons.mp h1 with ⟨hbc, hsu⟩ | ⟨_, v, hs, hu⟩
    · subst c; subst u
      rcases Multiset.cons_eq_cons.mp h2 with ⟨hda, hts⟩ | ⟨_, v, ht, hs⟩
      · subst d; subst t
        exact (hyz (by simp [mul_comm])).elim
      · subst s; subst t
        refine ⟨(a * b * d) ::ₘ v, ⟨a * b, d, v, rfl, rfl⟩, ?_⟩
        exact ⟨b * d, a, v, rfl, by simp [mul_comm, mul_left_comm]⟩
    · subst s; subst u
      rcases Multiset.cons_eq_cons.mp h2 with ⟨hda, ht⟩ | ⟨_, w, ht, h3⟩
      · subst d; subst t
        refine ⟨(a * b * c) ::ₘ v, ⟨a * b, c, v, rfl, rfl⟩, ?_⟩
        exact ⟨c * a, b, v, rfl, by simp [mul_comm, mul_left_comm]⟩
      · subst t
        rcases Multiset.cons_eq_cons.mp h3 with ⟨hbd, hvw⟩ | ⟨_, r, hv, hw⟩
        · subst d; subst w
          refine ⟨(a * b * c) ::ₘ v, ⟨a * b, c, v, rfl, rfl⟩, ?_⟩
          exact ⟨c * b, a, v, rfl, by simp [mul_comm, mul_left_comm]⟩
        · subst v; subst w
          refine ⟨(a * b) ::ₘ (c * d) ::ₘ r, ?_, ?_⟩
          · exact ⟨c, d, (a * b) ::ₘ r, by simp [Multiset.cons_swap],
              by simp [Multiset.cons_swap]⟩
          · exact ⟨a, b, (c * d) ::ₘ r, by simp [Multiset.cons_swap], rfl⟩

theorem factorization_upper_diamond {n : ℕ} {z x y : Factorization n}
    (hzx : z ⋖ x) (hzy : z ⋖ y) (hxy : x ≠ y) :
    ∃ w : Factorization n, x ⋖ w ∧ y ⋖ w := by
  obtain ⟨w, hxw, hyw⟩ := elementaryMerge_diamond
    ((factorization_covBy_iff_elementaryMerge z x).mp hzx)
    ((factorization_covBy_iff_elementaryMerge z y).mp hzy)
    (fun he => hxy (Subtype.ext he))
  have hwm := (pair_merge_properties x.property (mem_pairMerges_iff.mpr hxw)).1
  exact ⟨⟨w, hwm⟩, (factorization_covBy_iff_elementaryMerge x _).mpr hxw,
    (factorization_covBy_iff_elementaryMerge y _).mpr hyw⟩

#print axioms factorization_upper_diamond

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

theorem factorizationCount_one (k : ℕ) :
    factorizationCount 1 k = if k = 0 then 1 else 0 := by
  classical
  have hf : factorizations 1 = {0} := by
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨factorization_one, fun h => h ▸ mem_factorizations_iff.mpr ⟨by simp, by simp⟩⟩
  by_cases hk : k = 0
  · subst k; simp [factorizationCount, hf, Finset.filter_singleton]
  · simp [factorizationCount, hf, hk, Ne.symm hk]

#print axioms simple_prime_factorizationCount
#print axioms factorizationCount_one

private lemma no_lub_of_common_covers {α : Type*} [PartialOrder α] {x y u v : α}
    (hxy : x ≠ y) (huv : u ≠ v) (hxu : x ⋖ u) (hyu : y ⋖ u)
    (hxv : x ⋖ v) (hyv : y ⋖ v) : ¬ ∃ w, IsLUB ({x, y} : Set α) w := by
  rintro ⟨w, hw⟩
  have hxw : x ≤ w := hw.1 (by simp)
  have hyw : y ≤ w := hw.1 (by simp)
  have hwu : w ≤ u := hw.2 (by simpa using And.intro hxu.le hyu.le)
  have hwv : w ≤ v := hw.2 (by simpa using And.intro hxv.le hyv.le)
  have hne : w ≠ x := by
    intro he
    subst w
    rcases hyu.eq_or_eq hyw hxu.le with he | he
    · exact hxy he
    · exact hxu.ne he
  have hwe : w = u := (hxu.eq_or_eq hxw hwu).resolve_left hne
  have hwe' : w = v := (hxv.eq_or_eq hxw hwv).resolve_left hne
  exact huv (hwe.symm.trans hwe')

/-- Explicit exponent partitions give the two distinct minimal common upper bounds. -/
theorem prime_pow_five_common_covers {p : ℕ} (hp : p.Prime) :
    ∃ x y u v : Factorization (p ^ 5),
      x ≠ y ∧ u ≠ v ∧ x ⋖ u ∧ y ⋖ u ∧ x ⋖ v ∧ y ⋖ v := by
  let A : IntegerPartitions 5 := ⟨{1, 1, 3}, by norm_num, by simp⟩
  let B : IntegerPartitions 5 := ⟨{1, 2, 2}, by norm_num, by simp⟩
  let C : IntegerPartitions 5 := ⟨{1, 4}, by norm_num, by simp⟩
  let D : IntegerPartitions 5 := ⟨{2, 3}, by norm_num, by simp⟩
  let x : Factorization (p ^ 5) := ⟨A.val.map (fun b => p ^ b), partition_power_mem hp A⟩
  let y : Factorization (p ^ 5) := ⟨B.val.map (fun b => p ^ b), partition_power_mem hp B⟩
  let u : Factorization (p ^ 5) := ⟨C.val.map (fun b => p ^ b), partition_power_mem hp C⟩
  let v : Factorization (p ^ 5) := ⟨D.val.map (fun b => p ^ b), partition_power_mem hp D⟩
  have hxy : x ≠ y := by
    intro he
    have hm : A.val.map (fun b => p ^ b) = B.val.map (fun b => p ^ b) := congrArg Subtype.val he
    have h := Multiset.map_injective (Nat.pow_right_injective hp.two_le) hm
    exact (by decide : ({1, 1, 3} : Multiset ℕ) ≠ {1, 2, 2}) h
  have huv : u ≠ v := by
    intro he
    have hm : C.val.map (fun b => p ^ b) = D.val.map (fun b => p ^ b) := congrArg Subtype.val he
    have h := Multiset.map_injective (Nat.pow_right_injective hp.two_le) hm
    exact (by decide : ({1, 4} : Multiset ℕ) ≠ {2, 3}) h
  refine ⟨x, y, u, v, hxy, huv, ?_, ?_, ?_, ?_⟩ <;>
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
  · refine ⟨p, p ^ 3, {p}, ?_, ?_⟩
    · simp [x, A, ← Multiset.cons_zero, Multiset.cons_swap]
    · simp [u, C, pow_succ, mul_comm, ← Multiset.cons_zero, Multiset.cons_swap]
  · refine ⟨p ^ 2, p ^ 2, {p}, ?_, ?_⟩
    · simp [y, B, ← Multiset.cons_zero, Multiset.cons_swap]
    · have hpow : p ^ 2 * p ^ 2 = p ^ 4 := by rw [← pow_add]
      simp [u, C, hpow, ← Multiset.cons_zero, Multiset.cons_swap]
  · refine ⟨p, p, {p ^ 3}, ?_, ?_⟩
    · simp [x, A]
    · simp [v, D, pow_two]
  · refine ⟨p, p ^ 2, {p ^ 2}, ?_, ?_⟩
    · simp [y, B]
    · simp [v, D, pow_succ, mul_comm, ← Multiset.cons_zero, Multiset.cons_swap]

theorem factorization_prime_pow_five_no_join {p : ℕ} (hp : p.Prime) :
    ∃ x y : Factorization (p ^ 5), ¬ ∃ w, IsLUB ({x, y} : Set (Factorization (p ^ 5))) w := by
  obtain ⟨x, y, u, v, hxy, huv, hxu, hyu, hxv, hyv⟩ := prime_pow_five_common_covers hp
  exact ⟨x, y, no_lub_of_common_covers hxy huv hxu hyu hxv hyv⟩

#print axioms prime_pow_five_common_covers
#print axioms factorization_prime_pow_five_no_join

/-- A useful converse to the cover cardinality formula. -/
lemma factorization_covBy_of_le_card {n : ℕ} {x y : Factorization n}
    (hxy : x ≤ y) (hc : y.val.card + 1 = x.val.card) : x ⋖ y := by
  have hne : x ≠ y := by
    intro he
    have := congrArg (fun t : Factorization n => t.val.card) he
    omega
  refine ⟨lt_of_le_of_ne hxy hne, ?_⟩
  intro z hxz hzy
  have h1 := refines_card_lt z.property
    (fun he => hxz.ne (Subtype.ext he)) hxz.le
  have h2 := refines_card_lt y.property
    (fun he => hzy.ne (Subtype.ext he)) hzy.le
  omega

open Classical in
noncomputable def intervalMiddles {n : ℕ} (x y : Factorization n) : Finset (Multiset ℕ) :=
  (factorizations n).filter (fun z => x.val ≠ z ∧ z ≠ y.val ∧ Refines x.val z ∧ Refines z y.val)

theorem rank_two_middle_bound {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) :
    (intervalMiddles x y).card ≤ x.val.card.choose 2 := by
  classical
  apply le_trans (Finset.card_le_card (show intervalMiddles x y ⊆ pairMerges x.val from ?_))
    (pairMerges_card_le x.val)
  intro z hz
  obtain ⟨hz, hxz, hzy, h1, h2⟩ := Finset.mem_filter.mp hz
  have hcz := refines_card_lt hz hxz h1
  have hcy := refines_card_lt y.property hzy h2
  have hc : z.card + 1 = x.val.card := by omega
  exact (factorization_covBy_iff_pairMerges x ⟨z, hz⟩).mp
    (factorization_covBy_of_le_card h1 hc)

theorem rank_two_middle_bound_of_card_le_four {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) (hx : x.val.card ≤ 4) :
    (intervalMiddles x y).card ≤ 6 := by
  have h := rank_two_middle_bound x y hr
  have hc : x.val.card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 hx
  exact h.trans hc

#print axioms rank_two_middle_bound
#print axioms rank_two_middle_bound_of_card_le_four


-- Rank-two interval results.

/-- In a rank-two interval every middle is a cover of both endpoints. -/
theorem rank_two_middle_iff {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) (z : Multiset ℕ) :
    z ∈ intervalMiddles x y ↔ ∃ w : Factorization n,
      w.val = z ∧ x ⋖ w ∧ w ⋖ y := by
  classical
  constructor
  · intro hz
    obtain ⟨hzm, hxz, hzy, h1, h2⟩ := Finset.mem_filter.mp hz
    have hc1 := refines_card_lt hzm hxz h1
    have hc2 := refines_card_lt y.property hzy h2
    let w : Factorization n := ⟨z, hzm⟩
    refine ⟨w, rfl, factorization_covBy_of_le_card (x := x) (y := w) h1 ?_,
      factorization_covBy_of_le_card (x := w) (y := y) h2 ?_⟩ <;>
      dsimp [w] <;> omega
  · rintro ⟨w, rfl, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨w.property, (fun h => h1.ne (Subtype.ext h)),
      (fun h => h2.ne (Subtype.ext h)), h1.le, h2.le⟩

/-- Comparable endpoints two ranks apart have at least one middle. -/
theorem rank_two_middle_pos {n : ℕ} (x y : Factorization n)
    (hxy : x ≤ y) (hr : y.val.card + 2 = x.val.card) :
    1 ≤ (intervalMiddles x y).card := by
  classical
  have hne : x.val ≠ y.val := by intro h; have := congrArg Multiset.card h; omega
  obtain ⟨z, hz, hzy⟩ := strict_refines_pair y.property hne hxy
  obtain ⟨hzm, hc, hxz⟩ := pair_merge_properties x.property hz
  apply Finset.one_le_card.mpr
  refine ⟨z, Finset.mem_filter.mpr ⟨hzm, ?_, ?_, hxz, hzy⟩⟩
  · intro h; have := congrArg Multiset.card h; omega
  · intro h; have := congrArg Multiset.card h; omega

#print axioms rank_two_middle_iff
#print axioms rank_two_middle_pos

/-- Two consecutive pair merges have one triple or two disjoint pairs as support. -/
private lemma two_merges_shape {x z y : Multiset ℕ}
    (h1 : ElementaryMerge x z) (h2 : ElementaryMerge z y) :
    (∃ a b c s, x = a ::ₘ b ::ₘ c ::ₘ s ∧ y = (a * b * c) ::ₘ s) ∨
    (∃ a b c d s, x = a ::ₘ b ::ₘ c ::ₘ d ::ₘ s ∧
      z = (a * b) ::ₘ c ::ₘ d ::ₘ s ∧ y = (a * b) ::ₘ (c * d) ::ₘ s) := by
  obtain ⟨a, b, s, rfl, hz⟩ := h1
  obtain ⟨c, d, t, hz', rfl⟩ := h2
  have h : (a * b) ::ₘ s = c ::ₘ d ::ₘ t := hz.symm.trans hz'
  have hm : a * b ∈ c ::ₘ d ::ₘ t := by rw [← h]; simp
  simp only [Multiset.mem_cons] at hm
  rcases hm with he | he | hm
  · subst c
    have hs : s = d ::ₘ t := (Multiset.cons_inj_right _).mp h
    subst s
    exact Or.inl ⟨a, b, d, t, rfl, rfl⟩
  · subst d
    have hs : s = c ::ₘ t := (Multiset.cons_inj_right _).mp
      (h.trans (Multiset.cons_swap _ _ _))
    subst s
    exact Or.inl ⟨a, b, c, t, rfl, by simp [mul_comm]⟩
  · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hm
    have hs : s = c ::ₘ d ::ₘ r := (Multiset.cons_inj_right _).mp
      (h.trans (by simp [Multiset.cons_swap]))
    subst s
    exact Or.inr ⟨a, b, c, d, r, rfl, hz, by simp [Multiset.cons_swap]⟩

private lemma merge_balance {x z : Multiset ℕ} {a b : ℕ} {s : Multiset ℕ}
    (hx : x = a ::ₘ b ::ₘ s) (hz : z = (a * b) ::ₘ s) :
    x + {a * b} = z + {a, b} := by
  subst x; subst z
  simp [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc]

private lemma two_merges_balance {x z y : Multiset ℕ}
    {a b c d : ℕ} {s t : Multiset ℕ}
    (hx : x = a ::ₘ b ::ₘ s) (hz : z = (a * b) ::ₘ s)
    (hz' : z = c ::ₘ d ::ₘ t) (hy : y = (c * d) ::ₘ t) :
    x + {a * b, c * d} = y + {a, b, c, d} := by
  have h1 := merge_balance hx hz
  have h2 := merge_balance hz' hy
  calc
    x + {a * b, c * d} = (x + {a * b}) + {c * d} := by
      simp [← Multiset.singleton_add, add_assoc]
    _ = (z + {a, b}) + {c * d} := by rw [h1]
    _ = (z + {c * d}) + {a, b} := by ac_rfl
    _ = (y + {c, d}) + {a, b} := by rw [h2]
    _ = y + {a, b, c, d} := by simp [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc]

private lemma triple_omit {a b c u v w : ℕ}
    (h : ({a, b, c} : Multiset ℕ) = {u, v, w}) :
    ({u, v} : Multiset ℕ) = {a, b} ∨
    ({u, v} : Multiset ℕ) = {a, c} ∨
    ({u, v} : Multiset ℕ) = {b, c} := by
  have hw : w = a ∨ w = b ∨ w = c := by
    have : w ∈ ({a, b, c} : Multiset ℕ) := by rw [h]; simp
    simpa using this
  rcases hw with hw | hw | hw <;> subst w
  · right; right
    apply Eq.symm
    apply add_right_cancel (b := ({a} : Multiset ℕ))
    simpa [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
  · right; left
    apply Eq.symm
    apply add_right_cancel (b := ({b} : Multiset ℕ))
    simpa [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
  · left
    apply Eq.symm
    apply add_right_cancel (b := ({c} : Multiset ℕ))
    simpa [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h

private lemma triple_chain_pair {a b c u v t : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (ht : 2 ≤ t)
    (h : ({a, b, c, u * v * t} : Multiset ℕ) = {a * b * c, u, v, t}) :
    ({u, v} : Multiset ℕ) = {a, b} ∨
    ({u, v} : Multiset ℕ) = {a, c} ∨
    ({u, v} : Multiset ℕ) = {b, c} := by
  have hp : u * v * t = a * b * c := by
    have hm : u * v * t ∈ ({a * b * c, u, v, t} : Multiset ℕ) := by rw [← h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    have huv : 2 ≤ u * v := by nlinarith
    rcases hm with he | he | he | he
    · exact he
    · nlinarith
    · nlinarith
    · nlinarith
  apply triple_omit
  apply add_right_cancel (b := ({a * b * c} : Multiset ℕ))
  simpa [hp, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h

private lemma triple_extra_pair {a b c u v w t : ℕ}
    (hw : 2 ≤ w) (ht : 2 ≤ t)
    (_hp : u * v = a * b * c)
    (h : ({a, b, c, w * t} : Multiset ℕ) = {u, v, w, t}) :
    ({u, v} : Multiset ℕ) = {a, b * c} ∨
    ({u, v} : Multiset ℕ) = {b, a * c} ∨
    ({u, v} : Multiset ℕ) = {c, a * b} := by
  have hm : w * t = u ∨ w * t = v := by
    have hm : w * t ∈ ({u, v, w, t} : Multiset ℕ) := by rw [← h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with he | he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · nlinarith
    · nlinarith
  have aux : ∀ i j, ({a, b, c} : Multiset ℕ) = {i, w, t} →
      j = w * t → ({i, j} : Multiset ℕ) = {a, b * c} ∨
        ({i, j} : Multiset ℕ) = {b, a * c} ∨
        ({i, j} : Multiset ℕ) = {c, a * b} := by
    intro i j hh hj
    have hi : i = a ∨ i = b ∨ i = c := by
      have : i ∈ ({a, b, c} : Multiset ℕ) := by rw [hh]; simp
      simpa using this
    rcases hi with hi | hi | hi <;> subst i
    · have hh' := congrArg Multiset.prod ((Multiset.cons_inj_right a).mp hh)
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hh'
      left; rw [hj, ← hh']
    · have hh' : ({a, c} : Multiset ℕ) = {w, t} := by
        apply (Multiset.cons_inj_right b).mp
        simpa [← Multiset.cons_zero, Multiset.cons_swap] using hh
      have hh'' := congrArg Multiset.prod hh'
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hh''
      right; left; rw [hj, ← hh'']
    · have hh' : ({a, b} : Multiset ℕ) = {w, t} := by
        apply (Multiset.cons_inj_right c).mp
        simpa [← Multiset.cons_zero, Multiset.cons_swap] using hh
      have hh'' := congrArg Multiset.prod hh'
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hh''
      right; right; rw [hj, ← hh'']
  rcases hm with he | he
  · have hh : ({a, b, c} : Multiset ℕ) = {v, w, t} := by
      apply add_right_cancel (b := ({u} : Multiset ℕ))
      simpa [he, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
    simpa [← Multiset.cons_zero, Multiset.cons_swap] using aux v u hh he.symm
  · have hh : ({a, b, c} : Multiset ℕ) = {u, w, t} := by
      apply add_right_cancel (b := ({v} : Multiset ℕ))
      simpa [he, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
    exact aux u v hh he.symm

private lemma triple_balance_pair {a b c u v w t : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (ht : 2 ≤ t)
    (h : ({a, b, c, u * v, w * t} : Multiset ℕ) = {a * b * c, u, v, w, t}) :
    ({u, v} : Multiset ℕ) ∈
      ({({a, b} : Multiset ℕ), {a, c}, {b, c}, {a, b * c}, {b, a * c}, {c, a * b}} : Finset _) := by
  have hm : u * v = a * b * c ∨ u * v = w ∨ u * v = t := by
    have hm : u * v ∈ ({a * b * c, u, v, w, t} : Multiset ℕ) := by rw [← h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with he | he | he | he | he
    · exact Or.inl he
    · nlinarith
    · nlinarith
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  rcases hm with he | he | he
  · have hh : ({a, b, c, w * t} : Multiset ℕ) = {u, v, w, t} := by
      apply add_right_cancel (b := ({a * b * c} : Multiset ℕ))
      simpa [he, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
    rcases triple_extra_pair hw ht he hh with hh | hh | hh <;> simp [hh]
  · have hh : ({a, b, c, u * v * t} : Multiset ℕ) = {a * b * c, u, v, t} := by
      apply add_right_cancel (b := ({w} : Multiset ℕ))
      simpa [he, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
    rcases triple_chain_pair hu hv ht hh with hh | hh | hh <;> simp [hh]
  · have hh : ({a, b, c, u * v * w} : Multiset ℕ) = {a * b * c, u, v, w} := by
      apply add_right_cancel (b := ({t} : Multiset ℕ))
      simpa [he, mul_comm, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using h
    rcases triple_chain_pair hu hv hw hh with hh | hh | hh <;> simp [hh]

private lemma rank_two_triple_bound {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card) {a b c : ℕ} {s : Multiset ℕ}
    (hx : x.val = a ::ₘ b ::ₘ c ::ₘ s) (hy : y.val = (a * b * c) ::ₘ s) :
    (intervalMiddles x y).card ≤ 6 := by
  classical
  let P : Finset (Multiset ℕ) := {{a, b}, {a, c}, {b, c}, {a, b * c}, {b, a * c}, {c, a * b}}
  let f : Multiset ℕ → Multiset ℕ := fun p => {p.prod} + (x.val - p)
  have hsub : intervalMiddles x y ⊆ P.image f := by
    intro z hz
    obtain ⟨z', rfl, hxz, hzy⟩ := (rank_two_middle_iff x y hr z).mp hz
    obtain ⟨u, v, r, hxu, hzu⟩ := (factorization_covBy_iff_elementaryMerge x z').mp hxz
    obtain ⟨w, t, q, hzw, hyw⟩ := (factorization_covBy_iff_elementaryMerge z' y).mp hzy
    have hu : 2 ≤ u := factorization_factors x.property u (by rw [hxu]; simp)
    have hv : 2 ≤ v := factorization_factors x.property v (by rw [hxu]; simp)
    have hw : 2 ≤ w := factorization_factors z'.property w (by rw [hzw]; simp)
    have ht : 2 ≤ t := factorization_factors z'.property t (by rw [hzw]; simp)
    have hbal := two_merges_balance hxu hzu hzw hyw
    have hh : ({a, b, c, u * v, w * t} : Multiset ℕ) = {a * b * c, u, v, w, t} := by
      apply add_right_cancel (b := s)
      simpa [hx, hy, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using hbal
    refine Finset.mem_image.mpr ⟨{u, v}, triple_balance_pair hu hv hw ht hh, ?_⟩
    simp [f, hxu, hzu]
  have hcard : P.card ≤ 6 := by
    simpa [P] using (Multiset.toFinset_card_le
      ({({a, b} : Multiset ℕ), {a, c}, {b, c}, {a, b * c}, {b, a * c}, {c, a * b}} : Multiset _))
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hcard)

private lemma four_support_disjoint {a b c d : ℕ} {s x y : Multiset ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : x = a ::ₘ b ::ₘ c ::ₘ d ::ₘ s)
    (hy : y = (a * b) ::ₘ (c * d) ::ₘ s)
    (hno : ¬ ∃ u v w t, x = u ::ₘ v ::ₘ w ::ₘ t ∧ y = (u * v * w) ::ₘ t) :
    Disjoint ({a, b, c, d} : Multiset ℕ) {a * b, c * d} := by
  apply Multiset.disjoint_left.mpr
  intro z hz hz'
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz hz'
  rcases hz with hz | hz | hz | hz <;> subst z <;> rcases hz' with h | h
  · nlinarith
  · apply hno
    refine ⟨c, d, b, a ::ₘ s, ?_, ?_⟩
    · simpa [Multiset.cons_swap] using hx
    · simpa [← h, mul_comm, Multiset.cons_swap] using hy
  · nlinarith
  · apply hno
    refine ⟨c, d, a, b ::ₘ s, ?_, ?_⟩
    · simpa [Multiset.cons_swap] using hx
    · simpa [← h, mul_comm, Multiset.cons_swap] using hy
  · apply hno
    refine ⟨a, b, d, c ::ₘ s, ?_, ?_⟩
    · simpa [Multiset.cons_swap] using hx
    · simpa [← h, Multiset.cons_swap] using hy
  · nlinarith
  · apply hno
    refine ⟨a, b, c, d ::ₘ s, hx, ?_⟩
    simpa [← h, mul_comm, Multiset.cons_swap] using hy
  · nlinarith

private lemma presentation_balance {A B D E s t : Multiset ℕ}
    (h1 : A + s = D + t) (h2 : B + s = E + t) : A + E = B + D := by
  apply add_right_cancel (b := s + t)
  calc
    (A + E) + (s + t) = (A + s) + (E + t) := by ac_rfl
    _ = (D + t) + (B + s) := by rw [h1, ← h2]
    _ = (B + D) + (s + t) := by ac_rfl

private lemma disjoint_balance_le {A B D E : Multiset ℕ}
    (hd : Disjoint A B) (h : A + E = B + D) : A ≤ D := by
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases ha : a ∈ A
  · have hb : a ∉ B := Multiset.disjoint_left.mp hd ha
    have he := congrArg (Multiset.count a) h
    simp only [Multiset.count_add, Multiset.count_eq_zero_of_notMem hb] at he
    omega
  · simp [Multiset.count_eq_zero_of_notMem ha]

private lemma rank_two_four_bound {n : ℕ} (x y : Factorization n)
    (hr : y.val.card + 2 = x.val.card)
    (hno : ¬ ∃ a b c s, x.val = a ::ₘ b ::ₘ c ::ₘ s ∧ y.val = (a * b * c) ::ₘ s)
    {a b c d : ℕ} {s : Multiset ℕ}
    (hx : x.val = a ::ₘ b ::ₘ c ::ₘ d ::ₘ s)
    (hy : y.val = (a * b) ::ₘ (c * d) ::ₘ s) :
    (intervalMiddles x y).card ≤ 6 := by
  classical
  let A : Multiset ℕ := {a, b, c, d}
  let B : Multiset ℕ := {a * b, c * d}
  let f : Multiset ℕ → Multiset ℕ := fun p => {p.prod} + (x.val - p)
  let P := ((A.powersetCard 2).map f).toFinset
  have ha : 2 ≤ a := factorization_factors x.property a (by rw [hx]; simp)
  have hb : 2 ≤ b := factorization_factors x.property b (by rw [hx]; simp)
  have hc : 2 ≤ c := factorization_factors x.property c (by rw [hx]; simp)
  have hd : 2 ≤ d := factorization_factors x.property d (by rw [hx]; simp)
  have hdis : Disjoint A B := four_support_disjoint ha hb hc hd hx hy hno
  have hsub : intervalMiddles x y ⊆ P := by
    intro z hz
    obtain ⟨z', rfl, hxz, hzy⟩ := (rank_two_middle_iff x y hr z).mp hz
    rcases two_merges_shape
      ((factorization_covBy_iff_elementaryMerge x z').mp hxz)
      ((factorization_covBy_iff_elementaryMerge z' y).mp hzy) with h | h
    · exact (hno h).elim
    obtain ⟨u, v, w, t, r, hxu, hzu, hyu⟩ := h
    have hbal : A + ({u * v, w * t} : Multiset ℕ) = B + {u, v, w, t} := by
      apply presentation_balance (s := s) (t := r)
      · simpa [A, ← Multiset.singleton_add, add_assoc] using hx.symm.trans hxu
      · simpa [B, ← Multiset.singleton_add, add_assoc] using hy.symm.trans hyu
    have hle : A ≤ ({u, v, w, t} : Multiset ℕ) := disjoint_balance_le hdis hbal
    have heq : A = ({u, v, w, t} : Multiset ℕ) := Multiset.eq_of_le_of_card_le hle (by simp [A])
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_map.mpr
    refine ⟨{u, v}, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [heq]
      simp only [Multiset.insert_eq_cons]
      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    · simp [f, hxu, hzu]
  apply (Finset.card_le_card hsub).trans
  exact (Multiset.toFinset_card_le _).trans_eq (by simp [A, Multiset.card_powersetCard])

/-- Every rank-two factorization interval has between one and six middles. -/
theorem rank_two_interval_bounds {n : ℕ} (x y : Factorization n)
    (hxy : x ≤ y) (hr : y.val.card + 2 = x.val.card) :
    1 ≤ (intervalMiddles x y).card ∧ (intervalMiddles x y).card ≤ 6 := by
  classical
  refine ⟨rank_two_middle_pos x y hxy hr, ?_⟩
  by_cases ht : ∃ a b c s, x.val = a ::ₘ b ::ₘ c ::ₘ s ∧ y.val = (a * b * c) ::ₘ s
  · obtain ⟨a, b, c, s, hx, hy⟩ := ht
    exact rank_two_triple_bound x y hr hx hy
  · obtain ⟨z, hz⟩ := Finset.one_le_card.mp (rank_two_middle_pos x y hxy hr)
    obtain ⟨z', _, hxz, hzy⟩ := (rank_two_middle_iff x y hr z).mp hz
    rcases two_merges_shape
      ((factorization_covBy_iff_elementaryMerge x z').mp hxz)
      ((factorization_covBy_iff_elementaryMerge z' y).mp hzy) with h | h
    · exact (ht h).elim
    · obtain ⟨a, b, c, d, s, hx, _, hy⟩ := h
      exact rank_two_four_bound x y hr ht hx hy

#print axioms rank_two_interval_bounds

attribute [local irreducible] factorizations

private def goodFactorization (x : Multiset ℕ) (h : ∀ t ∈ x, 2 ≤ t) :
    Factorization x.prod := ⟨x, mem_factorizations_iff.mpr ⟨rfl, h⟩⟩

/-- A concrete lower endpoint in the factorization poset of 2^18. -/
def sixMiddleLower : Factorization (2 ^ 18) :=
  goodFactorization {2, 4, 8, 8, 16, 32} (by simp)

/-- The corresponding upper endpoint, two ranks higher. -/
def sixMiddleUpper : Factorization (2 ^ 18) :=
  goodFactorization {8, 16, 32, 64} (by simp)

private lemma middle_of_two_merges {n : ℕ} (x y : Factorization n) {z : Multiset ℕ}
    (h1 : ElementaryMerge x.val z) (h2 : ElementaryMerge z y.val) :
    z ∈ intervalMiddles x y := by
  classical
  obtain ⟨hz, hc1, hxz⟩ := pair_merge_properties x.property (mem_pairMerges_iff.mpr h1)
  obtain ⟨_, hc2, hzy⟩ := pair_merge_properties hz (mem_pairMerges_iff.mpr h2)
  refine Finset.mem_filter.mpr ⟨hz, ?_, ?_, hxz, hzy⟩
  · intro he; have := congrArg Multiset.card he; omega
  · intro he; have := congrArg Multiset.card he; omega

/-- Six distinct middles: the upper bound is attained. -/
theorem six_middle_example :
    sixMiddleLower ≤ sixMiddleUpper ∧
    sixMiddleUpper.val.card + 2 = sixMiddleLower.val.card ∧
    (intervalMiddles sixMiddleLower sixMiddleUpper).card = 6 := by
  classical
  let M : Finset (Multiset ℕ) :=
    {{8, 8, 8, 16, 32}, {4, 8, 16, 16, 32}, {2, 8, 16, 32, 32},
      {4, 8, 8, 16, 64}, {2, 8, 8, 32, 64}, {2, 4, 16, 32, 64}}
  have hM : M ⊆ intervalMiddles sixMiddleLower sixMiddleUpper := by
    intro z hz
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply middle_of_two_merges (n := 2 ^ 18) sixMiddleLower sixMiddleUpper
    · exact ⟨2, 4, {8, 8, 16, 32}, by decide, by decide⟩
    · exact ⟨8, 8, {8, 16, 32}, by decide, by decide⟩
    · exact ⟨2, 8, {4, 8, 16, 32}, by decide, by decide⟩
    · exact ⟨4, 16, {8, 16, 32}, by decide, by decide⟩
    · exact ⟨4, 8, {2, 8, 16, 32}, by decide, by decide⟩
    · exact ⟨2, 32, {8, 16, 32}, by decide, by decide⟩
    · exact ⟨2, 32, {4, 8, 8, 16}, by decide, by decide⟩
    · exact ⟨4, 8, {8, 16, 64}, by decide, by decide⟩
    · exact ⟨4, 16, {2, 8, 8, 32}, by decide, by decide⟩
    · exact ⟨2, 8, {8, 32, 64}, by decide, by decide⟩
    · exact ⟨8, 8, {2, 4, 16, 32}, by decide, by decide⟩
    · exact ⟨2, 4, {16, 32, 64}, by decide, by decide⟩
  have hcard : M.card = 6 := by decide
  have hxy : sixMiddleLower ≤ sixMiddleUpper := by
    have hz := hM (show ({8, 8, 8, 16, 32} : Multiset ℕ) ∈ M by simp [M])
    have hm : ({8, 8, 8, 16, 32} : Multiset ℕ) ∈ factorizations (2 ^ 18) ∧
        sixMiddleLower.val ≠ {8, 8, 8, 16, 32} ∧
        ({8, 8, 8, 16, 32} : Multiset ℕ) ≠ sixMiddleUpper.val ∧
        Refines sixMiddleLower.val {8, 8, 8, 16, 32} ∧
        Refines {8, 8, 8, 16, 32} sixMiddleUpper.val := Finset.mem_filter.mp hz
    exact refines_trans hm.2.2.2.1 hm.2.2.2.2
  have hr : sixMiddleUpper.val.card + 2 = sixMiddleLower.val.card := by decide
  exact ⟨hxy, hr, Nat.le_antisymm (rank_two_interval_bounds _ _ hxy hr).2
    (hcard ▸ Finset.card_le_card hM)⟩

#print axioms six_middle_example

/-- Every factor of a squarefree integer is squarefree. -/
theorem squarefree_factor {n a : ℕ} (hn : Squarefree n) (x : Factorization n)
    (ha : a ∈ x.val) : Squarefree a :=
  hn.squarefree_of_dvd (by rw [← factorization_prod x.property]; exact Multiset.dvd_prod ha)

private lemma squarefree_prime_owner {p a b : ℕ} {s : Multiset ℕ}
    (hs : Squarefree s.prod) (hp : p.Prime) (ha : a ∈ s) (hb : b ∈ s)
    (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rcases Multiset.mem_cons.mp hb with rfl | hb
  · rfl
  · have hd : p * p ∣ (a ::ₘ t).prod := by
      simpa using mul_dvd_mul hpa (hpb.trans (Multiset.dvd_prod hb))
    have hu : IsUnit p := hs p hd
    exact (hp.ne_one (Nat.isUnit_iff.mp hu)).elim

/-- Each prime divisor belongs to a unique factor value. -/
theorem squarefree_prime_factor_unique {n p : ℕ} (hn : Squarefree n)
    (x : Factorization n) (hp : p ∈ n.primeFactors) :
    ∃! a, a ∈ x.val ∧ p ∣ a := by
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨a, ha, hpa⟩ := prime_mem_of_dvd_prod hpp x.val
    (by simpa [factorization_prod x.property] using hpn)
  refine ⟨a, ⟨ha, hpa⟩, ?_⟩
  intro b hb
  exact squarefree_prime_owner (by simpa [factorization_prod x.property] using hn)
    hpp hb.1 ha hb.2 hpa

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

/-- Squarefree factorizations contain no repeated factors. -/
theorem squarefree_factorization_nodup {n : ℕ} (hn : Squarefree n) (x : Factorization n) :
    x.val.Nodup :=
  squarefree_good_nodup (by simpa [factorization_prod x.property] using hn)
    (factorization_factors x.property)

/-- Prime divisors are equivalent precisely when they occur in the same factor. -/
def squarefreeFactorSetoid {n : ℕ} (hn : Squarefree n) (x : Factorization n) :
    Setoid ↥n.primeFactors where
  r p q := ∃ a ∈ x.val, p.val ∣ a ∧ q.val ∣ a
  iseqv := {
    refl := by
      intro p
      obtain ⟨a, ha, _⟩ := squarefree_prime_factor_unique hn x p.property
      exact ⟨a, ha.1, ha.2, ha.2⟩
    symm := by
      rintro p q ⟨a, ha, hp, hq⟩
      exact ⟨a, ha, hq, hp⟩
    trans := by
      rintro p q r ⟨a, ha, hp, hq⟩ ⟨b, hb, hq', hr⟩
      have he : a = b := squarefree_prime_owner
        (by simpa [factorization_prod x.property] using hn)
        (Nat.mem_primeFactors.mp q.property).1 ha hb hq hq'
      exact ⟨b, hb, he ▸ hp, hr⟩ }

private lemma refines_factor_dvd {x y : Multiset ℕ} (h : Refines x y)
    {a : ℕ} (ha : a ∈ x) : ∃ b ∈ y, a ∣ b := by
  obtain ⟨blocks, rfl, rfl⟩ := h
  have hex : ∃ s ∈ blocks, a ∈ s := by
    induction blocks using Multiset.induction_on with
    | empty => simp at ha
    | cons s blocks ih =>
      simp only [Multiset.sum_cons, Multiset.mem_add] at ha
      rcases ha with ha | ha
      · exact ⟨s, by simp, ha⟩
      · obtain ⟨t, ht, hat⟩ := ih ha
        exact ⟨t, by simp [ht], hat⟩
  obtain ⟨s, hs, has⟩ := hex
  exact ⟨s.prod, Multiset.mem_map_of_mem _ hs, Multiset.dvd_prod has⟩

/-- Refinement gives inclusion of the equivalence relations; no order dual is used. -/
theorem squarefreeFactorSetoid_monotone {n : ℕ} (hn : Squarefree n) :
    Monotone (squarefreeFactorSetoid hn) := by
  intro x y hxy p q hpq
  obtain ⟨a, ha, hp, hq⟩ := hpq
  obtain ⟨b, hb, hab⟩ := refines_factor_dvd hxy ha
  exact ⟨b, hb, hp.trans hab, hq.trans hab⟩

#print axioms squarefree_factor
#print axioms squarefree_prime_factor_unique
#print axioms squarefree_factorization_nodup
#print axioms squarefreeFactorSetoid_monotone

private lemma squarefree_setoid_factor_eq {n a b : ℕ} (hn : Squarefree n)
    (x y : Factorization n) (he : squarefreeFactorSetoid hn x = squarefreeFactorSetoid hn y)
    (ha : a ∈ x.val) (hb : b ∈ y.val)
    (p : ↥n.primeFactors) (hpa : p.val ∣ a) (hpb : p.val ∣ b) : a = b := by
  apply (Nat.Squarefree.ext_iff (squarefree_factor hn x ha) (squarefree_factor hn y hb)).mpr
  intro q hq
  have aux : ∀ (u v : Factorization n) (A B : ℕ),
      squarefreeFactorSetoid hn u = squarefreeFactorSetoid hn v →
      A ∈ u.val → B ∈ v.val → p.val ∣ A → p.val ∣ B → q ∣ A → q ∣ B := by
    intro u v A B he hA hB hpA hpB hqA
    have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,
      hqA.trans (by rw [← factorization_prod u.property]; exact Multiset.dvd_prod hA), hn.ne_zero⟩
    let q' : ↥n.primeFactors := ⟨q, hqn⟩
    have hrel : (squarefreeFactorSetoid hn v).r p q' := by
      rw [← he]
      exact ⟨A, hA, hpA, hqA⟩
    obtain ⟨C, hC, hpC, hqC⟩ := hrel
    have hCB : C = B := squarefree_prime_owner
      (by simpa [factorization_prod v.property] using hn)
      (Nat.mem_primeFactors.mp p.property).1 hC hB hpC hpB
    exact hCB ▸ hqC
  exact ⟨aux x y a b he ha hb hpa hpb, aux y x b a he.symm hb ha hpb hpa⟩

/-- The partition of prime divisors determines the factorization. -/
theorem squarefreeFactorSetoid_injective {n : ℕ} (hn : Squarefree n) :
    Function.Injective (squarefreeFactorSetoid hn) := by
  intro x y he
  apply Subtype.ext
  apply (Multiset.Nodup.ext (squarefree_factorization_nodup hn x)
    (squarefree_factorization_nodup hn y)).mpr
  have aux : ∀ (u v : Factorization n),
      squarefreeFactorSetoid hn u = squarefreeFactorSetoid hn v →
      ∀ a ∈ u.val, a ∈ v.val := by
    intro u v he a ha
    have ha2 := factorization_factors u.property a ha
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,
      hpa.trans (by rw [← factorization_prod u.property]; exact Multiset.dvd_prod ha), hn.ne_zero⟩
    obtain ⟨b, hb, _⟩ := squarefree_prime_factor_unique hn v hpn
    have hab := squarefree_setoid_factor_eq hn u v he ha hb.1 ⟨p, hpn⟩ hpa hb.2
    exact hab ▸ hb.1
  intro a
  exact ⟨aux x y he a, aux y x he.symm a⟩

#print axioms squarefreeFactorSetoid_injective

open Classical in
noncomputable def primeClassProduct {n : ℕ} (R : Setoid ↥n.primeFactors)
    (c : Quotient R) : ℕ :=
  ∏ p : ↥n.primeFactors with Quotient.mk R p = c, p.val

private lemma primeClassProduct_pos {n : ℕ} (R : Setoid ↥n.primeFactors)
    (c : Quotient R) : 0 < primeClassProduct R c := by
  classical
  apply Finset.prod_pos
  intro p _
  exact (Nat.mem_primeFactors.mp p.property).1.pos

private lemma dvd_primeClassProduct {n : ℕ} (R : Setoid ↥n.primeFactors)
    (p : ↥n.primeFactors) (c : Quotient R) :
    p.val ∣ primeClassProduct R c ↔ Quotient.mk R p = c := by
  classical
  have hp := (Nat.mem_primeFactors.mp p.property).1
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ↥n.primeFactors => q.val)).mp hd
    have he : p = q := Subtype.ext (((Nat.mem_primeFactors.mp q.property).1.eq_one_or_self_of_dvd
      p.val hpq).resolve_left hp.ne_one)
    subst q
    exact (Finset.mem_filter.mp hq).2
  · intro he
    exact Finset.dvd_prod_of_mem (fun q : ↥n.primeFactors => q.val) (by simp [he])

private lemma primeClassProduct_two_le {n : ℕ} (R : Setoid ↥n.primeFactors)
    (c : Quotient R) : 2 ≤ primeClassProduct R c := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective c
  exact (Nat.mem_primeFactors.mp p.property).1.two_le.trans
    (Nat.le_of_dvd (primeClassProduct_pos R _) ((dvd_primeClassProduct R p _).mpr rfl))

open Classical in
noncomputable def factorizationOfPrimeSetoid {n : ℕ} (hn : Squarefree n)
    (R : Setoid ↥n.primeFactors) : Factorization n :=
  ⟨Finset.univ.val.map (primeClassProduct R), mem_factorizations_iff.mpr ⟨by
    change (∏ c : Quotient R, primeClassProduct R c) = n
    simp only [primeClassProduct]
    rw [Finset.prod_fiberwise]
    exact (Finset.prod_coe_sort n.primeFactors (fun p : ℕ => p)).trans
      (Nat.prod_primeFactors_of_squarefree hn),
    by
      intro a ha
      obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
      exact primeClassProduct_two_le R c⟩⟩

/-- Every equivalence relation on the prime divisors arises from a factorization. -/
theorem squarefreeFactorSetoid_rightInverse {n : ℕ} (hn : Squarefree n)
    (R : Setoid ↥n.primeFactors) :
    squarefreeFactorSetoid hn (factorizationOfPrimeSetoid hn R) = R := by
  classical
  apply Setoid.ext
  intro p q
  change (∃ a ∈ Finset.univ.val.map (primeClassProduct R), p.val ∣ a ∧ q.val ∣ a) ↔ R.r p q
  constructor
  · rintro ⟨a, ha, hp, hq⟩
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Quotient.exact (((dvd_primeClassProduct R p c).mp hp).trans
      ((dvd_primeClassProduct R q c).mp hq).symm)
  · intro hpq
    refine ⟨primeClassProduct R (Quotient.mk R p), ?_,
      (dvd_primeClassProduct R p _).mpr rfl,
      (dvd_primeClassProduct R q _).mpr (Quotient.sound (R.symm hpq))⟩
    exact Multiset.mem_map.mpr ⟨Quotient.mk R p, by simp, rfl⟩

#print axioms squarefreeFactorSetoid_rightInverse

private lemma sum_singletons_map {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, ({f i} : Multiset ℕ)) = s.val.map f := by
  rw [Finset.sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_def] using
    Multiset.sum_map_singleton (s.val.map f)

private lemma refines_fiber_products {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (g : ι → κ) (f : ι → ℕ) :
    Refines (Finset.univ.val.map f)
      (Finset.univ.val.map (fun j => ∏ i : ι with g i = j, f i)) := by
  classical
  let blocks : Multiset (Multiset ℕ) :=
    Finset.univ.val.map (fun j => (Finset.univ.filter (fun i => g i = j)).val.map f)
  refine ⟨blocks, ?_, ?_⟩
  · change (∑ j : κ, (Finset.univ.filter (fun i => g i = j)).val.map f) = _
    simp_rw [← sum_singletons_map]
    exact Finset.sum_fiberwise _ g (fun i => ({f i} : Multiset ℕ))
  · simp only [blocks, Multiset.map_map, Function.comp_def, Finset.prod_map_val]

/-- Coarsening an equivalence relation groups the corresponding prime products. -/
theorem factorizationOfPrimeSetoid_monotone {n : ℕ} (hn : Squarefree n) :
    Monotone (factorizationOfPrimeSetoid hn) := by
  classical
  intro R S hRS
  let g : Quotient R → Quotient S := Quotient.map id (fun _ _ h => hRS h)
  have he : ∀ c : Quotient S,
      (∏ d : Quotient R with g d = c, primeClassProduct R d) = primeClassProduct S c := by
    intro c
    simpa [primeClassProduct, g] using
      (Finset.prod_fiberwise_eq_prod_filter (Finset.univ : Finset ↥n.primeFactors)
        (Finset.univ.filter (fun d : Quotient R => g d = c)) (Quotient.mk R)
        (fun p : ↥n.primeFactors => p.val))
  change Refines (Finset.univ.val.map (primeClassProduct R))
    (Finset.univ.val.map (primeClassProduct S))
  simpa only [he] using refines_fiber_products g (primeClassProduct R)

/-- The squarefree factorization poset is the partition lattice of its prime divisors.
Both sides are ordered from finer to coarser: no `OrderDual` is required. -/
noncomputable def squarefreeFactorizationOrderIso {n : ℕ} (hn : Squarefree n) :
    Factorization n ≃o Setoid ↥n.primeFactors where
  toFun := squarefreeFactorSetoid hn
  invFun := factorizationOfPrimeSetoid hn
  left_inv x := squarefreeFactorSetoid_injective hn (squarefreeFactorSetoid_rightInverse hn _)
  right_inv := squarefreeFactorSetoid_rightInverse hn
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have h' := factorizationOfPrimeSetoid_monotone hn h
      have hx : factorizationOfPrimeSetoid hn (squarefreeFactorSetoid hn x) = x :=
        squarefreeFactorSetoid_injective hn (squarefreeFactorSetoid_rightInverse hn _)
      have hy : factorizationOfPrimeSetoid hn (squarefreeFactorSetoid hn y) = y :=
        squarefreeFactorSetoid_injective hn (squarefreeFactorSetoid_rightInverse hn _)
      simpa [hx, hy] using h'
    · intro h
      exact squarefreeFactorSetoid_monotone hn h

/-- Binary joins and meets exist in every squarefree factorization poset. -/
theorem squarefree_factorization_lattice {n : ℕ} (hn : Squarefree n)
    (x y : Factorization n) :
    (∃ z, IsLUB ({x, y} : Set (Factorization n)) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization n)) z) := by
  let e := squarefreeFactorizationOrderIso hn
  constructor
  · refine ⟨e.symm (e x ⊔ e y), ?_, ?_⟩
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> apply e.le_iff_le.mp <;> simp
    · intro z hz
      apply e.le_iff_le.mp
      simp only [e.apply_symm_apply]
      exact sup_le (e.monotone (hz (by simp))) (e.monotone (hz (by simp)))
  · refine ⟨e.symm (e x ⊓ e y), ?_, ?_⟩
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> apply e.le_iff_le.mp <;> simp
    · intro z hz
      apply e.le_iff_le.mp
      simp only [e.apply_symm_apply]
      exact le_inf (e.monotone (hz (by simp))) (e.monotone (hz (by simp)))

#print axioms factorizationOfPrimeSetoid_monotone
#print axioms squarefreeFactorizationOrderIso
#print axioms squarefree_factorization_lattice

/-- Binary joins descend to divisor factorization posets via the lower-ideal isomorphism. -/
theorem factorization_joins_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z) :
    ∀ x y : Factorization d, ∃ z, IsLUB ({x, y} : Set (Factorization d)) z := by
  intro x y
  let e := containmentOrderIso hd hn
  obtain ⟨z, hz⟩ := H (e x).val (e y).val
  have hzt : z ≤ containmentTop hd hn := hz.2 (by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact (e x).property
    · exact (e y).property)
  let w : Set.Iic (containmentTop hd hn) := ⟨z, hzt⟩
  refine ⟨e.symm w, ?_, ?_⟩
  · intro a ha
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    change (e a).val ≤ z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> exact hz.1 (by simp)
  · intro a ha
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    change z ≤ (e a).val
    apply hz.2
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact e.monotone (ha (by simp))
    · exact e.monotone (ha (by simp))

/-- A prime fifth-power divisor obstructs the existence of all binary joins. -/
theorem prime_fifth_power_dvd_no_all_joins {p n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hd : p ^ 5 ∣ n) :
    ¬ ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z := by
  intro H
  obtain ⟨x, y, hxy⟩ := factorization_prime_pow_five_no_join hp
  exact hxy (factorization_joins_of_dvd hd hn H x y)

#print axioms factorization_joins_of_dvd
#print axioms prime_fifth_power_dvd_no_all_joins

private def factorizationFrom (n : ℕ) (s : Multiset ℕ) (hp : s.prod = n)
    (hg : ∀ a ∈ s, 2 ≤ a) : Factorization n :=
  ⟨s, mem_factorizations_iff.mpr ⟨hp, hg⟩⟩

/-- The minimal mixed obstruction with prime multiplicities (3,1). -/
theorem prime_cube_times_prime_no_join {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ∃ x y : Factorization (p ^ 3 * q),
      ¬ ∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 3 * q))) z := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpq2 : 2 ≤ p * q := by nlinarith
  have hpp2 : 2 ≤ p ^ 2 := by nlinarith
  have hppq2 : 2 ≤ p ^ 2 * q := by nlinarith
  let x := factorizationFrom (p ^ 3 * q) {p, p, p * q}
    (by simp; ring) (by simp [hp2, hpq2])
  let y := factorizationFrom (p ^ 3 * q) {p, p ^ 2, q}
    (by simp; ring) (by simp [hp2, hq2, hpp2])
  let u := factorizationFrom (p ^ 3 * q) {p, p ^ 2 * q}
    (by simp; ring) (by simp [hp2, hppq2])
  let v := factorizationFrom (p ^ 3 * q) {p ^ 2, p * q}
    (by simp; ring) (by simp [hpp2, hpq2])
  have hxy : x ≠ y := by
    intro he
    have hm : ({p, p * q} : Multiset ℕ) = {p ^ 2, q} :=
      (Multiset.cons_inj_right p).mp (congrArg Subtype.val he)
    have hm' : p ∈ ({p ^ 2, q} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm'
    rcases hm' with he | he
    · nlinarith
    · exact hpq he
  have huv : u ≠ v := by
    intro he
    have hm : ({p, p ^ 2 * q} : Multiset ℕ) = {p ^ 2, p * q} := congrArg Subtype.val he
    have hm' : p ∈ ({p ^ 2, p * q} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm'
    rcases hm' with he | he <;> nlinarith
  have hxu : x ⋖ u := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p * q, {p}, by simp [x, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [u, factorizationFrom, pow_two, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hyu : y ⋖ u := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p ^ 2, q, {p}, by simp [y, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [u, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hxv : x ⋖ v := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p, {p * q}, rfl, by simp [v, factorizationFrom, pow_two]⟩
  have hyv : y ⋖ v := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, q, {p ^ 2}, by simp [y, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [v, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  exact ⟨x, y, no_lub_of_common_covers hxy huv hxu hyu hxv hyv⟩

/-- The minimal mixed obstruction with prime multiplicities (2,1,1). -/
theorem prime_square_times_two_primes_no_join {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (_hpq : p ≠ q) (_hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ x y : Factorization (p ^ 2 * q * r),
      ¬ ∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 2 * q * r))) z := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hpq2 : 2 ≤ p * q := by nlinarith
  have hpr2 : 2 ≤ p * r := by nlinarith
  have hpqr2 : 2 ≤ p * q * r := by nlinarith
  let x := factorizationFrom (p ^ 2 * q * r) {p, q, p * r}
    (by simp; ring) (by simp [hp2, hq2, hpr2])
  let y := factorizationFrom (p ^ 2 * q * r) {p, p * q, r}
    (by simp; ring) (by simp [hp2, hr2, hpq2])
  let u := factorizationFrom (p ^ 2 * q * r) {p, p * q * r}
    (by simp; ring) (by simp [hp2, hpqr2])
  let v := factorizationFrom (p ^ 2 * q * r) {p * q, p * r}
    (by simp; ring) (by simp [hpq2, hpr2])
  have hxy : x ≠ y := by
    intro he
    have hm : ({q, p * r} : Multiset ℕ) = {p * q, r} :=
      (Multiset.cons_inj_right p).mp (congrArg Subtype.val he)
    have hm' : q ∈ ({p * q, r} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm'
    rcases hm' with he | he
    · nlinarith
    · exact hqr he
  have huv : u ≠ v := by
    intro he
    have hm : ({p, p * q * r} : Multiset ℕ) = {p * q, p * r} := congrArg Subtype.val he
    have hm' : p ∈ ({p * q, p * r} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm'
    rcases hm' with he | he <;> nlinarith
  have hxu : x ⋖ u := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨q, p * r, {p}, by simp [x, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [u, factorizationFrom, mul_comm, mul_left_comm, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hyu : y ⋖ u := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p * q, r, {p}, by simp [y, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [u, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hxv : x ⋖ v := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, q, {p * r}, rfl, rfl⟩
  have hyv : y ⋖ v := by
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, r, {p * q}, by simp [y, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [v, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  exact ⟨x, y, no_lub_of_common_covers hxy huv hxu hyu hxv hyv⟩

/-- All three containment-minimal forbidden shapes obstruct binary joins. -/
theorem forbidden_divisor_no_all_joins {n : ℕ} (hn : 0 < n)
    (H : (∃ p, p.Prime ∧ p ^ 5 ∣ n) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 3 * q ∣ n) ∨
      (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        p ^ 2 * q * r ∣ n)) :
    ¬ ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z := by
  intro Hjoins
  rcases H with ⟨p, hp, hd⟩ | ⟨p, q, hp, hq, hpq, hd⟩ |
    ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hd⟩
  · exact prime_fifth_power_dvd_no_all_joins hp hn hd Hjoins
  · obtain ⟨x, y, hxy⟩ := prime_cube_times_prime_no_join hp hq hpq
    exact hxy (factorization_joins_of_dvd hd hn Hjoins x y)
  · obtain ⟨x, y, hxy⟩ := prime_square_times_two_primes_no_join hp hq hr hpq hpr hqr
    exact hxy (factorization_joins_of_dvd hd hn Hjoins x y)

#print axioms prime_cube_times_prime_no_join
#print axioms prime_square_times_two_primes_no_join
#print axioms forbidden_divisor_no_all_joins

-- The following declaration is copied verbatim from A369713.lean.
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma positivePartitions_four :
    positivePartitions 4 = {{1, 1, 1, 1}, {1, 1, 2}, {1, 3}, {2, 2}, {4}} := by decide

private lemma prime_four_cases {p : ℕ} (hp : p.Prime) (x : Factorization (p ^ 4)) :
    x.val = {p, p, p, p} ∨ x.val = {p, p, p ^ 2} ∨
    x.val = {p, p ^ 3} ∨ x.val = {p ^ 2, p ^ 2} ∨ x.val = {p ^ 4} := by
  obtain ⟨s, hx, hs, hg⟩ := pure_power_split hp (factorization_factors x.property)
    (factorization_prod x.property)
  have hm := positive_partition_mem hs hg
  rw [positivePartitions_four] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma pair_bounds_of_le {α : Type*} [PartialOrder α] {x y : α} (h : x ≤ y) :
    (∃ z, IsLUB ({x, y} : Set α) z) ∧ (∃ z, IsGLB ({x, y} : Set α) z) := by
  constructor
  · refine ⟨y, ?_, fun z hz => hz (by simp)⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact h
    · have he := Set.mem_singleton_iff.mp hz
      subst z; exact le_rfl
  · refine ⟨x, ?_, fun z hz => hz (by simp)⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · have he := Set.mem_singleton_iff.mp hz
      subst z; exact h

private lemma pair_bounds_comm {α : Type*} [PartialOrder α] {x y : α}
    (h : (∃ z, IsLUB ({x, y} : Set α) z) ∧ (∃ z, IsGLB ({x, y} : Set α) z)) :
    (∃ z, IsLUB ({y, x} : Set α) z) ∧ (∃ z, IsGLB ({y, x} : Set α) z) := by
  simpa only [Set.pair_comm] using h

private lemma five_element_bounds {α : Type*} [PartialOrder α] (B A C D T : α)
    (hcases : ∀ x, x = B ∨ x = A ∨ x = C ∨ x = D ∨ x = T)
    (hBA : B ≤ A) (hAC : A ≤ C) (hAD : A ≤ D) (hCT : C ≤ T) (hDT : D ≤ T)
    (hCD : ¬ C ≤ D) (hDC : ¬ D ≤ C) :
    ∀ x y : α, (∃ z, IsLUB ({x, y} : Set α) z) ∧ (∃ z, IsGLB ({x, y} : Set α) z) := by
  have hBC := hBA.trans hAC
  have hBD := hBA.trans hAD
  have hAT := hAC.trans hCT
  have hBT := hBA.trans hAT
  have hmiddle : (∃ z, IsLUB ({C, D} : Set α) z) ∧ (∃ z, IsGLB ({C, D} : Set α) z) := by
    constructor
    · refine ⟨T, by simpa using And.intro hCT hDT, ?_⟩
      intro z hz
      have hCz : C ≤ z := hz (by simp)
      have hDz : D ≤ z := hz (by simp)
      rcases hcases z with rfl | rfl | rfl | rfl | rfl
      · exact (hCD (hCz.trans hBD)).elim
      · exact (hCD (hCz.trans hAD)).elim
      · exact (hDC hDz).elim
      · exact (hCD hCz).elim
      · exact le_rfl
    · refine ⟨A, by simpa using And.intro hAC hAD, ?_⟩
      intro z hz
      have hzC : z ≤ C := hz (by simp)
      have hzD : z ≤ D := hz (by simp)
      rcases hcases z with rfl | rfl | rfl | rfl | rfl
      · exact hBA
      · exact le_rfl
      · exact (hCD hzD).elim
      · exact (hDC hzC).elim
      · exact (hCD (hCT.trans hzD)).elim
  intro x y
  rcases hcases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases y with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact pair_bounds_of_le le_rfl
    | exact pair_bounds_of_le hBA
    | exact pair_bounds_of_le hBC
    | exact pair_bounds_of_le hBD
    | exact pair_bounds_of_le hBT
    | exact pair_bounds_of_le hAC
    | exact pair_bounds_of_le hAD
    | exact pair_bounds_of_le hAT
    | exact pair_bounds_of_le hCT
    | exact pair_bounds_of_le hDT
    | exact pair_bounds_comm (pair_bounds_of_le hBA)
    | exact pair_bounds_comm (pair_bounds_of_le hBC)
    | exact pair_bounds_comm (pair_bounds_of_le hBD)
    | exact pair_bounds_comm (pair_bounds_of_le hBT)
    | exact pair_bounds_comm (pair_bounds_of_le hAC)
    | exact pair_bounds_comm (pair_bounds_of_le hAD)
    | exact pair_bounds_comm (pair_bounds_of_le hAT)
    | exact pair_bounds_comm (pair_bounds_of_le hCT)
    | exact pair_bounds_comm (pair_bounds_of_le hDT)
    | exact hmiddle
    | exact pair_bounds_comm hmiddle

/-- The five factorization types of a prime fourth power form a lattice. -/
theorem prime_four_factorization_lattice {p : ℕ} (hp : p.Prime)
    (x y : Factorization (p ^ 4)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 4))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ 4))) z) := by
  have hp2 := hp.two_le
  have hp22 : 2 ≤ p ^ 2 := by nlinarith
  have hp32 : 2 ≤ p ^ 3 := by nlinarith [pow_succ p 2]
  have hp42 : 2 ≤ p ^ 4 := by nlinarith [pow_succ p 3]
  let B := factorizationFrom (p ^ 4) {p, p, p, p} (by simp; ring) (by simp [hp2])
  let A := factorizationFrom (p ^ 4) {p, p, p ^ 2} (by simp; ring) (by simp [hp2, hp22])
  let C := factorizationFrom (p ^ 4) {p, p ^ 3} (by simp; ring) (by simp [hp2, hp32])
  let D := factorizationFrom (p ^ 4) {p ^ 2, p ^ 2} (by simp; ring) (by simp [hp22])
  let T := factorizationFrom (p ^ 4) {p ^ 4} (by simp) (by simp [hp42])
  have hcases : ∀ z : Factorization (p ^ 4), z = B ∨ z = A ∨ z = C ∨ z = D ∨ z = T := by
    intro z
    rcases prime_four_cases hp z with h | h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))
  have hBA : B ≤ A := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p, {p, p}, rfl,
      by simp [A, factorizationFrom, pow_two, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hAC : A ≤ C := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p ^ 2, {p}, by simp [A, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [C, factorizationFrom, pow_succ, mul_comm, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hAD : A ≤ D := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p, {p ^ 2}, rfl, by simp [D, factorizationFrom, pow_two]⟩
  have hCT : C ≤ T := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p ^ 3, 0, rfl, by simp [T, factorizationFrom, pow_succ, mul_comm]⟩
  have hDT : D ≤ T := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p ^ 2, p ^ 2, 0, rfl, by simp [T, factorizationFrom, ← pow_add]⟩
  have hne : C ≠ D := by
    intro he
    have hm : ({p, p ^ 3} : Multiset ℕ) = {p ^ 2, p ^ 2} := congrArg Subtype.val he
    have hh : p ∈ ({p ^ 2, p ^ 2} : Multiset ℕ) := by rw [← hm]; simp
    have hh' : p = p ^ 2 := by simpa using hh
    nlinarith
  have hCD : ¬ C ≤ D := by
    intro h
    exact hne (Subtype.ext ((refines_card D.property h).2 (by simp [C, D, factorizationFrom])))
  have hDC : ¬ D ≤ C := by
    intro h
    exact hne (Subtype.ext ((refines_card C.property h).2 (by simp [C, D, factorizationFrom]))).symm
  exact five_element_bounds B A C D T hcases hBA hAC hAD hCT hDT hCD hDC x y

/-- Binary meets also descend through the containment lower-ideal isomorphism. -/
theorem factorization_meets_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : ∀ x y : Factorization n, ∃ z, IsGLB ({x, y} : Set (Factorization n)) z) :
    ∀ x y : Factorization d, ∃ z, IsGLB ({x, y} : Set (Factorization d)) z := by
  intro x y
  let e := containmentOrderIso hd hn
  obtain ⟨z, hz⟩ := H (e x).val (e y).val
  have hzt : z ≤ containmentTop hd hn := (hz.1 (by simp)).trans (e x).property
  let w : Set.Iic (containmentTop hd hn) := ⟨z, hzt⟩
  refine ⟨e.symm w, ?_, ?_⟩
  · intro a ha
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    change z ≤ (e a).val
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> exact hz.1 (by simp)
  · intro a ha
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    change (e a).val ≤ z
    apply hz.2
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact e.monotone (ha (by simp))
    · exact e.monotone (ha (by simp))

/-- All prime powers of exponent at most four have binary joins and meets. -/
theorem prime_power_small_lattice {p k : ℕ} (hp : p.Prime) (hk : k ≤ 4)
    (x y : Factorization (p ^ k)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ k))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ k))) z) := by
  have hd : p ^ k ∣ p ^ 4 := pow_dvd_pow p hk
  have hn : 0 < p ^ 4 := pow_pos hp.pos 4
  exact ⟨factorization_joins_of_dvd hd hn (fun a b => (prime_four_factorization_lattice hp a b).1) x y,
    factorization_meets_of_dvd hd hn (fun a b => (prime_four_factorization_lattice hp a b).2) x y⟩

#print axioms prime_four_factorization_lattice
#print axioms factorization_meets_of_dvd
#print axioms prime_power_small_lattice

-- The following declaration is copied verbatim from A369713.lean.
theorem simple_prime_power_normal_form {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x : Multiset ℕ} (hx : x ∈ factorizations (p ^ k * q)) :
    ∃ u : ℕ, ∃ l : Multiset ℕ, x = (p ^ u * q) ::ₘ l.map (fun b => p ^ b) ∧ u + l.sum = k ∧ ∀ b ∈ l, 0 < b := by
  have hqp : ¬ q ∣ p := by
    intro h
    exact hpq ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
  have hqk : ¬ q ∣ p ^ k := fun h => hqp (hq.dvd_of_dvd_pow h)
  obtain ⟨d, s, he, hm, hqs⟩ := simple_prime_split hq hqk (by simpa [mul_comm] using hx)
  have hdd : d ∣ p ^ k := ⟨s.prod, hm.symm⟩
  obtain ⟨u, huk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdd
  have hsprod : s.prod = p ^ (k - u) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ u from pow_pos hp.pos u)
    simpa [← pow_add, Nat.add_sub_of_le huk] using hm
  have hsf : ∀ t ∈ s, 2 ≤ t := by
    intro t ht
    apply factorization_factors hx t
    rw [he]
    simp [ht]
  obtain ⟨l, hl, hls, hlpos⟩ := pure_power_split hp hsf hsprod
  refine ⟨u, l, ?_, ?_, hlpos⟩
  · simpa [hl, mul_comm] using he
  · omega

private lemma prime_square_prime_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (x : Factorization (p ^ 2 * q)) :
    x.val = {p, p, q} ∨ x.val = {p, p * q} ∨ x.val = {p ^ 2, q} ∨ x.val = {p ^ 2 * q} := by
  obtain ⟨u, l, hx, hu, hg⟩ := simple_prime_power_normal_form hp hq hpq x.property
  have hu2 : u ≤ 2 := by omega
  interval_cases u
  · have hl : l.sum = 2 := by omega
    have hm := positive_partition_mem hl hg
    have he : positivePartitions 2 = {{1, 1}, {2}} := by decide
    rw [he] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · left; simpa [← Multiset.cons_zero, Multiset.cons_swap] using hx
    · right; right; left; simpa [← Multiset.cons_zero, Multiset.cons_swap] using hx
  · have hl : l.sum = 1 := by omega
    have hm := positive_partition_mem hl hg
    have he : positivePartitions 1 = {{1}} := by decide
    rw [he, Finset.mem_singleton] at hm
    subst l
    right; left; simpa [← Multiset.cons_zero, Multiset.cons_swap] using hx
  · have hl : l.sum = 0 := by omega
    have hm := positive_partition_mem hl hg
    have he : positivePartitions 0 = {0} := by decide
    rw [he, Finset.mem_singleton] at hm
    subst l
    right; right; right; simpa using hx

/-- The mixed shape (2,1) is a four-element diamond. -/
theorem prime_square_prime_lattice {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : Factorization (p ^ 2 * q)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 2 * q))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ 2 * q))) z) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp22 : 2 ≤ p ^ 2 := by nlinarith
  have hpq2 : 2 ≤ p * q := by nlinarith
  have hp2q2 : 2 ≤ p ^ 2 * q := by nlinarith
  let B := factorizationFrom (p ^ 2 * q) {p, p, q} (by simp; ring) (by simp [hp2, hq2])
  let C := factorizationFrom (p ^ 2 * q) {p, p * q} (by simp; ring) (by simp [hp2, hpq2])
  let D := factorizationFrom (p ^ 2 * q) {p ^ 2, q} (by simp) (by simp [hp22, hq2])
  let T := factorizationFrom (p ^ 2 * q) {p ^ 2 * q} (by simp) (by simp [hp2q2])
  have hcases : ∀ z : Factorization (p ^ 2 * q), z = B ∨ z = B ∨ z = C ∨ z = D ∨ z = T := by
    intro z
    rcases prime_square_prime_cases hp hq hpq z with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))
  have hBC : B ≤ C := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, q, {p}, by simp [B, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap],
      by simp [C, factorizationFrom, ← Multiset.cons_zero, Multiset.cons_swap]⟩
  have hBD : B ≤ D := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p, {q}, rfl, by simp [D, factorizationFrom, pow_two]⟩
  have hCT : C ≤ T := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p, p * q, 0, rfl, by simp [T, factorizationFrom, pow_two, mul_assoc]⟩
  have hDT : D ≤ T := by
    apply CovBy.le
    apply (factorization_covBy_iff_elementaryMerge _ _).mpr
    exact ⟨p ^ 2, q, 0, rfl, rfl⟩
  have hne : C ≠ D := by
    intro he
    have hm : ({p, p * q} : Multiset ℕ) = {p ^ 2, q} := congrArg Subtype.val he
    have hh : p ∈ ({p ^ 2, q} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
    rcases hh with h | h
    · nlinarith
    · exact hpq h
  have hCD : ¬ C ≤ D := by
    intro h
    exact hne (Subtype.ext ((refines_card D.property h).2 (by simp [C, D, factorizationFrom])))
  have hDC : ¬ D ≤ C := by
    intro h
    exact hne (Subtype.ext ((refines_card C.property h).2 (by simp [C, D, factorizationFrom]))).symm
  exact five_element_bounds B B C D T hcases le_rfl hBC hBD hCT hDT hCD hDC x y

#print axioms prime_square_prime_lattice

/-- Removing one occurrence of a prime from a factor leaves a factorization of the quotient. -/
private lemma prime_removal {q N : ℕ} (hq : q.Prime)
    (x : Factorization (q * N)) :
    ∃ y : Factorization N, x.val = q ::ₘ y.val ∨ x.val ∈ pairMerges (q ::ₘ y.val) := by
  have hd : q ∣ x.val.prod := by rw [factorization_prod x.property]; exact dvd_mul_right q N
  obtain ⟨t, ht, hqt⟩ := prime_mem_of_dvd_prod hq x.val hd
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ht
  obtain ⟨d, htd⟩ := hqt
  have hxs : x.val = (q * d) ::ₘ s := by simpa [htd] using hs
  have hprod : d * s.prod = N := Nat.eq_of_mul_eq_mul_left hq.pos
    (by simpa [hxs, mul_assoc] using factorization_prod x.property)
  have hsg : ∀ a ∈ s, 2 ≤ a := fun a ha => factorization_factors x.property a (by rw [hxs]; simp [ha])
  have hdpos : 0 < d := by
    have ht2 := factorization_factors x.property t ht
    rw [htd] at ht2
    by_contra hh
    have : d = 0 := by omega
    simp [this] at ht2
  by_cases hd1 : d = 1
  · let y := factorizationFrom N s (by simpa [hd1] using hprod) hsg
    exact ⟨y, Or.inl (by simpa [hd1, y, factorizationFrom] using hxs)⟩
  · let y := factorizationFrom N (d ::ₘ s) (by simpa using hprod)
      (by intro a ha; rcases Multiset.mem_cons.mp ha with rfl | ha; omega; exact hsg a ha)
    refine ⟨y, Or.inr (mem_pairMerges_iff.mpr ?_)⟩
    exact ⟨q, d, s, rfl, hxs⟩
private lemma erase_second (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ b ::ₘ s).erase b = a ::ₘ s := by
  rw [Multiset.cons_swap, Multiset.erase_cons_head]

private lemma erase_third (a b c : ℕ) (s : Multiset ℕ) :
    (a ::ₘ b ::ₘ c ::ₘ s).erase c = a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, erase_second]

private lemma pairMerges_two (a b : ℕ) : pairMerges (a ::ₘ b ::ₘ 0) = {{a * b}} := by
  simp [pairMerges, Multiset.powersetCard_cons, Multiset.powersetCard_zero_right,
    ← Multiset.cons_zero]

private lemma pairMerges_three (a b c : ℕ) :
    pairMerges (a ::ₘ b ::ₘ c ::ₘ 0) = {{a * b, c}, {a * c, b}, {b * c, a}} := by
  simp [pairMerges, Multiset.powersetCard_cons, Multiset.powersetCard_zero_right,
    erase_second, ← Multiset.cons_zero, Multiset.cons_swap]

private lemma pairMerges_four (a b c d : ℕ) :
    pairMerges (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) =
      {{a * b, c, d}, {a * c, b, d}, {a * d, b, c},
        {b * c, a, d}, {b * d, a, c}, {c * d, a, b}} := by
  simp [pairMerges, Multiset.powersetCard_cons, Multiset.powersetCard_zero_right,
    erase_second, erase_third, ← Multiset.cons_zero, Multiset.cons_swap]

private def shape22 (p q : ℕ) : Fin 9 → Multiset ℕ :=
  ![{p, p, q, q}, {p ^ 2, q, q}, {p, q, p * q}, {p, p, q ^ 2},
    {q, p ^ 2 * q}, {p, p * q ^ 2}, {p ^ 2, q ^ 2}, {p * q, p * q}, {p ^ 2 * q ^ 2}]

private def shape22Next : Fin 9 → Finset (Fin 9) :=
  ![{1, 2, 3}, {4, 6}, {4, 5, 7}, {5, 6}, {8}, {8}, {8}, {8}, ∅]

private lemma pairMerges_singleton (a : ℕ) : pairMerges (a ::ₘ 0) = ∅ := by
  simp [pairMerges, Multiset.powersetCard_cons, Multiset.powersetCard_zero_right,
    ← Multiset.cons_zero]

private lemma shape22_merges (p q : ℕ) (i : Fin 9) :
    pairMerges (shape22 p q i) = (shape22Next i).image (shape22 p q) := by
  fin_cases i <;>
    simp [shape22, shape22Next, pairMerges_two, pairMerges_three, pairMerges_four,
      pairMerges_singleton, pow_two, mul_comm, mul_left_comm,
      ← Multiset.cons_zero, Multiset.cons_swap] <;>
    ext z <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma shape22_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i : Fin 9) :
    shape22 p q i ∈ factorizations (p ^ 2 * q ^ 2) := by
  apply mem_factorizations_iff.mpr
  constructor
  · fin_cases i <;> simp [shape22] <;> ring_nf <;> simp
  · have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpp : 2 ≤ p ^ 2 := by nlinarith
    have hqq : 2 ≤ q ^ 2 := by nlinarith
    have hpq : 2 ≤ p * q := by nlinarith
    have hppq : 2 ≤ p ^ 2 * q := by nlinarith
    have hpqq : 2 ≤ p * q ^ 2 := by nlinarith
    have hppqq : 2 ≤ p ^ 2 * q ^ 2 := by nlinarith
    fin_cases i <;> simp [shape22, hp2, hq2, hpp, hqq, hpq, hppq, hpqq, hppqq]

private def shape22Factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i : Fin 9) :
    Factorization (p ^ 2 * q ^ 2) := ⟨shape22 p q i, shape22_mem hp hq i⟩

private lemma shape22_surjective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Surjective (shape22Factor hp hq) := by
  intro x
  let x' : Factorization (q * (p ^ 2 * q)) :=
    factorizationFrom _ x.val (by rw [factorization_prod x.property]; ring)
      (factorization_factors x.property)
  obtain ⟨y, hy⟩ := prime_removal hq x'
  change x.val = q ::ₘ y.val ∨ x.val ∈ pairMerges (q ::ₘ y.val) at hy
  have hmem : x.val ∈ (Finset.univ.image (shape22 p q)) := by
    generalize hxx : x.val = z at hy ⊢
    rcases prime_square_prime_cases hp hq hpq y with h | h | h | h <;> rw [h] at hy
    all_goals
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, pairMerges_two, pairMerges_three, pairMerges_four,
        Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h | h | h | h | h | h
      all_goals first
        | exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨6, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨7, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
        | exact Finset.mem_image.mpr ⟨8, Finset.mem_univ _, by simpa [shape22, pow_two, mul_comm, mul_left_comm, mul_assoc, ← Multiset.cons_zero, Multiset.cons_swap] using h.symm⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, Subtype.ext hi⟩

private def shape22Code : Fin 9 → Multiset (ℕ × ℕ) :=
  ![{(1,0),(1,0),(0,1),(0,1)}, {(2,0),(0,1),(0,1)}, {(1,0),(0,1),(1,1)},
    {(1,0),(1,0),(0,2)}, {(0,1),(2,1)}, {(1,0),(1,2)}, {(2,0),(0,2)},
    {(1,1),(1,1)}, {(2,2)}]

private lemma shape22_encoding {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i : Fin 9) :
    (shape22 p q i).map (fun a => (a.factorization p, a.factorization q)) = shape22Code i := by
  fin_cases i <;>
    simp [shape22, shape22Code, Nat.factorization_mul, Nat.factorization_pow,
      hp.factorization, hq.factorization, hp.ne_zero, hq.ne_zero, hpq, Ne.symm hpq]

private lemma shape22_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Injective (shape22Factor hp hq) := by
  intro i j he
  have hm := congrArg (fun x : Factorization (p ^ 2 * q ^ 2) =>
    x.val.map (fun a => (a.factorization p, a.factorization q))) he
  change (shape22 p q i).map _ = (shape22 p q j).map _ at hm
  rw [shape22_encoding hp hq hpq, shape22_encoding hp hq hpq] at hm
  have hi : Function.Injective shape22Code := by decide
  exact hi hm

private def shape22Rel (i j : Fin 9) : Prop :=
  i.val = j.val ∨ i.val = 0 ∨ j.val = 8 ∨
    (i.val = 1 ∧ (j.val = 4 ∨ j.val = 6)) ∨
    (i.val = 2 ∧ (j.val = 4 ∨ j.val = 5 ∨ j.val = 7)) ∨
    (i.val = 3 ∧ (j.val = 5 ∨ j.val = 6))

private instance (i j : Fin 9) : Decidable (shape22Rel i j) := inferInstanceAs (Decidable (_ ∨ _))

private lemma shape22_step (i k j : Fin 9) (hk : k ∈ shape22Next i)
    (hkj : shape22Rel k j) : shape22Rel i j := by
  have H : ∀ i k j, k ∈ shape22Next i → shape22Rel k j → shape22Rel i j := by decide
  exact H i k j hk hkj

private lemma shape22_le_imp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ i j, shape22Factor hp hq i ≤ shape22Factor hp hq j → shape22Rel i j := by
  have aux : ∀ m i j, (shape22 p q i).card = m →
      shape22Factor hp hq i ≤ shape22Factor hp hq j → shape22Rel i j := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j hm hij
      by_cases he : shape22Factor hp hq i = shape22Factor hp hq j
      · have he' := shape22_injective hp hq hpq he
        exact Or.inl (congrArg Fin.val he')
      obtain ⟨z, hz, hzj⟩ := strict_refines_pair (shape22Factor hp hq j).property
        (fun h => he (Subtype.ext h)) hij
      change z ∈ pairMerges (shape22 p q i) at hz
      rw [shape22_merges] at hz
      obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hz
      have hik : shape22Factor hp hq i ⋖ shape22Factor hp hq k := by
        apply (factorization_covBy_iff_pairMerges _ _).mpr
        change shape22 p q k ∈ pairMerges (shape22 p q i)
        rw [shape22_merges]
        exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
      have hcard := factorization_covBy_card hik
      change (shape22 p q k).card + 1 = (shape22 p q i).card at hcard
      apply shape22_step i k j hk
      apply ih (shape22 p q k).card (by omega) k j rfl
      change Refines (shape22 p q k) _
      simpa only [hkz] using hzj
  intro i j h
  exact aux _ i j rfl h

private lemma shape22_rel_imp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∀ i j, shape22Rel i j → shape22Factor hp hq i ≤ shape22Factor hp hq j := by
  have edge : ∀ i j, j ∈ shape22Next i → shape22Factor hp hq i ≤ shape22Factor hp hq j := by
    intro i j h
    apply CovBy.le
    apply (factorization_covBy_iff_pairMerges _ _).mpr
    change shape22 p q j ∈ pairMerges (shape22 p q i)
    rw [shape22_merges]
    exact Finset.mem_image.mpr ⟨j, h, rfl⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [shape22Rel] at h
  · exact le_rfl
  · exact (edge 0 1 (by decide))
  · exact (edge 0 2 (by decide))
  · exact (edge 0 3 (by decide))
  · exact ((edge 0 1 (by decide)).trans (edge 1 4 (by decide)))
  · exact ((edge 0 2 (by decide)).trans (edge 2 5 (by decide)))
  · exact ((edge 0 1 (by decide)).trans (edge 1 6 (by decide)))
  · exact ((edge 0 2 (by decide)).trans (edge 2 7 (by decide)))
  · exact (((edge 0 1 (by decide)).trans (edge 1 4 (by decide))).trans (edge 4 8 (by decide)))
  · exact le_rfl
  · exact (edge 1 4 (by decide))
  · exact (edge 1 6 (by decide))
  · exact ((edge 1 4 (by decide)).trans (edge 4 8 (by decide)))
  · exact le_rfl
  · exact (edge 2 4 (by decide))
  · exact (edge 2 5 (by decide))
  · exact (edge 2 7 (by decide))
  · exact ((edge 2 4 (by decide)).trans (edge 4 8 (by decide)))
  · exact le_rfl
  · exact (edge 3 5 (by decide))
  · exact (edge 3 6 (by decide))
  · exact ((edge 3 5 (by decide)).trans (edge 5 8 (by decide)))
  · exact le_rfl
  · exact (edge 4 8 (by decide))
  · exact le_rfl
  · exact (edge 5 8 (by decide))
  · exact le_rfl
  · exact (edge 6 8 (by decide))
  · exact le_rfl
  · exact (edge 7 8 (by decide))
  · exact le_rfl

private def shape22Join : Fin 9 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8],
    ![1, 1, 4, 6, 4, 8, 6, 8, 8],
    ![2, 4, 2, 5, 4, 5, 8, 7, 8],
    ![3, 6, 5, 3, 8, 5, 6, 8, 8],
    ![4, 4, 4, 8, 4, 8, 8, 8, 8],
    ![5, 8, 5, 5, 8, 5, 8, 8, 8],
    ![6, 6, 8, 6, 8, 8, 6, 8, 8],
    ![7, 8, 7, 8, 8, 8, 8, 7, 8],
    ![8, 8, 8, 8, 8, 8, 8, 8, 8]]

private def shape22Meet : Fin 9 → Fin 9 → Fin 9 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0, 1],
    ![0, 0, 2, 0, 2, 2, 0, 2, 2],
    ![0, 0, 0, 3, 0, 3, 3, 0, 3],
    ![0, 1, 2, 0, 4, 2, 1, 2, 4],
    ![0, 0, 2, 3, 2, 5, 3, 2, 5],
    ![0, 1, 0, 3, 1, 3, 6, 0, 6],
    ![0, 0, 2, 0, 2, 2, 0, 7, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma shape22_bounds : ∀ i j : Fin 9,
    (shape22Rel i (shape22Join i j) ∧ shape22Rel j (shape22Join i j) ∧
      ∀ k, shape22Rel i k → shape22Rel j k → shape22Rel (shape22Join i j) k) ∧
    (shape22Rel (shape22Meet i j) i ∧ shape22Rel (shape22Meet i j) j ∧
      ∀ k, shape22Rel k i → shape22Rel k j → shape22Rel k (shape22Meet i j)) := by decide

/-- The mixed shape (2,2) is a nine-element lattice. -/
theorem prime_square_prime_square_lattice {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : Factorization (p ^ 2 * q ^ 2)) :
    (∃ z, IsLUB ({x, y} : Set (Factorization (p ^ 2 * q ^ 2))) z) ∧
    (∃ z, IsGLB ({x, y} : Set (Factorization (p ^ 2 * q ^ 2))) z) := by
  obtain ⟨i, rfl⟩ := shape22_surjective hp hq hpq x
  obtain ⟨j, rfl⟩ := shape22_surjective hp hq hpq y
  have hsup := (shape22_bounds i j).1
  have hinf := (shape22_bounds i j).2
  constructor
  · refine ⟨shape22Factor hp hq (shape22Join i j), ?_, ?_⟩
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact shape22_rel_imp hp hq _ _ hsup.1
      · rw [Set.mem_singleton_iff.mp ha]
        exact shape22_rel_imp hp hq _ _ hsup.2.1
    · intro z hz
      obtain ⟨k, rfl⟩ := shape22_surjective hp hq hpq z
      apply shape22_rel_imp hp hq
      exact hsup.2.2 k (shape22_le_imp hp hq hpq _ _ (hz (by simp)))
        (shape22_le_imp hp hq hpq _ _ (hz (by simp)))
  · refine ⟨shape22Factor hp hq (shape22Meet i j), ?_, ?_⟩
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact shape22_rel_imp hp hq _ _ hinf.1
      · rw [Set.mem_singleton_iff.mp ha]
        exact shape22_rel_imp hp hq _ _ hinf.2.1
    · intro z hz
      obtain ⟨k, rfl⟩ := shape22_surjective hp hq hpq z
      apply shape22_rel_imp hp hq
      exact hinf.2.2 k (shape22_le_imp hp hq hpq _ _ (hz (by simp)))
        (shape22_le_imp hp hq hpq _ _ (hz (by simp)))

#print axioms prime_square_prime_square_lattice

/-- The finite set of factorization elements, with the prescribed refinement order. -/
def factorizationElements (n : ℕ) : Finset (Factorization n) := (factorizations n).attach

open Classical in
noncomputable def strictIntervalAbove {n : ℕ} (x y : Factorization n) : Finset (Factorization n) :=
  (factorizationElements n).filter (fun z => x < z ∧ z ≤ y)

private lemma mem_strictIntervalAbove {n : ℕ} (x y z : Factorization n) :
    z ∈ strictIntervalAbove x y ↔ x < z ∧ z ≤ y := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ z, h⟩

open Classical in
/-- The interval Möbius function, defined by the standard upper recurrence. -/
noncomputable def intervalMoebius {n : ℕ} (x y : Factorization n) : ℤ :=
  if x = y then 1 else -∑ z : ↥(strictIntervalAbove x y), intervalMoebius z.val y
termination_by x.val.card
decreasing_by
  have hz := (mem_strictIntervalAbove x y z.val).mp z.property
  exact refines_card_lt z.val.property (fun he => hz.1.ne (Subtype.ext he)) hz.1.le

open Classical in
theorem intervalMoebius_recurrence {n : ℕ} (x y : Factorization n) :
    intervalMoebius x y =
      if x = y then 1 else -∑ z : ↥(strictIntervalAbove x y), intervalMoebius z.val y := by
  rw [intervalMoebius]

theorem intervalMoebius_self {n : ℕ} (x : Factorization n) : intervalMoebius x x = 1 := by
  rw [intervalMoebius_recurrence]
  simp

theorem intervalMoebius_eq_zero_of_not_le {n : ℕ} (x y : Factorization n) (h : ¬ x ≤ y) :
    intervalMoebius x y = 0 := by
  classical
  have hne : x ≠ y := fun he => h (le_of_eq he)
  have hem : strictIntervalAbove x y = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hxz, hzy⟩ := (mem_strictIntervalAbove x y z).mp hz
    exact h (hxz.le.trans hzy)
  rw [intervalMoebius_recurrence, if_neg hne]
  have he : IsEmpty ↥(strictIntervalAbove x y) := by rw [hem]; infer_instance
  simp

private noncomputable def strictIntervalAboveEquiv {d n : ℕ} {t : Factorization n}
    (e : Factorization d ≃o Set.Iic t) (x y : Factorization d) :
    ↥(strictIntervalAbove x y) ≃ ↥(strictIntervalAbove (e x).val (e y).val) where
  toFun z := ⟨(e z.val).val, (mem_strictIntervalAbove _ _ _).mpr
    ⟨e.strictMono ((mem_strictIntervalAbove _ _ _).mp z.property).1,
      e.monotone ((mem_strictIntervalAbove _ _ _).mp z.property).2⟩⟩
  invFun z := by
    have hz := (mem_strictIntervalAbove _ _ _).mp z.property
    let w : Set.Iic t := ⟨z.val, hz.2.trans (e y).property⟩
    refine ⟨e.symm w, (mem_strictIntervalAbove _ _ _).mpr ⟨?_, ?_⟩⟩
    · apply e.lt_iff_lt.mp
      rw [e.apply_symm_apply]
      exact hz.1
    · apply e.le_iff_le.mp
      rw [e.apply_symm_apply]
      exact hz.2
  left_inv z := by
    apply Subtype.ext
    exact e.symm_apply_apply z.val
  right_inv z := by
    have hz := (mem_strictIntervalAbove (e x).val (e y).val z.val).mp z.property
    exact Subtype.ext (congrArg (fun w : Set.Iic t => w.val)
      (e.apply_symm_apply ⟨z.val, hz.2.trans (e y).property⟩))

/-- The interval Möbius function is invariant under an isomorphism onto a lower ideal. -/
theorem intervalMoebius_lowerIdeal {d n : ℕ} {t : Factorization n}
    (e : Factorization d ≃o Set.Iic t) (x y : Factorization d) :
    intervalMoebius x y = intervalMoebius (e x).val (e y).val := by
  classical
  have aux : ∀ k (x y : Factorization d), x.val.card = k →
      intervalMoebius x y = intervalMoebius (e x).val (e y).val := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hk
      by_cases hxy : x = y
      · subst y
        rw [intervalMoebius_self, intervalMoebius_self]
      have hxy' : (e x).val ≠ (e y).val := fun he => hxy (e.injective (Subtype.ext he))
      rw [intervalMoebius_recurrence x y, intervalMoebius_recurrence (e x).val (e y).val,
        if_neg hxy, if_neg hxy']
      congr 1
      let E := strictIntervalAboveEquiv e x y
      calc
        (∑ z : ↥(strictIntervalAbove x y), intervalMoebius z.val y) =
            ∑ z : ↥(strictIntervalAbove x y), intervalMoebius (E z).val (e y).val := by
          apply Finset.sum_congr rfl
          intro z _
          have hz := (mem_strictIntervalAbove x y z.val).mp z.property
          have hc := refines_card_lt z.val.property
            (fun he => hz.1.ne (Subtype.ext he)) hz.1.le
          exact ih z.val.val.card (by omega) z.val y rfl
        _ = _ := Equiv.sum_comp E
          (fun z : ↥(strictIntervalAbove (e x).val (e y).val) => intervalMoebius z.val (e y).val)
  exact aux x.val.card x y rfl

/-- Divisor containment preserves every interval Möbius value. -/
theorem containmentOrderIso_moebius {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (x y : Factorization d) :
    intervalMoebius x y =
      intervalMoebius (containmentOrderIso hd hn x).val (containmentOrderIso hd hn y).val :=
  intervalMoebius_lowerIdeal (containmentOrderIso hd hn) x y

#print axioms intervalMoebius_recurrence
#print axioms intervalMoebius_self
#print axioms intervalMoebius_eq_zero_of_not_le
#print axioms intervalMoebius_lowerIdeal
#print axioms containmentOrderIso_moebius

open Classical in
private lemma strictIntervalAbove_top_sum {n : ℕ} [Fact (0 < n)]
    (x : Factorization n) (f : Multiset ℕ → ℤ) :
    (∑ z : ↥(strictIntervalAbove x ⊤), f z.val.val) =
      ∑ z ∈ (factorizations n).filter (fun z => x.val ≠ z ∧ Refines x.val z), f z := by
  classical
  apply Finset.sum_bij (fun (z : ↥(strictIntervalAbove x ⊤)) _ => z.val.val)
  · intro z _
    have hz := (mem_strictIntervalAbove x ⊤ z.val).mp z.property
    exact Finset.mem_filter.mpr ⟨z.val.property,
      (fun he => hz.1.ne (Subtype.ext he)), hz.1.le⟩
  · intro a _ b _ hab
    exact Subtype.ext (Subtype.ext hab)
  · intro z hz
    obtain ⟨hzm, hne, hrel⟩ := Finset.mem_filter.mp hz
    let w : Factorization n := ⟨z, hzm⟩
    have hxw : x < w := lt_of_le_of_ne hrel (fun he => hne (congrArg Subtype.val he))
    exact ⟨⟨w, (mem_strictIntervalAbove x ⊤ w).mpr ⟨hxw, le_top⟩⟩, Finset.mem_univ _, rfl⟩
  · intro z _
    rfl

/-- The official one-variable recurrence is the upper column of the interval Möbius function. -/
theorem followsMoebius_eq_intervalMoebius {n : ℕ} [Fact (0 < n)]
    {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu) (x : Factorization n) :
    mu x.val = intervalMoebius x ⊤ := by
  classical
  have aux : ∀ k (x : Factorization n), x.val.card = k → mu x.val = intervalMoebius x ⊤ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hk
      by_cases hxt : x = ⊤
      · subst x
        rw [intervalMoebius_self]
        exact hm.1
      have hne : x.val ≠ top n := fun he => hxt (Subtype.ext he)
      rw [hm.2 x.val x.property hne, intervalMoebius_recurrence, if_neg hxt,
        ← strictIntervalAbove_top_sum x mu]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      have hz := (mem_strictIntervalAbove x ⊤ z.val).mp z.property
      have hc := refines_card_lt z.val.property
        (fun he => hz.1.ne (Subtype.ext he)) hz.1.le
      exact ih z.val.val.card (by omega) z.val rfl
  exact aux x.val.card x rfl

#print axioms followsMoebius_eq_intervalMoebius


-- U5: the following supporting declarations are copied verbatim from A369713.lean.
open Classical
theorem moebius_unique {n : ℕ} {mu nu : Multiset ℕ → ℤ}
    (hmu : FollowsMoebius n mu) (hnu : FollowsMoebius n nu) :
    ∀ x ∈ factorizations n, mu x = nu x := by
  classical
  intro x
  induction hxcard : x.card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro hx
    by_cases ht : x = top n
    · subst x
      exact hmu.1.trans hnu.1.symm
    · rw [hmu.2 x hx ht, hnu.2 x hx ht]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨hy, hne, hxy⟩ := Finset.mem_filter.mp hy
      exact ih y.card (hxcard ▸ refines_card_lt hy hne hxy) y rfl hy


theorem refines_marked_iff {q r d : ℕ} (hr : 0 < r) (hqr : q ∣ r)
    {s u : Multiset ℕ} (hu : ∀ t ∈ u, ¬ q ∣ t) :
    Refines (r ::ₘ s) ((r * d) ::ₘ u) ↔ Refines s (d ::ₘ u) := by
  classical
  constructor
  · rintro ⟨b, hb, he⟩
    have hrb : r ∈ b.join := by change r ∈ b.sum; rw [hb]; simp
    obtain ⟨c, hc, hrc⟩ := Multiset.mem_join.mp hrb
    have hqcp : q ∣ c.prod := hqr.trans (Multiset.dvd_prod hrc)
    have hcp : c.prod ∈ (r * d) ::ₘ u := by rw [← he]; exact Multiset.mem_map_of_mem _ hc
    have hcp' : c.prod = r * d := (Multiset.mem_cons.mp hcp).resolve_right (fun h => hu _ h hqcp)
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hrc
    have hwp : w.prod = d := Nat.eq_of_mul_eq_mul_left hr (by simpa using hcp')
    have hsum : w + v.sum = s := by simpa using hb
    have hmap : v.map Multiset.prod = u := by simpa [hwp] using he
    exact ⟨w ::ₘ v, by simpa using hsum, by simp [hwp, hmap]⟩
  · rintro ⟨b, hb, he⟩
    have hd : d ∈ b.map Multiset.prod := by rw [he]; simp
    obtain ⟨c, hc, hcp⟩ := Multiset.mem_map.mp hd
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    have hsum : c + v.sum = s := by simpa using hb
    have hmap : v.map Multiset.prod = u := by simpa [hcp] using he
    refine ⟨(r ::ₘ c) ::ₘ v, ?_, ?_⟩
    · simpa using congrArg (fun t => r ::ₘ t) hsum
    · simp [hcp, hmap]

open Classical in
noncomputable def upper (n : ℕ) (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  (factorizations n).filter (Refines x)


private theorem refines_marker_dvd {q r t : ℕ} (hqr : q ∣ r)
    {s u : Multiset ℕ} (hu : ∀ a ∈ u, ¬ q ∣ a)
    (h : Refines (r ::ₘ s) (t ::ₘ u)) : r ∣ t := by
  obtain ⟨b, hb, he⟩ := h
  have hrb : r ∈ b.join := by change r ∈ b.sum; rw [hb]; simp
  obtain ⟨c, hc, hrc⟩ := Multiset.mem_join.mp hrb
  have hqcp : q ∣ c.prod := hqr.trans (Multiset.dvd_prod hrc)
  have hcp : c.prod ∈ t ::ₘ u := by rw [← he]; exact Multiset.mem_map_of_mem _ hc
  have hcp' : c.prod = t := (Multiset.mem_cons.mp hcp).resolve_right (fun h => hu _ h hqcp)
  exact hcp' ▸ Multiset.dvd_prod hrc


private theorem refines_cons (r : ℕ) {s t : Multiset ℕ} (h : Refines s t) :
    Refines (r ::ₘ s) (r ::ₘ t) := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨{r} ::ₘ b, by simp [hb], by simp [he]⟩

private theorem refines_absorb (r t : ℕ) (s : Multiset ℕ) :
    Refines (r ::ₘ t ::ₘ s) ((r * t) ::ₘ s) := by
  exact ⟨({r, t} : Multiset ℕ) ::ₘ s.map (fun a => ({a} : Multiset ℕ)), by simp, by simp⟩


private theorem follows_of_upper_zero {n : ℕ} {mu : Multiset ℕ → ℤ}
    (ht : mu (top n) = 1)
    (hz : ∀ x ∈ factorizations n, x ≠ top n → (∑ y ∈ upper n x, mu y) = 0) :
    FollowsMoebius n mu := by
  refine ⟨ht, ?_⟩
  intro x hx hne
  have he : upper n x = insert x ((factorizations n).filter (fun y => x ≠ y ∧ Refines x y)) := by
    ext y
    simp only [upper, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hxy⟩
      by_cases heq : x = y
      · exact Or.inl heq.symm
      · exact Or.inr ⟨hy, heq, hxy⟩
    · rintro (rfl | ⟨hy, hne, hxy⟩)
      · exact ⟨hx, refines_refl _⟩
      · exact ⟨hy, hxy⟩
  have hh := hz x hx hne
  rw [he, Finset.sum_insert (by simp)] at hh
  omega


open Classical
noncomputable def boundedWords : ℕ → Finset (List ℕ)
  | 0 => ∅
  | n + 1 => {[]} ∪ (Finset.range n).biUnion fun j =>
      (boundedWords ((n + 1) / (j + 2))).image (List.cons (j + 2))
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem mem_boundedWords {n : ℕ} {w : List ℕ} :
    w ∈ boundedWords n ↔ w.prod ≤ n ∧ ∀ t ∈ w, 2 ≤ t := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have hprod (w : List ℕ) (h : ∀ t ∈ w, 2 ≤ t) : 0 < w.prod :=
      List.prod_pos (fun t ht => by have := h t ht; omega)
    cases n with
    | zero =>
      simp only [boundedWords, Finset.notMem_empty, false_iff, not_and]
      intro hs hp
      have := hprod w hp
      omega
    | succ n =>
      rw [boundedWords]
      cases w with
      | nil => simp
      | cons t w =>
        simp only [Finset.mem_union, Finset.mem_singleton, List.cons_ne_nil, false_or,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.cons.injEq]
        constructor
        · rintro ⟨j, hj, v, hv, ht, rfl⟩
          subst t
          obtain ⟨hs, hp⟩ := (ih _ (Nat.div_lt_self (by omega) (by omega))).mp hv
          simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (show 0 < j + 2 by omega)).mp hs, by omega, hp⟩
        · rintro ⟨hs, hp⟩
          have ht := hp t (by simp)
          have hpw : ∀ a ∈ w, 2 ≤ a := fun a ha => hp a (by simp [ha])
          have hwpos := hprod w hpw
          have htbound : t ≤ n + 1 := by simp only [List.prod_cons] at hs; nlinarith
          refine ⟨t - 2, by omega, w, ?_, by omega, rfl⟩
          apply (ih _ (Nat.div_lt_self (by omega) (by omega))).mpr
          refine ⟨?_, hpw⟩
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have he : t - 2 + 2 = t := by omega
          simpa [he, Nat.mul_comm] using hs


noncomputable def divisorWords (n : ℕ) : Finset (List ℕ) :=
  (boundedWords n).filter (fun w => w.prod ∣ n)

private theorem positive_word_prod {w : List ℕ} (hp : ∀ t ∈ w, 2 ≤ t) : 0 < w.prod :=
  List.prod_pos (fun t ht => by have := hp t ht; omega)

theorem mem_divisorWords {n : ℕ} (hn : 0 < n) {w : List ℕ} :
    w ∈ divisorWords n ↔ w.prod ∣ n ∧ ∀ t ∈ w, 2 ≤ t := by
  simp only [divisorWords, Finset.mem_filter, mem_boundedWords]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Nat.le_of_dvd hn h.1, h.2⟩, h.1⟩⟩

def mulToggle (M : ℕ) (w : List ℕ) : List ℕ :=
  if w.prod < M then (M / w.prod) :: w else w.tail

theorem mulToggle_properties {M : ℕ} (hM : 1 < M) {w : List ℕ}
    (hw : w ∈ divisorWords M) :
    mulToggle M w ∈ divisorWords M ∧ mulToggle M (mulToggle M w) = w ∧
    (-1 : ℤ) ^ w.length + (-1 : ℤ) ^ (mulToggle M w).length = 0 ∧ mulToggle M w ≠ w := by
  obtain ⟨hd, hp⟩ := (mem_divisorWords (by omega)).mp hw
  have hwpos := positive_word_prod hp
  have hle := Nat.le_of_dvd (by omega : 0 < M) hd
  by_cases hlt : w.prod < M
  · have he : M / w.prod * w.prod = M := Nat.div_mul_cancel hd
    have hquot : 2 ≤ M / w.prod := by nlinarith
    have ht : mulToggle M w = (M / w.prod) :: w := by simp [mulToggle, hlt]
    rw [ht]
    refine ⟨(mem_divisorWords (by omega)).mpr ?_, ?_, ?_, ?_⟩
    · simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by rw [he], hquot, hp⟩
    · simp [mulToggle, he]
    · simp [pow_succ]
    · intro heq; have := congrArg List.length heq; simp at this
  · have he : w.prod = M := by omega
    cases w with
    | nil => simp at he; omega
    | cons t w =>
      have ht : 2 ≤ t := hp t (by simp)
      have hpw : ∀ a ∈ w, 2 ≤ a := fun a ha => hp a (by simp [ha])
      have hwpos := positive_word_prod hpw
      have he' : t * w.prod = M := he
      have hsmall : w.prod < M := by nlinarith
      have hquot : M / w.prod = t := by rw [← he']; exact Nat.mul_div_cancel t hwpos
      have heq : mulToggle M (t :: w) = w := by simp only [mulToggle, if_neg hlt, List.tail_cons]
      rw [heq]
      refine ⟨(mem_divisorWords (by omega)).mpr ⟨?_, hpw⟩, ?_, ?_, ?_⟩
      · rw [← he']; exact dvd_mul_left _ _
      · simp [mulToggle, hsmall, hquot]
      · simp [pow_succ]
      · intro heq; have := congrArg List.length heq; simp at this

def multiplicativeFactor (q N : ℕ) (w : List ℕ) : Multiset ℕ :=
  (q * (N / w.prod)) ::ₘ (w : Multiset ℕ)

private theorem multiplicativeFactor_mem {q N : ℕ} (hq : q.Prime) (hN : 0 < N)
    {w : List ℕ} (hw : w ∈ divisorWords N) :
    multiplicativeFactor q N w ∈ factorizations (q * N) := by
  obtain ⟨hd, hp⟩ := (mem_divisorWords hN).mp hw
  have he := Nat.div_mul_cancel hd
  have hquot : 0 < Nat.div N w.prod := Nat.div_pos (Nat.le_of_dvd hN hd) (positive_word_prod hp)
  apply mem_factorizations_iff.mpr
  constructor
  · simpa [multiplicativeFactor, mul_assoc] using congrArg (q * ·) he
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · change Nat.le 2 (q * Nat.div N w.prod)
      exact Nat.le_trans hq.two_le (by simpa using Nat.mul_le_mul_left q (Nat.succ_le_of_lt hquot))
    · exact hp t (by simpa using ht)

private theorem divisor_word_not_dvd {q N : ℕ} (hN : 0 < N) (hqn : ¬ q ∣ N)
    {w : List ℕ} (hw : w ∈ divisorWords N) : ∀ t ∈ (w : Multiset ℕ), ¬ q ∣ t := by
  intro t ht hqt
  exact hqn (hqt.trans ((Multiset.dvd_prod ht).trans ((mem_divisorWords hN).mp hw).1))

private theorem mul_word_upper_dvd {q N d : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) (hd : 0 < d) {s : Multiset ℕ} {w : List ℕ}
    (hw : w ∈ divisorWords N)
    (hr : Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w)) : w.prod ∣ N / d := by
  have hmark := refines_marker_dvd (dvd_mul_right q d) (divisor_word_not_dvd hN hqn hw) hr
  obtain ⟨c, hc⟩ := hmark
  have hc' : N / w.prod = d * c := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [mul_assoc] using hc)
  have hn := Nat.div_mul_cancel ((mem_divisorWords hN).mp hw).1
  have hNe : N = d * (c * w.prod) := by rw [hc'] at hn; nlinarith [hn]
  rw [hNe, Nat.mul_div_cancel_left _ hd]
  exact dvd_mul_left _ _

private theorem mul_word_toggle_refines {q N d : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) (hd : 0 < d) (hdN : d ∣ N) (hM : 1 < N / d)
    {s : Multiset ℕ} {w : List ℕ} (hw : w ∈ divisorWords N)
    (hr : Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w)) :
    Refines ((q * d) ::ₘ s) (multiplicativeFactor q N (mulToggle (N / d) w)) := by
  have hwp := positive_word_prod ((mem_divisorWords hN).mp hw).2
  have hdiv := mul_word_upper_dvd hq hN hqn hd hw hr
  have heN : d * (N / d) = N := Nat.mul_div_cancel' hdN
  by_cases hlt : w.prod < N / d
  · have he : (N / d / w.prod) * w.prod = N / d := Nat.div_mul_cancel hdiv
    have hmark : N / w.prod = d * (N / d / w.prod) := by
      apply Nat.eq_of_mul_eq_mul_right hwp
      rw [Nat.div_mul_cancel ((mem_divisorWords hN).mp hw).1, mul_assoc, he, heN]
    have hr' : Refines ((q * d) ::ₘ s) ((q * d * (N / d / w.prod)) ::ₘ (w : Multiset ℕ)) := by
      simpa [multiplicativeFactor, hmark, mul_assoc] using hr
    have hsmall := (refines_marked_iff (Nat.mul_pos hq.pos hd)
      (dvd_mul_right q d) (divisor_word_not_dvd hN hqn hw)).mp hr'
    have hh := refines_cons (q * d) hsmall
    have hquot : N / (N / d) = d := by
      calc
        _ = (d * (N / d)) / (N / d) := congrArg (fun z => z / (N / d)) heN.symm
        _ = d := Nat.mul_div_cancel d (by omega)
    simpa [mulToggle, hlt, multiplicativeFactor, he, hquot] using hh
  · have he : w.prod = N / d := by have := Nat.le_of_dvd (by omega : 0 < N / d) hdiv; omega
    cases w with
    | nil => simp at he; omega
    | cons t w =>
      have hquot : N / (t * w.prod) = d := by
        rw [show t * w.prod = N / d from he]
        calc
          _ = (d * (N / d)) / (N / d) := congrArg (fun z => z / (N / d)) heN.symm
          _ = d := Nat.mul_div_cancel d (by omega)
      have hpw : 0 < w.prod := positive_word_prod (fun a ha => ((mem_divisorWords hN).mp hw).2 a (by simp [ha]))
      have hnew : N / w.prod = d * t := by
        have he' : N = (d * t) * w.prod := by rw [← heN, ← he]; simp [mul_assoc]
        rw [he']; exact Nat.mul_div_cancel _ hpw
      have hr' : Refines ((q * d) ::ₘ s) ((q * d) ::ₘ t ::ₘ (w : Multiset ℕ)) := by
        simpa [multiplicativeFactor, hquot] using hr
      have hh := refines_trans hr' (refines_absorb (q * d) t _)
      simp only [mulToggle, if_neg hlt, List.tail_cons]
      simpa [multiplicativeFactor, hnew, mul_assoc] using hh

open Classical
noncomputable def multiplicativeMu (q N : ℕ) (x : Multiset ℕ) : ℤ :=
  ∑ w ∈ (divisorWords N).filter (fun w => multiplicativeFactor q N w = x), (-1 : ℤ) ^ w.length

private theorem multiplicativeMu_top {q N : ℕ} (hq : q.Prime) (hN : 0 < N) :
    multiplicativeMu q N (top (q * N)) = 1 := by
  have hfilter : (divisorWords N).filter (fun w => multiplicativeFactor q N w = top (q * N)) = {[]} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, he⟩
      have hc := congrArg Multiset.card he
      simpa [multiplicativeFactor, top, hq.ne_one] using hc
    · rintro rfl
      refine ⟨(mem_divisorWords hN).mpr (by simp), ?_⟩
      simp [multiplicativeFactor, top, hq.ne_one]
  simp [multiplicativeMu, hfilter]

private theorem multiplicativeMu_upper_zero {q N d : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) (hd : 0 < d) (hdN : d ∣ N) (hM : 1 < N / d) (s : Multiset ℕ) :
    (∑ y ∈ upper (q * N) ((q * d) ::ₘ s), multiplicativeMu q N y) = 0 := by
  simp only [multiplicativeMu]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have hfilter : (divisorWords N).filter (fun w => multiplicativeFactor q N w ∈ upper (q * N) ((q * d) ::ₘ s)) =
      (divisorWords N).filter (fun w => Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w)) := by
    apply Finset.filter_congr
    intro w hw
    simp [upper, multiplicativeFactor_mem hq hN hw]
  rw [hfilter]
  let S := (divisorWords N).filter (fun w => Refines ((q * d) ::ₘ s) (multiplicativeFactor q N w))
  have hdata (w : List ℕ) (hw : w ∈ S) :=
    mulToggle_properties hM ((mem_divisorWords (by omega : 0 < N / d)).mpr
      ⟨mul_word_upper_dvd hq hN hqn hd (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2,
        ((mem_divisorWords hN).mp (Finset.mem_filter.mp hw).1).2⟩)
  apply Finset.sum_involution (fun w _ => mulToggle (N / d) w)
  · intro w hw; exact (hdata w hw).2.2.1
  · intro w hw _; exact (hdata w hw).2.2.2
  · intro w hw
    have ht := (mem_divisorWords (by omega : 0 < N / d)).mp (hdata w hw).1
    exact Finset.mem_filter.mpr ⟨(mem_divisorWords hN).mpr
      ⟨ht.1.trans (Nat.div_dvd_of_dvd hdN), ht.2⟩,
      mul_word_toggle_refines hq hN hqn hd hdN hM (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2⟩
  · intro w hw; exact (hdata w hw).2.1

theorem multiplicativeMu_follows {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) :
    FollowsMoebius (q * N) (multiplicativeMu q N) := by
  apply follows_of_upper_zero (multiplicativeMu_top hq hN)
  intro x hx hne
  obtain ⟨d, s, he, hm, hs⟩ := simple_prime_split hq hqn hx
  have hd : 0 < d := by nlinarith [Nat.zero_le s.prod]
  have hdN : d ∣ N := ⟨s.prod, hm.symm⟩
  have hquot : N / d = s.prod := by rw [← hm]; exact Nat.mul_div_cancel_left _ hd
  have hsp : 0 < s.prod := by nlinarith
  have hM : 1 < N / d := by
    rw [hquot]
    by_contra h
    have hs1 : s.prod = 1 := by omega
    have hs0 : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro t ht
      have ht2 : 2 ≤ t := factorization_factors hx t (by rw [he]; simp [ht])
      have htd := Nat.le_of_dvd hsp (Multiset.dvd_prod ht)
      omega
    have hd' : d = N := by simpa [hs0] using hm
    apply hne
    simp [he, hs0, hd', top, hq.ne_one]
  rw [he]
  exact multiplicativeMu_upper_zero hq hN hqn hd hdN hM s

theorem multiplicativeMu_eq_signed_card (q N : ℕ) (x : Multiset ℕ) :
    multiplicativeMu q N x = (-1 : ℤ) ^ (x.card - 1) *
      (((divisorWords N).filter (fun w => multiplicativeFactor q N w = x)).card : ℤ) := by
  unfold multiplicativeMu
  calc
    _ = ∑ _w ∈ (divisorWords N).filter (fun w => multiplicativeFactor q N w = x), (-1 : ℤ) ^ (x.card - 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      have he := (Finset.mem_filter.mp hw).2
      have hc := congrArg Multiset.card he
      simp only [multiplicativeFactor, Multiset.card_cons, Multiset.coe_card] at hc
      have he' : w.length = x.card - 1 := by omega
      rw [he']
    _ = _ := by simp [mul_comm]


/-- The one-variable simple-prime sign formula, for any function satisfying the official recurrence. -/
theorem follows_simple_prime_signed_card {q N : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * N) mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations (q * N)) :
    mu x = (-1 : ℤ) ^ (x.card - 1) *
      (((divisorWords N).filter (fun w => multiplicativeFactor q N w = x)).card : ℤ) := by
  rw [moebius_unique hm (multiplicativeMu_follows hq hN hqn) x hx]
  exact multiplicativeMu_eq_signed_card q N x

/-- Upper-column Möbius values have strictly alternating signs when there is a simple prime. -/
theorem follows_simple_prime_strict_sign {q N : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hqn : ¬ q ∣ N) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (q * N) mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations (q * N)) :
    0 < (-1 : ℤ) ^ (x.card - 1) * mu x := by
  classical
  obtain ⟨d, s, hxs, hprod, _⟩ := simple_prime_split hq hqn hx
  have hsg : ∀ a ∈ s, 2 ≤ a := fun a ha => factorization_factors hx a (by rw [hxs]; simp [ha])
  have hsp : 0 < s.prod := good_prod_pos hsg
  have hdv : s.prod ∣ N := ⟨d, by simpa [mul_comm] using hprod.symm⟩
  have hquot : N / s.prod = d := by rw [← hprod]; exact Nat.mul_div_cancel d hsp
  have hf : ((divisorWords N).filter (fun w => multiplicativeFactor q N w = x)).Nonempty := by
    refine ⟨s.toList, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply (mem_divisorWords hN).mpr
      simpa using And.intro hdv hsg
    · simpa [multiplicativeFactor, hquot] using hxs.symm
  rw [follows_simple_prime_signed_card hq hN hqn hm hx, ← mul_assoc, ← mul_pow]
  simpa using (show (0 : ℤ) < (((divisorWords N).filter
    (fun w => multiplicativeFactor q N w = x)).card : ℤ) from
    by exact_mod_cast Finset.card_pos.mpr hf)

#print axioms follows_simple_prime_signed_card
#print axioms follows_simple_prime_strict_sign


-- U6: integer partitions counted by number of parts.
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

#print axioms prime_power_factorizationCount
#print axioms simple_prime_power_factorizationCount

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.follows_simple_prime_signed_card
#print axioms OMA.S_oeis_a369713.follows_simple_prime_strict_sign
#print axioms OMA.S_oeis_a369713.prime_power_factorizationCount
#print axioms OMA.S_oeis_a369713.simple_prime_power_factorizationCount

namespace OMA.S_oeis_a369713

/-- Existence of every binary join, without choosing a lattice structure. -/
def HasAllJoins (n : ℕ) : Prop :=
  ∀ x y : Factorization n, ∃ z, IsLUB ({x, y} : Set (Factorization n)) z

/-- Existence of every binary meet, without choosing a lattice structure. -/
def HasAllMeets (n : ℕ) : Prop :=
  ∀ x y : Factorization n, ∃ z, IsGLB ({x, y} : Set (Factorization n)) z

/-- The three forbidden divisibility patterns. -/
def HasForbiddenDivisor (n : ℕ) : Prop :=
  (∃ p, p.Prime ∧ p ^ 5 ∣ n) ∨
  (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 3 * q ∣ n) ∨
  (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    p ^ 2 * q * r ∣ n)

/-- The positive arithmetic list, including the empty squarefree shape at one. -/
def LatticeNumber (n : ℕ) : Prop :=
  Squarefree n ∨
  (∃ p, p.Prime ∧ (n = p ^ 2 ∨ n = p ^ 3 ∨ n = p ^ 4)) ∨
  (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (n = p ^ 2 * q ∨ n = p ^ 2 * q ^ 2))

private lemma distinct_prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ≠ q) : p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact h ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)

/-- Arithmetic exhaustion of the complement of the three forbidden patterns. -/
theorem latticeNumber_of_no_forbidden {n : ℕ} (hn : 0 < n)
    (H : ¬ HasForbiddenDivisor n) : LatticeNumber n := by
  classical
  by_cases hs : Squarefree n
  · exact Or.inl hs
  have hex : ∃ p, 2 ≤ n.factorization p := by
    by_contra! hh
    apply hs
    exact (Nat.squarefree_iff_factorization_le_one hn.ne').mpr (fun p => by have := hh p; omega)
  obtain ⟨p, hp2⟩ := hex
  have hp : p.Prime := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_prime n hh] at hp2
    omega
  have hp4 : n.factorization p ≤ 4 := by
    by_contra! hh
    exact H (Or.inl ⟨p, hp, (hp.pow_dvd_iff_le_factorization hn.ne').mpr hh⟩)
  have hpd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr hp2
  by_cases heq : ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ n
  · obtain ⟨q, hq, hqp, hqd⟩ := heq
    have hpq : p ≠ q := Ne.symm hqp
    have hcp := distinct_prime_coprime hp hq hpq
    have hq1 := (hq.dvd_iff_one_le_factorization hn.ne').mp hqd
    have hpe : n.factorization p = 2 := by
      have : ¬ 3 ≤ n.factorization p := by
        intro hh
        exact H (Or.inr (Or.inl ⟨p, q, hp, hq, hpq,
          (hcp.pow_left 3).mul_dvd_of_dvd_of_dvd
            ((hp.pow_dvd_iff_le_factorization hn.ne').mpr hh) hqd⟩))
      omega
    have hqe : n.factorization q ≤ 2 := by
      by_contra! hh
      exact H (Or.inr (Or.inl ⟨q, p, hq, hp, hqp,
        (hcp.symm.pow_left 3).mul_dvd_of_dvd_of_dvd
          ((hq.pow_dvd_iff_le_factorization hn.ne').mpr hh)
          (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpd)⟩))
    have hsupport : ∀ r, r ≠ p → r ≠ q → n.factorization r = 0 := by
      intro r hrp hrq
      by_contra hh
      have hr : r.Prime := by
        by_contra hnr
        exact hh (Nat.factorization_eq_zero_of_not_prime n hnr)
      have hrd := Nat.dvd_of_factorization_pos hh
      have hcpr := distinct_prime_coprime hp hr (Ne.symm hrp)
      have hcqr := distinct_prime_coprime hq hr (Ne.symm hrq)
      have hd := ((hcpr.pow_left 2).mul_left hcqr).mul_dvd_of_dvd_of_dvd
        ((hcp.pow_left 2).mul_dvd_of_dvd_of_dvd hpd hqd) hrd
      exact H (Or.inr (Or.inr ⟨p, q, r, hp, hq, hr, hpq, Ne.symm hrp, Ne.symm hrq, hd⟩))
    have he : n = p ^ 2 * q ^ n.factorization q := by
      apply Nat.factorization_inj hn.ne' (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
      ext r
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        hp.factorization_pow, hq.factorization_pow, Finsupp.add_apply]
      by_cases hrp : r = p
      · subst r; simp [hpq, hqp, hpe]
      · by_cases hrq : r = q
        · subst r; simp [hpq, hqp]
        · simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq, hsupport r hrp hrq]
    right; right
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    have : n.factorization q = 1 ∨ n.factorization q = 2 := by omega
    rcases this with h | h
    · exact Or.inl (by simpa [h] using he)
    · exact Or.inr (by simpa [h] using he)
  · have hsupport : ∀ r, r ≠ p → n.factorization r = 0 := by
      intro r hrp
      by_contra hh
      have hr : r.Prime := by
        by_contra hnr
        exact hh (Nat.factorization_eq_zero_of_not_prime n hnr)
      exact heq ⟨r, hr, hrp, Nat.dvd_of_factorization_pos hh⟩
    have he : n = p ^ n.factorization p := by
      apply Nat.eq_pow_of_factorization_eq_single hn.ne'
      ext r
      by_cases h : r = p
      · subst r; simp
      · simp [Finsupp.single_apply, Ne.symm h, hsupport r h]
    right; left
    refine ⟨p, hp, ?_⟩
    have : n.factorization p = 2 ∨ n.factorization p = 3 ∨ n.factorization p = 4 := by omega
    rcases this with h | h | h
    · exact Or.inl (by simpa [h] using he)
    · exact Or.inr (Or.inl (by simpa [h] using he))
    · exact Or.inr (Or.inr (by simpa [h] using he))

/-- Both binary bounds exist in every case on the arithmetic list. -/
theorem latticeNumber_has_bounds {n : ℕ} (H : LatticeNumber n) :
    HasAllJoins n ∧ HasAllMeets n := by
  suffices ∀ x y : Factorization n,
      (∃ z, IsLUB ({x, y} : Set (Factorization n)) z) ∧
      (∃ z, IsGLB ({x, y} : Set (Factorization n)) z) from
    ⟨fun x y => (this x y).1, fun x y => (this x y).2⟩
  rcases H with hs | ⟨p, hp, h | h | h⟩ | ⟨p, q, hp, hq, hpq, h | h⟩
  · exact squarefree_factorization_lattice hs
  · subst n; exact prime_power_small_lattice hp (by decide : 2 ≤ 4)
  · subst n; exact prime_power_small_lattice hp (by decide : 3 ≤ 4)
  · subst n; exact prime_power_small_lattice hp (by decide : 4 ≤ 4)
  · subst n; exact prime_square_prime_lattice hp hq hpq
  · subst n; exact prime_square_prime_square_lattice hp hq hpq

/-- One-statement classification of binary joins. -/
theorem hasAllJoins_iff_latticeNumber {n : ℕ} (hn : 0 < n) :
    HasAllJoins n ↔ LatticeNumber n := by
  constructor
  · intro H
    exact latticeNumber_of_no_forbidden hn (fun hf => forbidden_divisor_no_all_joins hn hf H)
  · exact fun H => (latticeNumber_has_bounds H).1

/-- The arithmetic list is exactly the complement of the forbidden divisibility patterns. -/
theorem no_forbidden_iff_latticeNumber {n : ℕ} (hn : 0 < n) :
    ¬ HasForbiddenDivisor n ↔ LatticeNumber n := by
  exact ⟨latticeNumber_of_no_forbidden hn, fun H hf =>
    forbidden_divisor_no_all_joins hn hf (latticeNumber_has_bounds H).1⟩

/-- Finiteness and a top turn all binary meets into all binary joins. -/
theorem hasAllMeets_hasAllJoins {n : ℕ} (hn : 0 < n) (H : HasAllMeets n) :
    HasAllJoins n := by
  classical
  letI : Fact (0 < n) := ⟨hn⟩
  intro x y
  let S := (factorizationElements n).filter (fun z => x ≤ z ∧ y ≤ z)
  have hmem : ∀ z, z ∈ S ↔ x ≤ z ∧ y ≤ z := by
    intro z
    constructor
    · intro h; exact (Finset.mem_filter.mp h).2
    · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ z, h⟩
  have hne : S.Nonempty := ⟨⊤, (hmem _).mpr ⟨le_top, le_top⟩⟩
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => z.val.card) hne
  refine ⟨z, ?_, ?_⟩
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact ((hmem _).mp hz).1
    · rw [Set.mem_singleton_iff.mp ha]; exact ((hmem _).mp hz).2
  · intro a ha
    obtain ⟨w, hw⟩ := H z a
    have hwz : w ≤ z := hw.1 (by simp)
    have hwa : w ≤ a := hw.1 (by simp)
    have hwS : w ∈ S := (hmem _).mpr ⟨hw.2 (by
      intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact ((hmem _).mp hz).1
      · rw [Set.mem_singleton_iff.mp hb]; exact ha (by simp)), hw.2 (by
      intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact ((hmem _).mp hz).2
      · rw [Set.mem_singleton_iff.mp hb]; exact ha (by simp))⟩
    have hcard := hmax w hwS
    have he : w = z := Subtype.ext ((refines_card z.property hwz).2 (Nat.le_antisymm (refines_card z.property hwz).1 hcard))
    simpa [he] using hwa

/-- The same arithmetic list classifies binary meets. -/
theorem hasAllMeets_iff_latticeNumber {n : ℕ} (hn : 0 < n) :
    HasAllMeets n ↔ LatticeNumber n := by
  exact ⟨fun H => (hasAllJoins_iff_latticeNumber hn).mp (hasAllMeets_hasAllJoins hn H),
    fun H => (latticeNumber_has_bounds H).2⟩

#print axioms latticeNumber_of_no_forbidden
#print axioms latticeNumber_has_bounds
#print axioms no_forbidden_iff_latticeNumber
#print axioms hasAllJoins_iff_latticeNumber
#print axioms hasAllMeets_hasAllJoins
#print axioms hasAllMeets_iff_latticeNumber

open Classical in
/-- The distinguished factor, with a harmless default when the prime is absent. -/
noncomputable def qFactor (q : ℕ) {n : ℕ} (x : Factorization n) : ℕ :=
  if h : ∃ r ∈ x.val, q ∣ r then h.choose else 1

lemma qFactor_mem_dvd {q N : ℕ} (hq : q.Prime) (x : Factorization (q * N)) :
    qFactor q x ∈ x.val ∧ q ∣ qFactor q x := by
  have h : ∃ r ∈ x.val, q ∣ r := prime_mem_of_dvd_prod hq x.val
    (by rw [factorization_prod x.property]; exact dvd_mul_right q N)
  simpa only [qFactor, dif_pos h] using h.choose_spec

lemma qFactor_unique {q N r : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x : Factorization (q * N)) (hr : r ∈ x.val) (hqr : q ∣ r) : r = qFactor q x := by
  obtain ⟨d, s, he, _, hs⟩ := simple_prime_split hq hqn x.property
  have hh := qFactor_mem_dvd hq x
  have h₁ : r = q * d := by
    rw [he] at hr
    exact (Multiset.mem_cons.mp hr).resolve_right (fun h => hs r h hqr)
  have h₂ : qFactor q x = q * d := by
    rw [he] at hh
    exact (Multiset.mem_cons.mp hh.1).resolve_right (fun h => hs _ h hh.2)
  exact h₁.trans h₂.symm

lemma qFactor_erase_no_dvd {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x : Factorization (q * N)) :
    ∀ t ∈ x.val.erase (qFactor q x), ¬ q ∣ t := by
  obtain ⟨d, s, he, _, hs⟩ := simple_prime_split hq hqn x.property
  have hh : q * d = qFactor q x := qFactor_unique hq hqn x (by rw [he]; simp) (dvd_mul_right q d)
  simpa [he, ← hh] using hs

private lemma refines_marked_extract {q r t : ℕ} {s u : Multiset ℕ}
    (hqr : q ∣ r) (hu : ∀ a ∈ u, ¬ q ∣ a)
    (h : Refines (r ::ₘ s) (t ::ₘ u)) :
    ∃ w b : Multiset ℕ, ∃ B : Multiset (Multiset ℕ),
      s = w + b ∧ t = r * w.prod ∧ B.sum = b ∧ B.map Multiset.prod = u := by
  obtain ⟨B, hb, he⟩ := h
  have hrB : r ∈ B.join := by change r ∈ B.sum; rw [hb]; simp
  obtain ⟨c, hc, hrc⟩ := Multiset.mem_join.mp hrB
  have hqc : q ∣ c.prod := hqr.trans (Multiset.dvd_prod hrc)
  have hcp : c.prod = t := by
    have hm : c.prod ∈ t ::ₘ u := by rw [← he]; exact Multiset.mem_map_of_mem _ hc
    exact (Multiset.mem_cons.mp hm).resolve_right (fun hh => hu _ hh hqc)
  obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hc
  obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hrc
  have hs : w + C.sum = s := by simpa using hb
  have ht : t = r * w.prod := by simpa using hcp.symm
  have hC : C.map Multiset.prod = u := by simpa [← ht] using he
  exact ⟨w, C.sum, C, hs.symm, ht, rfl, hC⟩

lemma qFactor_dvd_of_le {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {x y : Factorization (q * N)} (hxy : x ≤ y) : qFactor q x ∣ qFactor q y := by
  have hx := Multiset.cons_erase (qFactor_mem_dvd hq x).1
  have hy := Multiset.cons_erase (qFactor_mem_dvd hq y).1
  obtain ⟨w, b, B, _, ht, _, _⟩ := refines_marked_extract
    (qFactor_mem_dvd hq x).2 (qFactor_erase_no_dvd hq hqn y)
    (show Refines (qFactor q x ::ₘ x.val.erase (qFactor q x))
      (qFactor q y ::ₘ y.val.erase (qFactor q y)) from by rw [hx, hy]; exact hxy)
  exact ⟨w.prod, ht⟩

private lemma refines_marked_cancel {q r : ℕ} (hr : 0 < r) (hqr : q ∣ r)
    {s u : Multiset ℕ} (hs : ∀ a ∈ s, 2 ≤ a) (hu : ∀ a ∈ u, ¬ q ∣ a) :
    Refines (r ::ₘ s) (r ::ₘ u) ↔ Refines s u := by
  constructor
  · intro h
    obtain ⟨w, b, B, hsb, ht, hB, he⟩ := refines_marked_extract hqr hu h
    have hwp : w.prod = 1 := Nat.eq_of_mul_eq_mul_left hr (by simpa using ht.symm)
    have hwg : ∀ a ∈ w, 2 ≤ a := by
      intro a ha
      apply hs a
      rw [hsb]; simp [ha]
    have hw : w = 0 := good_prod_one hwg hwp
    refine ⟨B, ?_, he⟩
    simpa [hw] using hB.trans (by simpa [hw] using hsb.symm)
  · exact refines_cons r

/-- Delete one specified factor occurrence. -/
def deleteFactor {n : ℕ} (x : Factorization n) (r : ℕ) (hr : r ∈ x.val) :
    Factorization (n / r) :=
  ⟨x.val.erase r, mem_factorizations_iff.mpr ⟨by
    have he := Multiset.cons_erase hr
    have hp : r * (x.val.erase r).prod = n := by
      simpa only [Multiset.prod_cons] using congrArg Multiset.prod he |>.trans (factorization_prod x.property)
    have hrpos : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (factorization_factors x.property r hr)
    exact (Nat.mul_div_cancel_left _ hrpos).symm.trans (congrArg (fun a => a / r) hp),
    fun a ha => factorization_factors x.property a (Multiset.mem_of_mem_erase ha)⟩⟩

/-- Adjoin a marked factor whose prime does not divide the remaining product. -/
def markedFactorEmbedding {q r d n : ℕ} (hr : 2 ≤ r) (hqr : q ∣ r)
    (hqd : ¬ q ∣ d) (hprod : r * d = n) : Factorization d ↪o Factorization n where
  toFun x := ⟨r ::ₘ x.val, mem_factorizations_iff.mpr
    ⟨by simp [factorization_prod x.property, hprod], by
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hr
      · exact factorization_factors x.property a ha⟩⟩
  inj' := by
    intro x y h
    exact Subtype.ext ((Multiset.cons_inj_right r).mp (congrArg Subtype.val h))
  map_rel_iff' := by
    intro x y
    exact refines_marked_cancel (by omega) hqr (factorization_factors x.property)
      (fun a ha hqa => hqd (hqa.trans (by rw [← factorization_prod y.property]; exact Multiset.dvd_prod ha)))

private theorem intervalMoebius_convexEmbedding {d n : ℕ}
    (e : Factorization d ↪o Factorization n)
    (hc : ∀ x y z, e x ≤ z → z ≤ e y → ∃ w, e w = z)
    (x y : Factorization d) : intervalMoebius x y = intervalMoebius (e x) (e y) := by
  classical
  have aux : ∀ k (x y : Factorization d), x.val.card = k →
      intervalMoebius x y = intervalMoebius (e x) (e y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hk
      by_cases hxy : x = y
      · subst y; rw [intervalMoebius_self, intervalMoebius_self]
      have hxy' : e x ≠ e y := fun h => hxy (e.injective h)
      rw [intervalMoebius_recurrence, intervalMoebius_recurrence (e x), if_neg hxy, if_neg hxy']
      congr 1
      let f : ↥(strictIntervalAbove x y) → ↥(strictIntervalAbove (e x) (e y)) := fun z =>
        ⟨e z.val, (mem_strictIntervalAbove _ _ _).mpr
          ⟨e.strictMono ((mem_strictIntervalAbove _ _ _).mp z.property).1,
            e.monotone ((mem_strictIntervalAbove _ _ _).mp z.property).2⟩⟩
      have hf : Function.Bijective f := by
        constructor
        · intro a b h
          exact Subtype.ext (e.injective (congrArg Subtype.val h))
        · intro z
          have hz := (mem_strictIntervalAbove _ _ _).mp z.property
          obtain ⟨w, hw⟩ := hc x y z.val hz.1.le hz.2
          refine ⟨⟨w, (mem_strictIntervalAbove _ _ _).mpr ?_⟩, Subtype.ext hw⟩
          exact ⟨e.lt_iff_lt.mp (by simpa [hw] using hz.1),
            e.le_iff_le.mp (by simpa [hw] using hz.2)⟩
      let E := Equiv.ofBijective f hf
      calc
        (∑ z : ↥(strictIntervalAbove x y), intervalMoebius z.val y) =
            ∑ z : ↥(strictIntervalAbove x y), intervalMoebius (E z).val (e y) := by
          apply Finset.sum_congr rfl
          intro z _
          have hz := (mem_strictIntervalAbove _ _ _).mp z.property
          exact ih z.val.val.card (by
            have := refines_card_lt z.val.property (fun he => hz.1.ne (Subtype.ext he)) hz.1.le
            omega) z.val y rfl
        _ = _ := Equiv.sum_comp E
          (fun z : ↥(strictIntervalAbove (e x) (e y)) => intervalMoebius z.val (e y))
  exact aux _ x y rfl

#print axioms qFactor_unique
#print axioms qFactor_dvd_of_le
#print axioms markedFactorEmbedding
#print axioms intervalMoebius_convexEmbedding

private lemma markedFactorEmbedding_preimage {q r d n : ℕ} (hr : 2 ≤ r)
    (hqr : q ∣ r) (hqd : ¬ q ∣ d) (hprod : r * d = n)
    (z : Factorization n) (hrz : r ∈ z.val) :
    ∃ w, markedFactorEmbedding hr hqr hqd hprod w = z := by
  have he := Multiset.cons_erase hrz
  have hp : r * (z.val.erase r).prod = r * d := by
    calc
      _ = z.val.prod := by simpa only [Multiset.prod_cons] using congrArg Multiset.prod he
      _ = n := factorization_prod z.property
      _ = _ := hprod.symm
  let w : Factorization d := ⟨z.val.erase r, mem_factorizations_iff.mpr
    ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hp,
      fun a ha => factorization_factors z.property a (Multiset.mem_of_mem_erase ha)⟩⟩
  exact ⟨w, Subtype.ext he⟩

private lemma markedFactorEmbedding_convex {q N r d : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hr : 2 ≤ r) (hqr : q ∣ r) (hqd : ¬ q ∣ d)
    (hprod : r * d = q * N) :
    ∀ x y z, markedFactorEmbedding hr hqr hqd hprod x ≤ z →
      z ≤ markedFactorEmbedding hr hqr hqd hprod y →
      ∃ w, markedFactorEmbedding hr hqr hqd hprod w = z := by
  intro x y z hxz hzy
  have hx : r = qFactor q (markedFactorEmbedding hr hqr hqd hprod x) :=
    qFactor_unique hq hqn _ (by change r ∈ r ::ₘ x.val; simp) hqr
  have hy : r = qFactor q (markedFactorEmbedding hr hqr hqd hprod y) :=
    qFactor_unique hq hqn _ (by change r ∈ r ::ₘ y.val; simp) hqr
  have h₁ : r ∣ qFactor q z := by simpa [← hx] using qFactor_dvd_of_le hq hqn hxz
  have h₂ : qFactor q z ∣ r := by simpa [← hy] using qFactor_dvd_of_le hq hqn hzy
  have he := Nat.dvd_antisymm h₁ h₂
  exact markedFactorEmbedding_preimage hr hqr hqd hprod z (by rw [he]; exact (qFactor_mem_dvd hq z).1)

/-- Cancelling a common marked factor preserves the entire interval Möbius value. -/
theorem intervalMoebius_delete_common_factor {q N r : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (x y : Factorization (q * N))
    (hxr : r ∈ x.val) (hyr : r ∈ y.val) (hqr : q ∣ r) :
    intervalMoebius x y = intervalMoebius (deleteFactor x r hxr) (deleteFactor y r hyr) := by
  have hr : 2 ≤ r := factorization_factors x.property r hxr
  have hrx := qFactor_unique hq hqn x hxr hqr
  have hqd : ¬ q ∣ q * N / r := by
    intro hd
    have hd' : q ∣ (x.val.erase r).prod := by
      change q ∣ (deleteFactor x r hxr).val.prod
      rw [factorization_prod (deleteFactor x r hxr).property]; exact hd
    obtain ⟨a, ha, hqa⟩ := prime_mem_of_dvd_prod hq _ hd'
    exact qFactor_erase_no_dvd hq hqn x a (by simpa [hrx] using ha) hqa
  have hprod : r * (q * N / r) = q * N := by
    apply Nat.mul_div_cancel'
    rw [← factorization_prod x.property]
    exact Multiset.dvd_prod hxr
  let e := markedFactorEmbedding hr hqr hqd hprod
  have hx : e (deleteFactor x r hxr) = x := Subtype.ext (Multiset.cons_erase hxr)
  have hy : e (deleteFactor y r hyr) = y := Subtype.ext (Multiset.cons_erase hyr)
  have hh := intervalMoebius_convexEmbedding e
    (markedFactorEmbedding_convex hq hqn hr hqr hqd hprod)
    (deleteFactor x r hxr) (deleteFactor y r hyr)
  simpa [hx, hy] using hh.symm

/-- V2, fixed distinguished factor: deletion takes place in `(q*N)/qFactor q x`. -/
theorem intervalMoebius_delete_qFactor {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x y : Factorization (q * N)) (h : qFactor q x = qFactor q y) :
    intervalMoebius x y = intervalMoebius
      (deleteFactor x (qFactor q x) (qFactor_mem_dvd hq x).1)
      (deleteFactor y (qFactor q x) (by rw [h]; exact (qFactor_mem_dvd hq y).1)) := by
  exact intervalMoebius_delete_common_factor hq hqn x y
    (qFactor_mem_dvd hq x).1 (by rw [h]; exact (qFactor_mem_dvd hq y).1) (qFactor_mem_dvd hq x).2

#print axioms intervalMoebius_delete_common_factor
#print axioms intervalMoebius_delete_qFactor

private lemma refines_one_cons_iff {s t : Multiset ℕ} (hs : ∀ a ∈ s, 2 ≤ a) :
    Refines s (1 ::ₘ t) ↔ Refines s t := by
  constructor
  · rintro ⟨B, hb, he⟩
    have hm : 1 ∈ B.map Multiset.prod := by rw [he]; simp
    obtain ⟨c, hc, hcp⟩ := Multiset.mem_map.mp hm
    have hcg : ∀ a ∈ c, 2 ≤ a := by
      intro a ha
      apply hs a
      rw [← hb]
      exact Multiset.mem_join.mpr ⟨c, hc, ha⟩
    have hc0 := good_prod_one hcg hcp
    obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hc
    subst c
    exact ⟨C, by simpa using hb, by simpa using he⟩
  · rintro ⟨B, hb, he⟩
    exact ⟨0 ::ₘ B, by simpa using hb, by simpa using he⟩

private lemma refines_top_add_iff {s t : Multiset ℕ} (hs : ∀ a ∈ s, 2 ≤ a) (d : ℕ) :
    Refines s (top d + t) ↔ Refines s (d ::ₘ t) := by
  by_cases hd : d = 1
  · subst d
    simpa [top] using (refines_one_cons_iff hs).symm
  · simp [top, hd]

/-- Split off the initial marked factor from a later marked factor. -/
noncomputable def detachMarked {q N r : ℕ} (hq : q.Prime) (hr : 2 ≤ r)
    (z : Factorization (q * N)) (hrd : r ∣ qFactor q z) : Factorization (q * N) := by
  let t := qFactor q z
  let c := t / r
  let s := z.val.erase t
  have ht : 0 < t := lt_of_lt_of_le (by decide : 0 < 2)
    (factorization_factors z.property t (qFactor_mem_dvd hq z).1)
  have hrpos : 0 < r := by omega
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd ht hrd) hrpos
  have hrc : r * c = t := Nat.mul_div_cancel' hrd
  have htprod : (top c).prod = c := factorization_prod (top_mem hc)
  refine ⟨r ::ₘ (top c + s), mem_factorizations_iff.mpr ⟨?_, ?_⟩⟩
  · calc
      _ = r * c * s.prod := by simp [htprod, mul_assoc]
      _ = t * s.prod := by rw [hrc]
      _ = z.val.prod := by
        simpa only [Multiset.prod_cons] using congrArg Multiset.prod (Multiset.cons_erase (qFactor_mem_dvd hq z).1)
      _ = q * N := factorization_prod z.property
  · intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hr
    · rcases Multiset.mem_add.mp ha with ha | ha
      · exact factorization_factors (top_mem hc) a ha
      · exact factorization_factors z.property a (Multiset.mem_of_mem_erase ha)

lemma detachMarked_qFactor {q N r : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (hr : 2 ≤ r) (hqr : q ∣ r) (z : Factorization (q * N)) (hrd : r ∣ qFactor q z) :
    qFactor q (detachMarked hq hr z hrd) = r := by
  symm
  apply qFactor_unique hq hqn _ _ hqr
  change r ∈ r ::ₘ _
  simp

lemma detachMarked_fixed {q N r : ℕ} (hq : q.Prime) (hr : 2 ≤ r)
    (z : Factorization (q * N)) (hrd : r ∣ qFactor q z) (he : qFactor q z = r) :
    detachMarked hq hr z hrd = z := by
  apply Subtype.ext
  have hrpos : 0 < r := by omega
  simpa [detachMarked, he, Nat.div_self hrpos, top] using
    (Multiset.cons_erase (qFactor_mem_dvd hq z).1)

/-- The detachment is the greatest fixed-marked-factor element below `z`. -/
lemma detachMarked_universal {q N r : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (hr : 2 ≤ r) (hqr : q ∣ r) (z : Factorization (q * N)) (hrd : r ∣ qFactor q z)
    (y : Factorization (q * N)) (hy : qFactor q y = r) :
    y ≤ detachMarked hq hr z hrd ↔ y ≤ z := by
  let s := y.val.erase r
  let t := z.val.erase (qFactor q z)
  let c := qFactor q z / r
  have hyr : r ∈ y.val := by rw [← hy]; exact (qFactor_mem_dvd hq y).1
  have hys : r ::ₘ s = y.val := Multiset.cons_erase hyr
  have hzt : qFactor q z ::ₘ t = z.val := Multiset.cons_erase (qFactor_mem_dvd hq z).1
  have hrc : r * c = qFactor q z := Nat.mul_div_cancel' hrd
  have hs : ∀ a ∈ s, 2 ≤ a := fun a ha => factorization_factors y.property a (Multiset.mem_of_mem_erase ha)
  have ht : ∀ a ∈ t, ¬ q ∣ a := qFactor_erase_no_dvd hq hqn z
  have hrest : ∀ a ∈ top c + t, ¬ q ∣ a := by
    have hh := qFactor_erase_no_dvd hq hqn (detachMarked hq hr z hrd)
    rw [detachMarked_qFactor hq hqn hr hqr] at hh
    simpa only [detachMarked, Multiset.erase_cons_head] using hh
  change Refines y.val (r ::ₘ (top c + t)) ↔ Refines y.val z.val
  rw [← hys, ← hzt, ← hrc]
  rw [refines_marked_cancel (by omega) hqr hs hrest,
    refines_marked_iff (by omega) hqr ht, refines_top_add_iff hs]

lemma detachMarked_le {q N r : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (hr : 2 ≤ r) (hqr : q ∣ r) (z : Factorization (q * N)) (hrd : r ∣ qFactor q z) :
    detachMarked hq hr z hrd ≤ z :=
  (detachMarked_universal hq hqn hr hqr z hrd _
    (detachMarked_qFactor hq hqn hr hqr z hrd)).mp le_rfl

lemma detachMarked_card {q N r : ℕ} (hq : q.Prime) (hr : 2 ≤ r)
    (z : Factorization (q * N)) (hrd : r ∣ qFactor q z) :
    (detachMarked hq hr z hrd).val.card ≤ z.val.card + 1 := by
  have htcard := congrArg Multiset.card (Multiset.cons_erase (qFactor_mem_dvd hq z).1)
  have htop : (top (qFactor q z / r)).card ≤ 1 := by
    unfold top; split <;> simp
  change (r ::ₘ (top (qFactor q z / r) + z.val.erase (qFactor q z))).card ≤ _
  simp only [Multiset.card_cons, Multiset.card_add] at *
  omega

#print axioms detachMarked_universal
#print axioms detachMarked_le
#print axioms detachMarked_card

open Classical in
noncomputable def closedInterval {n : ℕ} (u v : Factorization n) : Finset (Factorization n) :=
  (factorizationElements n).filter (fun z => u ≤ z ∧ z ≤ v)

private lemma mem_closedInterval {n : ℕ} (u v z : Factorization n) :
    z ∈ closedInterval u v ↔ u ≤ z ∧ z ≤ v := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_attach _ z, h⟩

lemma intervalMoebius_closed_sum {n : ℕ} {u v : Factorization n} (h : u < v) :
    ∑ z ∈ closedInterval u v, intervalMoebius z v = 0 := by
  classical
  have he : closedInterval u v = insert u (strictIntervalAbove u v) := by
    ext z
    rw [mem_closedInterval, Finset.mem_insert, mem_strictIntervalAbove]
    constructor
    · rintro ⟨huz, hzv⟩
      by_cases hz : z = u
      · exact Or.inl hz
      · exact Or.inr ⟨lt_of_le_of_ne huz (Ne.symm hz), hzv⟩
    · rintro (rfl | ⟨huz, hzv⟩)
      · exact ⟨le_rfl, h.le⟩
      · exact ⟨huz.le, hzv⟩
  have hnot : u ∉ strictIntervalAbove u v := by simp [mem_strictIntervalAbove]
  rw [he, Finset.sum_insert hnot]
  have hh := intervalMoebius_recurrence u v
  rw [if_neg h.ne] at hh
  have hs : (∑ z : ↥(strictIntervalAbove u v), intervalMoebius z.val v) =
      ∑ z ∈ strictIntervalAbove u v, intervalMoebius z v :=
    Finset.sum_coe_sort (strictIntervalAbove u v) (fun z => intervalMoebius z v)
  rw [hs] at hh
  omega

open Classical in
/-- Finite descending-closure fiber identity, proved from the Möbius recurrence. -/
theorem intervalMoebius_closure_fiber {n : ℕ} {u v : Factorization n} (huv : u ≤ v)
    (f : Factorization n → Factorization n)
    (hf : ∀ z ∈ closedInterval u v, u ≤ f z ∧ f z ≤ z)
    (hi : ∀ z ∈ closedInterval u v, f (f z) = f z)
    (hm : ∀ x ∈ closedInterval u v, ∀ z ∈ closedInterval u v, x ≤ z → f x ≤ f z)
    (hu : f u = u) (hv : f v ≠ v) :
    ∑ z ∈ (closedInterval u v).filter (fun z => f z = u), intervalMoebius z v = 0 := by
  classical
  let S := closedInterval u v
  let g := fun x => ∑ z ∈ S.filter (fun z => f z = x), intervalMoebius z v
  have aux : ∀ k (x : Factorization n), x.val.card = k → x ∈ S → f x = x → g x = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hk hx hfx
      have hxuv := (mem_closedInterval _ _ _).mp hx
      let T := (closedInterval x v).filter (fun a => f a = a)
      have hTx : x ∈ T := Finset.mem_filter.mpr
        ⟨(mem_closedInterval _ _ _).mpr ⟨le_rfl, hxuv.2⟩, hfx⟩
      have hfilter : S.filter (fun z => f z ∈ T) = closedInterval x v := by
        ext z
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hfz⟩
          have hh := (mem_closedInterval _ _ _).mp (Finset.mem_filter.mp hfz).1
          exact (mem_closedInterval _ _ _).mpr ⟨hh.1.trans (hf z hz).2, ((mem_closedInterval _ _ _).mp hz).2⟩
        · intro hh
          obtain ⟨hxz, hzv⟩ := (mem_closedInterval _ _ _).mp hh
          have hz : z ∈ S := (mem_closedInterval _ _ _).mpr ⟨hxuv.1.trans hxz, hzv⟩
          exact ⟨hz, Finset.mem_filter.mpr ⟨(mem_closedInterval _ _ _).mpr
            ⟨by simpa [hfx] using hm x hx z hz hxz, (hf z hz).2.trans hzv⟩, hi z hz⟩⟩
      have hsum : ∑ a ∈ T, g a = 0 := by
        change (∑ a ∈ T, ∑ z ∈ S.filter (fun z => f z = a), intervalMoebius z v) = 0
        have hh := Finset.sum_fiberwise_eq_sum_filter S T f (fun z => intervalMoebius z v)
        rw [hfilter] at hh
        rw [hh]
        exact intervalMoebius_closed_sum (lt_of_le_of_ne hxuv.2 (by
          intro he; subst x; exact hv hfx))
      have he : ∑ a ∈ T, g a = g x := by
        apply Finset.sum_eq_single x
        · intro a ha hax
          obtain ⟨ha, hfa⟩ := Finset.mem_filter.mp ha
          have hav := (mem_closedInterval _ _ _).mp ha
          have hxa : x < a := lt_of_le_of_ne hav.1 (Ne.symm hax)
          have hc := refines_card_lt a.property (fun he => hxa.ne (Subtype.ext he)) hxa.le
          exact ih a.val.card (by omega) a rfl
            ((mem_closedInterval _ _ _).mpr ⟨hxuv.1.trans hav.1, hav.2⟩) hfa
        · intro hh; exact (hh hTx).elim
      exact he.symm.trans hsum
  exact aux u.val.card u rfl ((mem_closedInterval _ _ _).mpr ⟨le_rfl, huv⟩) hu

open Classical in
/-- Detachment, extended outside the upper set of `u` by the value `u`. -/
noncomputable def intervalDetachment {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (u z : Factorization (q * N)) : Factorization (q * N) :=
  if h : u ≤ z then
    detachMarked hq (factorization_factors u.property _ (qFactor_mem_dvd hq u).1) z
      (qFactor_dvd_of_le hq hqn h)
  else u

#print axioms intervalMoebius_closed_sum
#print axioms intervalMoebius_closure_fiber

private lemma intervalDetachment_spec {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {u z : Factorization (q * N)} (huz : u ≤ z) :
    u ≤ intervalDetachment hq hqn u z ∧ intervalDetachment hq hqn u z ≤ z ∧
    qFactor q (intervalDetachment hq hqn u z) = qFactor q u := by
  rw [intervalDetachment, dif_pos huz]
  have hr := factorization_factors u.property _ (qFactor_mem_dvd hq u).1
  have hqr := (qFactor_mem_dvd hq u).2
  exact ⟨(detachMarked_universal hq hqn hr hqr z _ u rfl).mpr huz,
    detachMarked_le hq hqn hr hqr z _, detachMarked_qFactor hq hqn hr hqr z _⟩

private lemma intervalDetachment_fixed {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {u z : Factorization (q * N)} (huz : u ≤ z) (he : qFactor q z = qFactor q u) :
    intervalDetachment hq hqn u z = z := by
  rw [intervalDetachment, dif_pos huz]
  exact detachMarked_fixed hq _ z _ he

private lemma intervalDetachment_mono {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {u x z : Factorization (q * N)} (hux : u ≤ x) (hxz : x ≤ z) :
    intervalDetachment hq hqn u x ≤ intervalDetachment hq hqn u z := by
  have hx := intervalDetachment_spec hq hqn hux
  conv_rhs => rw [intervalDetachment, dif_pos (hux.trans hxz)]
  exact (detachMarked_universal hq hqn _ (qFactor_mem_dvd hq u).2 z _ _ hx.2.2).mpr
    (hx.2.1.trans hxz)

open Classical in
/-- Distinct eligible covers; repeated occurrences are not counted twice. -/
noncomputable def markedCovers (q : ℕ) {n : ℕ} (u v : Factorization n) : Finset (Factorization n) :=
  (factorizationElements n).filter (fun a => u ⋖ a ∧ a ≤ v ∧ qFactor q u ≠ qFactor q a)

private lemma mem_markedCovers {q n : ℕ} (u v a : Factorization n) :
    a ∈ markedCovers q u v ↔ u ⋖ a ∧ a ≤ v ∧ qFactor q u ≠ qFactor q a := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_attach _ a, h⟩

/-- The distinguished-factor condition on a cover means exactly a merge involving that factor. -/
theorem markedCovers_iff_merge {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (u v a : Factorization (q * N)) :
    a ∈ markedCovers q u v ↔ a ≤ v ∧ ∃ b s,
      u.val = qFactor q u ::ₘ b ::ₘ s ∧ a.val = (qFactor q u * b) ::ₘ s := by
  rw [mem_markedCovers]
  constructor
  · rintro ⟨hcov, hav, hne⟩
    obtain ⟨b, c, s, hu, ha⟩ := (factorization_covBy_iff_elementaryMerge u a).mp hcov
    have hm := (qFactor_mem_dvd hq u).1
    rw [hu] at hm
    rcases Multiset.mem_cons.mp hm with hb | hm
    · exact ⟨hav, c, s, by simpa [hb] using hu, by simpa [hb] using ha⟩
    · rcases Multiset.mem_cons.mp hm with hc | hs
      · exact ⟨hav, b, s, by simpa [hc, Multiset.cons_swap] using hu,
          by simpa [hc, mul_comm] using ha⟩
      · exact (hne (qFactor_unique hq hqn a (by rw [ha]; simp [hs]) (qFactor_mem_dvd hq u).2)).elim
  · rintro ⟨hav, b, s, hu, ha⟩
    refine ⟨(factorization_covBy_iff_elementaryMerge u a).mpr ⟨qFactor q u, b, s, hu, ha⟩, hav, ?_⟩
    have hmark : qFactor q u * b = qFactor q a :=
      qFactor_unique hq hqn a (by rw [ha]; simp) (dvd_mul_of_dvd_left (qFactor_mem_dvd hq u).2 b)
    have hb : 2 ≤ b := factorization_factors u.property b (by rw [hu]; simp)
    have hr := factorization_factors u.property _ (qFactor_mem_dvd hq u).1
    intro he
    rw [← he] at hmark
    nlinarith

open Classical in
private lemma intervalDetachment_fiber {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {u v : Factorization (q * N)} (huv : u ≤ v) :
    (closedInterval u v).filter (fun z => intervalDetachment hq hqn u z = u) =
      insert u (markedCovers q u v) := by
  classical
  ext z
  rw [Finset.mem_filter, mem_closedInterval, Finset.mem_insert, mem_markedCovers]
  constructor
  · rintro ⟨⟨huz, hzv⟩, he⟩
    by_cases hzu : z = u
    · exact Or.inl hzu
    right
    have hlt : u < z := lt_of_le_of_ne huz (Ne.symm hzu)
    have hc : u.val.card ≤ z.val.card + 1 := by
      rw [intervalDetachment, dif_pos huz] at he
      rw [← he]
      exact detachMarked_card hq _ z _
    have hcard := refines_card_lt z.property (fun hh => hlt.ne (Subtype.ext hh)) huz
    refine ⟨factorization_covBy_of_le_card huz (by omega), hzv, ?_⟩
    intro hmark
    exact hzu ((intervalDetachment_fixed hq hqn huz hmark.symm).symm.trans he)
  · rintro (rfl | ⟨hcov, hzv, hmark⟩)
    · exact ⟨⟨le_rfl, huv⟩, intervalDetachment_fixed hq hqn le_rfl rfl⟩
    · have hs := intervalDetachment_spec hq hqn hcov.le
      refine ⟨⟨hcov.le, hzv⟩, ?_⟩
      rcases hcov.eq_or_eq hs.1 hs.2.1 with he | he
      · exact he
      · exact (hmark (hs.2.2.symm.trans (congrArg (qFactor q) he))).elim

/-- V2: the two-variable recurrence, including rank-one intervals. -/
theorem intervalMoebius_simple_prime_recurrence {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) {u v : Factorization (q * N)} (huv : u < v)
    (hmark : qFactor q u ≠ qFactor q v) :
    intervalMoebius u v = -∑ a ∈ markedCovers q u v, intervalMoebius a v := by
  classical
  let f := intervalDetachment hq hqn u
  have hf : ∀ z ∈ closedInterval u v, u ≤ f z ∧ f z ≤ z := by
    intro z hz
    have hh := intervalDetachment_spec hq hqn ((mem_closedInterval _ _ _).mp hz).1
    exact ⟨hh.1, hh.2.1⟩
  have hi : ∀ z ∈ closedInterval u v, f (f z) = f z := by
    intro z hz
    have hh := intervalDetachment_spec hq hqn ((mem_closedInterval _ _ _).mp hz).1
    exact intervalDetachment_fixed hq hqn hh.1 hh.2.2
  have hm : ∀ x ∈ closedInterval u v, ∀ z ∈ closedInterval u v, x ≤ z → f x ≤ f z := by
    intro x hx z _ hxz
    exact intervalDetachment_mono hq hqn ((mem_closedInterval _ _ _).mp hx).1 hxz
  have hu : f u = u := intervalDetachment_fixed hq hqn le_rfl rfl
  have hv : f v ≠ v := by
    intro he
    have hh := (intervalDetachment_spec hq hqn huv.le).2.2
    exact hmark (hh.symm.trans (congrArg (qFactor q) he))
  have hh := intervalMoebius_closure_fiber huv.le f hf hi hm hu hv
  change (∑ z ∈ (closedInterval u v).filter (fun z => intervalDetachment hq hqn u z = u),
    intervalMoebius z v) = 0 at hh
  rw [intervalDetachment_fiber hq hqn huv.le] at hh
  have hnot : u ∉ markedCovers q u v := by
    intro h
    exact ((mem_markedCovers _ _ _).mp h).1.lt.ne rfl
  rw [Finset.sum_insert hnot] at hh
  omega

#print axioms markedCovers_iff_merge
#print axioms intervalMoebius_simple_prime_recurrence

/-- Weak sign alternation on every interval, with the factor-count rank. -/
def IntervalAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, x ≤ y →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y

/-- Interval sign alternation is inherited by positive divisors. -/
theorem intervalAlternating_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : IntervalAlternating n) : IntervalAlternating d := by
  intro x y hxy
  have hh := H (containmentOrderIso hd hn x).val (containmentOrderIso hd hn y).val
    ((containmentOrderIso hd hn).monotone hxy)
  rw [← containmentOrderIso_moebius hd hn, containmentOrderIso_apply, containmentOrderIso_apply] at hh
  simpa only [Multiset.card_add, Nat.add_sub_add_right] using hh

lemma deleteFactor_card {n r : ℕ} (x : Factorization n) (hr : r ∈ x.val) :
    (deleteFactor x r hr).val.card + 1 = x.val.card := by
  simpa only [deleteFactor, Multiset.card_cons] using congrArg Multiset.card (Multiset.cons_erase hr)

lemma deleteFactor_le_iff {q N r : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x y : Factorization (q * N)) (hxr : r ∈ x.val) (hyr : r ∈ y.val) (hqr : q ∣ r) :
    deleteFactor x r hxr ≤ deleteFactor y r hyr ↔ x ≤ y := by
  have hr := factorization_factors x.property r hxr
  have hry := qFactor_unique hq hqn y hyr hqr
  have ht : ∀ a ∈ y.val.erase r, ¬ q ∣ a := by
    simpa [hry] using qFactor_erase_no_dvd hq hqn y
  have hs : ∀ a ∈ x.val.erase r, 2 ≤ a :=
    fun a ha => factorization_factors x.property a (Multiset.mem_of_mem_erase ha)
  change Refines (x.val.erase r) (y.val.erase r) ↔ Refines x.val y.val
  conv_rhs => rw [← Multiset.cons_erase hxr, ← Multiset.cons_erase hyr]
  exact (refines_marked_cancel (by omega) hqr hs ht).symm

lemma delete_qFactor_dvd {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (x : Factorization (q * N)) : q * N / qFactor q x ∣ N := by
  obtain ⟨d, s, he, hp, _⟩ := simple_prime_split hq hqn x.property
  have hr : q * d = qFactor q x := qFactor_unique hq hqn x
    (by rw [he]; simp) (dvd_mul_right q d)
  have hquot : q * N / qFactor q x = s.prod := by
    have hh := factorization_prod (deleteFactor x (qFactor q x) (qFactor_mem_dvd hq x).1).property
    simpa only [deleteFactor, he, ← hr, Multiset.erase_cons_head] using hh.symm
  rw [hquot]
  exact ⟨d, by simpa [mul_comm] using hp.symm⟩

/-- Signed version of the marked-cover recurrence. -/
theorem intervalMoebius_simple_prime_signed_recurrence {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) {u v : Factorization (q * N)} (huv : u < v)
    (hmark : qFactor q u ≠ qFactor q v) :
    (-1 : ℤ) ^ (u.val.card - v.val.card) * intervalMoebius u v =
      ∑ a ∈ markedCovers q u v,
        (-1 : ℤ) ^ (a.val.card - v.val.card) * intervalMoebius a v := by
  classical
  rw [intervalMoebius_simple_prime_recurrence hq hqn huv hmark, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hh := (mem_markedCovers _ _ _).mp ha
  have hc := factorization_covBy_card hh.1
  have hv := (refines_card v.property hh.2.1).1
  have he : u.val.card - v.val.card = (a.val.card - v.val.card) + 1 := by omega
  rw [he, pow_succ]
  ring

/-- Adding a simple prime leaves interval sign alternation unchanged. -/
theorem intervalAlternating_simple_prime_iff {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) : IntervalAlternating (q * N) ↔ IntervalAlternating N := by
  constructor
  · exact intervalAlternating_of_dvd (dvd_mul_left N q) (Nat.mul_pos hq.pos hN)
  · intro H
    have aux : ∀ k (x y : Factorization (q * N)), x.val.card = k → x ≤ y →
        0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro x y hk hxy
        by_cases he : x = y
        · subst y; simp [intervalMoebius_self]
        by_cases hm : qFactor q x = qFactor q y
        · let r := qFactor q x
          have hxr : r ∈ x.val := (qFactor_mem_dvd hq x).1
          have hyr : r ∈ y.val := by rw [show r = qFactor q y from hm]; exact (qFactor_mem_dvd hq y).1
          have hqr : q ∣ r := (qFactor_mem_dvd hq x).2
          have Hd := intervalAlternating_of_dvd (delete_qFactor_dvd hq hqn x) hN H
          have hh := Hd (deleteFactor x r hxr) (deleteFactor y r hyr)
            ((deleteFactor_le_iff hq hqn x y hxr hyr hqr).mpr hxy)
          have hc₁ := deleteFactor_card x hxr
          have hc₂ := deleteFactor_card y hyr
          have hc : (deleteFactor x r hxr).val.card - (deleteFactor y r hyr).val.card =
              x.val.card - y.val.card := by omega
          rw [hc, ← intervalMoebius_delete_common_factor hq hqn x y hxr hyr hqr] at hh
          exact hh
        · rw [intervalMoebius_simple_prime_signed_recurrence hq hqn (lt_of_le_of_ne hxy he) hm]
          apply Finset.sum_nonneg
          intro a ha
          have hh := (mem_markedCovers _ _ _).mp ha
          have hc := factorization_covBy_card hh.1
          exact ih a.val.card (by omega) a y rfl hh.2.1
    exact fun x y hxy => aux _ x y rfl hxy

#print axioms intervalAlternating_of_dvd
#print axioms intervalMoebius_simple_prime_signed_recurrence
#print axioms intervalAlternating_simple_prime_iff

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

lemma factorization_eq_bottom_of_primes {n : ℕ} (hn : 0 < n) (x : Factorization n)
    (hp : ∀ p ∈ x.val, p.Prime) : x = factorizationBottom hn := by
  apply Subtype.ext
  have hh : x.val.toList.Perm n.primeFactorsList := Nat.primeFactorsList_unique
    (by simpa using factorization_prod x.property) (by simpa using hp)
  have he : (x.val.toList : Multiset ℕ) = (n.primeFactorsList : Multiset ℕ) := Quot.sound hh
  simpa [factorizationBottom] using he

/-- Lower-column sign alternation, expressed without a positivity typeclass. -/
def BottomAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, (∀ p ∈ x.val, p.Prime) →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y

/-- For positive integers, the prime-source definition is precisely the bottom-column condition. -/
theorem bottomAlternating_iff {n : ℕ} [Fact (0 < n)] :
    BottomAlternating n ↔ ∀ y : Factorization n,
      0 ≤ (-1 : ℤ) ^ ((⊥ : Factorization n).val.card - y.val.card) * intervalMoebius ⊥ y := by
  constructor
  · intro H y
    apply H
    intro p hp
    exact Nat.prime_of_mem_primeFactorsList hp
  · intro H x y hp
    have hx : x = ⊥ := factorization_eq_bottom_of_primes Fact.out x hp
    simpa [hx] using H y

/-- Lower-column sign alternation passes to positive divisors. -/
theorem bottomAlternating_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (H : BottomAlternating n) : BottomAlternating d := by
  intro x y hp
  have hpr : ∀ p ∈ (containmentOrderIso hd hn x).val.val, p.Prime := by
    intro p h
    rw [containmentOrderIso_apply] at h
    rcases Multiset.mem_add.mp h with h | h
    · exact hp p h
    · exact containmentPrimes_prime d n p h
  have hh := H (containmentOrderIso hd hn x).val (containmentOrderIso hd hn y).val hpr
  rw [← containmentOrderIso_moebius hd hn, containmentOrderIso_apply, containmentOrderIso_apply] at hh
  simpa only [Multiset.card_add, Nat.add_sub_add_right] using hh

/-- The marked recurrence preserves an initially prime unmarked inventory. -/
theorem simple_prime_bottom_sign {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (hN : 0 < N) (H : BottomAlternating N) (x y : Factorization (q * N))
    (hp : ∀ p ∈ x.val.erase (qFactor q x), p.Prime) (hxy : x ≤ y) :
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y := by
  have aux : ∀ k (x y : Factorization (q * N)), x.val.card = k →
      (∀ p ∈ x.val.erase (qFactor q x), p.Prime) → x ≤ y →
      0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hk hp hxy
      by_cases he : x = y
      · subst y; simp [intervalMoebius_self]
      by_cases hm : qFactor q x = qFactor q y
      · let r := qFactor q x
        have hxr : r ∈ x.val := (qFactor_mem_dvd hq x).1
        have hyr : r ∈ y.val := by rw [show r = qFactor q y from hm]; exact (qFactor_mem_dvd hq y).1
        have hqr : q ∣ r := (qFactor_mem_dvd hq x).2
        have Hd := bottomAlternating_of_dvd (delete_qFactor_dvd hq hqn x) hN H
        have hh := Hd (deleteFactor x r hxr) (deleteFactor y r hyr) hp
        have hc₁ := deleteFactor_card x hxr
        have hc₂ := deleteFactor_card y hyr
        have hc : (deleteFactor x r hxr).val.card - (deleteFactor y r hyr).val.card =
            x.val.card - y.val.card := by omega
        rw [hc, ← intervalMoebius_delete_common_factor hq hqn x y hxr hyr hqr] at hh
        exact hh
      · rw [intervalMoebius_simple_prime_signed_recurrence hq hqn (lt_of_le_of_ne hxy he) hm]
        apply Finset.sum_nonneg
        intro a ha
        have hh := (mem_markedCovers _ _ _).mp ha
        have hc := factorization_covBy_card hh.1
        obtain ⟨_, b, s, hx, ha'⟩ := (markedCovers_iff_merge hq hqn x y a).mp ha
        have hqa : qFactor q x * b = qFactor q a := qFactor_unique hq hqn a
          (by rw [ha']; simp) (dvd_mul_of_dvd_left (qFactor_mem_dvd hq x).2 b)
        have hpa : ∀ p ∈ a.val.erase (qFactor q a), p.Prime := by
          intro p h
          rw [ha', ← hqa, Multiset.erase_cons_head] at h
          apply hp p
          rw [hx, Multiset.erase_cons_head]
          simp [h]
        exact ih a.val.card (by omega) a y rfl hpa hh.2.1
  exact aux _ x y rfl hp hxy

/-- V4: the lower-column corollary B(lambda,1) iff B(lambda). -/
theorem bottomAlternating_simple_prime_iff {q N : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ N) (hN : 0 < N) : BottomAlternating (q * N) ↔ BottomAlternating N := by
  constructor
  · exact bottomAlternating_of_dvd (dvd_mul_left N q) (Nat.mul_pos hq.pos hN)
  · intro H x y hp
    have hn := Nat.mul_pos hq.pos hN
    have hx := factorization_eq_bottom_of_primes hn x hp
    exact simple_prime_bottom_sign hq hqn hN H x y
      (fun p h => hp p (Multiset.mem_of_mem_erase h))
      (by rw [hx]; exact factorizationBottom_le hn y)

#print axioms factorizationOrderBot
#print axioms factorizationBottom_le
#print axioms bottomAlternating_iff
#print axioms bottomAlternating_of_dvd
#print axioms simple_prime_bottom_sign
#print axioms bottomAlternating_simple_prime_iff

/-- Executable elementary merges, using the natural-number decidable equality. -/
def pairMergesCalc (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  ((x.powersetCard 2).map (fun s => ({s.prod} : Multiset ℕ) + (x - s))).toFinset

lemma pairMergesCalc_eq (x : Multiset ℕ) : pairMergesCalc x = pairMerges x := rfl

/-- Coarsenings reachable in at most `k` elementary merges. -/
def mergeClosure : ℕ → Multiset ℕ → Finset (Multiset ℕ)
  | 0, x => {x}
  | k + 1, x => insert x ((pairMergesCalc x).biUnion (mergeClosure k))

lemma mem_mergeClosure {n : ℕ} (k : ℕ) {x y : Multiset ℕ} (hx : x ∈ factorizations n) :
    y ∈ mergeClosure k x ↔ y ∈ factorizations n ∧ Refines x y ∧ x.card ≤ y.card + k := by
  induction k generalizing x y with
  | zero =>
    simp only [mergeClosure, Finset.mem_singleton, Nat.add_zero]
    constructor
    · intro he; subst y; exact ⟨hx, refines_refl x, le_rfl⟩
    · rintro ⟨hy, hxy, hc⟩
      exact ((refines_card hy hxy).2 (Nat.le_antisymm (refines_card hy hxy).1 hc)).symm
  | succ k ih =>
    rw [mergeClosure, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (he | ⟨z, hz, hy⟩)
      · subst y; exact ⟨hx, refines_refl x, by omega⟩
      · rw [pairMergesCalc_eq] at hz
        obtain ⟨hzmem, hcard, hxz⟩ := pair_merge_properties hx hz
        obtain ⟨hy, hzy, hc⟩ := (ih hzmem).mp hy
        exact ⟨hy, refines_trans hxz hzy, by omega⟩
    · rintro ⟨hy, hxy, hc⟩
      by_cases he : y = x
      · exact Or.inl he
      · obtain ⟨z, hz, hzy⟩ := strict_refines_pair hy (Ne.symm he) hxy
        obtain ⟨hzmem, hcard, _⟩ := pair_merge_properties hx hz
        exact Or.inr ⟨z, by simpa [pairMergesCalc_eq] using hz,
          (ih hzmem).mpr ⟨hy, hzy, by omega⟩⟩

/-- A finite-rank evaluator, subsequently related to the official interval function. -/
def boundedMoebius : ℕ → Multiset ℕ → Multiset ℕ → ℤ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => if x = y then 1 else
      -∑ z ∈ (mergeClosure (k + 1) x).filter (fun z => z ≠ x ∧ y ∈ mergeClosure k z),
        boundedMoebius k z y

/-- Every evaluation within the supplied rank bound agrees with the official Möbius function. -/
theorem boundedMoebius_eq {n : ℕ} (k : ℕ) (x y : Factorization n)
    (hbound : x.val.card ≤ y.val.card + k) :
    boundedMoebius k x.val y.val = intervalMoebius x y := by
  classical
  induction k generalizing x y with
  | zero =>
    by_cases he : x = y
    · subst y; simp [boundedMoebius, intervalMoebius_self]
    · have hne : x.val ≠ y.val := fun hh => he (Subtype.ext hh)
      have hnle : ¬ x ≤ y := by
        intro hh
        apply he
        exact Subtype.ext ((refines_card y.property hh).2
          (Nat.le_antisymm (refines_card y.property hh).1 (by simpa using hbound)))
      simp [boundedMoebius, hne, intervalMoebius_eq_zero_of_not_le x y hnle]
  | succ k ih =>
    by_cases he : x = y
    · subst y; simp [boundedMoebius, intervalMoebius_self]
    have hne : x.val ≠ y.val := fun hh => he (Subtype.ext hh)
    rw [boundedMoebius, if_neg hne, intervalMoebius_recurrence, if_neg he]
    congr 1
    let S := (mergeClosure (k + 1) x.val).filter (fun z => z ≠ x.val ∧ y.val ∈ mergeClosure k z)
    have hmem : ∀ z, z ∈ S ↔ z ∈ factorizations n ∧
        x.val ≠ z ∧ Refines x.val z ∧ Refines z y.val := by
      intro z
      constructor
      · intro hz
        obtain ⟨hzcl, hzx, hzy⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzmem, hxz, _⟩ := (mem_mergeClosure _ x.property).mp hzcl
        obtain ⟨_, hzy, _⟩ := (mem_mergeClosure _ hzmem).mp hzy
        exact ⟨hzmem, Ne.symm hzx, hxz, hzy⟩
      · rintro ⟨hz, hxne, hxz, hzy⟩
        have hc₁ := refines_card_lt hz hxne hxz
        have hc₂ := (refines_card y.property hzy).1
        exact Finset.mem_filter.mpr
          ⟨(mem_mergeClosure _ x.property).mpr ⟨hz, hxz, by omega⟩,
            Ne.symm hxne, (mem_mergeClosure _ hz).mpr ⟨y.property, hzy, by omega⟩⟩
    let f : ↥S → ↥(strictIntervalAbove x y) := fun z =>
      ⟨⟨z.val, ((hmem z.val).mp z.property).1⟩,
        (mem_strictIntervalAbove _ _ _).mpr
          ⟨lt_of_le_of_ne ((hmem z.val).mp z.property).2.2.1
            (fun he => ((hmem z.val).mp z.property).2.1 (congrArg Subtype.val he)),
            ((hmem z.val).mp z.property).2.2.2⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        exact Subtype.ext (congrArg (fun t : ↥(strictIntervalAbove x y) => t.val.val) h)
      · intro z
        have hz := (mem_strictIntervalAbove _ _ _).mp z.property
        exact ⟨⟨z.val.val, (hmem _).mpr ⟨z.val.property, (fun he => hz.1.ne (Subtype.ext he)), hz.1.le, hz.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
    let E := Equiv.ofBijective f hf
    calc
      (∑ z ∈ S, boundedMoebius k z y.val) = ∑ z : ↥S, boundedMoebius k z.val y.val :=
        (Finset.sum_coe_sort S (fun z => boundedMoebius k z y.val)).symm
      _ = ∑ z : ↥S, intervalMoebius (E z).val y := by
        apply Finset.sum_congr rfl
        intro z _
        apply ih (E z).val y
        have hz := ((mem_mergeClosure k ((hmem z.val).mp z.property).1).mp
          (Finset.mem_filter.mp z.property).2.2).2.2
        exact hz
      _ = _ := Equiv.sum_comp E (fun z : ↥(strictIntervalAbove x y) => intervalMoebius z.val y)

/-- A rank-three interval with two hexagonal components in its proper part. -/
def hexagonLower : Factorization (2 ^ 9 * 3 ^ 2) :=
  goodFactorization {2, 4, 4, 8, 3, 6} (by simp)

def hexagonUpper : Factorization (2 ^ 9 * 3 ^ 2) :=
  goodFactorization {16, 12, 24} (by simp)

#print axioms boundedMoebius_eq


/-- Every cover interval has Möbius value minus one. -/
theorem intervalMoebius_covBy {n : ℕ} {x y : Factorization n} (h : x ⋖ y) :
    intervalMoebius x y = -1 := by
  classical
  have he : strictIntervalAbove x y = {y} := by
    ext z
    rw [mem_strictIntervalAbove, Finset.mem_singleton]
    constructor
    · rintro ⟨hxz, hzy⟩
      exact (h.eq_or_eq hxz.le hzy).resolve_left (Ne.symm hxz.ne)
    · rintro rfl; exact ⟨h.lt, le_rfl⟩
  rw [intervalMoebius_recurrence, if_neg h.ne]
  have hs := Finset.sum_coe_sort (strictIntervalAbove x y) (fun z => intervalMoebius z y)
  rw [hs, he]
  simp [intervalMoebius_self]

/-- A rank-two interval has Möbius value equal to its number of middles minus one. -/
theorem intervalMoebius_rank_two {n : ℕ} (x y : Factorization n) (hxy : x ≤ y)
    (hr : y.val.card + 2 = x.val.card) :
    intervalMoebius x y = ((intervalMiddles x y).card : ℤ) - 1 := by
  classical
  have hne : x ≠ y := by
    intro he
    have := congrArg (fun z : Factorization n => z.val.card) he
    omega
  have hlt := lt_of_le_of_ne hxy hne
  let M := (strictIntervalAbove x y).erase y
  have hmem : ∀ z, z ∈ M ↔ x < z ∧ z < y := by
    intro z
    simp only [M, Finset.mem_erase, mem_strictIntervalAbove]
    constructor
    · rintro ⟨hne, hxz, hzy⟩; exact ⟨hxz, lt_of_le_of_ne hzy hne⟩
    · rintro ⟨hxz, hzy⟩; exact ⟨hzy.ne, hxz, hzy.le⟩
  have hcard : M.card = (intervalMiddles x y).card := by
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      have hh := (hmem z).mp hz
      exact Finset.mem_filter.mpr ⟨z.property,
        (fun he => hh.1.ne (Subtype.ext he)), (fun he => hh.2.ne (Subtype.ext he)), hh.1.le, hh.2.le⟩
    · intro a _ b _ he; exact Subtype.ext he
    · intro z hz
      obtain ⟨w, rfl, hxw, hwy⟩ := (rank_two_middle_iff x y hr z).mp hz
      exact ⟨w, (hmem w).mpr ⟨hxw.lt, hwy.lt⟩, rfl⟩
  have hmu : ∀ z ∈ M, intervalMoebius z y = -1 := by
    intro z hz
    have hh := (hmem z).mp hz
    have hc₁ := refines_card_lt z.property (fun he => hh.1.ne (Subtype.ext he)) hh.1.le
    have hc₂ := refines_card_lt y.property (fun he => hh.2.ne (Subtype.ext he)) hh.2.le
    exact intervalMoebius_covBy (factorization_covBy_of_le_card hh.2.le (by omega))
  have hy : y ∈ strictIntervalAbove x y := (mem_strictIntervalAbove _ _ _).mpr ⟨hlt, le_rfl⟩
  have hs : strictIntervalAbove x y = insert y M := (Finset.insert_erase hy).symm
  rw [intervalMoebius_recurrence, if_neg hne,
    Finset.sum_coe_sort (strictIntervalAbove x y) (fun z => intervalMoebius z y), hs,
    Finset.sum_insert (Finset.notMem_erase _ _), intervalMoebius_self]
  have he : (∑ z ∈ M, intervalMoebius z y) = - (M.card : ℤ) := by
    calc
      _ = ∑ _z ∈ M, (-1 : ℤ) := Finset.sum_congr rfl hmu
      _ = _ := by simp
  rw [he, hcard]
  ring

/-- A concrete sharp rank-two example; its positive value is not a sign failure. -/
theorem six_middle_interval_moebius :
    sixMiddleLower ≤ sixMiddleUpper ∧
    sixMiddleLower.val.card - sixMiddleUpper.val.card = 2 ∧
    intervalMoebius sixMiddleLower sixMiddleUpper = 5 := by
  obtain ⟨hxy, hr, hc⟩ := six_middle_example
  refine ⟨hxy, by omega, ?_⟩
  rw [intervalMoebius_rank_two _ _ hxy hr, hc]
  norm_num

#print axioms intervalMoebius_covBy
#print axioms intervalMoebius_rank_two
#print axioms six_middle_interval_moebius

end OMA.S_oeis_a369713

-- Fourth batch: certified interval Möbius values and order-structure examples.

namespace OMA.S_oeis_a369713

/-! ### Certified evaluation of interval Möbius values

A finite certificate lists the elements of an interval `[x, y]`, their elementary-merge
covers inside the interval, their strict up-sets, and the claimed Möbius values. The
checker below is a decidable proposition; `certValid_moebius` shows that a valid
certificate computes the official `intervalMoebius`. -/

/-- All elementary merges of a list, as lists (with repetitions). -/
def certMerges (l : List ℕ) : List (List ℕ) :=
  l.flatMap (fun a => (l.erase a).map (fun b => (a * b) :: ((l.erase a).erase b)))

lemma certMerges_sound {l m : List ℕ} (h : m ∈ certMerges l) :
    ElementaryMerge (l : Multiset ℕ) (m : Multiset ℕ) := by
  simp only [certMerges, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  refine ⟨a, b, (((l.erase a).erase b : List ℕ) : Multiset ℕ), ?_, rfl⟩
  have h1 : (l : Multiset ℕ) = a ::ₘ ((l.erase a : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.coe_erase]; exact (Multiset.cons_erase (Multiset.mem_coe.mpr ha)).symm
  have h2 : ((l.erase a : List ℕ) : Multiset ℕ) =
      b ::ₘ (((l.erase a).erase b : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.coe_erase (l.erase a) b]
    exact (Multiset.cons_erase (Multiset.mem_coe.mpr hb)).symm
  rw [h1, h2]

lemma certMerges_complete {l : List ℕ} {y : Multiset ℕ}
    (h : ElementaryMerge (l : Multiset ℕ) y) : ∃ m ∈ certMerges l, (m : Multiset ℕ) = y := by
  obtain ⟨a, b, s, hl, rfl⟩ := h
  have ha : a ∈ l := by rw [← Multiset.mem_coe, hl]; simp
  have hea : ((l.erase a : List ℕ) : Multiset ℕ) = b ::ₘ s := by
    rw [← Multiset.coe_erase, hl, Multiset.erase_cons_head]
  have hb : b ∈ l.erase a := by rw [← Multiset.mem_coe, hea]; simp
  have heb : (((l.erase a).erase b : List ℕ) : Multiset ℕ) = s := by
    rw [← Multiset.coe_erase, hea, Multiset.erase_cons_head]
  refine ⟨(a * b) :: (l.erase a).erase b, ?_, ?_⟩
  · simp only [certMerges, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, b, hb, rfl⟩
  · rw [← Multiset.cons_coe, heb]

/-- A search for a grouping of a list into blocks with prescribed products. -/
def CertAssign : List ℕ → Multiset ℕ → Prop
  | [], bins => ∀ q ∈ bins, q = 1
  | a :: z, bins => ∃ q ∈ bins.toFinset, a ∣ q ∧ CertAssign z ((q / a) ::ₘ bins.erase q)

instance certAssignDecidable : ∀ (z : List ℕ) (bins : Multiset ℕ), Decidable (CertAssign z bins)
  | [], bins => inferInstanceAs (Decidable (∀ q ∈ bins, q = 1))
  | a :: z, bins =>
    have : ∀ b, Decidable (CertAssign z b) := certAssignDecidable z
    inferInstanceAs
      (Decidable (∃ q ∈ bins.toFinset, a ∣ q ∧ CertAssign z ((q / a) ::ₘ bins.erase q)))

lemma certAssign_of_blocks : ∀ (z : List ℕ) (bins : Multiset ℕ) (M : Multiset (Multiset ℕ)),
    (∀ t ∈ z, 0 < t) → M.sum = (z : Multiset ℕ) → M.map Multiset.prod = bins →
      CertAssign z bins
  | [], bins, M, _, hs, hb => by
    intro q hq
    rw [← hb] at hq
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hq
    have hs' : M.sum = 0 := by simpa using hs
    have : c = 0 := Multiset.sum_eq_zero_iff.mp hs' c hc
    simp [this]
  | a :: z, bins, M, hpos, hs, hb => by
    have ha : a ∈ M.sum := by rw [hs]; simp
    obtain ⟨c, hcM, hac⟩ := Multiset.mem_join.mp (show a ∈ Multiset.join M from ha)
    refine ⟨c.prod, ?_, Multiset.dvd_prod hac, ?_⟩
    · rw [Multiset.mem_toFinset, ← hb]; exact Multiset.mem_map_of_mem _ hcM
    · apply certAssign_of_blocks z _ ((c.erase a) ::ₘ M.erase c)
        (fun t ht => hpos t (by simp [ht]))
      · have h1 : c + (M.erase c).sum = M.sum := Multiset.sum_erase hcM
        have h2 : a ::ₘ c.erase a = c := Multiset.cons_erase hac
        apply (Multiset.cons_inj_right a).mp
        rw [Multiset.sum_cons, ← Multiset.cons_add, h2, h1, hs]
        simp
      · rw [Multiset.map_cons, Multiset.map_erase_of_mem _ _ hcM, hb]
        congr 1
        have h2 : c.prod = a * (c.erase a).prod := by
          rw [← Multiset.prod_cons, Multiset.cons_erase hac]
        rw [h2, Nat.mul_div_cancel_left _ (hpos a (by simp))]

lemma certAssign_of_refines {z : List ℕ} {v : Multiset ℕ} (hpos : ∀ t ∈ z, 0 < t)
    (h : Refines (z : Multiset ℕ) v) : CertAssign z v := by
  obtain ⟨M, hs, hb⟩ := h
  exact certAssign_of_blocks z v M hpos hs hb

/-- The element with index `i` of a certificate, as a multiset. -/
def certElem (E : List (List ℕ)) (i : ℕ) : Multiset ℕ := (E.getD i [] : Multiset ℕ)

/-- Validity of an interval certificate with elements `E`, covers `C`, strict up-sets `U`,
Möbius values `M`, and top index `t`. -/
def CertValid (n : ℕ) (E C U : List (List ℕ)) (M : List ℤ) (t : ℕ) : Prop :=
  t < E.length ∧
  (∀ i < E.length, (E.getD i []).prod = n ∧ ∀ x ∈ E.getD i [], 2 ≤ x) ∧
  (∀ i < E.length, ∀ j < E.length, certElem E i = certElem E j → i = j) ∧
  (∀ i < E.length, ∀ j ∈ C.getD i [], j < E.length ∧
    ∃ m ∈ certMerges (E.getD i []), (m : Multiset ℕ) = certElem E j) ∧
  (∀ i < E.length, ∀ m ∈ certMerges (E.getD i []),
    (∃ j ∈ C.getD i [], (m : Multiset ℕ) = certElem E j) ∨ ¬ CertAssign m (certElem E t)) ∧
  (∀ i < E.length, (U.getD i []).Nodup ∧ ∀ k ∈ U.getD i [], k < E.length ∧
    ∃ j ∈ C.getD i [], k = j ∨ k ∈ U.getD j []) ∧
  (∀ i < E.length, ∀ j ∈ C.getD i [], j ∈ U.getD i [] ∧ ∀ k ∈ U.getD j [], k ∈ U.getD i []) ∧
  (∀ i < E.length, i = t ∨ t ∈ U.getD i []) ∧
  (∀ i < E.length, M.getD i 0 = if i = t then 1 else -((U.getD i []).map (fun k => M.getD k 0)).sum)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
instance (n : ℕ) (E C U : List (List ℕ)) (M : List ℤ) (t : ℕ) :
    Decidable (CertValid n E C U M t) := by
  unfold CertValid certElem; infer_instance

lemma certElem_mem {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {i : ℕ} (hi : i < E.length) :
    certElem E i ∈ factorizations n := by
  obtain ⟨hp, hf⟩ := hv.2.1 i hi
  exact mem_factorizations_iff.mpr ⟨by simpa [certElem] using hp, fun x hx => hf x (by simpa [certElem] using hx)⟩

lemma certElem_card (E : List (List ℕ)) (i : ℕ) : (certElem E i).card = (E.getD i []).length := by
  simp [certElem]

/-- A valid certificate describes every strict up-set inside the interval. -/
theorem certValid_upset {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) :
    ∀ i < E.length, ∀ w ∈ factorizations n,
      (Refines (certElem E i) w ∧ certElem E i ≠ w ∧ Refines w (certElem E t)) ↔
        ∃ k ∈ U.getD i [], certElem E k = w := by
  obtain ⟨ht, _, _, hcov, hclo, hup, hupc, htop, _⟩ := id hv
  have key : ∀ L, ∀ i < E.length, (E.getD i []).length = L → ∀ w ∈ factorizations n,
      (Refines (certElem E i) w ∧ certElem E i ≠ w ∧ Refines w (certElem E t)) ↔
        ∃ k ∈ U.getD i [], certElem E k = w := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro i hi hL w hw
      have hx := certElem_mem hv hi
      -- the covers of `i` are merges, one rank higher
      have hcovP : ∀ j ∈ C.getD i [], j < E.length ∧ certElem E j ∈ factorizations n ∧
          (E.getD j []).length < L ∧ Refines (certElem E i) (certElem E j) ∧
          certElem E i ≠ certElem E j := by
        intro j hj
        obtain ⟨hjN, m, hm, hmj⟩ := hcov i hi j hj
        have hEM := certMerges_sound hm
        rw [hmj] at hEM
        obtain ⟨hjmem, hjcard, hij⟩ :=
          pair_merge_properties hx (mem_pairMerges_iff.mpr hEM)
        rw [certElem_card, certElem_card] at hjcard
        refine ⟨hjN, hjmem, by omega, hij, ?_⟩
        intro he
        have := congrArg Multiset.card he
        rw [certElem_card, certElem_card] at this
        omega
      -- every cover lies below the top
      have hcovT : ∀ j ∈ C.getD i [], Refines (certElem E j) (certElem E t) := by
        intro j hj
        obtain ⟨hjN, _, hjL, _, _⟩ := hcovP j hj
        rcases htop j hjN with rfl | htU
        · exact refines_refl _
        · exact ((ih _ hjL j hjN rfl _ (certElem_mem hv ht)).mpr ⟨t, htU, rfl⟩).1
      constructor
      · rintro ⟨hR, hne, hwT⟩
        obtain ⟨y, hy, hyw⟩ := strict_refines_pair hw hne hR
        obtain ⟨hymem, _, _⟩ := pair_merge_properties hx hy
        obtain ⟨m, hm, rfl⟩ := certMerges_complete (mem_pairMerges_iff.mp hy)
        have hA : CertAssign m (certElem E t) :=
          certAssign_of_refines
            (fun x hx' => by
              have := factorization_factors hymem x (Multiset.mem_coe.mpr hx'); omega)
            (refines_trans hyw hwT)
        rcases hclo i hi m hm with ⟨j, hj, hjeq⟩ | hn
        · obtain ⟨hjN, hjmem, hjL, _, _⟩ := hcovP j hj
          have hjU := (hupc i hi j hj).1
          by_cases hyw' : certElem E j = w
          · exact ⟨j, hjU, hyw'⟩
          · rw [hjeq] at hyw
            obtain ⟨k, hk, hkw⟩ := (ih _ hjL j hjN rfl w hw).mp ⟨hyw, hyw', hwT⟩
            exact ⟨k, (hupc i hi j hj).2 k hk, hkw⟩
        · exact (hn hA).elim
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨hkN, j, hj, hkj⟩ := (hup i hi).2 k hk
        obtain ⟨hjN, hjmem, hjL, hij, hne⟩ := hcovP j hj
        rcases hkj with rfl | hkU
        · exact ⟨hij, hne, hcovT k hj⟩
        · obtain ⟨hjk, hne', hkT⟩ := (ih _ hjL j hjN rfl _ hw).mpr ⟨k, hkU, rfl⟩
          refine ⟨refines_trans hij hjk, ?_, hkT⟩
          intro he
          have h1 := refines_card_lt hjmem hne hij
          have h2 := refines_card_lt hw hne' hjk
          rw [← he] at h2
          omega
  intro i hi w hw
  exact key _ i hi rfl w hw

/-- A valid certificate computes the official interval Möbius function. -/
theorem certValid_moebius {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) (V : Factorization n) (hV : V.val = certElem E t) :
    ∀ i < E.length, ∀ z : Factorization n, z.val = certElem E i →
      intervalMoebius z V = M.getD i 0 := by
  classical
  have hupset := certValid_upset hv
  obtain ⟨ht, _, hinj, _, _, hup, _, htop, hmu⟩ := id hv
  have key : ∀ L, ∀ i < E.length, (E.getD i []).length = L → ∀ z : Factorization n,
      z.val = certElem E i → intervalMoebius z V = M.getD i 0 := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro i hi hL z hz
      by_cases hit : i = t
      · subst hit
        have hzV : z = V := Subtype.ext (hz.trans hV.symm)
        subst hzV
        rw [intervalMoebius_self, hmu i hi, if_pos rfl]
      have htU : t ∈ U.getD i [] := (htop i hi).resolve_left hit
      have hne : z ≠ V := by
        intro he
        have h := ((hupset i hi _ (certElem_mem hv ht)).mpr ⟨t, htU, rfl⟩).2.1
        apply h
        rw [← hz, ← hV, he]
      rw [intervalMoebius_recurrence, if_neg hne, hmu i hi, if_neg hit]
      congr 1
      rw [Finset.sum_coe_sort (strictIntervalAbove z V) (fun w => intervalMoebius w V),
        ← List.sum_toFinset _ (hup i hi).1]
      symm
      refine Finset.sum_bij
        (fun k hk => (⟨certElem E k, certElem_mem hv
          ((hup i hi).2 k (List.mem_toFinset.mp hk)).1⟩ : Factorization n)) ?_ ?_ ?_ ?_
      · intro k hk
        have hkU := List.mem_toFinset.mp hk
        have hkN := ((hup i hi).2 k hkU).1
        obtain ⟨h1, h2, h3⟩ := (hupset i hi _ (certElem_mem hv hkN)).mpr ⟨k, hkU, rfl⟩
        refine (mem_strictIntervalAbove z V _).mpr ⟨lt_of_le_of_ne (show Refines z.val (certElem E k) by rw [hz]; exact h1) ?_,
          show Refines (certElem E k) V.val by rw [hV]; exact h3⟩
        intro he
        apply h2
        rw [← hz, he]
      · intro a ha b hb hab
        have haN := ((hup i hi).2 a (List.mem_toFinset.mp ha)).1
        have hbN := ((hup i hi).2 b (List.mem_toFinset.mp hb)).1
        exact hinj a haN b hbN (congrArg Subtype.val hab)
      · intro w hw
        have hw' := (mem_strictIntervalAbove z V w).mp hw
        obtain ⟨k, hk, hkw⟩ := (hupset i hi w.val w.property).mp
          ⟨by rw [← hz]; exact hw'.1.le, by rw [← hz]; exact fun he => hw'.1.ne (Subtype.ext he),
            by rw [← hV]; exact hw'.2⟩
        exact ⟨k, List.mem_toFinset.mpr hk, Subtype.ext hkw⟩
      · intro k hk
        have hkU := List.mem_toFinset.mp hk
        have hkN := ((hup i hi).2 k hkU).1
        obtain ⟨h1, h2, _⟩ := (hupset i hi _ (certElem_mem hv hkN)).mpr ⟨k, hkU, rfl⟩
        have hc := refines_card_lt (certElem_mem hv hkN) h2 h1
        rw [certElem_card, certElem_card] at hc
        exact (ih _ (by omega) k hkN rfl _ rfl).symm
  intro i hi z hz
  exact key _ i hi rfl z hz

/-- A valid certificate decides comparability inside the interval. -/
theorem certValid_lt_iff {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {i k : ℕ} (hi : i < E.length) (hk : k < E.length) :
    (Refines (certElem E i) (certElem E k) ∧ certElem E i ≠ certElem E k) ↔
      k ∈ U.getD i [] := by
  have hkmem := certElem_mem hv hk
  have hkT : Refines (certElem E k) (certElem E t) := by
    rcases hv.2.2.2.2.2.2.2.1 k hk with rfl | htU
    · exact refines_refl _
    · exact ((certValid_upset hv k hk _ (certElem_mem hv hv.1)).mpr ⟨t, htU, rfl⟩).1
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k', hk', he⟩ := (certValid_upset hv i hi _ hkmem).mp ⟨h1, h2, hkT⟩
    have hk'N := ((hv.2.2.2.2.2.1 i hi).2 k' hk').1
    rw [hv.2.2.1 k' hk'N k hk he] at hk'
    exact hk'
  · intro hkU
    obtain ⟨h1, h2, _⟩ := (certValid_upset hv i hi _ hkmem).mpr ⟨k, hkU, rfl⟩
    exact ⟨h1, h2⟩



namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ### Consequences of a valid certificate -/

lemma certValid_lt {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {i k : ℕ} (hi : i < E.length) (hk : k < E.length)
    (x z : Factorization n) (hx : x.val = certElem E i) (hz : z.val = certElem E k)
    (h : k ∈ U.getD i []) : x < z := by
  obtain ⟨h1, h2⟩ := (certValid_lt_iff hv hi hk).mpr h
  exact lt_of_le_of_ne (show Refines x.val z.val by rw [hx, hz]; exact h1)
    (fun he => h2 (by rw [← hx, ← hz, he]))

lemma certValid_le_index {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {i k : ℕ} (hi : i < E.length) (hk : k < E.length)
    (z w : Factorization n) (hz : z.val = certElem E i) (hw : w.val = certElem E k)
    (h : z ≤ w) : i = k ∨ k ∈ U.getD i [] := by
  by_cases hik : i = k
  · exact Or.inl hik
  · right
    apply (certValid_lt_iff hv hi hk).mp
    refine ⟨by rw [← hz, ← hw]; exact h, fun he => hik (hv.2.2.1 i hi k hk he)⟩

lemma certValid_index {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {b : ℕ} (hb : b < E.length) (z : Factorization n)
    (h1 : Refines (certElem E b) z.val) (h2 : Refines z.val (certElem E t)) :
    ∃ k < E.length, z.val = certElem E k := by
  by_cases h : certElem E b = z.val
  · exact ⟨b, hb, h.symm⟩
  · obtain ⟨k, hk, he⟩ := (certValid_upset hv b hb z.val z.property).mp ⟨h1, h, h2⟩
    exact ⟨k, ((hv.2.2.2.2.2.1 b hb).2 k hk).1, he.symm⟩

lemma certValid_endpoints {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {b : ℕ} (hb : b < E.length) (x y : Factorization n)
    (hx : x.val = certElem E b) (hy : y.val = certElem E t) (hbt : t ∈ U.getD b []) :
    x ≤ y ∧ intervalMoebius x y = M.getD b 0 :=
  ⟨(certValid_lt hv hb hv.1 x y hx hy hbt).le, certValid_moebius hv y hy b hb x hx⟩

#print axioms certMerges_sound
#print axioms certMerges_complete
#print axioms certAssign_of_refines
#print axioms certValid_upset
#print axioms certValid_moebius
#print axioms certValid_lt_iff

end OMA.S_oeis_a369713

-- Fifth batch (p^16 part): fast certificates, relabelling of primes, the obstruction at p^20,
-- and the whole-poset certificate of 2^16.

namespace OMA.S_oeis_a369713
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] factorizations

/-! ### A faster certificate format

`CertFast` stores the strict up-sets as bit masks and records, for every cover, the two
merged factors.  `certFast_valid` shows that it yields a certificate in the sense of
`CertValid`, so all consequences of `certValid_moebius` apply. -/

/-- Strict lexicographic comparison of lists of naturals. -/
def lexLT : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLT as bs)

lemma lexLT_irrefl : ∀ l : List ℕ, lexLT l l = false
  | [] => rfl
  | a :: as => by simp [lexLT, lexLT_irrefl as]

lemma lexLT_trans : ∀ a b c : List ℕ, lexLT a b = true → lexLT b c = true → lexLT a c = true
  | [], [], _, h, _ => by simp [lexLT] at h
  | [], _ :: _, [], _, h => by simp [lexLT] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLT] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLT] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, lexLT_trans as bs cs h1 h2⟩

/-- Insertion sort for natural numbers. -/
def insSort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

lemma insSort_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : insSort l₁ = insSort l₂ := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _
  · exact ((List.perm_insertionSort _ _).trans h).trans (List.perm_insertionSort _ _).symm

/-- Sum of the entries of `M` at the positions of the set bits of `m`. -/
def sumMasked : ℕ → List ℤ → ℤ
  | _, [] => 0
  | m, v :: vs => (if m % 2 = 1 then v else 0) + sumMasked (m / 2) vs

/-- The set of positions below `N` of the set bits of `m`. -/
def maskList (N m : ℕ) : List ℕ := (List.range N).filter (fun k => m.testBit k)

lemma mem_maskList {N m k : ℕ} : k ∈ maskList N m ↔ k < N ∧ m.testBit k = true := by
  simp [maskList]

lemma sumMasked_eq : ∀ (M : List ℤ) (m : ℕ),
    sumMasked m M = ((maskList M.length m).map (fun k => M.getD k 0)).sum
  | [], m => by simp [sumMasked, maskList]
  | v :: vs, m => by
    have ih := sumMasked_eq vs (m / 2)
    simp only [sumMasked, ih, maskList, List.length_cons, List.range_succ_eq_map,
      List.filter_cons, List.filter_map]
    by_cases hm : m % 2 = 1
    · simp [hm, Nat.testBit_zero, Function.comp_def, Nat.testBit_div_two]
    · simp [hm, Nat.testBit_zero, Function.comp_def, Nat.testBit_div_two]

/-- The mask of the strict up-set generated by a list of covers. -/
def coverMask (masks : List ℕ) (ct : List (ℕ × ℕ × ℕ)) : ℕ :=
  ct.foldr (fun c acc => (2 ^ c.1 ||| masks.getD c.1 0) ||| acc) 0

lemma testBit_coverMask (masks : List ℕ) (k : ℕ) : ∀ ct : List (ℕ × ℕ × ℕ),
    (coverMask masks ct).testBit k = true ↔
      ∃ c ∈ ct, k = c.1 ∨ (masks.getD c.1 0).testBit k = true
  | [] => by simp [coverMask]
  | c :: ct => by
    have ih := testBit_coverMask masks k ct
    simp only [coverMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨d, hd, h⟩)
      · exact ⟨c, Or.inl rfl, Or.inl h.symm⟩
      · exact ⟨c, Or.inl rfl, Or.inr h⟩
      · exact ⟨d, Or.inr hd, h⟩
    · rintro ⟨d, rfl | hd, h | h⟩
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨d, hd, Or.inl h⟩
      · exact Or.inr ⟨d, hd, Or.inr h⟩

/-- Removal of adjacent repetitions. -/
def nubAdj : List ℕ → List ℕ
  | a :: b :: l => if a = b then nubAdj (b :: l) else a :: nubAdj (b :: l)
  | l => l

lemma mem_nubAdj {x : ℕ} : ∀ {l : List ℕ}, x ∈ nubAdj l ↔ x ∈ l
  | [] => by simp [nubAdj]
  | [a] => by simp [nubAdj]
  | a :: b :: l => by
    have ih := @mem_nubAdj x (b :: l)
    by_cases hab : a = b
    · subst hab
      rw [show nubAdj (a :: a :: l) = nubAdj (a :: l) by simp [nubAdj], ih]
      simp
    · simp only [nubAdj, if_neg hab, List.mem_cons, ih]

/-- The checks attached to one element `e` (index `i`, covers `ct`, up-set mask `mk`). -/
def FastRow (n N t : ℕ) (E : List (List ℕ)) (masks : List ℕ) (M : List ℤ) (i : ℕ)
    (e : List ℕ) (ct : List (ℕ × ℕ × ℕ)) (mk : ℕ) : Prop :=
  e.prod = n ∧ (∀ x ∈ e, 2 ≤ x) ∧ insSort e = e ∧
  (∀ c ∈ ct, c.1 < N ∧ c.2.1 ∈ e ∧ c.2.2 ∈ e.erase c.2.1 ∧
    insSort ((c.2.1 * c.2.2) :: (e.erase c.2.1).erase c.2.2) = E.getD c.1 []) ∧
  (∀ a ∈ nubAdj e, ∀ b ∈ nubAdj (e.erase a),
    (∃ c ∈ ct, insSort ((a * b) :: (e.erase a).erase b) = E.getD c.1 []) ∨
    ¬ CertAssign ((a * b) :: (e.erase a).erase b) (certElem E t)) ∧
  mk = coverMask masks ct ∧
  (i = t ∨ mk.testBit t = true) ∧
  M.getD i 0 = if i = t then 1 else -sumMasked mk M

instance (n N t : ℕ) (E : List (List ℕ)) (masks : List ℕ) (M : List ℤ) (i : ℕ)
    (e : List ℕ) (ct : List (ℕ × ℕ × ℕ)) (mk : ℕ) :
    Decidable (FastRow n N t E masks M i e ct mk) := by
  unfold FastRow; infer_instance

/-- The checks attached to the element with index `i`. -/
def FastRowAt (n t : ℕ) (E : List (List ℕ)) (CT : List (List (ℕ × ℕ × ℕ))) (masks : List ℕ)
    (M : List ℤ) (i : ℕ) : Prop :=
  FastRow n E.length t E masks M i (E.getD i []) (CT.getD i []) (masks.getD i 0)

instance (n t : ℕ) (E : List (List ℕ)) (CT : List (List (ℕ × ℕ × ℕ))) (masks : List ℕ)
    (M : List ℤ) (i : ℕ) : Decidable (FastRowAt n t E CT masks M i) := by
  unfold FastRowAt; infer_instance

/-- The fast certificate: elements `E` (each sorted, the list strictly increasing
lexicographically), covers `CT` with their merged factors, up-set masks, Möbius values. -/
def CertFast (n : ℕ) (E : List (List ℕ)) (CT : List (List (ℕ × ℕ × ℕ))) (masks : List ℕ)
    (M : List ℤ) (t : ℕ) : Prop :=
  t < E.length ∧ M.length = E.length ∧ List.IsChain (fun a b => lexLT a b = true) E ∧
  ∀ i < E.length, FastRowAt n t E CT masks M i

/-- Row checks proved in blocks give all rows. -/
lemma rows_of_block {P : ℕ → Prop} {lo sz : ℕ} (h : ∀ j < sz, P (lo + j)) (i : ℕ)
    (h1 : lo ≤ i) (h2 : i < lo + sz) : P i := by
  have := h (i - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

instance (n : ℕ) (E : List (List ℕ)) (CT : List (List (ℕ × ℕ × ℕ))) (masks : List ℕ)
    (M : List ℤ) (t : ℕ) : Decidable (CertFast n E CT masks M t) := by
  unfold CertFast; infer_instance

/-- The cover lists of a fast certificate. -/
def fastC (CT : List (List (ℕ × ℕ × ℕ))) : List (List ℕ) := CT.map (fun l => l.map (·.1))

/-- The up-set lists of a fast certificate. -/
def fastU (N : ℕ) (masks : List ℕ) : List (List ℕ) := masks.map (maskList N)

lemma fastC_getD (CT : List (List (ℕ × ℕ × ℕ))) (i : ℕ) :
    (fastC CT).getD i [] = (CT.getD i []).map (·.1) := by
  simp only [fastC, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases CT[i]? <;> rfl

lemma fastU_getD (N : ℕ) (masks : List ℕ) (i : ℕ) :
    (fastU N masks).getD i [] = maskList N (masks.getD i 0) := by
  simp only [fastU, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases masks[i]? <;> simp [maskList]

/-- A fast certificate is a certificate. -/
theorem certFast_valid {n : ℕ} {E : List (List ℕ)} {CT : List (List (ℕ × ℕ × ℕ))}
    {masks : List ℕ} {M : List ℤ} {t : ℕ} (h : CertFast n E CT masks M t) :
    CertValid n E (fastC CT) (fastU E.length masks) M t := by
  obtain ⟨ht, hM, hchain, hrow'⟩ := h
  have hrow : ∀ i < E.length, FastRow n E.length t E masks M i (E.getD i []) (CT.getD i [])
      (masks.getD i 0) := hrow'
  have hpair : List.Pairwise (fun a b => lexLT a b = true) E := by
    have : Trans (fun a b : List ℕ => lexLT a b = true) (fun a b => lexLT a b = true)
        (fun a b => lexLT a b = true) := ⟨fun h1 h2 => lexLT_trans _ _ _ h1 h2⟩
    exact List.isChain_iff_pairwise.mp hchain
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(hrow i hi).1, (hrow i hi).2.1⟩
  · intro i hi j hj hij
    have hs : ∀ k < E.length, insSort (E.getD k []) = E.getD k [] := fun k hk => (hrow k hk).2.2.1
    have heq : E.getD i [] = E.getD j [] := by
      rw [← hs i hi, ← hs j hj]
      exact insSort_eq_of_perm (Multiset.coe_eq_coe.mp hij)
    by_contra hne
    have key : ∀ a b, a < E.length → b < E.length → a < b → E.getD a [] ≠ E.getD b [] := by
      intro a b ha hb hab he
      have := List.pairwise_iff_getElem.mp hpair a b ha hb hab
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
        List.getElem?_eq_getElem hb, Option.getD_some] at he
      rw [he, lexLT_irrefl] at this
      exact Bool.false_ne_true this
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j hi hj h heq
    · exact key j i hj hi h heq.symm
  · intro i hi j hj
    rw [fastC_getD] at hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
    obtain ⟨hcN, ha, hb, hsort⟩ := (hrow i hi).2.2.2.1 c hc
    refine ⟨hcN, (c.2.1 * c.2.2) :: ((E.getD i []).erase c.2.1).erase c.2.2, ?_, ?_⟩
    · simp only [certMerges, List.mem_flatMap, List.mem_map]
      exact ⟨c.2.1, ha, c.2.2, hb, rfl⟩
    · rw [certElem, ← hsort]
      exact Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _).symm
  · intro i hi m hm
    simp only [certMerges, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    rcases (hrow i hi).2.2.2.2.1 a (mem_nubAdj.mpr ha) b (mem_nubAdj.mpr hb) with
      ⟨c, hc, hsort⟩ | hn
    · left
      refine ⟨c.1, by rw [fastC_getD]; exact List.mem_map_of_mem hc, ?_⟩
      rw [certElem, ← hsort]
      exact Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _).symm
    · exact Or.inr hn
  · intro i hi
    rw [fastU_getD]
    refine ⟨List.Nodup.filter _ List.nodup_range, ?_⟩
    intro k hk
    obtain ⟨hkN, hkb⟩ := mem_maskList.mp hk
    rw [(hrow i hi).2.2.2.2.2.1] at hkb
    obtain ⟨c, hc, hcase⟩ := (testBit_coverMask masks k _).mp hkb
    refine ⟨hkN, c.1, by rw [fastC_getD]; exact List.mem_map_of_mem hc, ?_⟩
    rcases hcase with h | h
    · exact Or.inl h
    · right; rw [fastU_getD]; exact mem_maskList.mpr ⟨hkN, h⟩
  · intro i hi j hj
    rw [fastC_getD] at hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
    have hcN := ((hrow i hi).2.2.2.1 c hc).1
    have hmk := (hrow i hi).2.2.2.2.2.1
    rw [fastU_getD, fastU_getD]
    refine ⟨mem_maskList.mpr ⟨hcN, ?_⟩, ?_⟩
    · rw [hmk]; exact (testBit_coverMask masks _ _).mpr ⟨c, hc, Or.inl rfl⟩
    · intro k hk
      obtain ⟨hkN, hkb⟩ := mem_maskList.mp hk
      refine mem_maskList.mpr ⟨hkN, ?_⟩
      rw [hmk]; exact (testBit_coverMask masks _ _).mpr ⟨c, hc, Or.inr hkb⟩
  · intro i hi
    rcases (hrow i hi).2.2.2.2.2.2.1 with h | h
    · exact Or.inl h
    · right; rw [fastU_getD]; exact mem_maskList.mpr ⟨ht, h⟩
  · intro i hi
    rw [(hrow i hi).2.2.2.2.2.2.2, fastU_getD, sumMasked_eq, hM]

/-! ### Relabelling the primes

`relabel σ t` replaces every prime `p` of `t` by `σ p`.  When `σ` and `τ` are mutually
inverse on the primes involved, relabelling is an order isomorphism of factorization posets
that preserves factor counts and interval Möbius values. -/

/-- Replace each prime `p` in the factorization of `t` by `σ p`. -/
noncomputable def relabel (σ : ℕ → ℕ) (t : ℕ) : ℕ := t.factorization.prod (fun p e => σ p ^ e)

lemma relabel_mul (σ : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    relabel σ (a * b) = relabel σ a * relabel σ b := by
  unfold relabel
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index']
  · intro p; simp
  · intro p e₁ e₂; rw [pow_add]

lemma relabel_one (σ : ℕ → ℕ) : relabel σ 1 = 1 := by simp [relabel]

lemma relabel_prime_pow (σ : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    relabel σ (p ^ k) = σ p ^ k := by
  unfold relabel
  rw [hp.factorization_pow, Finsupp.prod_single_index (by simp)]

lemma relabel_prime (σ : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : relabel σ p = σ p := by
  simpa using relabel_prime_pow σ hp 1

lemma relabel_multiset_prod (σ : ℕ → ℕ) :
    ∀ s : Multiset ℕ, (∀ a ∈ s, a ≠ 0) → relabel σ s.prod = (s.map (relabel σ)).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp [relabel_one]
  | cons a s ih =>
    intro hs
    have ha : a ≠ 0 := hs a (by simp)
    have hs' : ∀ b ∈ s, b ≠ 0 := fun b hb => hs b (by simp [hb])
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hs' 0 h rfl)
    rw [Multiset.prod_cons, relabel_mul σ ha hp, ih hs', Multiset.map_cons, Multiset.prod_cons]

/-- `σ` sends the primes of `n` to primes, and `τ` undoes it. -/
def RelabelPair (σ τ : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → (σ p).Prime ∧ τ (σ p) = p

lemma relabel_pos {σ τ : ℕ → ℕ} {n : ℕ} (h : RelabelPair σ τ n) {t : ℕ}
    (ht : t ∣ n) : 0 < relabel σ t := by
  unfold relabel Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  rw [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpt := Nat.dvd_of_mem_primeFactors hp
  exact pow_pos (h p hpp (hpt.trans ht)).1.pos _

lemma relabel_relabel {σ τ : ℕ → ℕ} {n : ℕ} (h : RelabelPair σ τ n) (hn : n ≠ 0) :
    ∀ t, t ∣ n → relabel τ (relabel σ t) = t := by
  intro t
  induction t using induction_on_primes with
  | zero => intro h0; exact absurd (Nat.eq_zero_of_zero_dvd h0) hn
  | one => intro _; rw [relabel_one, relabel_one]
  | prime_mul p a hp ih =>
    intro hpa
    have hpn : p ∣ n := (dvd_mul_right p a).trans hpa
    have han : a ∣ n := (dvd_mul_left a p).trans hpa
    have ha : a ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd (by simpa using hpa))
    obtain ⟨hσp, hτσ⟩ := h p hp hpn
    rw [relabel_mul σ hp.ne_zero ha, relabel_prime σ hp,
      relabel_mul τ hσp.ne_zero (relabel_pos h han).ne', relabel_prime τ hσp, hτσ, ih han]

lemma two_le_relabel {σ τ : ℕ → ℕ} {n : ℕ} (h : RelabelPair σ τ n) {t : ℕ}
    (ht : t ∣ n) (h2 : 2 ≤ t) : 2 ≤ relabel σ t := by
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  obtain ⟨a, rfl⟩ := hpt
  have ha : a ≠ 0 := by rintro rfl; simp at h2
  have hpn : p ∣ n := (dvd_mul_right p a).trans ht
  rw [relabel_mul σ hp.ne_zero ha, relabel_prime σ hp]
  have h1 := (h p hp hpn).1.two_le
  have h3 := relabel_pos h ((dvd_mul_left a p).trans ht)
  nlinarith

lemma refines_map (r : ℕ → ℕ) {x y : Multiset ℕ} (hxy : Refines x y)
    (hmul : ∀ c : Multiset ℕ, c ≤ x → r c.prod = (c.map r).prod) :
    Refines (x.map r) (y.map r) := by
  obtain ⟨B, hB, hBy⟩ := hxy
  refine ⟨B.map (Multiset.map r), ?_, ?_⟩
  · rw [← hB]
    clear hB hBy hmul
    induction B using Multiset.induction_on with
    | empty => simp
    | cons c B ih => simp [ih]
  · rw [Multiset.map_map, ← hBy, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c hc
    simp only [Function.comp]
    exact (hmul c (hB ▸ Multiset.le_sum_of_mem hc)).symm

lemma factorization_ne_zero_of_le {n : ℕ} {x c : Multiset ℕ} (hx : x ∈ factorizations n)
    (hc : c ≤ x) : ∀ a ∈ c, a ≠ 0 := by
  intro a ha
  have := factorization_factors hx a (Multiset.mem_of_le hc ha)
  omega

/-- Relabelling a factorization. -/
noncomputable def relabelFact (σ : ℕ → ℕ) {τ : ℕ → ℕ} {n m : ℕ} (_hn : n ≠ 0)
    (hm : relabel σ n = m) (h : RelabelPair σ τ n) (x : Factorization n) : Factorization m :=
  ⟨x.val.map (relabel σ), mem_factorizations_iff.mpr ⟨by
    rw [← relabel_multiset_prod σ _ (factorization_ne_zero_of_le x.property le_rfl),
      factorization_prod x.property, hm], by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    have hd : a ∣ n := by
      rw [← factorization_prod x.property]; exact Multiset.dvd_prod ha
    exact two_le_relabel h hd (factorization_factors x.property a ha)⟩⟩

lemma relabelFact_val (σ : ℕ → ℕ) {τ : ℕ → ℕ} {n m : ℕ} (hn : n ≠ 0)
    (hm : relabel σ n = m) (h : RelabelPair σ τ n) (x : Factorization n) :
    (relabelFact σ hn hm h x).val = x.val.map (relabel σ) := rfl

lemma relabelFact_relabelFact {σ τ : ℕ → ℕ} {n m : ℕ} (hn : n ≠ 0) (hm' : m ≠ 0)
    (hm : relabel σ n = m) (hn' : relabel τ m = n) (h : RelabelPair σ τ n)
    (h' : RelabelPair τ σ m) (x : Factorization n) :
    relabelFact τ hm' hn' h' (relabelFact σ hn hm h x) = x := by
  apply Subtype.ext
  rw [relabelFact_val, relabelFact_val, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id x.val]
  apply Multiset.map_congr rfl
  intro a ha
  have hd : a ∣ n := by
    rw [← factorization_prod x.property]; exact Multiset.dvd_prod ha
  exact relabel_relabel h hn a hd

lemma relabelFact_monotone (σ : ℕ → ℕ) {τ : ℕ → ℕ} {n m : ℕ} (hn : n ≠ 0)
    (hm : relabel σ n = m) (h : RelabelPair σ τ n) {x y : Factorization n} (hxy : x ≤ y) :
    relabelFact σ hn hm h x ≤ relabelFact σ hn hm h y := by
  show Refines (x.val.map (relabel σ)) (y.val.map (relabel σ))
  exact refines_map _ hxy (fun c hc =>
    relabel_multiset_prod σ c (factorization_ne_zero_of_le x.property hc))

/-- Relabelling the primes is an order isomorphism of factorization posets. -/
noncomputable def relabelOrderIso (σ τ : ℕ → ℕ) {n m : ℕ} (hn : n ≠ 0)
    (hm : relabel σ n = m) (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) :
    Factorization n ≃o Factorization m :=
  have hm' : m ≠ 0 := by rw [← hm]; exact (relabel_pos h dvd_rfl).ne'
  have hn' : relabel τ m = n := by rw [← hm]; exact relabel_relabel h hn n dvd_rfl
  { toFun := relabelFact σ hn hm h
    invFun := relabelFact τ hm' hn' h'
    left_inv := relabelFact_relabelFact hn hm' hm hn' h h'
    right_inv := relabelFact_relabelFact hm' hn hn' hm h' h
    map_rel_iff' := by
      intro x y
      constructor
      · intro hxy
        have := relabelFact_monotone τ hm' hn' h' hxy
        simp only [Equiv.coe_fn_mk] at this
        rwa [relabelFact_relabelFact hn hm' hm hn' h h',
          relabelFact_relabelFact hn hm' hm hn' h h'] at this
      · exact relabelFact_monotone σ hn hm h }

lemma relabelOrderIso_val (σ τ : ℕ → ℕ) {n m : ℕ} (hn : n ≠ 0)
    (hm : relabel σ n = m) (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m)
    (x : Factorization n) : (relabelOrderIso σ τ hn hm h h' x).val = x.val.map (relabel σ) :=
  rfl

/-- The interval Möbius function is invariant under order isomorphisms. -/
theorem intervalMoebius_orderIso {d n : ℕ} (e : Factorization d ≃o Factorization n)
    (x y : Factorization d) : intervalMoebius x y = intervalMoebius (e x) (e y) := by
  classical
  have aux : ∀ k (x y : Factorization d), x.val.card = k →
      intervalMoebius x y = intervalMoebius (e x) (e y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hk
      by_cases hxy : x = y
      · subst y
        rw [intervalMoebius_self, intervalMoebius_self]
      have hxy' : e x ≠ e y := fun he => hxy (e.injective he)
      rw [intervalMoebius_recurrence x y, intervalMoebius_recurrence (e x) (e y),
        if_neg hxy, if_neg hxy']
      congr 1
      let E : ↥(strictIntervalAbove x y) ≃ ↥(strictIntervalAbove (e x) (e y)) :=
        { toFun := fun z => ⟨e z.val, (mem_strictIntervalAbove _ _ _).mpr
            ⟨e.strictMono ((mem_strictIntervalAbove _ _ _).mp z.property).1,
              e.monotone ((mem_strictIntervalAbove _ _ _).mp z.property).2⟩⟩
          invFun := fun z => ⟨e.symm z.val, (mem_strictIntervalAbove _ _ _).mpr
            ⟨by
              have := e.symm.strictMono ((mem_strictIntervalAbove _ _ _).mp z.property).1
              rwa [e.symm_apply_apply] at this,
             by
              have := e.symm.monotone ((mem_strictIntervalAbove _ _ _).mp z.property).2
              rwa [e.symm_apply_apply] at this⟩⟩
          left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
          right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val) }
      calc
        (∑ z : ↥(strictIntervalAbove x y), intervalMoebius z.val y) =
            ∑ z : ↥(strictIntervalAbove x y), intervalMoebius (E z).val (e y) := by
          apply Finset.sum_congr rfl
          intro z _
          have hz := (mem_strictIntervalAbove x y z.val).mp z.property
          have hc := refines_card_lt z.val.property
            (fun he => hz.1.ne (Subtype.ext he)) hz.1.le
          exact ih z.val.val.card (by omega) z.val y rfl
        _ = _ := Equiv.sum_comp E
          (fun z : ↥(strictIntervalAbove (e x) (e y)) => intervalMoebius z.val (e y))
  exact aux x.val.card x y rfl

/-- Weak sign alternation on every upper interval `[x, 1̂]`. -/
def TopAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, (∀ z, z ≤ y) →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y

section RelabelTransfer

variable {σ τ : ℕ → ℕ} {n m : ℕ}

/-- Interval sign alternation is invariant under relabelling the primes. -/
theorem intervalAlternating_of_relabel (hn : n ≠ 0) (hm : relabel σ n = m)
    (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) (H : IntervalAlternating m) :
    IntervalAlternating n := by
  intro x y hxy
  let e := relabelOrderIso σ τ hn hm h h'
  have hh := H (e x) (e y) (e.monotone hxy)
  rw [← intervalMoebius_orderIso e, relabelOrderIso_val, relabelOrderIso_val,
    Multiset.card_map, Multiset.card_map] at hh
  exact hh

/-- Lower-column sign alternation is invariant under relabelling the primes. -/
theorem bottomAlternating_of_relabel (hn : n ≠ 0) (hm : relabel σ n = m)
    (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) (H : BottomAlternating m) :
    BottomAlternating n := by
  intro x y hp
  let e := relabelOrderIso σ τ hn hm h h'
  have hp' : ∀ q ∈ (e x).val, q.Prime := by
    intro q hq
    rw [relabelOrderIso_val] at hq
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
    have hd : a ∣ n := by
      rw [← factorization_prod x.property]; exact Multiset.dvd_prod ha
    rw [relabel_prime σ (hp a ha)]
    exact (h a (hp a ha) hd).1
  have hh := H (e x) (e y) hp'
  rw [← intervalMoebius_orderIso e, relabelOrderIso_val, relabelOrderIso_val,
    Multiset.card_map, Multiset.card_map] at hh
  exact hh

/-- Upper-column sign alternation is invariant under relabelling the primes. -/
theorem topAlternating_of_relabel (hn : n ≠ 0) (hm : relabel σ n = m)
    (h : RelabelPair σ τ n) (h' : RelabelPair τ σ m) (H : TopAlternating m) :
    TopAlternating n := by
  intro x y hy
  let e := relabelOrderIso σ τ hn hm h h'
  have hy' : ∀ z, z ≤ e y := by
    intro z
    have := e.monotone (hy (e.symm z))
    rwa [e.apply_symm_apply] at this
  have hh := H (e x) (e y) hy'
  rw [← intervalMoebius_orderIso e, relabelOrderIso_val, relabelOrderIso_val,
    Multiset.card_map, Multiset.card_map] at hh
  exact hh

end RelabelTransfer

/-! #### Relabelling one, two and four primes -/

lemma prime_dvd_prime_pow_eq {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) :
    p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

lemma relabelPair_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (k : ℕ) :
    RelabelPair (fun _ => q) (fun _ => p) (p ^ k) := by
  intro r hr hrd
  exact ⟨hq, (prime_dvd_prime_pow_eq hr hp hrd).symm⟩

/-- For primes `p`, `q`, interval sign alternation of `q ^ k` implies that of `p ^ k`. -/
theorem intervalAlternating_prime_pow_of {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : IntervalAlternating (q ^ k)) : IntervalAlternating (p ^ k) :=
  intervalAlternating_of_relabel (pow_ne_zero k hp.ne_zero) (relabel_prime_pow _ hp k)
    (relabelPair_prime_pow hp hq k) (relabelPair_prime_pow hq hp k) H

/-- For primes `p`, `q`, upper-column sign alternation of `q ^ k` implies that of `p ^ k`. -/
theorem topAlternating_prime_pow_of {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : TopAlternating (q ^ k)) : TopAlternating (p ^ k) :=
  topAlternating_of_relabel (pow_ne_zero k hp.ne_zero) (relabel_prime_pow _ hp k)
    (relabelPair_prime_pow hp hq k) (relabelPair_prime_pow hq hp k) H

lemma prime_dvd_two_pows {r p q a b : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : r ∣ p ^ a * q ^ b) : r = p ∨ r = q := by
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact Or.inl (prime_dvd_prime_pow_eq hr hp h)
  · exact Or.inr (prime_dvd_prime_pow_eq hr hq h)

lemma relabel_two_pows (σ : ℕ → ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a b : ℕ) :
    relabel σ (p ^ a * q ^ b) = σ p ^ a * σ q ^ b := by
  rw [relabel_mul σ (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    relabel_prime_pow σ hp, relabel_prime_pow σ hq]

/-- Two distinct primes `p`, `q` relabel `2`, `3`. -/
lemma relabelPair_two_pows {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ) :
    RelabelPair (fun r => if r = 2 then p else q) (fun r => if r = p then 2 else 3)
      (2 ^ a * 3 ^ b) ∧
    RelabelPair (fun r => if r = p then 2 else 3) (fun r => if r = 2 then p else q)
      (p ^ a * q ^ b) := by
  constructor
  · intro r hr hrd
    rcases prime_dvd_two_pows hr Nat.prime_two Nat.prime_three hrd with rfl | rfl
    · simp [hp]
    · simp [hq, Ne.symm hpq]
  · intro r hr hrd
    rcases prime_dvd_two_pows hr hp hq hrd with rfl | rfl
    · simp [Nat.prime_two]
    · simp [Ne.symm hpq, Nat.prime_three]

lemma relabel_to_two_pows (p q a b : ℕ) :
    relabel (fun r => if r = 2 then p else q) (2 ^ a * 3 ^ b) = p ^ a * q ^ b := by
  rw [relabel_two_pows _ Nat.prime_two Nat.prime_three]
  simp

/-- For distinct primes, interval sign alternation of `p^a q^b` implies that of `2^a 3^b`. -/
theorem intervalAlternating_two_pows_of {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (H : IntervalAlternating (p ^ a * q ^ b)) :
    IntervalAlternating (2 ^ a * 3 ^ b) :=
  intervalAlternating_of_relabel (by positivity) (relabel_to_two_pows p q a b)
    (relabelPair_two_pows hp hq hpq a b).1 (relabelPair_two_pows hp hq hpq a b).2 H

/-- For distinct primes, lower-column sign alternation of `p^a q^b` implies that of
`2^a 3^b`. -/
theorem bottomAlternating_two_pows_of {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (H : BottomAlternating (p ^ a * q ^ b)) :
    BottomAlternating (2 ^ a * 3 ^ b) :=
  bottomAlternating_of_relabel (by positivity) (relabel_to_two_pows p q a b)
    (relabelPair_two_pows hp hq hpq a b).1 (relabelPair_two_pows hp hq hpq a b).2 H

/-! ### Consequences of certificates: interval sizes and the top element -/

/-- A valid certificate gives the size of the open-closed interval above an element. -/
theorem certValid_card {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {b : ℕ} (hb : b < E.length) (x V : Factorization n)
    (hx : x.val = certElem E b) (hV : V.val = certElem E t) :
    (strictIntervalAbove x V).card = (U.getD b []).length := by
  classical
  have hupset := certValid_upset hv b hb
  rw [← List.toFinset_card_of_nodup (hv.2.2.2.2.2.1 b hb).1]
  symm
  refine Finset.card_bij
    (fun k hk => (⟨certElem E k, certElem_mem hv (i := k)
      ((hv.2.2.2.2.2.1 b hb).2 k (List.mem_toFinset.mp hk)).1⟩ : Factorization n)) ?_ ?_ ?_
  · intro k hk
    have hkU := List.mem_toFinset.mp hk
    have hkN := ((hv.2.2.2.2.2.1 b hb).2 k hkU).1
    obtain ⟨h1, h2, h3⟩ := (hupset _ (certElem_mem hv hkN)).mpr ⟨k, hkU, rfl⟩
    refine (mem_strictIntervalAbove _ _ _).mpr ⟨lt_of_le_of_ne
      (show Refines x.val (certElem E k) by rw [hx]; exact h1) ?_,
      show Refines (certElem E k) V.val by rw [hV]; exact h3⟩
    intro he
    apply h2
    rw [← hx, he]
  · intro a ha c hc hac
    exact hv.2.2.1 a ((hv.2.2.2.2.2.1 b hb).2 a (List.mem_toFinset.mp ha)).1
      c ((hv.2.2.2.2.2.1 b hb).2 c (List.mem_toFinset.mp hc)).1
      (congrArg Subtype.val hac)
  · intro w hw
    have hw' := (mem_strictIntervalAbove _ _ w).mp hw
    obtain ⟨k, hk, hkw⟩ := (hupset w.val w.property).mp
      ⟨by rw [← hx]; exact hw'.1.le, by rw [← hx]; exact fun he => hw'.1.ne (Subtype.ext he),
        by rw [← hV]; exact hw'.2⟩
    exact ⟨k, List.mem_toFinset.mpr hk, Subtype.ext hkw⟩

/-- The one-factor factorization `{n}` is the top element. -/
lemma le_of_val_singleton {n : ℕ} (y : Factorization n) (hy : y.val = {n}) :
    ∀ z : Factorization n, z ≤ y := by
  intro z
  show Refines z.val y.val
  have := refines_singleton z.val
  rwa [factorization_prod z.property, ← hy] at this

/-! ### Whole-poset certificates: all interval Möbius values

A certificate of the whole poset (its top is the one-factor factorization) together with one
Möbius column for every element `t` gives `μ(x, t)` for all `x`.  Each column is checked
against the recurrence using the up-set masks. -/

/-- The recurrence for the Möbius column of the top index `t`, with up-sets `U`. -/
def ColValid (N t : ℕ) (U : List (List ℕ)) (col : List ℤ) : Prop :=
  ∀ i < N, col.getD i 0 =
    if i = t then 1 else if t ∈ U.getD i [] then -((U.getD i []).map (col.getD · 0)).sum else 0

/-- A Möbius column of a whole-poset certificate computes the interval Möbius function. -/
theorem colValid_moebius {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {tG : ℕ}
    (hv : CertValid n E C U M tG) {t : ℕ} (ht : t < E.length) {col : List ℤ}
    (hc : ColValid E.length t U col) (V : Factorization n) (hV : V.val = certElem E t) :
    ∀ i < E.length, ∀ z : Factorization n, z.val = certElem E i →
      intervalMoebius z V = col.getD i 0 := by
  classical
  have hupset := certValid_upset hv
  obtain ⟨_, _, hinj, _, _, hup, _, _, _⟩ := id hv
  have key : ∀ L, ∀ i < E.length, (E.getD i []).length = L → ∀ z : Factorization n,
      z.val = certElem E i → intervalMoebius z V = col.getD i 0 := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro i hi hL z hz
      by_cases hit : i = t
      · subst hit
        have hzV : z = V := Subtype.ext (hz.trans hV.symm)
        subst hzV
        rw [intervalMoebius_self, hc i hi, if_pos rfl]
      by_cases htU : t ∈ U.getD i []
      · have hne : z ≠ V := by
          intro he
          have h := (certValid_lt_iff hv hi ht).mpr htU
          apply h.2
          rw [← hz, ← hV, he]
        rw [intervalMoebius_recurrence, if_neg hne, hc i hi, if_neg hit, if_pos htU]
        congr 1
        rw [Finset.sum_coe_sort (strictIntervalAbove z V) (fun w => intervalMoebius w V),
          ← List.sum_toFinset _ (hup i hi).1]
        -- split the up-set into the part below `t` and the rest
        rw [← Finset.sum_filter_add_sum_filter_not (U.getD i []).toFinset
          (fun k => k = t ∨ t ∈ U.getD k [])]
        have hrest : ∑ k ∈ (U.getD i []).toFinset.filter
            (fun k => ¬ (k = t ∨ t ∈ U.getD k [])), col.getD k 0 = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          obtain ⟨hkU, hkn⟩ := Finset.mem_filter.mp hk
          have hkN := ((hup i hi).2 k (List.mem_toFinset.mp hkU)).1
          rw [not_or] at hkn
          rw [hc k hkN, if_neg hkn.1, if_neg hkn.2]
        rw [hrest, add_zero]
        symm
        refine Finset.sum_bij
          (fun k hk => (⟨certElem E k, certElem_mem hv
            ((hup i hi).2 k (List.mem_toFinset.mp (Finset.mem_filter.mp hk).1)).1⟩ :
              Factorization n)) ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨hkU', hkt⟩ := Finset.mem_filter.mp hk
          have hkU := List.mem_toFinset.mp hkU'
          have hkN := ((hup i hi).2 k hkU).1
          obtain ⟨h1, h2⟩ := (certValid_lt_iff hv hi hkN).mpr hkU
          refine (mem_strictIntervalAbove z V _).mpr
            ⟨lt_of_le_of_ne (show Refines z.val (certElem E k) by rw [hz]; exact h1) ?_, ?_⟩
          · intro he; apply h2; rw [← hz, he]
          · show Refines (certElem E k) V.val
            rw [hV]
            rcases hkt with rfl | hkt
            · exact refines_refl _
            · exact ((certValid_lt_iff hv hkN ht).mpr hkt).1
        · intro a ha b hb hab
          have haN := ((hup i hi).2 a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)).1
          have hbN := ((hup i hi).2 b (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)).1
          exact hinj a haN b hbN (congrArg Subtype.val hab)
        · intro w hw
          have hw' := (mem_strictIntervalAbove z V w).mp hw
          obtain ⟨k, hk, hkw⟩ := (hupset i hi w.val w.property).mp
            ⟨by rw [← hz]; exact hw'.1.le,
              by rw [← hz]; exact fun he => hw'.1.ne (Subtype.ext he),
              by
                have h3 := hw'.2
                have hkT : Refines V.val (certElem E tG) := by
                  rcases hv.2.2.2.2.2.2.2.1 t ht with rfl | htG
                  · rw [hV]; exact refines_refl _
                  · rw [hV]
                    exact ((certValid_upset hv t ht _ (certElem_mem hv hv.1)).mpr
                      ⟨tG, htG, rfl⟩).1
                exact refines_trans h3 hkT⟩
          have hkN := ((hup i hi).2 k hk).1
          refine ⟨k, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk, ?_⟩, Subtype.ext hkw⟩
          by_cases hkt : k = t
          · exact Or.inl hkt
          · right
            apply (certValid_lt_iff hv hkN ht).mp
            refine ⟨by rw [hkw, ← hV]; exact hw'.2, fun he => hkt (hinj k hkN t ht ?_)⟩
            exact he
        · intro k hk
          have hkU := List.mem_toFinset.mp (Finset.mem_filter.mp hk).1
          have hkN := ((hup i hi).2 k hkU).1
          obtain ⟨h1, h2⟩ := (certValid_lt_iff hv hi hkN).mpr hkU
          have hcl := refines_card_lt (certElem_mem hv hkN) h2 h1
          rw [certElem_card, certElem_card] at hcl
          exact (ih _ (by omega) k hkN rfl _ rfl).symm
      · rw [hc i hi, if_neg hit, if_neg htU]
        apply intervalMoebius_eq_zero_of_not_le
        intro hle
        apply htU
        apply (certValid_lt_iff hv hi ht).mp
        refine ⟨by rw [← hz, ← hV]; exact hle, fun he => hit (hinj i hi t ht he)⟩
  intro i hi z hz
  exact key _ i hi rfl z hz

/-- Expand a column given by its values at the elements below `t` (in index order) to a
dense list, using the up-set masks. -/
def expandAux (t : ℕ) : ℕ → List ℕ → List ℤ → List ℤ
  | _, [], _ => []
  | i, m :: ms, sp =>
    if i = t ∨ m.testBit t = true then sp.headD 0 :: expandAux t (i + 1) ms sp.tail
    else 0 :: expandAux t (i + 1) ms sp

/-- The dense column of `t` from its sparse values. -/
def expandCol (masks : List ℕ) (t : ℕ) (sp : List ℤ) : List ℤ := expandAux t 0 masks sp

/-- The fast form of one column, with its sign condition. -/
def ColCheck (E : List (List ℕ)) (masks : List ℕ) (t : ℕ) (col : List ℤ) : Prop :=
  col.length = E.length ∧ ∀ i < E.length,
    col.getD i 0 = (if i = t then 1 else if (masks.getD i 0).testBit t = true then
      -sumMasked (masks.getD i 0) col else 0) ∧
    0 ≤ (-1 : ℤ) ^ ((E.getD i []).length - (E.getD t []).length) * col.getD i 0

instance (E : List (List ℕ)) (masks : List ℕ) (t : ℕ) (col : List ℤ) :
    Decidable (ColCheck E masks t col) := by
  unfold ColCheck; infer_instance

lemma colValid_of_colCheck {E : List (List ℕ)} {masks : List ℕ} {t : ℕ} {col : List ℤ}
    (ht : t < E.length) (h : ColCheck E masks t col) :
    ColValid E.length t (fastU E.length masks) col := by
  intro i hi
  rw [(h.2 i hi).1, fastU_getD, sumMasked_eq, h.1]
  by_cases hit : i = t
  · simp [hit]
  · rw [if_neg hit, if_neg hit]
    have hm : t ∈ maskList E.length (masks.getD i 0) ↔ (masks.getD i 0).testBit t = true := by
      rw [mem_maskList]; exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
    by_cases hb : (masks.getD i 0).testBit t = true
    · rw [if_pos hb, if_pos (hm.mpr hb)]
    · rw [if_neg hb, if_neg (fun h => hb (hm.mp h))]

/-- Interval sign alternation from a whole-poset certificate and checked Möbius columns. -/
theorem intervalAlternating_of_columns {n : ℕ} {E : List (List ℕ)}
    {CT : List (List (ℕ × ℕ × ℕ))} {masks : List ℕ} {M : List ℤ} {tG b : ℕ}
    (hf : CertFast n E CT masks M tG) (hb : b < E.length)
    (hbot : ∀ z : Factorization n, Refines (certElem E b) z.val)
    (htop : ∀ z : Factorization n, Refines z.val (certElem E tG)) (col : ℕ → List ℤ)
    (hcols : ∀ t < E.length, ColCheck E masks t (col t)) :
    IntervalAlternating n := by
  have hv := certFast_valid hf
  intro x y hxy
  obtain ⟨t, ht, hyt⟩ := certValid_index hv hb y (hbot y) (htop y)
  obtain ⟨i, hi, hxi⟩ := certValid_index hv hb x (hbot x) (htop x)
  have hmu := colValid_moebius hv ht (colValid_of_colCheck ht (hcols t ht)) y hyt i hi x hxi
  have hs := ((hcols t ht).2 i hi).2
  rw [hmu, hxi, hyt, certElem_card, certElem_card]
  exact hs

/-- A factorization consisting of primes refines every factorization. -/
lemma refines_of_all_prime {n : ℕ} (hn : 0 < n) (s : Multiset ℕ) (hs : s ∈ factorizations n)
    (hp : ∀ p ∈ s, p.Prime) (z : Factorization n) : Refines s z.val := by
  have h := factorizationBottom_le hn z
  rw [← factorization_eq_bottom_of_primes hn ⟨s, hs⟩ hp] at h
  exact h
/-! Certificate `a20`:  (178 elements). -/

def a20E0 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 8, 8, 8, 8, 8],
   [2, 2, 2, 2, 2, 8, 8, 8, 64],
   [2, 2, 2, 2, 2, 8, 8, 512],
   [2, 2, 2, 2, 2, 8, 64, 64],
   [2, 2, 2, 2, 2, 8, 4096],
   [2, 2, 2, 2, 2, 64, 512],
   [2, 2, 2, 2, 8, 8, 8, 8, 16],
   [2, 2, 2, 2, 8, 8, 8, 128],
   [2, 2, 2, 2, 8, 8, 16, 64],
   [2, 2, 2, 2, 8, 8, 1024],
   [2, 2, 2, 2, 8, 16, 512],
   [2, 2, 2, 2, 8, 64, 128],
   [2, 2, 2, 2, 16, 64, 64],
   [2, 2, 2, 2, 16, 4096],
   [2, 2, 2, 2, 64, 1024],
   [2, 2, 2, 2, 128, 512],
   [2, 2, 2, 4, 8, 8, 8, 8, 8],
   [2, 2, 2, 4, 8, 8, 8, 64],
   [2, 2, 2, 4, 8, 8, 512],
   [2, 2, 2, 4, 8, 64, 64],
   [2, 2, 2, 4, 8, 4096],
   [2, 2, 2, 4, 64, 512],
   [2, 2, 2, 8, 8, 8, 8, 32],
   [2, 2, 2, 8, 8, 8, 16, 16],
   [2, 2, 2, 8, 8, 8, 256],
   [2, 2, 2, 8, 8, 16, 128],
   [2, 2, 2, 8, 8, 32, 64],
   [2, 2, 2, 8, 8, 2048],
   [2, 2, 2, 8, 16, 16, 64],
   [2, 2, 2, 8, 16, 1024],
   [2, 2, 2, 8, 32, 512],
   [2, 2, 2, 8, 64, 256],
   [2, 2, 2, 8, 128, 128],
   [2, 2, 2, 16, 16, 512],
   [2, 2, 2, 16, 64, 128],
   [2, 2, 2, 32, 64, 64],
   [2, 2, 2, 32, 4096],
   [2, 2, 2, 64, 2048],
   [2, 2, 2, 128, 1024],
   [2, 2, 2, 256, 512],
   [2, 2, 4, 8, 8, 8, 8, 16],
   [2, 2, 4, 8, 8, 8, 128],
   [2, 2, 4, 8, 8, 16, 64],
   [2, 2, 4, 8, 8, 1024],
   [2, 2, 4, 8, 16, 512],
   [2, 2, 4, 8, 64, 128],
   [2, 2, 4, 16, 64, 64],
   [2, 2, 4, 16, 4096],
   [2, 2, 4, 64, 1024],
   [2, 2, 4, 128, 512],
   [2, 2, 8, 8, 8, 8, 8, 8],
   [2, 2, 8, 8, 8, 8, 64],
   [2, 2, 8, 8, 8, 16, 32],
   [2, 2, 8, 8, 8, 512],
   [2, 2, 8, 8, 16, 16, 16],
   [2, 2, 8, 8, 16, 256],
   [2, 2, 8, 8, 32, 128],
   [2, 2, 8, 8, 64, 64],
   [2, 2, 8, 8, 4096],
   [2, 2, 8, 16, 16, 128],
   [2, 2, 8, 16, 32, 64],
   [2, 2, 8, 16, 2048],
   [2, 2, 8, 32, 1024],
   [2, 2, 8, 64, 512]]

def a20E1 : List (List ℕ) :=
  [[2, 2, 8, 128, 256],
   [2, 2, 16, 16, 16, 64],
   [2, 2, 16, 16, 1024],
   [2, 2, 16, 64, 256],
   [2, 2, 16, 128, 128],
   [2, 2, 32, 64, 128],
   [2, 2, 64, 64, 64],
   [2, 2, 64, 4096],
   [2, 2, 128, 2048],
   [2, 2, 256, 1024],
   [2, 4, 4, 8, 8, 8, 8, 8],
   [2, 4, 4, 8, 8, 8, 64],
   [2, 4, 4, 8, 8, 512],
   [2, 4, 4, 8, 64, 64],
   [2, 4, 4, 8, 4096],
   [2, 4, 4, 64, 512],
   [2, 4, 8, 8, 8, 8, 32],
   [2, 4, 8, 8, 8, 16, 16],
   [2, 4, 8, 8, 8, 256],
   [2, 4, 8, 8, 16, 128],
   [2, 4, 8, 8, 32, 64],
   [2, 4, 8, 8, 2048],
   [2, 4, 8, 16, 16, 64],
   [2, 4, 8, 16, 1024],
   [2, 4, 8, 32, 512],
   [2, 4, 8, 64, 256],
   [2, 4, 8, 128, 128],
   [2, 4, 16, 16, 512],
   [2, 4, 16, 64, 128],
   [2, 4, 32, 64, 64],
   [2, 4, 32, 4096],
   [2, 4, 64, 2048],
   [2, 4, 128, 1024],
   [2, 4, 256, 512],
   [2, 8, 8, 8, 8, 8, 16],
   [2, 8, 8, 8, 8, 128],
   [2, 8, 8, 8, 16, 64],
   [2, 8, 8, 8, 32, 32],
   [2, 8, 8, 16, 16, 32],
   [2, 8, 8, 16, 512],
   [2, 8, 8, 32, 256],
   [2, 8, 8, 64, 128],
   [2, 8, 16, 16, 16, 16],
   [2, 8, 16, 16, 256],
   [2, 8, 16, 32, 128],
   [2, 8, 16, 64, 64],
   [2, 8, 16, 4096],
   [2, 8, 32, 32, 64],
   [2, 8, 32, 2048],
   [2, 8, 128, 512],
   [2, 8, 256, 256],
   [2, 16, 16, 16, 128],
   [2, 16, 16, 32, 64],
   [2, 16, 16, 2048],
   [2, 16, 128, 256],
   [2, 32, 64, 256],
   [2, 32, 128, 128],
   [2, 64, 64, 128],
   [2, 128, 4096],
   [2, 256, 2048],
   [4, 4, 8, 8, 8, 8, 16],
   [4, 4, 8, 8, 8, 128],
   [4, 4, 8, 8, 16, 64],
   [4, 4, 8, 8, 1024]]

def a20E2 : List (List ℕ) :=
  [[4, 4, 8, 16, 512],
   [4, 4, 8, 64, 128],
   [4, 4, 16, 64, 64],
   [4, 4, 16, 4096],
   [4, 4, 64, 1024],
   [4, 8, 8, 8, 8, 8, 8],
   [4, 8, 8, 8, 8, 64],
   [4, 8, 8, 8, 16, 32],
   [4, 8, 8, 8, 512],
   [4, 8, 8, 16, 16, 16],
   [4, 8, 8, 16, 256],
   [4, 8, 8, 32, 128],
   [4, 8, 8, 64, 64],
   [4, 8, 8, 4096],
   [4, 8, 16, 16, 128],
   [4, 8, 16, 32, 64],
   [4, 8, 32, 1024],
   [4, 8, 64, 512],
   [4, 8, 128, 256],
   [4, 16, 16, 16, 64],
   [4, 16, 16, 1024],
   [4, 16, 64, 256],
   [4, 32, 64, 128],
   [4, 64, 64, 64],
   [4, 64, 4096],
   [4, 256, 1024],
   [8, 8, 8, 8, 8, 32],
   [8, 8, 8, 8, 16, 16],
   [8, 8, 8, 8, 256],
   [8, 8, 8, 32, 64],
   [8, 8, 16, 16, 64],
   [8, 8, 16, 32, 32],
   [8, 8, 32, 512],
   [8, 8, 64, 256],
   [8, 16, 16, 16, 32],
   [8, 16, 16, 512],
   [8, 16, 32, 256],
   [8, 32, 32, 128],
   [8, 32, 64, 64],
   [8, 32, 4096],
   [8, 256, 512],
   [16, 16, 16, 16, 16],
   [16, 16, 16, 256],
   [16, 16, 32, 128],
   [16, 16, 64, 64],
   [16, 16, 4096],
   [16, 256, 256],
   [32, 128, 256],
   [64, 64, 256],
   [256, 4096]]

def a20E : List (List ℕ) :=
  a20E0 ++ a20E1 ++ a20E2

def a20T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 8, 8), (6, 2, 8), (16, 2, 2)],
   [(2, 8, 64), (3, 8, 8), (7, 2, 64), (8, 2, 8), (17, 2, 2)],
   [(4, 8, 512), (5, 8, 8), (9, 2, 512), (10, 2, 8), (18, 2, 2)],
   [(4, 64, 64), (5, 8, 64), (11, 2, 64), (12, 2, 8), (19, 2, 2)],
   [(13, 2, 8), (20, 2, 2)],
   [(14, 2, 512), (15, 2, 64), (21, 2, 2)],
   [(7, 8, 16), (8, 8, 8), (22, 2, 16), (23, 2, 8), (40, 2, 2)],
   [(9, 8, 128), (11, 8, 8), (24, 2, 128), (25, 2, 8), (41, 2, 2)],
   [(9, 16, 64), (10, 8, 64), (11, 8, 16), (12, 8, 8), (25, 2, 64), (26, 2, 16), (28, 2, 8), (42, 2, 2)],
   [(14, 8, 8), (27, 2, 1024), (29, 2, 8), (43, 2, 2)],
   [(13, 8, 512), (15, 8, 16), (29, 2, 512), (30, 2, 16), (33, 2, 8), (44, 2, 2)],
   [(14, 8, 128), (15, 8, 64), (31, 2, 128), (32, 2, 64), (34, 2, 8), (45, 2, 2)],
   [(13, 64, 64), (14, 16, 64), (34, 2, 64), (35, 2, 16), (46, 2, 2)],
   [(36, 2, 16), (47, 2, 2)],
   [(37, 2, 1024), (38, 2, 64), (48, 2, 2)],
   [(38, 2, 512), (39, 2, 128), (49, 2, 2)],
   [(17, 8, 8), (22, 4, 8), (40, 2, 8), (50, 2, 4), (74, 2, 2)],
   [(18, 8, 64), (19, 8, 8), (24, 4, 64), (26, 4, 8), (41, 2, 64), (42, 2, 8), (51, 2, 4), (75, 2, 2)],
   [(20, 8, 512), (21, 8, 8), (27, 4, 512), (30, 4, 8), (43, 2, 512), (44, 2, 8), (53, 2, 4), (76, 2, 2)],
   [(20, 64, 64), (21, 8, 64), (31, 4, 64), (35, 4, 8), (45, 2, 64), (46, 2, 8), (57, 2, 4), (77, 2, 2)],
   [(36, 4, 8), (47, 2, 8), (58, 2, 4), (78, 2, 2)],
   [(37, 4, 512), (39, 4, 64), (48, 2, 512), (49, 2, 64), (63, 2, 4), (79, 2, 2)],
   [(24, 8, 32), (26, 8, 8), (51, 2, 32), (52, 2, 8), (80, 2, 2)],
   [(24, 16, 16), (25, 8, 16), (28, 8, 8), (52, 2, 16), (54, 2, 8), (81, 2, 2)],
   [(27, 8, 256), (31, 8, 8), (53, 2, 256), (55, 2, 8), (82, 2, 2)],
   [(27, 16, 128), (29, 8, 128), (32, 8, 16), (34, 8, 8), (55, 2, 128), (56, 2, 16), (59, 2, 8), (83, 2, 2)],
   [(27, 32, 64), (30, 8, 64), (31, 8, 32), (35, 8, 8), (56, 2, 64), (57, 2, 32), (60, 2, 8), (84, 2, 2)],
   [(37, 8, 8), (58, 2, 2048), (61, 2, 8), (85, 2, 2)],
   [(29, 16, 64), (31, 16, 16), (33, 8, 64), (34, 8, 16), (59, 2, 64), (60, 2, 16), (65, 2, 8), (86, 2, 2)],
   [(38, 8, 16), (61, 2, 1024), (62, 2, 16), (66, 2, 8), (87, 2, 2)],
   [(36, 8, 512), (39, 8, 32), (62, 2, 512), (63, 2, 32), (88, 2, 2)],
   [(37, 8, 256), (39, 8, 64), (63, 2, 256), (64, 2, 64), (67, 2, 8), (89, 2, 2)],
   [(38, 8, 128), (64, 2, 128), (68, 2, 8), (90, 2, 2)],
   [(39, 16, 16), (66, 2, 512), (91, 2, 2)],
   [(37, 16, 128), (38, 16, 64), (67, 2, 128), (68, 2, 64), (69, 2, 16), (92, 2, 2)],
   [(36, 64, 64), (37, 32, 64), (69, 2, 64), (70, 2, 32), (93, 2, 2)],
   [(71, 2, 32), (94, 2, 2)],
   [(71, 2, 2048), (72, 2, 64), (95, 2, 2)],
   [(72, 2, 1024), (73, 2, 128), (96, 2, 2)],
   [(73, 2, 512), (97, 2, 2)],
   [(41, 8, 16), (42, 8, 8), (51, 4, 16), (52, 4, 8), (80, 2, 16), (81, 2, 8), (98, 2, 4), (124, 2, 2)],
   [(43, 8, 128), (45, 8, 8), (53, 4, 128), (56, 4, 8), (82, 2, 128), (83, 2, 8), (99, 2, 4), (125, 2, 2)],
   [(43, 16, 64), (44, 8, 64), (45, 8, 16), (46, 8, 8), (55, 4, 64), (57, 4, 16), (60, 4, 8), (83, 2, 64), (84, 2, 16), (86, 2, 8), (100, 2, 4), (126, 2, 2)],
   [(48, 8, 8), (58, 4, 1024), (62, 4, 8), (85, 2, 1024), (87, 2, 8), (127, 2, 2)],
   [(47, 8, 512), (49, 8, 16), (61, 4, 512), (63, 4, 16), (87, 2, 512), (88, 2, 16), (91, 2, 8), (103, 2, 4), (128, 2, 2)],
   [(48, 8, 128), (49, 8, 64), (63, 4, 128), (64, 4, 64), (69, 4, 8), (89, 2, 128), (90, 2, 64), (92, 2, 8), (105, 2, 4), (129, 2, 2)],
   [(47, 64, 64), (48, 16, 64), (67, 4, 64), (70, 4, 16), (92, 2, 64), (93, 2, 16), (109, 2, 4), (130, 2, 2)],
   [(71, 4, 16), (94, 2, 16), (110, 2, 4), (131, 2, 2)],
   [(71, 4, 1024), (73, 4, 64), (95, 2, 1024), (96, 2, 64), (132, 2, 2)],
   [(72, 4, 512), (96, 2, 512), (97, 2, 128), (113, 2, 4)],
   [(51, 8, 8), (98, 2, 8), (133, 2, 2)],
   [(53, 8, 64), (57, 8, 8), (99, 2, 64), (100, 2, 8), (134, 2, 2)],
   [(53, 16, 32), (55, 8, 32), (56, 8, 16), (60, 8, 8), (100, 2, 32), (101, 2, 16), (102, 2, 8), (135, 2, 2)],
   [(58, 8, 512), (63, 8, 8), (103, 2, 8), (136, 2, 2)],
   [(55, 16, 16), (59, 8, 16), (65, 8, 8), (102, 2, 16), (106, 2, 8), (137, 2, 2)],
   [(58, 16, 256), (61, 8, 256), (64, 8, 16), (67, 8, 8), (103, 2, 256), (104, 2, 16), (107, 2, 8), (138, 2, 2)],
   [(58, 32, 128), (62, 8, 128), (64, 8, 32), (69, 8, 8), (104, 2, 128), (105, 2, 32), (108, 2, 8), (139, 2, 2)],
   [(58, 64, 64), (63, 8, 64), (70, 8, 8), (105, 2, 64), (109, 2, 8), (140, 2, 2)],
   [(71, 8, 8), (110, 2, 8), (141, 2, 2)],
   [(61, 16, 128), (64, 16, 16), (66, 8, 128), (68, 8, 16), (107, 2, 128), (108, 2, 16), (115, 2, 8), (142, 2, 2)],
   [(61, 32, 64), (62, 16, 64), (63, 16, 32), (67, 8, 32), (69, 8, 16), (108, 2, 64), (109, 2, 32), (111, 2, 16), (116, 2, 8), (143, 2, 2)],
   [(72, 8, 16), (110, 2, 2048), (112, 2, 16), (117, 2, 8)],
   [(73, 8, 32), (112, 2, 1024), (144, 2, 2)],
   [(71, 8, 512), (113, 2, 64), (145, 2, 2)]]

def a20T1 : List (List (ℕ × ℕ × ℕ)) :=
  [[(72, 8, 256), (73, 8, 128), (113, 2, 256), (114, 2, 128), (118, 2, 8), (146, 2, 2)],
   [(66, 16, 64), (67, 16, 16), (115, 2, 64), (116, 2, 16), (147, 2, 2)],
   [(73, 16, 16), (117, 2, 1024), (148, 2, 2)],
   [(71, 16, 256), (73, 16, 64), (118, 2, 64), (119, 2, 16), (149, 2, 2)],
   [(72, 16, 128), (118, 2, 128), (120, 2, 16)],
   [(71, 32, 128), (72, 32, 64), (119, 2, 128), (120, 2, 64), (121, 2, 32), (150, 2, 2)],
   [(71, 64, 64), (121, 2, 64), (151, 2, 2)],
   [(122, 2, 64), (152, 2, 2)],
   [(122, 2, 2048), (123, 2, 128)],
   [(123, 2, 1024), (153, 2, 2)],
   [(75, 8, 8), (80, 4, 8), (98, 4, 4), (124, 2, 8), (133, 2, 4)],
   [(76, 8, 64), (77, 8, 8), (82, 4, 64), (84, 4, 8), (100, 4, 4), (125, 2, 64), (126, 2, 8), (134, 2, 4)],
   [(78, 8, 512), (79, 8, 8), (85, 4, 512), (88, 4, 8), (103, 4, 4), (127, 2, 512), (128, 2, 8), (136, 2, 4)],
   [(78, 64, 64), (79, 8, 64), (89, 4, 64), (93, 4, 8), (109, 4, 4), (129, 2, 64), (130, 2, 8), (140, 2, 4)],
   [(94, 4, 8), (110, 4, 4), (131, 2, 8), (141, 2, 4)],
   [(95, 4, 512), (97, 4, 64), (132, 2, 512), (145, 2, 4)],
   [(82, 8, 32), (84, 8, 8), (99, 4, 32), (101, 4, 8), (134, 2, 32), (135, 2, 8), (154, 2, 4)],
   [(82, 16, 16), (83, 8, 16), (86, 8, 8), (100, 4, 16), (102, 4, 8), (135, 2, 16), (137, 2, 8), (155, 2, 4)],
   [(85, 8, 256), (89, 8, 8), (104, 4, 8), (136, 2, 256), (138, 2, 8), (156, 2, 4)],
   [(85, 16, 128), (87, 8, 128), (90, 8, 16), (92, 8, 8), (103, 4, 128), (105, 4, 16), (108, 4, 8), (138, 2, 128), (139, 2, 16), (142, 2, 8)],
   [(85, 32, 64), (88, 8, 64), (89, 8, 32), (93, 8, 8), (104, 4, 64), (105, 4, 32), (111, 4, 8), (139, 2, 64), (140, 2, 32), (143, 2, 8), (157, 2, 4)],
   [(95, 8, 8), (112, 4, 8), (141, 2, 2048)],
   [(87, 16, 64), (89, 16, 16), (91, 8, 64), (92, 8, 16), (107, 4, 64), (109, 4, 16), (116, 4, 8), (142, 2, 64), (143, 2, 16), (147, 2, 8), (158, 2, 4)],
   [(96, 8, 16), (110, 4, 1024), (144, 2, 16), (148, 2, 8)],
   [(94, 8, 512), (97, 8, 32), (112, 4, 512), (113, 4, 32), (144, 2, 512), (145, 2, 32), (160, 2, 4)],
   [(95, 8, 256), (97, 8, 64), (114, 4, 64), (119, 4, 8), (145, 2, 256), (146, 2, 64), (149, 2, 8), (161, 2, 4)],
   [(96, 8, 128), (113, 4, 128), (120, 4, 8), (146, 2, 128)],
   [(97, 16, 16), (117, 4, 512), (148, 2, 512), (163, 2, 4)],
   [(95, 16, 128), (96, 16, 64), (118, 4, 64), (121, 4, 16), (149, 2, 128), (150, 2, 16)],
   [(94, 64, 64), (95, 32, 64), (119, 4, 64), (121, 4, 32), (150, 2, 64), (151, 2, 32), (166, 2, 4)],
   [(122, 4, 32), (152, 2, 32), (167, 2, 4)],
   [(123, 4, 64), (152, 2, 2048)],
   [(122, 4, 1024), (153, 2, 128)],
   [(123, 4, 512), (153, 2, 512), (168, 2, 4)],
   [(99, 8, 16), (100, 8, 8), (154, 2, 16), (155, 2, 8)],
   [(105, 8, 8), (156, 2, 128)],
   [(103, 8, 64), (105, 8, 16), (109, 8, 8), (157, 2, 16), (158, 2, 8)],
   [(104, 8, 32), (111, 8, 8), (157, 2, 32), (159, 2, 8)],
   [(103, 16, 32), (104, 16, 16), (107, 8, 32), (108, 8, 16), (116, 8, 8), (158, 2, 32), (159, 2, 16), (162, 2, 8)],
   [(110, 8, 512), (113, 8, 16), (160, 2, 16), (163, 2, 8)],
   [(112, 8, 256), (114, 8, 32), (119, 8, 8), (160, 2, 256), (161, 2, 32), (164, 2, 8)],
   [(113, 8, 64), (121, 8, 8), (161, 2, 128)],
   [(107, 16, 16), (115, 8, 16), (162, 2, 16), (169, 2, 8)],
   [(110, 16, 256), (114, 16, 16), (117, 8, 256), (118, 8, 16), (163, 2, 256), (164, 2, 16), (170, 2, 8)],
   [(110, 32, 128), (112, 16, 128), (113, 16, 32), (118, 8, 32), (120, 8, 16), (164, 2, 128), (165, 2, 16), (171, 2, 8)],
   [(110, 64, 64), (121, 8, 16), (166, 2, 16), (172, 2, 8)],
   [(122, 8, 16), (167, 2, 16), (173, 2, 8)],
   [(112, 32, 64), (119, 8, 32), (165, 2, 64), (166, 2, 32)],
   [(123, 8, 32), (167, 2, 2048)],
   [(122, 8, 512), (168, 2, 128)],
   [(123, 8, 256), (168, 2, 256), (174, 2, 8)],
   [(117, 16, 128), (118, 16, 16), (170, 2, 128), (171, 2, 16)],
   [(117, 32, 64), (119, 16, 16), (171, 2, 64), (172, 2, 32)],
   [(123, 16, 16), (173, 2, 2048)],
   [(122, 16, 256), (123, 16, 128), (174, 2, 128), (175, 2, 16)],
   [(123, 32, 64), (175, 2, 64), (176, 2, 32)],
   [(122, 32, 128), (175, 2, 128)],
   [(122, 64, 64), (176, 2, 128)],
   [(177, 2, 128)],
   [(177, 2, 2048)],
   [(125, 8, 16), (126, 8, 8), (134, 4, 16), (135, 4, 8), (155, 4, 4)],
   [(127, 8, 128), (129, 8, 8), (136, 4, 128), (139, 4, 8)],
   [(127, 16, 64), (128, 8, 64), (129, 8, 16), (130, 8, 8), (138, 4, 64), (140, 4, 16), (143, 4, 8), (158, 4, 4)],
   [(132, 8, 8), (141, 4, 1024), (144, 4, 8)]]

def a20T2 : List (List (ℕ × ℕ × ℕ)) :=
  [[(131, 8, 512), (145, 4, 16), (163, 4, 4)],
   [(132, 8, 128), (145, 4, 128), (146, 4, 64), (150, 4, 8)],
   [(131, 64, 64), (132, 16, 64), (149, 4, 64), (151, 4, 16), (172, 4, 4)],
   [(152, 4, 16), (173, 4, 4)],
   [(152, 4, 1024), (153, 4, 64)],
   [(134, 8, 8), (154, 4, 8)],
   [(136, 8, 64), (140, 8, 8), (156, 4, 64), (157, 4, 8)],
   [(136, 16, 32), (138, 8, 32), (139, 8, 16), (143, 8, 8), (157, 4, 16), (159, 4, 8)],
   [(141, 8, 512), (145, 8, 8), (160, 4, 8)],
   [(138, 16, 16), (142, 8, 16), (147, 8, 8), (158, 4, 16), (162, 4, 8)],
   [(141, 16, 256), (146, 8, 16), (149, 8, 8), (161, 4, 16), (164, 4, 8)],
   [(141, 32, 128), (144, 8, 128), (146, 8, 32), (150, 8, 8), (160, 4, 128), (165, 4, 8)],
   [(141, 64, 64), (145, 8, 64), (151, 8, 8), (161, 4, 64), (166, 4, 8)],
   [(152, 8, 8), (167, 4, 8)],
   [(146, 16, 16), (148, 8, 128), (163, 4, 128), (171, 4, 8)],
   [(144, 16, 64), (145, 16, 32), (149, 8, 32), (150, 8, 16), (164, 4, 64), (166, 4, 16)],
   [(153, 8, 32), (167, 4, 1024)],
   [(152, 8, 512), (168, 4, 64)],
   [(153, 8, 128), (168, 4, 128), (175, 4, 8)],
   [(148, 16, 64), (149, 16, 16), (170, 4, 64), (172, 4, 16)],
   [(153, 16, 16), (173, 4, 1024)],
   [(152, 16, 256), (153, 16, 64), (174, 4, 64), (176, 4, 16)],
   [(152, 32, 128), (175, 4, 64)],
   [(152, 64, 64), (176, 4, 64)],
   [(177, 4, 64)],
   [(177, 4, 1024)],
   [(156, 8, 32), (157, 8, 8)],
   [(156, 16, 16), (158, 8, 8)],
   [(161, 8, 8)],
   [(160, 8, 64), (161, 8, 32), (166, 8, 8)],
   [(161, 16, 16), (163, 8, 64), (172, 8, 8)],
   [(160, 16, 32), (164, 8, 32), (165, 8, 16)],
   [(167, 8, 512), (168, 8, 32)],
   [(168, 8, 64), (176, 8, 8)],
   [(163, 16, 32), (164, 16, 16), (170, 8, 32), (171, 8, 16)],
   [(168, 16, 16), (173, 8, 512)],
   [(167, 16, 256), (168, 16, 32), (174, 8, 32), (175, 8, 16)],
   [(167, 32, 128), (175, 8, 32)],
   [(167, 64, 64), (176, 8, 32)],
   [(177, 8, 32)],
   [(177, 8, 512)],
   [(170, 16, 16)],
   [(173, 16, 256), (174, 16, 16)],
   [(173, 32, 128), (175, 16, 16)],
   [(173, 64, 64), (176, 16, 16)],
   [(177, 16, 16)],
   [(177, 16, 256)],
   [(177, 32, 128)],
   [(177, 64, 64)],
   []]

def a20T : List (List (ℕ × ℕ × ℕ)) :=
  a20T0 ++ a20T1 ++ a20T2

def a20K0 : List ℕ :=
  [0x3fffffffffffffffffffffffffffffffffffffffffffe,
   0x3fdfb73fffd5feffffb9bfffcfbffffabfeffff3effbc,
   0x22189031321198c234083c9a0d384e42398f26834e630,
   0x3f1c203e6301e0fc66203f600e3f98603e0fd8038f830,
   0x220800100200804004000400040800400801000102000,
   0x20100030200100c02000380008380800300e00020c000,
   0x3ffffffffffdfffffffffffff03fffffbffffffc0ff80,
   0x3edbb13776d12afef5b8b96ac03bdeda32ae5ab00ca00,
   0x3fdfb63fffc1fcffffb93fff803ffff83fcfffe00fe00,
   0x22080031120108c21400180a003846401086028004000,
   0x22189031300090c23408349800384e00290d26000a000,
   0x3c102036600120fc60203960003b9800320e58000c000,
   0x3f0c003e0001c0fc06001f00003f80001c07c00006000,
   0x220800100000804004000400000800000801000000000,
   0x20000030000100c000001800003800001006000000000,
   0x20100020000000c02000300000300000200c000000000,
   0x3fdfffffffffffff7fbffffffffe9f7bfffb8cd7e0000,
   0x3fdfb73fffd5feff7fb9bfffcfbe9f7abfeb8cd3c0000,
   0x22189031321198c234083c9a0d380e42398b048300000,
   0x3f1c203e6301e0fc66203f600e3e98603e0b880300000,
   0x220800100200804004000400040800400801000000000,
   0x20100030200100c02000380008380800300a000000000,
   0x3fdfff7e7bdc00ff7fbfae33503e9f7b800b8cd000000,
   0x3fffffb7fef800ffffff39eee03bffdf000e7bb000000,
   0x3e59b132625000ce7498282240389a4a000a088000000,
   0x3edbb03756c000fef5b8194a803bd6d80006528000000,
   0x3f9f323e7b8000ff7f302e33003e9f70000b8c8000000,
   0x22080010020000c214000802001802400002000000000,
   0x3fdfa437fc0000ffff8039ac003bff80000e6a0000000,
   0x22080021100000c214001008003046000004000000000,
   0x20181030300000c03000241000280c000009000000000,
   0x3c102032600000cc6000282000389800000a000000000,
   0x2c100020400000d460001040003110000004000000000,
   0x221080210000008200002080002040000008000000000,
   0x3c000036000000fc00001900003b80000006000000000,
   0x380c001c000000f800000e00001e00000003000000000,
   0x200800100000004000000400000800000000000000000,
   0x20000010000000c000000800001800000000000000000,
   0x20000020000000c000001000003000000000000000000,
   0x201000200000008000002000002000000000000000000,
   0x3fdffffffffdffff7fbffffff03e9f7bbfe0000000000,
   0x3e9bb13776d12afc7538b96ac03a1c523280000000000,
   0x3fdfb63fffc1fcff7fb93fff803e9f683f80000000000,
   0x22080031120108c01400180a002804401000000000000,
   0x22189031300090c23408349800180a002800000000000,
   0x3c102036600120fc60203960003a18003000000000000,
   0x3f0c003e0001c0ec06001f00002c80001800000000000,
   0x220800100000804004000400000800000000000000000,
   0x20000030000100c000001800002800000000000000000,
   0x20100020000000c020003000001000000000000000000,
   0x331cb7d8231600602629c000000c08628000000000000,
   0x331cb7182314006026298000000c08620000000000000,
   0x3fdffe367ad800ff7fbf0000003a9f5a0000000000000,
   0x221890102210004024080000000808400000000000000,
   0x3ffbfc33c66000dff5dc00000039f2c80000000000000,
   0x3e59b032424000ce74980000003892400000000000000,
   0x3e9b3034528000fc75300000003a14400000000000000,
   0x331c20182300006026200000000c08400000000000000,
   0x220800100200004004000000000800000000000000000,
   0x2edb8021440000d6f5800000003152000000000000000,
   0x3f9f0036380000ff3f000000003a8e000000000000000,
   0x22080000000000c214000000001000000000000000000,
   0x200800201000008010000000002000000000000000000,
   0x201000102000004020000000000800000000000000000]

def a20K1 : List ℕ :=
  [0x2c100020400000c460000000003000000000000000000,
   0x3fc00033800000cf800000000028c0000000000000000,
   0x220000210000008200000000002000000000000000000,
   0x3c000032000000cc00000000002800000000000000000,
   0x2c000000000000d400000000001000000000000000000,
   0x38000014000000f800000000001800000000000000000,
   0x300000180000006000000000000800000000000000000,
   0x200000100000004000000000000000000000000000000,
   0x20000000000000c000000000000000000000000000000,
   0x200000200000008000000000000000000000000000000,
   0x3f1fbffe7bdfffe87e3bee335f8000000000000000000,
   0x3f1fb73e7bd5fee87e392e334f0000000000000000000,
   0x22189030321198c034082c120c0000000000000000000,
   0x3f1c203e6301e0e846002e200c0000000000000000000,
   0x220800100200804004000400000000000000000000000,
   0x201000302001008000002800000000000000000000000,
   0x3c1f3b7e7bdc00e87832ae33400000000000000000000,
   0x3fdfffb7fef800ff77bd39eec00000000000000000000,
   0x3c1931326250008850102822000000000000000000000,
   0x3e9bb03756c000f43528194a000000000000000000000,
   0x3c1f323e7b8000e878302e32000000000000000000000,
   0x200800100200008010000800000000000000000000000,
   0x3fdda437fc0000ef468039a8000000000000000000000,
   0x220800211000004004001000000000000000000000000,
   0x20181030300000c030002400000000000000000000000,
   0x3c1020326000008840002800000000000000000000000,
   0x281000204000005020001000000000000000000000000,
   0x221080210000008200002000000000000000000000000,
   0x3c000036000000e400001800000000000000000000000,
   0x380c001c000000e800000c00000000000000000000000,
   0x200800100000004000000000000000000000000000000,
   0x200000100000008000000000000000000000000000000,
   0x200000200000004000000000000000000000000000000,
   0x201000200000008000000000000000000000000000000,
   0x331cb7c00000006026298000000000000000000000000,
   0x301021000000006020200000000000000000000000000,
   0x331cb6000000006026280000000000000000000000000,
   0x3c1f3a000000008858100000000000000000000000000,
   0x3fdbfc00000000df75980000000000000000000000000,
   0x221890000000004024000000000000000000000000000,
   0x3c1930000000008850000000000000000000000000000,
   0x301020000000006020000000000000000000000000000,
   0x2ef9c000000000c6c4800000000000000000000000000,
   0x2e598000000000c644000000000000000000000000000,
   0x2e9b0000000000d434000000000000000000000000000,
   0x330c00000000006004000000000000000000000000000,
   0x220800000000004000000000000000000000000000000,
   0x380e00000000008810000000000000000000000000000,
   0x200800000000008000000000000000000000000000000,
   0x201000000000004000000000000000000000000000000,
   0x241000000000008000000000000000000000000000000,
   0x2ec00000000000c600000000000000000000000000000,
   0x3b8000000000008a00000000000000000000000000000,
   0x220000000000008000000000000000000000000000000,
   0x2c000000000000c000000000000000000000000000000,
   0x380000000000008000000000000000000000000000000,
   0x280000000000004000000000000000000000000000000,
   0x300000000000004000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x3f1fbfbe7bddfe0000000000000000000000000000000,
   0x281a10347291280000000000000000000000000000000,
   0x3f1da43e7b41f80000000000000000000000000000000,
   0x200800301201000000000000000000000000000000000]

def a20K2 : List ℕ :=
  [0x221080102000800000000000000000000000000000000,
   0x281000346001000000000000000000000000000000000,
   0x3700003a0001800000000000000000000000000000000,
   0x220000100000000000000000000000000000000000000,
   0x200000300000000000000000000000000000000000000,
   0x301c33582314000000000000000000000000000000000,
   0x301c33182310000000000000000000000000000000000,
   0x3c1f3a367ad0000000000000000000000000000000000,
   0x201810102200000000000000000000000000000000000,
   0x3fd9e433c640000000000000000000000000000000000,
   0x3c1920324200000000000000000000000000000000000,
   0x281a10345200000000000000000000000000000000000,
   0x301c20182200000000000000000000000000000000000,
   0x200800100000000000000000000000000000000000000,
   0x2a9080214000000000000000000000000000000000000,
   0x3c1d00363000000000000000000000000000000000000,
   0x200800200000000000000000000000000000000000000,
   0x201000100000000000000000000000000000000000000,
   0x281000200000000000000000000000000000000000000,
   0x374000330000000000000000000000000000000000000,
   0x220000200000000000000000000000000000000000000,
   0x340000300000000000000000000000000000000000000,
   0x280000100000000000000000000000000000000000000,
   0x300000100000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x301c33000000000000000000000000000000000000000,
   0x3310a5000000000000000000000000000000000000000,
   0x301020000000000000000000000000000000000000000,
   0x301c30000000000000000000000000000000000000000,
   0x3310a0000000000000000000000000000000000000000,
   0x2c1b10000000000000000000000000000000000000000,
   0x201800000000000000000000000000000000000000000,
   0x301000000000000000000000000000000000000000000,
   0x2ed980000000000000000000000000000000000000000,
   0x221000000000000000000000000000000000000000000,
   0x2c1800000000000000000000000000000000000000000,
   0x280800000000000000000000000000000000000000000,
   0x300800000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x264000000000000000000000000000000000000000000,
   0x260000000000000000000000000000000000000000000,
   0x2a0000000000000000000000000000000000000000000,
   0x320000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0x200000000000000000000000000000000000000000000,
   0]

def a20K : List ℕ :=
  a20K0 ++ a20K1 ++ a20K2

def a20M0 : List ℤ :=
  [-2,
   -3,
   2,
   5,
   -1,
   -1,
   -5,
   5,
   12,
   -1,
   -3,
   -7,
   -4,
   1,
   1,
   1,
   -3,
   17,
   -7,
   -14,
   4,
   3,
   5,
   19,
   -5,
   -15,
   -9,
   1,
   -12,
   2,
   2,
   6,
   3,
   1,
   5,
   3,
   -1,
   -1,
   -1,
   -1,
   12,
   -8,
   -25,
   2,
   7,
   11,
   8,
   -3,
   -2,
   -2,
   0,
   -1,
   -15,
   1,
   -15,
   11,
   7,
   2,
   -1,
   12,
   9,
   -2,
   -1,
   -1]

def a20M1 : List ℤ :=
  [-5,
   3,
   -1,
   -4,
   -2,
   -3,
   -1,
   1,
   1,
   1,
   5,
   -14,
   5,
   9,
   -3,
   -2,
   -8,
   -12,
   6,
   9,
   14,
   -1,
   12,
   -2,
   -4,
   -8,
   -2,
   -2,
   -4,
   -4,
   2,
   1,
   1,
   2,
   0,
   0,
   2,
   3,
   12,
   -2,
   -5,
   -1,
   3,
   -7,
   -7,
   -2,
   2,
   -2,
   1,
   1,
   2,
   -2,
   -2,
   1,
   3,
   2,
   1,
   1,
   -1,
   -1,
   -3,
   2,
   6,
   -1]

def a20M2 : List ℤ :=
  [-1,
   -2,
   -3,
   1,
   1,
   0,
   1,
   5,
   -1,
   3,
   -4,
   -3,
   -2,
   1,
   -2,
   -4,
   1,
   1,
   2,
   -2,
   1,
   3,
   1,
   1,
   -1,
   -1,
   0,
   0,
   0,
   -1,
   -1,
   -2,
   1,
   1,
   -2,
   1,
   3,
   1,
   1,
   -1,
   -1,
   0,
   1,
   1,
   1,
   -1,
   -1,
   -1,
   -1,
   1]

def a20M : List ℤ :=
  a20M0 ++ a20M1 ++ a20M2

theorem a20Head : 177 < a20E.length ∧ a20M.length = a20E.length ∧
    List.IsChain (fun a b => lexLT a b = true) a20E := by
  decide +kernel

theorem a20Len : a20E.length = 178 := by
  decide +kernel

theorem a20Rows0 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (0 + j) := by
  decide +kernel

theorem a20Rows1 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (8 + j) := by
  decide +kernel

theorem a20Rows2 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (16 + j) := by
  decide +kernel

theorem a20Rows3 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (24 + j) := by
  decide +kernel

theorem a20Rows4 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (32 + j) := by
  decide +kernel

theorem a20Rows5 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (40 + j) := by
  decide +kernel

theorem a20Rows6 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (48 + j) := by
  decide +kernel

theorem a20Rows7 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (56 + j) := by
  decide +kernel

theorem a20Rows8 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (64 + j) := by
  decide +kernel

theorem a20Rows9 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (72 + j) := by
  decide +kernel

theorem a20Rows10 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (80 + j) := by
  decide +kernel

theorem a20Rows11 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (88 + j) := by
  decide +kernel

theorem a20Rows12 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (96 + j) := by
  decide +kernel

theorem a20Rows13 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (104 + j) := by
  decide +kernel

theorem a20Rows14 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (112 + j) := by
  decide +kernel

theorem a20Rows15 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (120 + j) := by
  decide +kernel

theorem a20Rows16 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (128 + j) := by
  decide +kernel

theorem a20Rows17 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (136 + j) := by
  decide +kernel

theorem a20Rows18 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (144 + j) := by
  decide +kernel

theorem a20Rows19 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (152 + j) := by
  decide +kernel

theorem a20Rows20 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (160 + j) := by
  decide +kernel

theorem a20Rows21 : ∀ j < 8, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (168 + j) := by
  decide +kernel

theorem a20Rows22 : ∀ j < 2, FastRowAt (2 ^ 20) 177 a20E a20T a20K a20M (176 + j) := by
  decide +kernel

theorem a20Fast : CertFast (2 ^ 20) a20E a20T a20K a20M 177 := by
  refine ⟨a20Head.1, a20Head.2.1, a20Head.2.2, fun i hi => ?_⟩
  rw [a20Len] at hi
  rcases Nat.lt_or_ge i 8 with h | h
  · exact rows_of_block a20Rows0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block a20Rows1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h
  · exact rows_of_block a20Rows2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block a20Rows3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 40 with h | h
  · exact rows_of_block a20Rows4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block a20Rows5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 56 with h | h
  · exact rows_of_block a20Rows6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block a20Rows7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 72 with h | h
  · exact rows_of_block a20Rows8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 80 with h | h
  · exact rows_of_block a20Rows9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 88 with h | h
  · exact rows_of_block a20Rows10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 96 with h | h
  · exact rows_of_block a20Rows11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 104 with h | h
  · exact rows_of_block a20Rows12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 112 with h | h
  · exact rows_of_block a20Rows13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 120 with h | h
  · exact rows_of_block a20Rows14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 128 with h | h
  · exact rows_of_block a20Rows15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 136 with h | h
  · exact rows_of_block a20Rows16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 144 with h | h
  · exact rows_of_block a20Rows17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 152 with h | h
  · exact rows_of_block a20Rows18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 160 with h | h
  · exact rows_of_block a20Rows19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 168 with h | h
  · exact rows_of_block a20Rows20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 176 with h | h
  · exact rows_of_block a20Rows21 i (by omega) (by omega)
  exact rows_of_block a20Rows22 i (by omega) (by omega)

theorem a20Cert_valid :
    CertValid (2 ^ 20) a20E (fastC a20T) (fastU a20E.length a20K) a20M 177 :=
  certFast_valid a20Fast



/-! ### One colour: the obstruction at `p ^ 20` and the upper-column failure at `p ^ 22` -/

/-- Lower endpoint `1^[5] | 3^[5]` (exponents of `2`) of the rank-eight witness in `2 ^ 20`. -/
def alt20Lower : Factorization (2 ^ 20) :=
  ⟨{2, 2, 2, 2, 2, 8, 8, 8, 8, 8}, mem_factorizations_iff.mpr
    ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Upper endpoint `8 | 12` (exponents of `2`), i.e. `2^8 * 2^12`. -/
def alt20Upper : Factorization (2 ^ 20) :=
  ⟨{2 ^ 8, 2 ^ 12}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-eight interval of `2 ^ 20` with Möbius value `-2`: the sign is wrong. -/
theorem alternation_failure_2p20 :
    alt20Lower ≤ alt20Upper ∧
    alt20Lower.val.card - alt20Upper.val.card = 8 ∧
    intervalMoebius alt20Lower alt20Upper = -2 := by
  have hx : alt20Lower.val = certElem a20E 0 := by decide +kernel
  have hy : alt20Upper.val = certElem a20E 177 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints a20Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  exact ⟨hle, by decide +kernel, by rw [hmu]; decide +kernel⟩

/-- The interval in `alternation_failure_2p20` has 178 elements. -/
theorem alternation_failure_2p20_card :
    (strictIntervalAbove alt20Lower alt20Upper).card = 177 := by
  have hx : alt20Lower.val = certElem a20E 0 := by decide +kernel
  have hy : alt20Upper.val = certElem a20E 177 := by decide +kernel
  rw [certValid_card a20Cert_valid (by decide +kernel) _ _ hx hy]
  decide +kernel

/-- Weak interval sign alternation fails for `2 ^ 20`. -/
theorem not_intervalAlternating_2p20 : ¬ IntervalAlternating (2 ^ 20) := by
  intro H
  obtain ⟨hle, hc, hmu⟩ := alternation_failure_2p20
  have h := H _ _ hle
  rw [hc, hmu] at h
  norm_num at h

/-! ### General consequences: every prime and every multiple -/

/-- For every prime `p`, weak interval sign alternation fails for every positive multiple
of `p ^ 20`. -/
theorem not_intervalAlternating_of_prime_pow_twenty_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : p ^ 20 ∣ n) : ¬ IntervalAlternating n := fun H =>
  not_intervalAlternating_2p20
    (intervalAlternating_prime_pow_of Nat.prime_two hp (intervalAlternating_of_dvd h hn H))


/-! Certificate `v16`: the whole factorization poset of `2 ^ 16` (231 elements). -/

def v16E0 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 16],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 32],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 16],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 64],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 8],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 32],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 16],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 128],
   [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4],
   [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 16],
   [2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 8],
   [2, 2, 2, 2, 2, 2, 2, 2, 4, 64],
   [2, 2, 2, 2, 2, 2, 2, 2, 8, 32],
   [2, 2, 2, 2, 2, 2, 2, 2, 16, 16],
   [2, 2, 2, 2, 2, 2, 2, 2, 256],
   [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 8],
   [2, 2, 2, 2, 2, 2, 2, 4, 4, 32],
   [2, 2, 2, 2, 2, 2, 2, 4, 8, 16],
   [2, 2, 2, 2, 2, 2, 2, 4, 128],
   [2, 2, 2, 2, 2, 2, 2, 8, 8, 8],
   [2, 2, 2, 2, 2, 2, 2, 8, 64],
   [2, 2, 2, 2, 2, 2, 2, 16, 32],
   [2, 2, 2, 2, 2, 2, 2, 512],
   [2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4],
   [2, 2, 2, 2, 2, 2, 4, 4, 4, 16],
   [2, 2, 2, 2, 2, 2, 4, 4, 8, 8],
   [2, 2, 2, 2, 2, 2, 4, 4, 64],
   [2, 2, 2, 2, 2, 2, 4, 8, 32],
   [2, 2, 2, 2, 2, 2, 4, 16, 16],
   [2, 2, 2, 2, 2, 2, 4, 256],
   [2, 2, 2, 2, 2, 2, 8, 8, 16],
   [2, 2, 2, 2, 2, 2, 8, 128],
   [2, 2, 2, 2, 2, 2, 16, 64],
   [2, 2, 2, 2, 2, 2, 32, 32],
   [2, 2, 2, 2, 2, 2, 1024],
   [2, 2, 2, 2, 2, 4, 4, 4, 4, 8],
   [2, 2, 2, 2, 2, 4, 4, 4, 32],
   [2, 2, 2, 2, 2, 4, 4, 8, 16],
   [2, 2, 2, 2, 2, 4, 4, 128],
   [2, 2, 2, 2, 2, 4, 8, 8, 8],
   [2, 2, 2, 2, 2, 4, 8, 64],
   [2, 2, 2, 2, 2, 4, 16, 32],
   [2, 2, 2, 2, 2, 4, 512],
   [2, 2, 2, 2, 2, 8, 8, 32],
   [2, 2, 2, 2, 2, 8, 16, 16],
   [2, 2, 2, 2, 2, 8, 256],
   [2, 2, 2, 2, 2, 16, 128],
   [2, 2, 2, 2, 2, 32, 64],
   [2, 2, 2, 2, 2, 2048],
   [2, 2, 2, 2, 4, 4, 4, 4, 4, 4],
   [2, 2, 2, 2, 4, 4, 4, 4, 16],
   [2, 2, 2, 2, 4, 4, 4, 8, 8],
   [2, 2, 2, 2, 4, 4, 4, 64],
   [2, 2, 2, 2, 4, 4, 8, 32],
   [2, 2, 2, 2, 4, 4, 16, 16],
   [2, 2, 2, 2, 4, 4, 256],
   [2, 2, 2, 2, 4, 8, 8, 16]]

def v16E1 : List (List ℕ) :=
  [[2, 2, 2, 2, 4, 8, 128],
   [2, 2, 2, 2, 4, 16, 64],
   [2, 2, 2, 2, 4, 32, 32],
   [2, 2, 2, 2, 4, 1024],
   [2, 2, 2, 2, 8, 8, 8, 8],
   [2, 2, 2, 2, 8, 8, 64],
   [2, 2, 2, 2, 8, 16, 32],
   [2, 2, 2, 2, 8, 512],
   [2, 2, 2, 2, 16, 16, 16],
   [2, 2, 2, 2, 16, 256],
   [2, 2, 2, 2, 32, 128],
   [2, 2, 2, 2, 64, 64],
   [2, 2, 2, 2, 4096],
   [2, 2, 2, 4, 4, 4, 4, 4, 8],
   [2, 2, 2, 4, 4, 4, 4, 32],
   [2, 2, 2, 4, 4, 4, 8, 16],
   [2, 2, 2, 4, 4, 4, 128],
   [2, 2, 2, 4, 4, 8, 8, 8],
   [2, 2, 2, 4, 4, 8, 64],
   [2, 2, 2, 4, 4, 16, 32],
   [2, 2, 2, 4, 4, 512],
   [2, 2, 2, 4, 8, 8, 32],
   [2, 2, 2, 4, 8, 16, 16],
   [2, 2, 2, 4, 8, 256],
   [2, 2, 2, 4, 16, 128],
   [2, 2, 2, 4, 32, 64],
   [2, 2, 2, 4, 2048],
   [2, 2, 2, 8, 8, 8, 16],
   [2, 2, 2, 8, 8, 128],
   [2, 2, 2, 8, 16, 64],
   [2, 2, 2, 8, 32, 32],
   [2, 2, 2, 8, 1024],
   [2, 2, 2, 16, 16, 32],
   [2, 2, 2, 16, 512],
   [2, 2, 2, 32, 256],
   [2, 2, 2, 64, 128],
   [2, 2, 2, 8192],
   [2, 2, 4, 4, 4, 4, 4, 4, 4],
   [2, 2, 4, 4, 4, 4, 4, 16],
   [2, 2, 4, 4, 4, 4, 8, 8],
   [2, 2, 4, 4, 4, 4, 64],
   [2, 2, 4, 4, 4, 8, 32],
   [2, 2, 4, 4, 4, 16, 16],
   [2, 2, 4, 4, 4, 256],
   [2, 2, 4, 4, 8, 8, 16],
   [2, 2, 4, 4, 8, 128],
   [2, 2, 4, 4, 16, 64],
   [2, 2, 4, 4, 32, 32],
   [2, 2, 4, 4, 1024],
   [2, 2, 4, 8, 8, 8, 8],
   [2, 2, 4, 8, 8, 64],
   [2, 2, 4, 8, 16, 32],
   [2, 2, 4, 8, 512],
   [2, 2, 4, 16, 16, 16],
   [2, 2, 4, 16, 256],
   [2, 2, 4, 32, 128],
   [2, 2, 4, 64, 64],
   [2, 2, 4, 4096],
   [2, 2, 8, 8, 8, 32],
   [2, 2, 8, 8, 16, 16],
   [2, 2, 8, 8, 256],
   [2, 2, 8, 16, 128],
   [2, 2, 8, 32, 64],
   [2, 2, 8, 2048]]

def v16E2 : List (List ℕ) :=
  [[2, 2, 16, 16, 64],
   [2, 2, 16, 32, 32],
   [2, 2, 16, 1024],
   [2, 2, 32, 512],
   [2, 2, 64, 256],
   [2, 2, 128, 128],
   [2, 2, 16384],
   [2, 4, 4, 4, 4, 4, 4, 8],
   [2, 4, 4, 4, 4, 4, 32],
   [2, 4, 4, 4, 4, 8, 16],
   [2, 4, 4, 4, 4, 128],
   [2, 4, 4, 4, 8, 8, 8],
   [2, 4, 4, 4, 8, 64],
   [2, 4, 4, 4, 16, 32],
   [2, 4, 4, 4, 512],
   [2, 4, 4, 8, 8, 32],
   [2, 4, 4, 8, 16, 16],
   [2, 4, 4, 8, 256],
   [2, 4, 4, 16, 128],
   [2, 4, 4, 32, 64],
   [2, 4, 4, 2048],
   [2, 4, 8, 8, 8, 16],
   [2, 4, 8, 8, 128],
   [2, 4, 8, 16, 64],
   [2, 4, 8, 32, 32],
   [2, 4, 8, 1024],
   [2, 4, 16, 16, 32],
   [2, 4, 16, 512],
   [2, 4, 32, 256],
   [2, 4, 64, 128],
   [2, 4, 8192],
   [2, 8, 8, 8, 8, 8],
   [2, 8, 8, 8, 64],
   [2, 8, 8, 16, 32],
   [2, 8, 8, 512],
   [2, 8, 16, 16, 16],
   [2, 8, 16, 256],
   [2, 8, 32, 128],
   [2, 8, 64, 64],
   [2, 8, 4096],
   [2, 16, 16, 128],
   [2, 16, 32, 64],
   [2, 16, 2048],
   [2, 32, 32, 32],
   [2, 32, 1024],
   [2, 64, 512],
   [2, 128, 256],
   [2, 32768],
   [4, 4, 4, 4, 4, 4, 4, 4],
   [4, 4, 4, 4, 4, 4, 16],
   [4, 4, 4, 4, 4, 8, 8],
   [4, 4, 4, 4, 4, 64],
   [4, 4, 4, 4, 8, 32],
   [4, 4, 4, 4, 16, 16],
   [4, 4, 4, 4, 256],
   [4, 4, 4, 8, 8, 16],
   [4, 4, 4, 8, 128],
   [4, 4, 4, 16, 64],
   [4, 4, 4, 32, 32],
   [4, 4, 4, 1024],
   [4, 4, 8, 8, 8, 8],
   [4, 4, 8, 8, 64],
   [4, 4, 8, 16, 32],
   [4, 4, 8, 512]]

def v16E3 : List (List ℕ) :=
  [[4, 4, 16, 16, 16],
   [4, 4, 16, 256],
   [4, 4, 32, 128],
   [4, 4, 64, 64],
   [4, 4, 4096],
   [4, 8, 8, 8, 32],
   [4, 8, 8, 16, 16],
   [4, 8, 8, 256],
   [4, 8, 16, 128],
   [4, 8, 32, 64],
   [4, 8, 2048],
   [4, 16, 16, 64],
   [4, 16, 32, 32],
   [4, 16, 1024],
   [4, 32, 512],
   [4, 64, 256],
   [4, 128, 128],
   [4, 16384],
   [8, 8, 8, 8, 16],
   [8, 8, 8, 128],
   [8, 8, 16, 64],
   [8, 8, 32, 32],
   [8, 8, 1024],
   [8, 16, 16, 32],
   [8, 16, 512],
   [8, 32, 256],
   [8, 64, 128],
   [8, 8192],
   [16, 16, 16, 16],
   [16, 16, 256],
   [16, 32, 128],
   [16, 64, 64],
   [16, 4096],
   [32, 32, 64],
   [32, 2048],
   [64, 1024],
   [128, 512],
   [256, 256],
   [65536]]

def v16E : List (List ℕ) :=
  v16E0 ++ v16E1 ++ v16E2 ++ v16E3

def v16T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 2)],
   [(2, 2, 4), (3, 2, 2)],
   [(4, 2, 8), (5, 2, 2)],
   [(4, 4, 4), (5, 2, 4), (7, 2, 2)],
   [(6, 2, 16), (8, 2, 2)],
   [(6, 4, 8), (8, 2, 8), (9, 2, 4), (11, 2, 2)],
   [(10, 2, 32), (12, 2, 2)],
   [(8, 4, 4), (11, 2, 4), (15, 2, 2)],
   [(10, 4, 16), (12, 2, 16), (13, 2, 4), (16, 2, 2)],
   [(10, 8, 8), (13, 2, 8), (17, 2, 2)],
   [(14, 2, 64), (18, 2, 2)],
   [(12, 4, 8), (13, 4, 4), (16, 2, 8), (17, 2, 4), (22, 2, 2)],
   [(14, 4, 32), (18, 2, 32), (19, 2, 4), (23, 2, 2)],
   [(14, 8, 16), (19, 2, 16), (20, 2, 8), (24, 2, 2)],
   [(21, 2, 128), (25, 2, 2)],
   [(16, 4, 4), (22, 2, 4), (30, 2, 2)],
   [(18, 4, 16), (20, 4, 4), (23, 2, 16), (24, 2, 4), (31, 2, 2)],
   [(18, 8, 8), (19, 4, 8), (24, 2, 8), (26, 2, 4), (32, 2, 2)],
   [(21, 4, 64), (25, 2, 64), (27, 2, 4), (33, 2, 2)],
   [(21, 8, 32), (27, 2, 32), (28, 2, 8), (34, 2, 2)],
   [(21, 16, 16), (28, 2, 16), (35, 2, 2)],
   [(29, 2, 256), (36, 2, 2)],
   [(23, 4, 8), (24, 4, 4), (31, 2, 8), (32, 2, 4), (42, 2, 2)],
   [(25, 4, 32), (28, 4, 4), (33, 2, 32), (34, 2, 4), (43, 2, 2)],
   [(25, 8, 16), (27, 4, 16), (28, 4, 8), (34, 2, 16), (35, 2, 8), (37, 2, 4), (44, 2, 2)],
   [(29, 4, 128), (36, 2, 128), (38, 2, 4), (45, 2, 2)],
   [(27, 8, 8), (37, 2, 8), (46, 2, 2)],
   [(29, 8, 64), (38, 2, 64), (39, 2, 8), (47, 2, 2)],
   [(29, 16, 32), (39, 2, 32), (40, 2, 16), (48, 2, 2)],
   [(41, 2, 512), (49, 2, 2)],
   [(31, 4, 4), (42, 2, 4), (56, 2, 2)],
   [(33, 4, 16), (35, 4, 4), (43, 2, 16), (44, 2, 4), (57, 2, 2)],
   [(33, 8, 8), (34, 4, 8), (37, 4, 4), (44, 2, 8), (46, 2, 4), (58, 2, 2)],
   [(36, 4, 64), (39, 4, 4), (45, 2, 64), (47, 2, 4), (59, 2, 2)],
   [(36, 8, 32), (38, 4, 32), (40, 4, 8), (47, 2, 32), (48, 2, 8), (50, 2, 4), (60, 2, 2)],
   [(36, 16, 16), (39, 4, 16), (48, 2, 16), (51, 2, 4), (61, 2, 2)],
   [(41, 4, 256), (49, 2, 256), (52, 2, 4), (62, 2, 2)],
   [(38, 8, 16), (39, 8, 8), (50, 2, 16), (51, 2, 8), (63, 2, 2)],
   [(41, 8, 128), (52, 2, 128), (53, 2, 8), (64, 2, 2)],
   [(41, 16, 64), (53, 2, 64), (54, 2, 16), (65, 2, 2)],
   [(41, 32, 32), (54, 2, 32), (66, 2, 2)],
   [(55, 2, 1024), (67, 2, 2)],
   [(43, 4, 8), (44, 4, 4), (57, 2, 8), (58, 2, 4), (77, 2, 2)],
   [(45, 4, 32), (48, 4, 4), (59, 2, 32), (60, 2, 4), (78, 2, 2)],
   [(45, 8, 16), (47, 4, 16), (48, 4, 8), (51, 4, 4), (60, 2, 16), (61, 2, 8), (63, 2, 4), (79, 2, 2)],
   [(49, 4, 128), (53, 4, 4), (62, 2, 128), (64, 2, 4), (80, 2, 2)],
   [(47, 8, 8), (50, 4, 8), (63, 2, 8), (68, 2, 4), (81, 2, 2)],
   [(49, 8, 64), (52, 4, 64), (54, 4, 8), (64, 2, 64), (65, 2, 8), (69, 2, 4), (82, 2, 2)],
   [(49, 16, 32), (53, 4, 32), (54, 4, 16), (65, 2, 32), (66, 2, 16), (70, 2, 4), (83, 2, 2)],
   [(55, 4, 512), (67, 2, 512), (71, 2, 4), (84, 2, 2)],
   [(52, 8, 32), (54, 8, 8), (69, 2, 32), (70, 2, 8), (85, 2, 2)],
   [(52, 16, 16), (53, 8, 16), (70, 2, 16), (72, 2, 8), (86, 2, 2)],
   [(55, 8, 256), (71, 2, 256), (73, 2, 8), (87, 2, 2)],
   [(55, 16, 128), (73, 2, 128), (74, 2, 16), (88, 2, 2)],
   [(55, 32, 64), (74, 2, 64), (75, 2, 32), (89, 2, 2)],
   [(76, 2, 2048), (90, 2, 2)],
   [(57, 4, 4), (77, 2, 4), (101, 2, 2)],
   [(59, 4, 16), (61, 4, 4), (78, 2, 16), (79, 2, 4), (102, 2, 2)],
   [(59, 8, 8), (60, 4, 8), (63, 4, 4), (79, 2, 8), (81, 2, 4), (103, 2, 2)],
   [(62, 4, 64), (65, 4, 4), (80, 2, 64), (82, 2, 4), (104, 2, 2)],
   [(62, 8, 32), (64, 4, 32), (66, 4, 8), (70, 4, 4), (82, 2, 32), (83, 2, 8), (85, 2, 4), (105, 2, 2)],
   [(62, 16, 16), (65, 4, 16), (72, 4, 4), (83, 2, 16), (86, 2, 4), (106, 2, 2)],
   [(67, 4, 256), (73, 4, 4), (84, 2, 256), (87, 2, 4), (107, 2, 2)],
   [(64, 8, 16), (65, 8, 8), (69, 4, 16), (70, 4, 8), (85, 2, 16), (86, 2, 8), (91, 2, 4), (108, 2, 2)]]

def v16T1 : List (List (ℕ × ℕ × ℕ)) :=
  [[(67, 8, 128), (71, 4, 128), (74, 4, 8), (87, 2, 128), (88, 2, 8), (92, 2, 4), (109, 2, 2)],
   [(67, 16, 64), (73, 4, 64), (75, 4, 16), (88, 2, 64), (89, 2, 16), (93, 2, 4), (110, 2, 2)],
   [(67, 32, 32), (74, 4, 32), (89, 2, 32), (94, 2, 4), (111, 2, 2)],
   [(76, 4, 1024), (90, 2, 1024), (95, 2, 4), (112, 2, 2)],
   [(69, 8, 8), (91, 2, 8), (113, 2, 2)],
   [(71, 8, 64), (75, 8, 8), (92, 2, 64), (93, 2, 8), (114, 2, 2)],
   [(71, 16, 32), (73, 8, 32), (74, 8, 16), (93, 2, 32), (94, 2, 16), (96, 2, 8), (115, 2, 2)],
   [(76, 8, 512), (95, 2, 512), (97, 2, 8), (116, 2, 2)],
   [(73, 16, 16), (96, 2, 16), (117, 2, 2)],
   [(76, 16, 256), (97, 2, 256), (98, 2, 16), (118, 2, 2)],
   [(76, 32, 128), (98, 2, 128), (99, 2, 32), (119, 2, 2)],
   [(76, 64, 64), (99, 2, 64), (120, 2, 2)],
   [(100, 2, 4096), (121, 2, 2)],
   [(78, 4, 8), (79, 4, 4), (102, 2, 8), (103, 2, 4), (135, 2, 2)],
   [(80, 4, 32), (83, 4, 4), (104, 2, 32), (105, 2, 4), (136, 2, 2)],
   [(80, 8, 16), (82, 4, 16), (83, 4, 8), (86, 4, 4), (105, 2, 16), (106, 2, 8), (108, 2, 4), (137, 2, 2)],
   [(84, 4, 128), (88, 4, 4), (107, 2, 128), (109, 2, 4), (138, 2, 2)],
   [(82, 8, 8), (85, 4, 8), (91, 4, 4), (108, 2, 8), (113, 2, 4), (139, 2, 2)],
   [(84, 8, 64), (87, 4, 64), (89, 4, 8), (93, 4, 4), (109, 2, 64), (110, 2, 8), (114, 2, 4), (140, 2, 2)],
   [(84, 16, 32), (88, 4, 32), (89, 4, 16), (96, 4, 4), (110, 2, 32), (111, 2, 16), (115, 2, 4), (141, 2, 2)],
   [(90, 4, 512), (97, 4, 4), (112, 2, 512), (116, 2, 4), (142, 2, 2)],
   [(87, 8, 32), (89, 8, 8), (92, 4, 32), (94, 4, 8), (114, 2, 32), (115, 2, 8), (122, 2, 4), (143, 2, 2)],
   [(87, 16, 16), (88, 8, 16), (93, 4, 16), (96, 4, 8), (115, 2, 16), (117, 2, 8), (123, 2, 4), (144, 2, 2)],
   [(90, 8, 256), (95, 4, 256), (98, 4, 8), (116, 2, 256), (118, 2, 8), (124, 2, 4), (145, 2, 2)],
   [(90, 16, 128), (97, 4, 128), (99, 4, 16), (118, 2, 128), (119, 2, 16), (125, 2, 4), (146, 2, 2)],
   [(90, 32, 64), (98, 4, 64), (99, 4, 32), (119, 2, 64), (120, 2, 32), (126, 2, 4), (147, 2, 2)],
   [(100, 4, 2048), (121, 2, 2048), (127, 2, 4), (148, 2, 2)],
   [(92, 8, 16), (93, 8, 8), (122, 2, 16), (123, 2, 8), (149, 2, 2)],
   [(95, 8, 128), (99, 8, 8), (124, 2, 128), (125, 2, 8), (150, 2, 2)],
   [(95, 16, 64), (97, 8, 64), (99, 8, 16), (125, 2, 64), (126, 2, 16), (128, 2, 8), (151, 2, 2)],
   [(95, 32, 32), (98, 8, 32), (126, 2, 32), (129, 2, 8), (152, 2, 2)],
   [(100, 8, 1024), (127, 2, 1024), (130, 2, 8), (153, 2, 2)],
   [(97, 16, 32), (98, 16, 16), (128, 2, 32), (129, 2, 16), (154, 2, 2)],
   [(100, 16, 512), (130, 2, 512), (131, 2, 16), (155, 2, 2)],
   [(100, 32, 256), (131, 2, 256), (132, 2, 32), (156, 2, 2)],
   [(100, 64, 128), (132, 2, 128), (133, 2, 64), (157, 2, 2)],
   [(134, 2, 8192), (158, 2, 2)],
   [(102, 4, 4), (135, 2, 4), (176, 2, 2)],
   [(104, 4, 16), (106, 4, 4), (136, 2, 16), (137, 2, 4), (177, 2, 2)],
   [(104, 8, 8), (105, 4, 8), (108, 4, 4), (137, 2, 8), (139, 2, 4), (178, 2, 2)],
   [(107, 4, 64), (110, 4, 4), (138, 2, 64), (140, 2, 4), (179, 2, 2)],
   [(107, 8, 32), (109, 4, 32), (111, 4, 8), (115, 4, 4), (140, 2, 32), (141, 2, 8), (143, 2, 4), (180, 2, 2)],
   [(107, 16, 16), (110, 4, 16), (117, 4, 4), (141, 2, 16), (144, 2, 4), (181, 2, 2)],
   [(112, 4, 256), (118, 4, 4), (142, 2, 256), (145, 2, 4), (182, 2, 2)],
   [(109, 8, 16), (110, 8, 8), (114, 4, 16), (115, 4, 8), (123, 4, 4), (143, 2, 16), (144, 2, 8), (149, 2, 4), (183, 2, 2)],
   [(112, 8, 128), (116, 4, 128), (119, 4, 8), (125, 4, 4), (145, 2, 128), (146, 2, 8), (150, 2, 4), (184, 2, 2)],
   [(112, 16, 64), (118, 4, 64), (120, 4, 16), (128, 4, 4), (146, 2, 64), (147, 2, 16), (151, 2, 4), (185, 2, 2)],
   [(112, 32, 32), (119, 4, 32), (129, 4, 4), (147, 2, 32), (152, 2, 4), (186, 2, 2)],
   [(121, 4, 1024), (130, 4, 4), (148, 2, 1024), (153, 2, 4), (187, 2, 2)],
   [(114, 8, 8), (122, 4, 8), (149, 2, 8), (159, 2, 4), (188, 2, 2)],
   [(116, 8, 64), (120, 8, 8), (124, 4, 64), (126, 4, 8), (150, 2, 64), (151, 2, 8), (160, 2, 4), (189, 2, 2)],
   [(116, 16, 32), (118, 8, 32), (119, 8, 16), (125, 4, 32), (126, 4, 16), (129, 4, 8), (151, 2, 32), (152, 2, 16), (154, 2, 8), (161, 2, 4), (190, 2, 2)],
   [(121, 8, 512), (127, 4, 512), (131, 4, 8), (153, 2, 512), (155, 2, 8), (162, 2, 4), (191, 2, 2)],
   [(118, 16, 16), (128, 4, 16), (154, 2, 16), (163, 2, 4), (192, 2, 2)],
   [(121, 16, 256), (130, 4, 256), (132, 4, 16), (155, 2, 256), (156, 2, 16), (164, 2, 4), (193, 2, 2)],
   [(121, 32, 128), (131, 4, 128), (133, 4, 32), (156, 2, 128), (157, 2, 32), (165, 2, 4), (194, 2, 2)],
   [(121, 64, 64), (132, 4, 64), (157, 2, 64), (166, 2, 4), (195, 2, 2)],
   [(134, 4, 4096), (158, 2, 4096), (167, 2, 4), (196, 2, 2)],
   [(124, 8, 32), (126, 8, 8), (160, 2, 32), (161, 2, 8), (197, 2, 2)],
   [(124, 16, 16), (125, 8, 16), (128, 8, 8), (161, 2, 16), (163, 2, 8), (198, 2, 2)],
   [(127, 8, 256), (132, 8, 8), (162, 2, 256), (164, 2, 8), (199, 2, 2)],
   [(127, 16, 128), (130, 8, 128), (133, 8, 16), (164, 2, 128), (165, 2, 16), (168, 2, 8), (200, 2, 2)],
   [(127, 32, 64), (131, 8, 64), (132, 8, 32), (165, 2, 64), (166, 2, 32), (169, 2, 8), (201, 2, 2)],
   [(134, 8, 2048), (167, 2, 2048), (170, 2, 8), (202, 2, 2)]]

def v16T2 : List (List (ℕ × ℕ × ℕ)) :=
  [[(130, 16, 64), (132, 16, 16), (168, 2, 64), (169, 2, 16), (203, 2, 2)],
   [(130, 32, 32), (131, 16, 32), (169, 2, 32), (171, 2, 16), (204, 2, 2)],
   [(134, 16, 1024), (170, 2, 1024), (172, 2, 16), (205, 2, 2)],
   [(134, 32, 512), (172, 2, 512), (173, 2, 32), (206, 2, 2)],
   [(134, 64, 256), (173, 2, 256), (174, 2, 64), (207, 2, 2)],
   [(134, 128, 128), (174, 2, 128), (208, 2, 2)],
   [(175, 2, 16384), (209, 2, 2)],
   [(136, 4, 8), (137, 4, 4), (177, 2, 8), (178, 2, 4)],
   [(138, 4, 32), (141, 4, 4), (179, 2, 32), (180, 2, 4)],
   [(138, 8, 16), (140, 4, 16), (141, 4, 8), (144, 4, 4), (180, 2, 16), (181, 2, 8), (183, 2, 4)],
   [(142, 4, 128), (146, 4, 4), (182, 2, 128), (184, 2, 4)],
   [(140, 8, 8), (143, 4, 8), (149, 4, 4), (183, 2, 8), (188, 2, 4)],
   [(142, 8, 64), (145, 4, 64), (147, 4, 8), (151, 4, 4), (184, 2, 64), (185, 2, 8), (189, 2, 4)],
   [(142, 16, 32), (146, 4, 32), (147, 4, 16), (154, 4, 4), (185, 2, 32), (186, 2, 16), (190, 2, 4)],
   [(148, 4, 512), (155, 4, 4), (187, 2, 512), (191, 2, 4)],
   [(145, 8, 32), (147, 8, 8), (150, 4, 32), (152, 4, 8), (161, 4, 4), (189, 2, 32), (190, 2, 8), (197, 2, 4)],
   [(145, 16, 16), (146, 8, 16), (151, 4, 16), (154, 4, 8), (163, 4, 4), (190, 2, 16), (192, 2, 8), (198, 2, 4)],
   [(148, 8, 256), (153, 4, 256), (156, 4, 8), (164, 4, 4), (191, 2, 256), (193, 2, 8), (199, 2, 4)],
   [(148, 16, 128), (155, 4, 128), (157, 4, 16), (168, 4, 4), (193, 2, 128), (194, 2, 16), (200, 2, 4)],
   [(148, 32, 64), (156, 4, 64), (157, 4, 32), (169, 4, 4), (194, 2, 64), (195, 2, 32), (201, 2, 4)],
   [(158, 4, 2048), (170, 4, 4), (196, 2, 2048), (202, 2, 4)],
   [(150, 8, 16), (151, 8, 8), (160, 4, 16), (161, 4, 8), (197, 2, 16), (198, 2, 8), (210, 2, 4)],
   [(153, 8, 128), (157, 8, 8), (162, 4, 128), (165, 4, 8), (199, 2, 128), (200, 2, 8), (211, 2, 4)],
   [(153, 16, 64), (155, 8, 64), (157, 8, 16), (164, 4, 64), (166, 4, 16), (169, 4, 8), (200, 2, 64), (201, 2, 16), (203, 2, 8), (212, 2, 4)],
   [(153, 32, 32), (156, 8, 32), (165, 4, 32), (171, 4, 8), (201, 2, 32), (204, 2, 8), (213, 2, 4)],
   [(158, 8, 1024), (167, 4, 1024), (172, 4, 8), (202, 2, 1024), (205, 2, 8), (214, 2, 4)],
   [(155, 16, 32), (156, 16, 16), (168, 4, 32), (169, 4, 16), (203, 2, 32), (204, 2, 16), (215, 2, 4)],
   [(158, 16, 512), (170, 4, 512), (173, 4, 16), (205, 2, 512), (206, 2, 16), (216, 2, 4)],
   [(158, 32, 256), (172, 4, 256), (174, 4, 32), (206, 2, 256), (207, 2, 32), (217, 2, 4)],
   [(158, 64, 128), (173, 4, 128), (174, 4, 64), (207, 2, 128), (208, 2, 64), (218, 2, 4)],
   [(175, 4, 8192), (209, 2, 8192), (219, 2, 4)],
   [(160, 8, 8), (210, 2, 8)],
   [(162, 8, 64), (166, 8, 8), (211, 2, 64), (212, 2, 8)],
   [(162, 16, 32), (164, 8, 32), (165, 8, 16), (169, 8, 8), (212, 2, 32), (213, 2, 16), (215, 2, 8)],
   [(167, 8, 512), (173, 8, 8), (214, 2, 512), (216, 2, 8)],
   [(164, 16, 16), (168, 8, 16), (215, 2, 16), (220, 2, 8)],
   [(167, 16, 256), (170, 8, 256), (174, 8, 16), (216, 2, 256), (217, 2, 16), (221, 2, 8)],
   [(167, 32, 128), (172, 8, 128), (174, 8, 32), (217, 2, 128), (218, 2, 32), (222, 2, 8)],
   [(167, 64, 64), (173, 8, 64), (218, 2, 64), (223, 2, 8)],
   [(175, 8, 4096), (219, 2, 4096), (224, 2, 8)],
   [(170, 16, 128), (174, 16, 16), (221, 2, 128), (222, 2, 16)],
   [(170, 32, 64), (172, 16, 64), (173, 16, 32), (222, 2, 64), (223, 2, 32), (225, 2, 16)],
   [(175, 16, 2048), (224, 2, 2048), (226, 2, 16)],
   [(172, 32, 32), (225, 2, 32)],
   [(175, 32, 1024), (226, 2, 1024), (227, 2, 32)],
   [(175, 64, 512), (227, 2, 512), (228, 2, 64)],
   [(175, 128, 256), (228, 2, 256), (229, 2, 128)],
   [(230, 2, 32768)],
   [(177, 4, 4)],
   [(179, 4, 16), (181, 4, 4)],
   [(179, 8, 8), (180, 4, 8), (183, 4, 4)],
   [(182, 4, 64), (185, 4, 4)],
   [(182, 8, 32), (184, 4, 32), (186, 4, 8), (190, 4, 4)],
   [(182, 16, 16), (185, 4, 16), (192, 4, 4)],
   [(187, 4, 256), (193, 4, 4)],
   [(184, 8, 16), (185, 8, 8), (189, 4, 16), (190, 4, 8), (198, 4, 4)],
   [(187, 8, 128), (191, 4, 128), (194, 4, 8), (200, 4, 4)],
   [(187, 16, 64), (193, 4, 64), (195, 4, 16), (203, 4, 4)],
   [(187, 32, 32), (194, 4, 32), (204, 4, 4)],
   [(196, 4, 1024), (205, 4, 4)],
   [(189, 8, 8), (197, 4, 8), (210, 4, 4)],
   [(191, 8, 64), (195, 8, 8), (199, 4, 64), (201, 4, 8), (212, 4, 4)],
   [(191, 16, 32), (193, 8, 32), (194, 8, 16), (200, 4, 32), (201, 4, 16), (204, 4, 8), (215, 4, 4)],
   [(196, 8, 512), (202, 4, 512), (206, 4, 8), (216, 4, 4)]]

def v16T3 : List (List (ℕ × ℕ × ℕ)) :=
  [[(193, 16, 16), (203, 4, 16), (220, 4, 4)],
   [(196, 16, 256), (205, 4, 256), (207, 4, 16), (221, 4, 4)],
   [(196, 32, 128), (206, 4, 128), (208, 4, 32), (222, 4, 4)],
   [(196, 64, 64), (207, 4, 64), (223, 4, 4)],
   [(209, 4, 4096), (224, 4, 4)],
   [(199, 8, 32), (201, 8, 8), (211, 4, 32), (213, 4, 8)],
   [(199, 16, 16), (200, 8, 16), (203, 8, 8), (212, 4, 16), (215, 4, 8)],
   [(202, 8, 256), (207, 8, 8), (214, 4, 256), (217, 4, 8)],
   [(202, 16, 128), (205, 8, 128), (208, 8, 16), (216, 4, 128), (218, 4, 16), (222, 4, 8)],
   [(202, 32, 64), (206, 8, 64), (207, 8, 32), (217, 4, 64), (218, 4, 32), (225, 4, 8)],
   [(209, 8, 2048), (219, 4, 2048), (226, 4, 8)],
   [(205, 16, 64), (207, 16, 16), (221, 4, 64), (223, 4, 16)],
   [(205, 32, 32), (206, 16, 32), (222, 4, 32), (225, 4, 16)],
   [(209, 16, 1024), (224, 4, 1024), (227, 4, 16)],
   [(209, 32, 512), (226, 4, 512), (228, 4, 32)],
   [(209, 64, 256), (227, 4, 256), (229, 4, 64)],
   [(209, 128, 128), (228, 4, 128)],
   [(230, 4, 16384)],
   [(211, 8, 16), (212, 8, 8)],
   [(214, 8, 128), (218, 8, 8)],
   [(214, 16, 64), (216, 8, 64), (218, 8, 16), (223, 8, 8)],
   [(214, 32, 32), (217, 8, 32), (225, 8, 8)],
   [(219, 8, 1024), (227, 8, 8)],
   [(216, 16, 32), (217, 16, 16), (221, 8, 32), (222, 8, 16)],
   [(219, 16, 512), (224, 8, 512), (228, 8, 16)],
   [(219, 32, 256), (226, 8, 256), (229, 8, 32)],
   [(219, 64, 128), (227, 8, 128), (228, 8, 64)],
   [(230, 8, 8192)],
   [(221, 16, 16)],
   [(224, 16, 256), (229, 16, 16)],
   [(224, 32, 128), (226, 16, 128), (228, 16, 32)],
   [(224, 64, 64), (227, 16, 64)],
   [(230, 16, 4096)],
   [(226, 32, 64), (227, 32, 32)],
   [(230, 32, 2048)],
   [(230, 64, 1024)],
   [(230, 128, 512)],
   [(230, 256, 256)],
   []]

def v16T : List (List (ℕ × ℕ × ℕ)) :=
  v16T0 ++ v16T1 ++ v16T2 ++ v16T3

def v16K0 : List ℕ :=
  [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
   0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc,
   0x7ffffffffffffeffffffffffffffffffdffffffffffeffffffbfff7f70,
   0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0,
   0x7fffffffffeffaffff7ffff77ffffdff5ffffddfeffaffbbfebbbd7540,
   0x7ffffffffffffeffffffffffffffffffdffffffffffeffffffbfff7f40,
   0x7feffbffbeef58fff77fdef57ff7ddeb1ff7bd5eef58f7abd63aac5400,
   0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffd00,
   0x7fffffffffeffaffff7ffff77ffffdff5ffffddfeffaffbbfebbbd7400,
   0x7ffffffffffffcfffffffffe7fffffff9fffff9ffffcfff3ff3f3e6400,
   0x7fef5bef9eab48f7f57ade547df3d5691eb7951eab48f2a2d22a244000,
   0x7ffffffffffffeffffffffffffffffffdffffffffffeffffffbfff7000,
   0x7feffbffbeef58fff77fdef57ff7ddeb1ff7bd5eef58f7abd63aac4000,
   0x7fffffffffeff0ffff7ffff67ffffdfe1ffffd9feff0ffb3fc3b384000,
   0x7d6f4be5968940f5b47a56447cb2d1281e9591168940b2225022200000,
   0x7ffffffffffffffffffffffffffffffffffffffffffffffffffbf50000,
   0x7fffffffffeffaffff7ffff77ffffdff5ffffddfeffaffbbfebbb40000,
   0x7ffffffffffffcfffffffffe7fffffff9fffff9ffffcfff3ff3f2c0000,
   0x7fef5bef9eab48f7f57ade547df3d5691eb7951eab48f2a2d22a200000,
   0x7feffbffbeef50fff77fdef07ff7ddea1ff7bc1eef50f783d438200000,
   0x7ffff3ffdfce60fffe7f9f607ffbf9cc1fe7d81fce60fb039830200000,
   0x7d2b42e4928840f4945a12405c92510816849012884092021020000000,
   0x7ffffffffffffeffffffffffffffffffdffffffffffeffffffbb800000,
   0x7feffbffbeef58fff77fdef57ff7ddeb1ff7bd5eef58f7abd632000000,
   0x7fffffffffeff0ffff7ffff67ffffdfe1ffffd9feff0ffb3fc3a000000,
   0x7d6f4be5968940f5b47a56447cb2d1281e9591168940b2225020000000,
   0x7ffffffffffb80ffffffffd87fffff701ffff61ffb80fec2e028000000,
   0x7fef5bef9eab00f7f57ade507df3d5601eb7941eab00f282c020000000,
   0x7feff3ff1ece00fff67f9c607fe3d9c01fe7181ece00e3038020000000,
   0x5d094264108800b4844a10404c82110012841010880082020000000000,
   0x7fffffffffffffffffffffffffffffffffffffffeffffbbe9a80000000,
   0x7fffffffffeffaffff7ffff77ffffdff5ffffddfeffafbba9a00000000,
   0x7ffffffffffffcfffffffffe7fffffff9fffff9ffffcfff3f600000000,
   0x7fef5bef9eab48f7f57ade547df3d5691eb7951eab48f2a29000000000,
   0x7feffbffbeef50fff77fdef07ff7ddea1ff7bc1eef50f7835000000000,
   0x7ffff3ffdfce60fffe7f9f607ffbf9cc1fe7d81fce60fb029000000000,
   0x7d2b42e4928840f4945a12405c92510816849012884092020000000000,
   0x7fffffffffeb80ffff7fff807ffffd701fffe01feb80fc02c000000000,
   0x7d6f4be5968900f5b47a56007cb2d1201e9580168900b0020000000000,
   0x7fef53ef1e0a00f7f07a9c007de3c1401ea7001e0a00e0020000000000,
   0x7fce63f61c0c00fee07318007ec381801cc6001c0c00c0020000000000,
   0x4d08422410080094804210004482010010840010080080000000000000,
   0x7ffffffffffffeffffffffffffffffffdfffffffeffefbb80000000000,
   0x7feffbffbeef58fff77fdef57ff7ddeb1ff7bd5ecf58e3200000000000,
   0x7fffffffffeff0ffff7ffff67ffffdfe1ffffd9feff0fba00000000000,
   0x7d6f4be5968940f5b47a56447cb2d1281e9591168940a2000000000000,
   0x7ffffffffffb80ffffffffd87fffff701ffff61efb80d6800000000000,
   0x7fef5bef9eab00f7f57ade507df3d5601eb7941eab00d2000000000000,
   0x7feff3ff1ece00fff67f9c607fe3d9c01fe7181ece00e2000000000000,
   0x5d094264108800b4844a10404c82110012841010880080000000000000,
   0x7feffbffbee000fff77fda807ff7dc001ff6a01ee000d0000000000000,
   0x7ffff3ffd7c000fffe7f97007ffaf8001fe5c017c000b0000000000000,
   0x7d2b42e4928000f4945a12005c92500016848012800080000000000000,
   0x7d6f03e5160000f5b07814007ca2c0001e050016000080000000000000,
   0x7fce03c61c0000f6e070180078c380001c06001c000080000000000000,
   0x4508020410000084804010004082000010040010000000000000000000,
   0x7fffffffffffffffff7ffffffffbfdffffa7ddfb0a6a00000000000000,
   0x7fffffffffeffaffff7ffff77ffbfdff5fa7dddb0a6800000000000000,
   0x7ffffffffffffcfffffffffe7fffffff9fffff9eefd800000000000000,
   0x7fef5bef9eab48f7f57ade547df3d5691ea7951a0a4000000000000000,
   0x7feffbffbeef50fff77fdef07ff7ddea1ff7bc16cd4000000000000000,
   0x7ffff3ffdfce60fffe7f9f607ffbf9cc1fa7d81b0a4000000000000000,
   0x7d2b42e4928840f4945a12405c92510816849012080000000000000000,
   0x7fffffffffeb80ffff7fff807ffffd701fffe01eeb0000000000000000]

def v16K1 : List ℕ :=
  [0x7d6f4be5968900f5b47a56007cb2d1201e958014880000000000000000,
   0x7fef53ef1e0a00f7f07a9c007de3c1401ea7001a080000000000000000,
   0x7fce63f61c0c00fee07318007ec381801cc60014080000000000000000,
   0x4d08422410080094804210004482010010840010000000000000000000,
   0x7fffffeff8b000f7ffeae0007dff16001ab80018a00000000000000000,
   0x7fef5bef98a000f7f56ac0007df314001ab00018800000000000000000,
   0x7feff3ff16c000fff67f80007fe2d8001fe00016800000000000000000,
   0x5d094264108000b4844a00004c82100012800010000000000000000000,
   0x7ffb82f8130000ff985c00005f02600017000012000000000000000000,
   0x7d2b02e0120000f4905800005c02400016000010000000000000000000,
   0x7d4e03c0140000f0a0700000780280001c000010000000000000000000,
   0x798c0380180000e0c06000007003000018000010000000000000000000,
   0x4108020010000080804000004002000010000000000000000000000000,
   0x7ffffffffffffeffff7ffffffffbfdffdfa7ddc0000000000000000000,
   0x7feffbffbeef58fff67fdef57fe3d9eb1f071900000000000000000000,
   0x7fffffffffeff0ffff7ffff67ffbfdfe1fa7dd00000000000000000000,
   0x7d6f4be5968940f5b47a56447ca2d1281a051000000000000000000000,
   0x7ffffffffffb80ffffffffd87fffdf701efeb400000000000000000000,
   0x7fef5bef9eab00f7f57ade507df3d5601ea69000000000000000000000,
   0x7feff3ff1ece00fff67f9c607fe3d9c01f071000000000000000000000,
   0x5d094264108800b4844a10404c82110012040000000000000000000000,
   0x7feffbffbee000fff77fda807ef7dc001cd68000000000000000000000,
   0x7ffff3ffd7c000fffe7f97007ffaf8001fa58000000000000000000000,
   0x7d2b42e4928000f4945a12005c92500014840000000000000000000000,
   0x7d6f03e5160000f5b07814007ca2c0001a040000000000000000000000,
   0x7fce03c61c0000f6e070180078c380001c040000000000000000000000,
   0x4508020410000084804010004082000010000000000000000000000000,
   0x7fffffefe00000f7ff6ae0007dfc00001ab00000000000000000000000,
   0x7d6f4ba5800000f5b462400074b0000018800000000000000000000000,
   0x7fef53ef000000f7f06a80007de000001a800000000000000000000000,
   0x7fce62f6000000fee05300005ec0000014800000000000000000000000,
   0x4d08422400000094804200004480000010000000000000000000000000,
   0x7feb82f8000000ff005c00005f00000016000000000000000000000000,
   0x5d090260000000b4004800004c00000010000000000000000000000000,
   0x7c0a02c0000000f0005000005800000010000000000000000000000000,
   0x780c0380000000e0006000007000000010000000000000000000000000,
   0x4008020000000080004000004000000000000000000000000000000000,
   0x7fffd3ffdfeffff7d87e9f77d503614d40000000000000000000000000,
   0x7fffd3ffdfeffaf7d87e9f775503614d00000000000000000000000000,
   0x7ffffffffffffcffff7ffffe7ffbddfb00000000000000000000000000,
   0x7fef53ef9eab48f7d07a9e545503414800000000000000000000000000,
   0x7feffbffbeef50fff67fdef07ee2d9a800000000000000000000000000,
   0x7fffd3ffdfce60f7d87e9f605503614800000000000000000000000000,
   0x7d2b42e4928840f4905a12405402410000000000000000000000000000,
   0x7fffffffffeb80ffff7fff807ffbdd6000000000000000000000000000,
   0x7d6f4be5968900f5b47a56006ca2910000000000000000000000000000,
   0x7fef53ef1e0a00f7d07a9c005503410000000000000000000000000000,
   0x7fce63f61c0c00fea07318006e02810000000000000000000000000000,
   0x4d08422410080094804210004402000000000000000000000000000000,
   0x7fefffeff8b000f6f7eae00058d7140000000000000000000000000000,
   0x7fef5bef98a000f6f56ac00058d3100000000000000000000000000000,
   0x7feff3ff16c000fff67f80007ee2d00000000000000000000000000000,
   0x5d094264108000b4844a00004882000000000000000000000000000000,
   0x7ffb82f8130000f7985c00005502400000000000000000000000000000,
   0x7d2b02e0120000f4905800005402000000000000000000000000000000,
   0x7d4e03c0140000f0a07000006802000000000000000000000000000000,
   0x798c0380180000e0c06000005002000000000000000000000000000000,
   0x4108020010000080804000004000000000000000000000000000000000,
   0x7feffac6a00000f6f700000058d0000000000000000000000000000000,
   0x7ffff3adc00000f7be00000075b0000000000000000000000000000000,
   0x7d2b4284800000e4940000005080000000000000000000000000000000,
   0x7d6f0325000000d5b00000006480000000000000000000000000000000,
   0x7fce02c6000000f6e00000005880000000000000000000000000000000,
   0x4508020400000084800000004000000000000000000000000000000000]

def v16K2 : List ℕ :=
  [0x7fe002a8000000f7000000005400000000000000000000000000000000,
   0x5fc00270000000be000000004c00000000000000000000000000000000,
   0x4d00022000000094000000004000000000000000000000000000000000,
   0x5c000240000000b0000000004000000000000000000000000000000000,
   0x78000280000000e0000000004000000000000000000000000000000000,
   0x70000300000000c0000000004000000000000000000000000000000000,
   0x4000020000000080000000000000000000000000000000000000000000,
   0x7fffd3ffdfeffef7d87e9f770000000000000000000000000000000000,
   0x7fef83ff1ecf58f7007c1c640000000000000000000000000000000000,
   0x7fffd3ffdfeff0f7d87e9f740000000000000000000000000000000000,
   0x7d6d03e5168940e5006814400000000000000000000000000000000000,
   0x7feffffffefb80fef77bfad00000000000000000000000000000000000,
   0x7fef53ef9eab00f6d07a9a400000000000000000000000000000000000,
   0x7fef83ff1ece00f7007c1c400000000000000000000000000000000000,
   0x5d090264108800a4004810000000000000000000000000000000000000,
   0x7feffbf7bee000feb6735a000000000000000000000000000000000000,
   0x7fffd3ffd7c000f7d87e96000000000000000000000000000000000000,
   0x7d2b42e4928000d4905210000000000000000000000000000000000000,
   0x7d6d03e5160000e5006810000000000000000000000000000000000000,
   0x7fce03c61c0000f6007010000000000000000000000000000000000000,
   0x4508020410000084004000000000000000000000000000000000000000,
   0x7fefffefe00000f6f76ac0000000000000000000000000000000000000,
   0x7d4f4ba5800000f0a46200000000000000000000000000000000000000,
   0x7fef53ef000000f6d06a00000000000000000000000000000000000000,
   0x7f4e62f6000000d8a05200000000000000000000000000000000000000,
   0x4d08422400000090804000000000000000000000000000000000000000,
   0x7feb82f8000000f7005800000000000000000000000000000000000000,
   0x5d090260000000a4004000000000000000000000000000000000000000,
   0x7c0a02c0000000d0004000000000000000000000000000000000000000,
   0x780c0380000000e0004000000000000000000000000000000000000000,
   0x4008020000000080000000000000000000000000000000000000000000,
   0x598d5c00000000a0c50000000000000000000000000000000000000000,
   0x598d5800000000a0c40000000000000000000000000000000000000000,
   0x7feff000000000f6b40000000000000000000000000000000000000000,
   0x59094000000000a0800000000000000000000000000000000000000000,
   0x757b8000000000c5900000000000000000000000000000000000000000,
   0x752b0000000000c4800000000000000000000000000000000000000000,
   0x7d4e0000000000d0800000000000000000000000000000000000000000,
   0x598c0000000000a0800000000000000000000000000000000000000000,
   0x4108000000000080000000000000000000000000000000000000000000,
   0x75600000000000c4000000000000000000000000000000000000000000,
   0x5fc00000000000b4000000000000000000000000000000000000000000,
   0x4500000000000080000000000000000000000000000000000000000000,
   0x4e00000000000090000000000000000000000000000000000000000000,
   0x4c00000000000080000000000000000000000000000000000000000000,
   0x5800000000000080000000000000000000000000000000000000000000,
   0x7000000000000080000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x69b002a81b0a6a00000000000000000000000000000000000000000000,
   0x69b002a81b0a6800000000000000000000000000000000000000000000,
   0x7fefd3ffdeefd800000000000000000000000000000000000000000000,
   0x69a002a81a0a4000000000000000000000000000000000000000000000,
   0x7f6f83f716cd4000000000000000000000000000000000000000000000,
   0x69b002a81b0a4000000000000000000000000000000000000000000000,
   0x692002a012080000000000000000000000000000000000000000000000,
   0x7fefd3ffdeeb0000000000000000000000000000000000000000000000,
   0x5d4d036514880000000000000000000000000000000000000000000000,
   0x69a002a81a080000000000000000000000000000000000000000000000,
   0x5f40037014080000000000000000000000000000000000000000000000,
   0x4900022010000000000000000000000000000000000000000000000000,
   0x7f8f7ec6b8a00000000000000000000000000000000000000000000000,
   0x7f8f52c698800000000000000000000000000000000000000000000000,
   0x7f6f83f716800000000000000000000000000000000000000000000000,
   0x5509024410000000000000000000000000000000000000000000000000]

def v16K3 : List ℕ :=
  [0x69b002a812000000000000000000000000000000000000000000000000,
   0x692002a010000000000000000000000000000000000000000000000000,
   0x5540034010000000000000000000000000000000000000000000000000,
   0x6980028010000000000000000000000000000000000000000000000000,
   0x4100020000000000000000000000000000000000000000000000000000,
   0x7e0e6ac680000000000000000000000000000000000000000000000000,
   0x7defd3ad80000000000000000000000000000000000000000000000000,
   0x6c0a428400000000000000000000000000000000000000000000000000,
   0x5d4d032400000000000000000000000000000000000000000000000000,
   0x7e0e02c400000000000000000000000000000000000000000000000000,
   0x4408020000000000000000000000000000000000000000000000000000,
   0x69a002a000000000000000000000000000000000000000000000000000,
   0x5f40026000000000000000000000000000000000000000000000000000,
   0x4900020000000000000000000000000000000000000000000000000000,
   0x5400020000000000000000000000000000000000000000000000000000,
   0x6800020000000000000000000000000000000000000000000000000000,
   0x5000020000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x598d580000000000000000000000000000000000000000000000000000,
   0x580c400000000000000000000000000000000000000000000000000000,
   0x598d400000000000000000000000000000000000000000000000000000,
   0x6e0a400000000000000000000000000000000000000000000000000000,
   0x4808000000000000000000000000000000000000000000000000000000,
   0x756b000000000000000000000000000000000000000000000000000000,
   0x5108000000000000000000000000000000000000000000000000000000,
   0x6408000000000000000000000000000000000000000000000000000000,
   0x5808000000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x6120000000000000000000000000000000000000000000000000000000,
   0x6100000000000000000000000000000000000000000000000000000000,
   0x5500000000000000000000000000000000000000000000000000000000,
   0x4900000000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x4c00000000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0x4000000000000000000000000000000000000000000000000000000000,
   0]

def v16K : List ℕ :=
  v16K0 ++ v16K1 ++ v16K2 ++ v16K3

def v16M0 : List ℤ :=
  [0,
   1,
   -1,
   -25,
   1,
   40,
   -1,
   94,
   -25,
   -15,
   1,
   -178,
   16,
   24,
   -1,
   -153,
   89,
   104,
   -11,
   -15,
   -9,
   1,
   311,
   -47,
   -128,
   8,
   -20,
   10,
   14,
   -1,
   124,
   -136,
   -219,
   30,
   70,
   38,
   -7,
   40,
   -7,
   -9,
   -5,
   1,
   -253,
   63,
   242,
   -21,
   69,
   -44,
   -53,
   6,
   -24,
   -25,
   6,
   6,
   8,
   -1,
   -48,
   96,
   194,
   -35,
   -117,
   -60,
   15,
   -127]

def v16M1 : List ℤ :=
  [30,
   32,
   17,
   -5,
   -8,
   15,
   33,
   -5,
   5,
   -5,
   -5,
   -3,
   1,
   91,
   -38,
   -180,
   20,
   -81,
   61,
   68,
   -10,
   65,
   67,
   -20,
   -20,
   -22,
   4,
   20,
   -10,
   -20,
   -10,
   4,
   -10,
   4,
   4,
   4,
   -1,
   7,
   -25,
   -61,
   15,
   64,
   32,
   -10,
   106,
   -30,
   -31,
   -16,
   6,
   17,
   -31,
   -66,
   12,
   -10,
   12,
   12,
   6,
   -3,
   -10,
   -16,
   6,
   12,
   12,
   -3]

def v16M2 : List ℤ :=
  [6,
   6,
   -3,
   -3,
   -3,
   -1,
   1,
   -11,
   7,
   35,
   -5,
   21,
   -20,
   -21,
   4,
   -31,
   -32,
   12,
   12,
   12,
   -3,
   -22,
   12,
   25,
   12,
   -6,
   12,
   -6,
   -6,
   -6,
   2,
   -1,
   4,
   12,
   -3,
   4,
   -6,
   -6,
   -3,
   2,
   -3,
   -6,
   2,
   -1,
   2,
   2,
   2,
   -1,
   0,
   1,
   4,
   -1,
   -6,
   -3,
   1,
   -11,
   4,
   4,
   2,
   -1,
   -3,
   6,
   13,
   -3]

def v16M3 : List ℤ :=
  [2,
   -3,
   -3,
   -1,
   1,
   4,
   6,
   -3,
   -6,
   -6,
   2,
   -3,
   -3,
   2,
   2,
   2,
   1,
   -1,
   1,
   -1,
   -3,
   -1,
   1,
   -3,
   2,
   2,
   2,
   -1,
   0,
   1,
   2,
   1,
   -1,
   1,
   -1,
   -1,
   -1,
   -1,
   1]

def v16M : List ℤ :=
  v16M0 ++ v16M1 ++ v16M2 ++ v16M3

theorem v16Head : 230 < v16E.length ∧ v16M.length = v16E.length ∧
    List.IsChain (fun a b => lexLT a b = true) v16E := by
  decide +kernel

theorem v16Len : v16E.length = 231 := by
  decide +kernel

theorem v16Rows0 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (0 + j) := by
  decide +kernel

theorem v16Rows1 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (16 + j) := by
  decide +kernel

theorem v16Rows2 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (32 + j) := by
  decide +kernel

theorem v16Rows3 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (48 + j) := by
  decide +kernel

theorem v16Rows4 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (64 + j) := by
  decide +kernel

theorem v16Rows5 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (80 + j) := by
  decide +kernel

theorem v16Rows6 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (96 + j) := by
  decide +kernel

theorem v16Rows7 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (112 + j) := by
  decide +kernel

theorem v16Rows8 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (128 + j) := by
  decide +kernel

theorem v16Rows9 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (144 + j) := by
  decide +kernel

theorem v16Rows10 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (160 + j) := by
  decide +kernel

theorem v16Rows11 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (176 + j) := by
  decide +kernel

theorem v16Rows12 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (192 + j) := by
  decide +kernel

theorem v16Rows13 : ∀ j < 16, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (208 + j) := by
  decide +kernel

theorem v16Rows14 : ∀ j < 7, FastRowAt (2 ^ 16) 230 v16E v16T v16K v16M (224 + j) := by
  decide +kernel

theorem v16Fast : CertFast (2 ^ 16) v16E v16T v16K v16M 230 := by
  refine ⟨v16Head.1, v16Head.2.1, v16Head.2.2, fun i hi => ?_⟩
  rw [v16Len] at hi
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block v16Rows0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block v16Rows1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block v16Rows2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block v16Rows3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 80 with h | h
  · exact rows_of_block v16Rows4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 96 with h | h
  · exact rows_of_block v16Rows5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 112 with h | h
  · exact rows_of_block v16Rows6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 128 with h | h
  · exact rows_of_block v16Rows7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 144 with h | h
  · exact rows_of_block v16Rows8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 160 with h | h
  · exact rows_of_block v16Rows9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 176 with h | h
  · exact rows_of_block v16Rows10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 192 with h | h
  · exact rows_of_block v16Rows11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 208 with h | h
  · exact rows_of_block v16Rows12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 224 with h | h
  · exact rows_of_block v16Rows13 i (by omega) (by omega)
  exact rows_of_block v16Rows14 i (by omega) (by omega)

theorem v16Cert_valid :
    CertValid (2 ^ 16) v16E (fastC v16T) (fastU v16E.length v16K) v16M 230 :=
  certFast_valid v16Fast

def v16S0 : List (List ℤ) :=
  [[1],
   [-1, 1],
   [0, -1, 1],
   [0, -1, 1],
   [0, 1, -1, -1, 1],
   [0, 1, -1, -1, 1],
   [0, -1, 1, 1, -1, -1, 1],
   [0, 0, -1, 1]]

def v16S1 : List (List ℤ) :=
  [[0, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, -1, 1],
   [0, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 1, -1, -1, 1],
   [0, 1, -1, -2, 1, 2, -1, 1, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 1, -1, -1, -1, 1],
   [0, -1, 1, 2, -1, -3, 1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, -1, 1]]

def v16S2 : List (List ℤ) :=
  [[0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, -1, 1, 2, -1, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -1, 1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, -1, 1, 0, 1, -1, 0, -1, 1],
   [0, 1, -1, -3, 1, 4, -1, 2, -3, -1, 1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, 0, -2, 1, 2, -1, 1, -1, -1, 1]]

def v16S3 : List (List ℤ) :=
  [[0, 0, 0, 1, 0, -2, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1],
   [0, 1, -1, -3, 1, 4, -1, 3, -3, -1, 1, -4, 2, 1, -1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 1, -1, -1, 0, -3, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 3, -2, -1, -4, 1, 2, -1, 2, 1, -1, -1, 1, -1, -1, 1],
   [0, -1, 1, 4, -1, -6, 1, -4, 4, 2, -1, 7, -3, -3, 1, 1, -3, -3, 2, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1]]

def v16S4 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, -1, 0, 1, 0, 2, -1, 0, 0, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 2, -1, -1, -4, 1, 1, -1, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, -1, 0, 1, 2, -1, 0, -2, 1, -1, 2, 0, -1, 1, -1, 0, -1, 1],
   [0, -1, 1, 4, -1, -5, 1, -5, 4, 1, -1, 7, -3, -2, 1, 2, -4, -2, 2, 1, 1, -1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -2, 1, 1, 0, 5, -1, -1, 0, 1, -2, -4, 1, 1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -3, 2, 1, 0, 5, -1, -2, 1, -3, -3, 1, 1, 1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1]]

def v16S5 : List (List ℤ) :=
  [[0, 0, 0, 1, 0, -2, 0, -2, 1, 1, 3, -1, -1, 1, -1, -1, 1, 0, -1, 1, 1, -1, 0, -1, 1],
   [0, 1, -1, -5, 1, 8, -1, 7, -5, -3, 1, -12, 4, 4, -1, -3, 6, 6, -3, -3, -1, 1, 4, -3, -6, 2, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -2, 1, 2, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, 0, -3, 1, 0, 0, 4, -1, 0, 0, 3, -3, -1, 1, -4, 2, 1, -1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -2, 1, 1, 0, 5, -1, -1, 1, -2, -4, 1, 1, -3, 1, 2, 1, -1, 0, 1, 3, -1, -1, 0, -1, -1, 1]]

def v16S6 : List (List ℤ) :=
  [[0, 0, 0, 2, 0, -3, 0, -5, 2, 1, 7, -1, -2, 4, -4, -2, 1, 1, -5, 2, 3, -1, -1, 2, 1, -1, -1, 1, -1, -1, 1],
   [0, 1, -1, -5, 1, 7, -1, 8, -5, -2, 1, -13, 4, 3, -1, -5, 7, 5, -3, -2, -1, 1, 8, -4, -5, 2, 0, 1, 1, -1, 1, -3, -3, 2, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, -1, 0, 1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 1, -1, -1, 0, -2, 2, 0, 0, 1, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 3, -1, -1, 0, -7, 1, 1, 0, -2, 3, 5, -1, -1, 0, 0, 5, -2, -5, 1, -1, 1, 0, -1, -4, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 5, -2, -1, 0, -8, 1, 2, 0, -4, 5, 4, -1, -1, -1, 6, -2, -6, 1, -1, 1, 1, 1, -3, -2, 1, 1, 2, 2, -1, -1, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, -3, 0, 5, 0, 5, -3, -2, 0, -9, 2, 3, -2, 4, 5, -1, -2, -1, 4, -2, -5, -1, 1, 2, 0, -1, -3, 1, 3, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, -1, 1, 7, -1, -11, 1, -12, 7, 4, -1, 21, -5, -6, 1, 7, -11, -11, 4, 4, 2, -1, -12, 6, 13, -3, 2, -3, -3, 1, -1, 4, 6, -3, -6, -3, 2, -3, 2, 2, 1, -1, 1, -1, -3, 1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1]]

def v16S7 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 2, -1, 0, 0, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 2, -1, -1, 0, -4, 1, 1, -1, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 2, -1, 0, 0, -2, 1, -1, 2, 0, -1, 1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 1, 0, 4, -1, 0, 0, -5, 1, 0, 0, -5, 4, 1, -1, 0, 0, 0, 7, -3, -2, 1, 2, -4, -2, 2, 1, 1, -1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, -2, 1, 1, 0, 0, 3, -1, 1, -1, -1, -1, 1]]

def v16S8 : List (List ℤ) :=
  [[0, 0, 0, -1, 0, 2, 0, 3, -1, -1, 0, -7, 1, 1, 0, -3, 3, 5, -1, -1, 7, -2, -4, 1, -1, 1, 1, -2, -5, 1, 2, 1, -1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 5, -2, -1, 0, -8, 1, 2, -4, 5, 4, -1, -1, -1, 7, -2, -5, -1, 1, 1, 1, -4, -4, 2, 1, 2, 1, -1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 3, -1, -1, -5, 1, 1, -3, 2, 2, -1, 0, 4, -2, -2, 1, 1, -1, -1, 2, 0, -1, -1, 1, 1, -1, 0, -1, 1],
   [0, -1, 1, 6, -1, -9, 1, -12, 6, 3, -1, 20, -5, -4, 1, 10, -11, -9, 4, 3, 1, -1, -16, 7, 10, -3, 1, -2, -2, 1, -3, 7, 7, -4, -5, -2, 2, -1, 1, 1, 1, -1, 4, -3, -6, 2, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 1, 0, -1, -1, 0, 0, 0, -3, 0, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -5, 0, 0, -3, 2, 4, 0, 0, 7, -1, -4, -1, 0, 1, -2, -5, 2, 1, 2, -2, 1, 3, 1, -1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -4, 1, 1, 0, 10, -1, -1, 0, 4, -4, -8, 1, 1, 0, 0, -11, 3, 7, -1, 2, -1, 0, 0, -1, 3, 10, -2, -5, -1, 1, -3, 1, 2, -1, -5, 1, -3, 3, 1, -1, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1]]

def v16S9 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 0, 1, 0, 0, 1, -1, 0, 0, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -7, 2, 1, 0, 11, -1, -2, 0, 7, -7, -5, 1, 1, 1, 0, -11, 3, 9, -1, 1, -1, -1, -2, 6, 5, -2, -3, -4, 1, -3, 1, 1, 3, -2, -6, 1, -1, 1, 2, 1, 3, -1, -1, 0, -1, -1, 1, 1, 2, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -8, 3, 2, 0, 14, -2, -3, 0, 7, -7, -7, 1, 2, 1, -12, 4, 9, -1, 1, -1, -2, -2, 4, 6, -1, -5, -2, -2, 1, 1, 1, 3, -2, -5, 1, -1, 1, 3, 1, 1, -1, -1, -1, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -3, 2, 1, 0, 6, -1, -2, 1, -3, -4, 1, 1, 1, -3, 1, 4, 1, -1, -1, 0, 1, 4, -1, -2, -1, -1, 1, 0, 0, 0, -2, -2, 2, 1, 1, -1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
   [0, 1, -1, -9, 1, 14, -1, 19, -9, -5, 1, -34, 6, 8, -1, -15, 18, 18, -5, -5, -3, 1, 28, -10, -23, 4, -3, 4, 4, -1, 4, -11, -17, 6, 12, 6, -3, 6, -3, -3, -1, 1, -6, 4, 13, -3, 4, -6, -6, 2, -3, -3, 2, 2, 2, -1, 0, 1, 2, -1, -3, -1, 1, -3, 2, 2, 1, -1, 0, 1, 2, -1, 0, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -2, 1, 2, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1]]

def v16S10 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -3, 1, 0, 0, 4, -1, 0, 0, 3, -3, -1, 1, -4, 2, 1, -1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, -2, 1, 1, 0, 0, 5, -1, -1, 0, 0, 1, -2, -4, 1, 1, -3, 1, 2, 1, -1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -3, 0, 0, -5, 2, 1, 0, 0, 7, -1, -2, 0, 4, -4, -2, 1, 1, -5, 2, 3, -1, -1, 2, 1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, 0, -5, 1, 0, 0, 7, -1, 0, 0, 8, -5, -2, 1, 0, 0, 0, -13, 4, 3, -1, 0, 0, 0, 0, -5, 7, 5, -3, -2, -1, 1, 8, -4, -5, 2, 0, 1, 1, -1, 1, -3, -3, 2, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 2, 0, -1, -1, 0, 0, -4, 1, 1, -1, 0, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, -2, 1, 1, 0, 4, -2, 0, 1, -2, -2, 1, 1, -2, 3, 0, -1, 0, 1, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -4, 1, 1, 0, 9, -1, -1, 0, 5, -4, -6, 1, 1, 0, 0, -12, 3, 6, -1, 1, -1, -2, 4, 9, -2, -4, -1, 1, -2, 1, 5, -2, -6, 1, -2, 2, 1, 1, -1, 0, -1, -4, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -1, -1, 1]]

def v16S11 : List (List ℤ) :=
  [[0, 0, 0, 2, 0, -3, 0, -7, 2, 1, 0, 11, -1, -2, 0, 9, -7, -5, 1, 1, 1, -14, 3, 8, -1, 1, -1, -1, -5, 8, 6, -2, -2, -3, -2, 1, 1, 7, -3, -8, 2, -1, 1, 2, 1, -1, 1, -3, -2, 1, 1, 2, 2, -1, -1, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -8, 3, 2, 0, 14, -2, -3, 7, -7, -7, 1, 2, 1, -13, 4, 8, 1, -1, -2, -2, 5, 8, -2, -5, -2, -1, 1, 1, 4, -2, -6, -2, 2, 3, 1, -1, 0, -1, -3, 1, 3, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 1, -1, -8, 1, 12, -1, 19, -8, -4, 1, -32, 6, 6, -1, -19, 18, 15, -5, -4, -2, 1, 33, -11, -19, 4, -2, 3, 3, -1, 8, -15, -17, 7, 10, 5, -3, 3, -2, -2, -1, 1, -13, 7, 16, -4, 3, -5, -5, 2, -1, -1, 1, 1, 1, -1, -1, 4, 6, -3, -6, -3, 2, -3, 2, 2, 1, -1, 1, -1, -3, 1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 1, 0, 1, 0, 0, 0, 5, 0, -1, -1, 0, 1, 0, -2, 0, -4, 1, 1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 5, 0, 0, 3, -2, -4, 0, 0, 0, -8, 1, 4, 1, 0, 0, -1, 3, 8, -1, -2, -1, -2, 0, 3, -1, -6, -4, 2, 1, 1, 1, 0, -1, -3, 1, 1, 1, 4, -1, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 3, 0, 0, 2, -1, -3, 0, 0, -5, 1, 2, 1, 0, -1, 1, 4, -2, 0, -1, 0, 2, -1, -2, -1, 1, 1, 0, -1, 2, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 5, -1, -1, 0, -13, 1, 1, 0, -7, 5, 11, -1, -1, 0, 0, 19, -4, -9, 1, -3, 1, 0, 0, 3, -6, -18, 3, 7, 1, -1, 4, -1, 0, 0, 0, -7, 3, 12, -2, 7, -5, -2, 1, -3, -1, 1, 0, 1, 5, -1, -5, -1, 1, -7, 3, 1, 1, -1, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1]]

def v16S12 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 5, 0, 0, 5, -3, -2, 0, 0, -8, 1, 4, 0, 0, -2, 4, 3, -1, -2, -1, 3, -1, -5, 0, 1, 0, 2, 0, -1, -1, 1, 2, 1, -1, -1, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 9, -2, -1, 0, -16, 1, 2, 0, -12, 9, 9, -1, -1, -1, 0, 22, -4, -13, 1, -2, 1, 1, 0, 6, -11, -13, 3, 5, 5, -1, 5, -1, -1, -10, 4, 15, -2, 3, -3, -4, 1, -2, -4, 1, 1, -1, 4, 4, -2, -3, -4, 1, -5, 1, 2, 0, 1, 3, -1, 1, -1, 1, -1, -3, 1, 0, 1, 2, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, -3, 0, 5, 0, 11, -3, -2, 0, -19, 2, 3, 0, -12, 10, 9, -1, -2, -1, 0, 21, -6, -13, 1, -1, 1, 2, 4, -8, -11, 2, 8, 4, -1, 3, -1, -1, -1, -7, 4, 11, -1, 2, -2, -5, -2, -3, 1, 1, 1, 0, 1, 4, -1, -6, -2, 1, -3, 1, 1, 2, 3, 1, -1, -1, 0, 0, -1, -1, 1, 1, 2, 1, -1, -1, -1, -1, 1],
   [0, 0, 0, -5, 0, 8, 0, 12, -5, -3, 0, -21, 3, 5, 0, -9, 11, 11, -2, -3, -2, 17, -5, -14, 1, -2, 2, 3, 2, -7, -13, 3, 7, 4, 3, -1, -2, -1, -4, 2, 12, -1, 6, -5, -5, -2, -1, 1, 2, 0, 1, 3, -1, -3, -2, -6, 2, 3, 1, -1, 2, 1, -1, -1, 0, 0, -1, 0, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1],
   [0, -1, 1, 12, -1, -19, 1, -31, 12, 7, -1, 55, -8, -11, 1, 30, -29, -29, 6, 7, 4, -1, -56, 16, 38, -5, 5, -5, -6, 1, -11, 24, 36, -10, -21, -11, 4, -10, 4, 4, 2, -1, 19, -10, -35, 6, -11, 12, 13, -3, 6, 6, -3, -3, -3, 1, 1, -5, -10, 4, 12, 6, -3, 13, -6, -6, -3, 2, 1, -3, -6, 2, -1, 2, 2, 1, -1, -1, 1, 4, -1, 2, -3, -3, 1, -3, -3, 2, 2, 2, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1]]

def v16S13 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 2, -1, 0, 0, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 2, -1, -1, 0, -4, 1, 1, -1, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 2, -1, 0, 0, -2, 1, -1, 2, 0, -1, 1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 4, -1, 0, 0, 0, 0, 0, -5, 1, 0, 0, -5, 4, 1, -1, 0, 0, 0, 7, -3, -2, 1, 2, -4, -2, 2, 1, 1, -1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, -2, 1, 1, 0, 0, 3, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 3, -1, -1, 0, 0, -7, 1, 1, 0, 0, 0, -3, 3, 5, -1, -1, 0, 0, 7, -2, -4, 1, -1, 1, 1, -2, -5, 1, 2, 1, -1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 3, 0, 0, 5, -2, -1, 0, 0, 0, -8, 1, 2, 0, 0, 0, -4, 5, 4, -1, -1, -1, 0, 0, 7, -2, -5, -1, 1, 1, 1, -4, -4, 2, 1, 2, 1, -1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 3, -1, -1, 0, 0, -5, 1, 1, 0, -3, 2, 2, -1, 0, 0, 4, -2, -2, 1, 1, -1, -1, 2, 0, -1, -1, 1, 1, -1, 0, -1, 1]]

def v16S14 : List (List ℤ) :=
  [[0, 0, 0, -1, 0, 1, 0, 6, -1, 0, 0, -9, 1, 0, 0, -12, 6, 3, -1, 0, 0, 0, 20, -5, -4, 1, 0, 0, 0, 0, 10, -11, -9, 4, 3, 1, -1, 0, 0, 0, 0, 0, -16, 7, 10, -3, 1, -2, -2, 1, -3, 7, 7, -4, -5, -2, 2, -1, 1, 1, 1, -1, 4, -3, -6, 2, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, -2, 0, 1, 1, 0, 0, 0, 5, 0, -1, -1, 1, 0, -2, -4, 1, 1, 0, 0, -3, 0, 1, 2, 1, -1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 5, 0, 0, 5, -2, -4, 0, 0, -12, 1, 4, 1, 0, -4, 4, 9, -2, -1, -2, 9, -2, -7, -2, 1, 1, 1, 1, -2, -6, 3, 1, 3, -1, -2, 1, 3, 1, -1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 5, -1, -1, 0, -12, 1, 1, 0, -8, 5, 9, -1, -1, 0, 0, 21, -4, -8, 1, -2, 1, 0, 0, 5, -7, -18, 3, 6, 1, -1, 3, -1, -13, 4, 12, -2, 5, -4, -1, 1, -2, -1, 1, -1, 3, 11, -2, -6, -1, 1, -5, 2, 0, 1, 1, -1, 2, -1, -5, 1, -3, 3, 1, -1, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 2, -1, 0, 0, -2, 1, 0, -1, 2, 0, -1, 0, 1, -2, 0, 1, 0, -1, 0, 2, 0, -1, 0, 1, -1, 0, 0, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 9, -2, -1, 0, -14, 1, 2, 0, -14, 9, 6, -1, -1, -1, 0, 22, -4, -11, 1, -1, 1, 1, 9, -13, -10, 3, 4, 5, -1, 3, -1, -1, -14, 5, 15, -2, 2, -2, -3, -1, -3, 1, 1, -2, 7, 6, -3, -4, -6, 2, -4, 1, 2, 1, 1, -1, 3, -2, -6, 1, -1, 1, 2, 1, 3, -1, -1, 0, -1, -1, 1, 1, 2, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, -3, 0, 5, 0, 11, -3, -2, 0, -19, 2, 3, 0, -15, 10, 9, -1, -2, -1, 26, -6, -12, 1, -1, 1, 2, 9, -11, -13, 2, 7, 3, 2, -1, -1, -1, -15, 6, 14, -2, 2, -2, -5, -1, -1, 1, 1, -2, 4, 7, -1, -7, -2, -3, 2, 1, 2, 1, -1, 3, -2, -5, 1, -1, 1, 3, 1, 1, -1, -1, -1, 2, 1, -1, -1, -1, 1]]

def v16S15 : List (List ℤ) :=
  [[0, 0, 0, -2, 0, 3, 0, 5, -2, -1, 0, -9, 1, 2, -4, 5, 5, -1, -1, -1, 9, -2, -6, -1, 1, 1, 1, -4, -8, 2, 3, 2, 1, -1, 0, -3, 1, 6, 3, -3, -2, -1, 1, 0, 1, 4, -1, -2, -1, -2, 2, 0, 0, 1, -1, 0, 0, -2, -2, 2, 1, 1, -1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
   [0, -1, 1, 10, -1, -15, 1, -28, 10, 5, -1, 48, -7, -8, 1, 34, -27, -23, 6, 5, 3, -1, -62, 16, 31, -5, 3, -4, -4, 1, -19, 29, 35, -11, -17, -9, 4, -6, 3, 3, 1, -1, 34, -14, -36, 7, -7, 10, 10, -3, 3, 3, -2, -2, -2, 1, 4, -12, -19, 7, 15, 7, -4, 9, -5, -5, -2, 2, 0, -1, -2, 1, 0, 1, 1, 1, -1, -6, 4, 13, -3, 4, -6, -6, 2, -3, -3, 2, 2, 2, -1, 0, 1, 2, -1, -3, -1, 1, -3, 2, 2, 1, -1, 0, 1, 2, -1, 0, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, -1, 0, 1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 1, -1, -1, 0, 0, 0, -2, 0, 2, 0, 0, 1, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, -1, 0, -1, 0, 0, 0, -7, 0, 1, 0, 0, 1, 0, -2, 0, 3, 0, 5, -1, -1, 0, 0, 0, 0, 5, 0, -2, 0, 0, -5, 1, -1, 1, 0, -1, -4, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -5, 0, 0, 0, -5, 2, 4, 0, 0, 0, 13, -1, -4, 0, -1, 0, 0, 4, -5, -12, 1, 2, 1, 2, 0, 0, -10, 2, 11, -1, 5, -2, -1, -1, -1, 0, -1, 3, 8, -1, -3, -2, -8, 2, 1, -1, 1, 1, 2, -1, -5, 1, -2, 1, 1, 1, 3, -1, 2, -1, -1, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -8, 0, 0, -5, 3, 7, 0, 0, 0, 14, -2, -6, -2, 0, 0, 2, -4, -14, 1, 4, 1, 3, 0, 0, -6, 2, 9, 6, -2, -2, -2, -1, 0, 0, 1, 7, -1, -5, -1, -6, 1, 1, -1, 1, 2, 0, 0, -2, -4, 2, 1, 4, 1, -1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -7, 1, 1, 0, 18, -1, -1, 0, 12, -7, -15, 1, 1, 0, 0, -33, 5, 13, -1, 4, -1, 0, 0, -7, 11, 32, -4, -9, -2, 1, -6, 1, 0, 0, 0, 19, -6, -24, 3, -13, 7, 3, -1, 4, 2, -1, 0, 0, 0, 1, -4, -18, 3, 12, 3, -2, 16, -5, -2, -1, 1, 2, -3, -3, 1, -2, 1, 7, -1, 7, -5, -2, 1, -7, -4, 3, 1, 1, -1, -3, 2, 2, 1, -1, 1, -1, -3, 1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1]]

def v16S16 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -5, 0, 0, -5, 3, 2, 0, 0, 0, 9, -1, -4, 0, 0, 0, 2, -5, -5, 1, 1, 2, 1, 0, -4, 1, 7, 1, -1, -1, 0, -2, 0, 2, 3, -1, -1, -3, -3, 1, 0, 0, 1, 1, 0, 0, -3, -1, 1, 1, 3, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, -7, 0, 0, -7, 3, 5, 0, 0, 14, -2, -5, -1, 0, 5, -5, -8, 3, 1, 2, 0, -8, 3, 7, 1, -2, -1, -1, -1, 2, 3, -4, -1, -2, 1, 2, 0, 1, -1, -2, 0, 2, 1, 1, -1, -1, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -11, 2, 1, 0, 21, -1, -2, 0, 19, -11, -13, 1, 1, 1, 0, -36, 5, 17, -1, 3, -1, -1, 0, -13, 18, 23, -4, -7, -6, 1, -7, 1, 1, 0, 0, 22, -7, -28, 3, -7, 5, 6, -1, 3, 5, -1, -1, 3, -10, -11, 4, 8, 8, -2, 13, -3, -4, -1, 1, 1, -2, -5, 1, -1, 1, -4, 3, 11, -2, 2, -3, -5, 1, -2, -7, 1, 2, -2, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -2, -2, 1, -2, 1, 2, 1, -1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -14, 3, 2, 0, 27, -2, -3, 0, 20, -13, -16, 1, 2, 1, 0, -40, 8, 19, -1, 3, -1, -2, 0, -11, 15, 26, -3, -12, -5, 1, -6, 1, 1, 1, 21, -8, -24, 2, -6, 4, 8, -1, 4, 4, -1, -1, -1, 2, -5, -13, 2, 13, 4, -1, 9, -2, -2, -3, 0, -1, -6, 1, -1, 1, 1, -3, 2, 7, -1, 3, -3, -5, 1, -5, -3, 1, 1, 2, 0, 1, 2, 2, -1, -1, 1, -2, -2, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 5, 0, -8, 0, -15, 5, 3, 0, 26, -3, -5, 0, 14, -14, -13, 2, 3, 2, 0, -27, 7, 18, -1, 2, -2, -3, -4, 12, 20, -5, -10, -6, 1, -4, 1, 2, 1, 9, -4, -20, 1, -8, 7, 7, 3, 3, -1, -1, -2, 0, -3, -10, 3, 9, 5, -1, 10, -2, -5, -2, 1, -2, -3, -1, 1, 1, 1, 0, 0, 5, 0, 6, -5, -3, -6, -4, 2, 1, 3, -2, 1, 2, 1, 1, -1, -1, 0, 0, 0, 0, 0, -1, 0, -2, 2, -1, 2, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -9, 3, 2, 0, 15, -2, -3, 0, 10, -8, -7, 1, 2, 1, -17, 4, 10, -1, 1, -1, -2, -5, 8, 10, -2, -5, -3, -2, 1, 1, 1, 9, -3, -13, 2, -4, 3, 4, 1, 1, -1, -1, 1, -3, -5, 1, 4, 3, 6, -3, -2, -1, 1, -1, -1, 1, 0, -2, 1, 4, -1, 1, -1, -2, -1, -2, 2, 1, -1, 1, 1, -1, 1, -1, -1, 1, 0, 1, -1, 0, -1, 1],
   [0, 1, -1, -15, 1, 24, -1, 45, -15, -9, 1, -81, 10, 14, -1, -53, 42, 44, -7, -9, -5, 1, 101, -23, -57, 6, -8, 6, 8, -1, 27, -45, -68, 15, 32, 17, -5, 16, -5, -5, -3, 1, -51, 20, 73, -10, 23, -20, -22, 4, -10, -10, 4, 4, 4, -1, -5, 17, 34, -10, -31, -16, 6, -33, 12, 12, 6, -3, -3, 6, 12, -3, 2, -3, -3, -1, 1, 8, -5, -22, 4, -11, 12, 12, -3, 13, 12, -6, -6, -6, 2, 4, -3, -6, -3, 2, -3, 2, 2, 2, -1, 0, -1, -3, 1, 4, 2, -1, 6, -3, -3, -1, 1, 1, -3, -6, 2, -1, 2, 2, 1, -1, -1, -1, 1, 2, 2, -1, 1, 1, -1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1]]

def v16S17 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -2, 1, 2, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -3, 1, 0, 0, 4, -1, 0, 0, 3, -3, -1, 1, -4, 2, 1, -1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 1, 1, 0, 0, 5, -1, -1, 0, 0, 1, -2, -4, 1, 1, -3, 1, 2, 1, -1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -3, 0, 0, 0, -5, 2, 1, 0, 0, 7, -1, -2, 0, 4, -4, -2, 1, 1, -5, 2, 3, -1, -1, 2, 1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -5, 1, 0, 0, 0, 0, 0, 7, -1, 0, 0, 0, 0, 0, 0, 8, -5, -2, 1, 0, 0, 0, -13, 4, 3, -1, 0, 0, 0, 0, -5, 7, 5, -3, -2, -1, 1, 8, -4, -5, 2, 0, 1, 1, -1, 1, -3, -3, 2, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -1, -1, 0, 0, 0, -4, 1, 1, -1, 0, 1, 2, -1, 2, -1, -1, -1, 1]]

def v16S18 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, -2, 1, 1, 0, 0, 4, -2, 0, 0, 1, -2, -2, 1, 1, -2, 3, 0, -1, 0, 1, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, -4, 1, 1, 0, 0, 0, 0, 9, -1, -1, 0, 0, 0, 5, -4, -6, 1, 1, 0, 0, 0, 0, -12, 3, 6, -1, 1, -1, 0, 0, 0, -2, 4, 9, -2, -4, -1, 1, -2, 1, 5, -2, -6, 1, -2, 2, 1, 1, -1, 0, -1, -4, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -3, 0, 0, 0, -7, 2, 1, 0, 0, 0, 11, -1, -2, 0, 0, 0, 0, 9, -7, -5, 1, 1, 1, 0, 0, 0, -14, 3, 8, -1, 1, -1, -1, 0, 0, -5, 8, 6, -2, -2, -3, -2, 1, 1, 7, -3, -8, 2, -1, 1, 2, 1, -1, 1, -3, -2, 1, 1, 2, 2, -1, -1, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -5, 0, 0, -8, 3, 2, 0, 0, 0, 14, -2, -3, 0, 0, 0, 7, -7, -7, 1, 2, 1, 0, 0, 0, -13, 4, 8, 1, -1, -2, 0, 0, -2, 5, 8, -2, -5, -2, -1, 1, 1, 4, -2, -6, -2, 2, 3, 1, -1, 0, -1, -3, 1, 3, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, 0, -8, 1, 0, 0, 12, -1, 0, 0, 19, -8, -4, 1, 0, 0, 0, -32, 6, 6, -1, 0, 0, 0, 0, -19, 18, 15, -5, -4, -2, 1, 0, 0, 0, 0, 0, 33, -11, -19, 4, -2, 3, 3, -1, 0, 0, 0, 0, 0, 0, 8, -15, -17, 7, 10, 5, -3, 3, -2, -2, -1, 1, -13, 7, 16, -4, 3, -5, -5, 2, -1, -1, 1, 1, 1, -1, -1, 4, 6, -3, -6, -3, 2, -3, 2, 2, 1, -1, 1, -1, -3, 1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, -2, 1, 1, 0, 0, 3, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, -1, 0, -1, 0, 0, 0, -7, 0, 1, 1, 0, -3, 0, 3, 0, 5, -1, -1, 0, 0, 7, 0, -2, -4, 1, -1, 1, 1, 0, -2, 0, -5, 1, 2, 1, -1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -5, 0, 0, -5, 2, 4, 0, 0, 0, 13, -1, -4, -1, 0, 0, 4, -5, -12, 1, 2, 1, 2, 0, -11, 2, 10, 5, -2, -1, -1, -1, -1, 4, 11, -2, -3, -2, -6, 1, -1, 1, 1, 3, -1, -7, -5, 3, 1, 1, 2, 1, -1, 0, -1, -3, 1, 1, 1, 4, -1, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1]]

def v16S19 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -3, 0, 0, -3, 1, 3, 0, 0, 8, -1, -2, -1, 0, 3, -2, -7, 2, 0, 1, 0, -7, 2, 4, 2, -1, -1, 0, -1, 1, 5, -4, 0, -2, 1, 1, 2, -1, -2, -1, 1, 2, 0, -1, -1, 2, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -6, 1, 1, 0, 15, -1, -1, 0, 12, -6, -12, 1, 1, 0, 0, -32, 5, 10, -1, 3, -1, 0, 0, -10, 11, 29, -4, -8, -1, 1, -4, 1, 0, 0, 0, 26, -7, -21, 3, -10, 6, 2, -1, 3, 1, -1, 3, -7, -23, 4, 12, 2, -2, 11, -4, -1, -1, 1, 1, -2, -2, 1, -7, 3, 13, -2, 8, -6, -2, 1, -5, -2, 2, -1, 1, 1, 1, -1, 0, 1, 5, -1, -5, -1, 1, -7, 3, 1, 1, -1, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, -5, 0, 0, -8, 3, 2, 0, 0, 13, -1, -4, 0, 0, 7, -7, -5, 1, 2, 1, -11, 2, 9, 0, -1, 0, -2, -2, 5, 4, -2, -4, -2, 1, 1, 3, -1, -6, 0, 2, 0, 3, -1, 0, -1, -1, 1, 2, 1, -1, -1, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -11, 2, 1, 0, 19, -1, -2, 0, 21, -11, -10, 1, 1, 1, 0, -38, 5, 15, -1, 2, -1, -1, 0, -18, 20, 22, -4, -6, -6, 1, -5, 1, 1, 32, -8, -28, 3, -5, 4, 5, -1, 2, 4, -1, -1, 7, -15, -17, 5, 8, 9, -2, 10, -2, -3, 0, -1, -3, 1, -1, 1, -11, 5, 18, -3, 3, -4, -6, 2, -2, -6, 1, 2, 0, 1, 1, -1, -1, 4, 4, -2, -3, -4, 1, -5, 1, 2, 0, 1, 3, -1, 1, -1, 1, -1, -3, 1, 0, 1, 2, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -14, 3, 2, 0, 24, -2, -3, 0, 23, -13, -11, 1, 2, 1, 0, -40, 8, 16, -1, 1, -1, -2, -16, 18, 20, -3, -10, -5, 1, -3, 1, 1, 1, 28, -10, -24, 2, -3, 3, 7, 2, 3, -1, -1, -1, 4, -9, -15, 3, 14, 6, -2, 6, -2, -2, -3, -3, -1, 1, 1, -7, 4, 12, -1, 3, -3, -6, -4, -4, 2, 1, 2, 1, 1, -1, 0, 1, 4, -1, -6, -2, 1, -3, 1, 1, 2, 3, 1, -1, -1, 0, 0, -1, -1, 1, 1, 2, 1, -1, -1, -1, -1, 1],
   [0, 0, 0, 5, 0, -8, 0, -17, 5, 3, 0, 29, -3, -5, 0, 21, -16, -14, 2, 3, 2, -38, 8, 19, -1, 2, -2, -3, -11, 18, 24, -5, -10, -6, -3, 1, 2, 1, 21, -7, -26, 2, -8, 7, 8, 2, 1, -1, -2, 2, -8, -16, 4, 10, 6, 9, -3, -5, -2, 1, -2, -1, 1, 1, -4, 2, 13, -1, 7, -6, -6, -3, -2, 2, 3, -1, 1, 1, -1, 0, 1, 3, -1, -3, -2, -6, 2, 3, 1, -1, 2, 1, -1, -1, 0, 0, -1, 0, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1],
   [0, 1, -1, -13, 1, 20, -1, 43, -13, -7, 1, -74, 9, 11, -1, -61, 41, 36, -7, -7, -4, 1, 111, -24, -49, 6, -5, 5, 6, -1, 41, -53, -65, 16, 28, 15, -5, 10, -4, -4, -2, 1, -75, 26, 73, -11, 16, -17, -19, 4, -6, -6, 3, 3, 3, -1, -12, 29, 46, -14, -33, -17, 7, -23, 10, 10, 5, -3, -1, 3, 6, -2, 1, -2, -2, -1, 1, 20, -11, -39, 7, -13, 15, 16, -4, 9, 9, -5, -5, -5, 2, 1, -1, -2, -1, 1, -1, 1, 1, 1, -1, 1, -5, -10, 4, 12, 6, -3, 13, -6, -6, -3, 2, 1, -3, -6, 2, -1, 2, 2, 1, -1, -1, 1, 4, -1, 2, -3, -3, 1, -3, -3, 2, 2, 2, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1]]

def v16S20 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, -3, 0, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, -3, 0, 2, 4, 0, 0, 0, 0, 0, 7, -1, 0, -4, -1, 0, 1, 0, -2, -5, 0, 2, 1, 2, -2, 1, 3, 1, -1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 10, 0, -1, 0, 0, -1, 0, 4, 0, -4, 0, -8, 1, 0, 0, 1, 0, 0, 0, 0, -11, 0, 3, 0, 0, 7, -1, 2, -1, 0, 0, -1, 0, 3, 0, 10, -2, 0, 0, -5, -1, 1, -3, 1, 2, -1, -5, 1, -3, 3, 1, -1, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 1, -1, -1, 0, 0, -2, 2, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 5, 0, 0, 0, 7, -2, -4, 0, 0, 0, 0, -18, 1, 4, 0, 1, 0, 0, -7, 7, 16, -1, -2, -1, 0, -2, 0, 0, 18, -3, -16, 1, -6, 2, 1, 1, 1, 0, 0, 2, -6, -16, 2, 6, 4, -1, 12, -2, -1, 1, -1, -1, 0, 0, -5, 2, 12, -1, 6, -3, -2, -4, -7, 2, 1, -3, 1, 1, 0, 1, 4, -1, -3, -2, 1, -7, 1, 1, -1, 1, 3, 1, -1, 1, 3, -1, -1, 0, -1, -1, 1, 1, 2, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 8, 0, 0, 0, 8, -3, -7, 0, 0, 0, -22, 2, 6, 0, 2, 0, 0, -7, 7, 21, -1, -4, -1, -3, 0, 0, 0, 19, -4, -16, 1, -8, 2, 2, 2, 1, 0, 0, 2, -4, -18, 1, 9, 2, 11, -2, -1, -1, 1, -1, -2, 0, -5, 2, 9, -1, 7, -2, -3, -6, -3, 1, 1, -2, 1, 1, 1, 4, -4, -6, 2, 1, -1, 1, 4, -1, 1, 1, -1, -1, -1, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 5, 0, 0, 3, -2, -4, 0, 0, 0, -9, 1, 4, 1, 0, 0, -1, 3, 10, -1, -2, -1, -2, 0, 0, 4, -1, -7, -5, 2, 1, 1, 1, 0, 0, -1, -7, 1, 3, 1, 5, -1, 0, 1, -1, -1, 0, 0, 0, 3, 6, -3, -1, -3, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, -3, 1, -2, 3, 1, -1, 1, -1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 9, -1, -1, 0, -23, 1, 1, 0, -19, 9, 19, -1, -1, 0, 0, 53, -6, -17, 1, -5, 1, 0, 0, 15, -18, -52, 5, 11, 3, -1, 8, -1, 0, 0, 0, -43, 10, 41, -4, 21, -9, -4, 1, -5, -3, 1, 0, 0, 0, -4, 11, 45, -6, -22, -6, 3, -29, 7, 3, 1, -1, -3, 4, 4, -1, 0, 0, 0, 0, 0, 10, -4, -24, 3, -21, 12, 6, -2, 15, 9, -5, -2, -2, 1, 6, -3, -3, -1, 1, 0, -1, -8, 1, 7, 1, -1, 16, -5, -2, -1, 1, 4, -7, -8, 3, 0, 1, 1, 1, -1, -3, -3, 2, 2, 2, -1, 0, 1, 2, -1, -3, -1, 1, -3, 2, 2, 1, -1, 0, 1, 2, -1, 0, -1, -1, -1, 1]]

def v16S21 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, 0, 0, 8, -3, -2, 0, 0, 0, -14, 1, 4, 0, 0, 0, 0, -7, 8, 7, -1, -1, -2, -1, 0, 0, 12, -2, -12, 1, -1, 1, 1, 0, 2, 0, 2, -6, -6, 1, 2, 5, 5, -1, -1, 0, 0, -1, -1, -3, 1, 9, -1, 1, -1, -2, 0, -6, 1, -1, 0, 1, 1, 0, 1, 1, 0, -1, -3, -3, 1, 1, 1, 2, 2, -1, -1, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 17, 0, 0, 17, -8, -11, 0, 0, 0, -36, 4, 13, 2, 0, 0, -11, 15, 25, -2, -6, -4, -5, 0, 0, 23, -6, -24, -7, 3, 4, 2, 4, 0, 2, -8, -17, 3, 9, 6, 11, -2, -1, 1, -1, -4, -1, -4, 2, 12, 6, -4, -5, -4, -6, 1, -2, 2, 1, 2, 0, 1, 3, -1, -3, -2, -5, 2, 1, -1, 1, 4, 1, 1, 1, -1, -1, -1, 0, 0, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 15, -2, -1, 0, -29, 1, 2, 0, -31, 15, 18, -1, -1, -1, 0, 61, -6, -24, 1, -4, 1, 1, 0, 26, -30, -41, 5, 9, 9, -1, 10, -1, -1, 0, 0, -49, 11, 51, -4, 13, -7, -8, 1, -4, -8, 1, 1, 0, 0, -9, 22, 31, -7, -16, -16, 3, -27, 5, 6, 1, -1, -2, 3, 7, -1, 2, -1, 15, -7, -32, 4, -9, 8, 11, -2, 7, 17, -3, -4, -1, 1, 5, -2, -5, -1, 1, -3, 1, 1, -5, -7, 3, 7, 7, -2, 12, -3, -5, -1, 1, 1, -2, -8, 1, -3, 2, -1, -4, 1, 3, 1, -1, 2, 1, -1, -1, 1, 4, -1, 1, -2, -3, 1, -1, -4, 1, 2, 1, -1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 3, 0, 0, 3, -1, -3, 0, 0, -7, 1, 2, 1, 0, -3, 2, 5, -2, 0, -1, 0, 5, -2, -3, -1, 1, 1, 0, 1, -1, -2, 3, 0, 1, -1, -1, 0, -1, 1, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, 0, 0, -1, 1],
   [0, 0, 0, -3, 0, 5, 0, 17, -3, -2, 0, -35, 2, 3, 0, -31, 16, 23, -1, -2, -1, 0, 64, -10, -25, 1, -5, 1, 2, 0, 23, -25, -44, 4, 16, 6, -1, 9, -1, -1, -1, 0, -44, 14, 42, -3, 12, -6, -11, 1, -6, -5, 1, 1, 1, -6, 13, 28, -4, -24, -8, 2, -19, 4, 4, 5, -1, -1, 2, 9, -1, 1, -1, -1, 10, -6, -20, 2, -8, 6, 11, -1, 11, 8, -2, -2, -3, 2, -1, -3, -4, 1, -3, 1, 1, 0, -1, -5, 1, 9, 2, -1, 8, -3, -2, -4, 1, 1, -2, -10, 1, -1, 1, 2, -1, -1, 1, 2, 1, 3, -1, -1, 0, 0, 1, 1, -1, -1, -3, -1, 1, 1, -1, 1, 1, 3, -1, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, -5, 0, 8, 0, 20, -5, -3, 0, -39, 3, 5, 0, -26, 19, 24, -2, -3, -2, 0, 57, -10, -28, 1, -5, 2, 3, 0, 13, -23, -46, 7, 16, 8, -1, 9, -1, -2, -1, -30, 9, 42, -2, 17, -11, -11, 1, -6, -5, 1, 1, 2, -2, 10, 30, -6, -19, -9, 1, -22, 3, 7, 3, -2, 4, 7, -1, 1, -1, -1, -1, 4, -2, -20, 1, -16, 12, 9, -1, 12, 8, -2, -2, -5, 3, -1, -4, -2, -2, 1, 1, 1, 0, -1, -3, 1, 3, 3, 0, 12, -2, -5, -1, 3, -7, -7, 2, -1, 1, 1, 2, -2, -1, 1, 3, 1, 1, -1, -1, 0, 0, 1, 0, 1, -1, -1, 0, -1, -2, 1, 1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, -8, 0, 13, 0, 25, -8, -5, 0, -42, 5, 8, 0, -32, 23, 19, -3, -5, -3, 0, 56, -12, -28, 2, -2, 3, 5, 20, -27, -31, 7, 15, 9, -1, 5, -2, -3, -2, -36, 12, 42, -5, 8, -9, -12, -3, -4, 1, 2, 3, -5, 13, 22, -5, -19, -11, 2, -18, 7, 7, 4, -1, 2, 4, 1, -1, -2, -1, 9, -5, -21, 3, -7, 7, 10, 8, 11, -3, -5, -5, 3, -2, -3, -1, -1, 1, 2, 0, -1, -5, 1, 7, 3, -1, 9, -4, -3, -2, 1, -2, -7, -2, 2, 3, 1, -1, -3, 1, 3, 1, 1, -1, -1, 0, 0, 1, 0, 1, -1, -1, -2, -2, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1],
   [0, -1, 1, 20, -1, -32, 1, -67, 20, 12, -1, 124, -13, -19, 1, 94, -63, -70, 9, 12, 7, -1, -185, 34, 88, -7, 13, -8, -11, 1, -62, 82, 127, -22, -49, -26, 6, -26, 6, 7, 4, -1, 122, -38, -140, 15, -41, 31, 36, -5, 16, 16, -5, -5, -6, 1, 17, -44, -88, 20, 66, 33, -10, 69, -20, -21, -11, 4, 5, -10, -21, 4, -3, 4, 4, 2, -1, -30, 16, 72, -10, 33, -30, -33, 6, -33, -32, 12, 12, 13, -3, -10, 6, 12, 6, -3, 6, -3, -3, -3, 1, -1, 6, 16, -5, -21, -10, 4, -33, 12, 12, 6, -3, -5, 12, 26, -6, 4, -6, -6, -3, 2, 4, 6, -3, -6, -6, 2, -3, -3, 2, 2, 2, 1, -1, 1, -1, -5, 1, -3, 4, 4, -1, 6, 6, -3, -3, -3, 1, 4, -3, -6, -3, 2, -3, 2, 2, 2, -1, 0, -1, -3, 1, -1, 2, 2, 1, -1, 1, 2, -1, 0, -1, -1, -1, 1]]

def v16S22 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 2, -1, 0, 0, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 2, -1, -1, 0, -4, 1, 1, -1, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 2, -1, 0, 0, -2, 1, -1, 2, 0, -1, 1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, -1, 0, 0, 0, 0, 0, -5, 1, 0, 0, -5, 4, 1, -1, 0, 0, 0, 7, -3, -2, 1, 2, -4, -2, 2, 1, 1, -1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, -2, 1, 1, 0, 0, 3, -1, 1, -1, -1, -1, 1]]

def v16S23 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, -1, -1, 0, 0, 0, 0, -7, 1, 1, 0, 0, 0, -3, 3, 5, -1, -1, 0, 0, 7, -2, -4, 1, -1, 1, 1, -2, -5, 1, 2, 1, -1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, -2, -1, 0, 0, 0, 0, 0, -8, 1, 2, 0, 0, 0, -4, 5, 4, -1, -1, -1, 0, 0, 7, -2, -5, -1, 1, 1, 1, -4, -4, 2, 1, 2, 1, -1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 3, -1, -1, 0, 0, 0, -5, 1, 1, 0, -3, 2, 2, -1, 0, 0, 4, -2, -2, 1, 1, -1, -1, 2, 0, -1, -1, 1, 1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 6, -1, 0, 0, 0, 0, 0, -9, 1, 0, 0, 0, 0, 0, 0, -12, 6, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 20, -5, -4, 1, 0, 0, 0, 0, 10, -11, -9, 4, 3, 1, -1, 0, 0, 0, 0, 0, -16, 7, 10, -3, 1, -2, -2, 1, -3, 7, 7, -4, -5, -2, 2, -1, 1, 1, 1, -1, 4, -3, -6, 2, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 1, 1, 0, 0, 0, 0, 5, 0, -1, -1, 0, 0, 1, 0, -2, -4, 1, 1, 0, 0, -3, 0, 1, 2, 1, -1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, -2, -4, 0, 0, 0, -12, 1, 4, 1, 0, 0, 0, -4, 4, 9, -2, -1, -2, 0, 9, -2, -7, -2, 1, 1, 1, 1, -2, -6, 3, 1, 3, -1, -2, 1, 3, 1, -1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 5, -1, -1, 0, 0, 0, 0, -12, 1, 1, 0, 0, 0, 0, 0, -8, 5, 9, -1, -1, 0, 0, 0, 0, 21, -4, -8, 1, -2, 1, 0, 0, 0, 0, 0, 5, -7, -18, 3, 6, 1, -1, 3, -1, 0, 0, 0, 0, -13, 4, 12, -2, 5, -4, -1, 1, -2, -1, 1, -1, 3, 11, -2, -6, -1, 1, -5, 2, 0, 1, 1, -1, 2, -1, -5, 1, -3, 3, 1, -1, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1]]

def v16S24 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 2, -1, 0, 0, 0, -2, 1, 0, 0, -1, 2, 0, -1, 0, 0, 1, -2, 0, 1, 0, -1, 0, 2, 0, -1, 0, 1, -1, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 3, 0, 0, 0, 9, -2, -1, 0, 0, 0, 0, -14, 1, 2, 0, 0, 0, 0, -14, 9, 6, -1, -1, -1, 0, 0, 0, 0, 22, -4, -11, 1, -1, 1, 1, 0, 0, 0, 0, 9, -13, -10, 3, 4, 5, -1, 3, -1, -1, 0, 0, 0, -14, 5, 15, -2, 2, -2, -3, -1, -3, 1, 1, -2, 7, 6, -3, -4, -6, 2, -4, 1, 2, 1, 1, -1, 3, -2, -6, 1, -1, 1, 2, 1, 3, -1, -1, 0, -1, -1, 1, 1, 2, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, 0, 0, 11, -3, -2, 0, 0, 0, -19, 2, 3, 0, 0, 0, 0, -15, 10, 9, -1, -2, -1, 0, 0, 0, 0, 26, -6, -12, 1, -1, 1, 2, 0, 0, 0, 0, 9, -11, -13, 2, 7, 3, 2, -1, -1, -1, 0, 0, -15, 6, 14, -2, 2, -2, -5, -1, -1, 1, 1, -2, 4, 7, -1, -7, -2, -3, 2, 1, 2, 1, -1, 3, -2, -5, 1, -1, 1, 3, 1, 1, -1, -1, -1, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 3, 0, 0, 5, -2, -1, 0, 0, 0, -9, 1, 2, 0, 0, 0, -4, 5, 5, -1, -1, -1, 0, 0, 0, 9, -2, -6, -1, 1, 1, 0, 0, 1, -4, -8, 2, 3, 2, 1, -1, 0, 0, 0, 0, -3, 1, 6, 3, -3, -2, -1, 1, 0, 1, 4, -1, -2, -1, -2, 2, 0, 0, 1, -1, 0, 0, -2, -2, 2, 1, 1, -1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 1, 0, 10, -1, 0, 0, -15, 1, 0, 0, -28, 10, 5, -1, 0, 0, 0, 48, -7, -8, 1, 0, 0, 0, 0, 34, -27, -23, 6, 5, 3, -1, 0, 0, 0, 0, 0, -62, 16, 31, -5, 3, -4, -4, 1, 0, 0, 0, 0, 0, 0, -19, 29, 35, -11, -17, -9, 4, -6, 3, 3, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, -14, -36, 7, -7, 10, 10, -3, 3, 3, -2, -2, -2, 1, 4, -12, -19, 7, 15, 7, -4, 9, -5, -5, -2, 2, 0, -1, -2, 1, 0, 1, 1, 1, -1, -6, 4, 13, -3, 4, -6, -6, 2, -3, -3, 2, 2, 2, -1, 0, 1, 2, -1, -3, -1, 1, -3, 2, 2, 1, -1, 0, 1, 2, -1, 0, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, -1, -1, 0, 0, 0, -4, 1, 1, -1, 0, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, -2, 1, 1, 0, 0, 0, 4, 0, -2, 0, 1, -2, -2, 1, 1, 0, 0, -2, 0, 3, 0, -1, 0, 1, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -4, 0, 1, 0, 1, 0, 0, 0, 9, 0, -1, 0, 0, -1, 0, 5, 0, -4, 0, -6, 1, 1, 0, 0, 0, 0, -12, 0, 3, 0, 0, 6, -1, 1, -1, -2, 0, 4, 0, 9, -2, -4, -1, 1, -2, 1, 0, 0, 5, 0, -2, 0, 0, -6, 1, -2, 2, 1, 1, -1, 0, -1, -4, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -1, -1, 1]]

def v16S25 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 5, 0, 0, 0, 7, -2, -4, 0, 0, 0, -18, 1, 4, 0, 1, 0, 0, -9, 7, 16, -1, -2, -1, -2, 0, 0, 23, -3, -15, 1, -6, 2, 1, 1, 1, 0, 5, -8, -20, 2, 5, 3, 10, -2, -1, 1, -1, -1, -12, 3, 16, -2, 7, -3, -2, -2, -4, 1, -2, 1, 1, -1, 3, 9, -1, -4, -2, -10, 3, 1, -1, 1, 2, 1, -1, 2, -1, -5, 1, -2, 1, 1, 1, 3, -1, 2, -1, -1, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 8, 0, 0, 8, -3, -7, 0, 0, 0, -22, 2, 6, 2, 0, 0, -7, 7, 21, -1, -4, -1, -3, 0, 0, 20, -4, -15, -8, 2, 2, 2, 1, 0, 2, -5, -21, 2, 9, 2, 9, -1, -1, 1, -1, -2, -6, 2, 11, 10, -4, -3, -6, -2, 1, -1, 1, 1, 0, 1, 7, -1, -5, -1, -7, 1, 1, -2, 2, 3, 1, -1, 0, 0, -2, -4, 2, 1, 4, 1, -1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 8, -1, -1, 0, -20, 1, 1, 0, -19, 8, 16, -1, -1, 0, 0, 51, -6, -14, 1, -4, 1, 0, 0, 19, -18, -47, 5, 10, 2, -1, 6, -1, 0, 0, 0, -52, 11, 37, -4, 17, -8, -3, 1, -4, -2, 1, 0, 0, 0, -8, 15, 50, -7, -21, -5, 3, -22, 6, 2, 1, -1, -2, 3, 3, -1, 21, -7, -31, 4, -20, 12, 5, -2, 11, 6, -4, -1, -1, 1, 3, -2, -2, -1, 1, 1, -4, -19, 3, 13, 3, -2, 19, -6, -2, -1, 1, 3, -5, -5, 2, -1, -1, 1, 1, 1, -1, -2, 1, 7, -1, 7, -5, -2, 1, -7, -4, 3, 1, 1, -1, -3, 2, 2, 1, -1, 1, -1, -3, 1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, 0, 8, -3, -2, 0, 0, 0, -14, 1, 4, 0, 0, 0, -7, 8, 7, -1, -1, -2, -1, 0, 13, -2, -11, -1, 1, 1, 0, 2, 2, -7, -8, 2, 2, 5, 4, -1, 0, 0, -1, -1, -4, 1, 10, 2, -2, -2, 0, -5, -1, 1, 1, 0, 2, 3, -1, -1, -4, -4, 2, 0, 0, 1, 2, 1, -1, 0, 0, -3, -1, 1, 1, 3, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 7, 0, 0, 10, -3, -5, 0, 0, -21, 2, 5, 1, 0, -12, 8, 13, -3, -1, -2, 0, 22, -5, -12, -2, 2, 1, 1, 6, -7, -11, 7, 2, 4, -1, -2, 0, -9, 4, 9, 1, -4, -2, -2, 1, 1, -1, 2, 3, -5, -1, -2, 2, 3, 0, -1, 1, -1, -2, 0, 2, 1, 1, -1, -1, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 13, -2, -1, 0, -24, 1, 2, 0, -30, 13, 14, -1, -1, -1, 0, 57, -6, -19, 1, -3, 1, 1, 0, 32, -29, -36, 5, 8, 7, -1, 7, -1, -1, 0, 0, -58, 12, 45, -4, 10, -6, -7, 1, -3, -5, 1, 1, -16, 28, 34, -8, -15, -14, 3, -20, 4, 5, 1, -1, -1, 2, 5, -1, 1, -1, 26, -10, -39, 5, -9, 8, 11, -2, 5, 12, -2, -3, 2, -1, -3, -1, 1, -2, 1, 3, -11, -12, 5, 10, 10, -3, 15, -4, -6, -2, 2, 1, -2, -7, 1, -2, 2, -1, 1, 1, 1, -1, -4, 3, 11, -2, 2, -3, -5, 1, -2, -7, 1, 2, -2, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -2, -2, 1, -2, 1, 2, 1, -1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, -3, 0, 5, 0, 17, -3, -2, 0, -32, 2, 3, 0, -34, 16, 18, -1, -2, -1, 0, 67, -10, -22, 1, -3, 1, 2, 0, 31, -28, -42, 4, 14, 6, -1, 6, -1, -1, -1, -61, 16, 43, -3, 9, -5, -10, 1, -4, -4, 1, 1, 1, -13, 20, 39, -5, -25, -9, 2, -15, 3, 3, 4, 0, 1, 6, -1, 1, -1, -1, 24, -10, -31, 3, -9, 7, 13, -2, 9, 7, -2, -2, -3, 0, -1, -2, -2, 1, 1, 2, -5, -14, 2, 15, 4, -1, 11, -3, -2, -4, 0, -2, -9, 2, -1, 1, 2, 0, 1, 1, -1, -3, 2, 7, -1, 3, -3, -5, 1, -5, -3, 1, 1, 2, 0, 1, 2, 2, -1, -1, 1, -2, -2, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, -5, 0, 8, 0, 20, -5, -3, 0, -34, 3, 5, 0, -29, 19, 16, -2, -3, -2, 0, 53, -10, -23, 1, -2, 2, 3, 18, -26, -33, 7, 13, 8, -1, 4, -1, -2, -1, -36, 11, 38, -2, 10, -9, -10, -3, -3, 1, 1, 2, -4, 15, 30, -8, -19, -11, 2, -14, 3, 7, 3, -1, 2, 3, 1, -1, -1, -1, 9, -4, -25, 1, -14, 12, 10, 9, 7, -3, -2, -5, 2, -1, -2, -1, -1, 1, 1, 0, -3, -10, 3, 9, 6, -1, 12, -2, -7, -2, 2, -4, -4, -2, 2, 1, 2, -1, -1, 1, 1, 1, -1, 0, 0, 5, 0, 6, -5, -3, -6, -4, 2, 1, 3, -2, 1, 2, 1, 1, -1, -1, 0, 0, 0, 0, 0, -1, 0, -2, 2, -1, 2, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1]]

def v16S26 : List (List ℤ) :=
  [[0, 0, 0, -3, 0, 5, 0, 12, -3, -2, 0, -20, 2, 3, 0, -19, 11, 9, -1, -2, -1, 32, -6, -13, 1, -1, 1, 2, 15, -16, -17, 3, 7, 4, 2, -1, -1, -1, -26, 7, 23, -3, 5, -4, -6, -1, -1, 1, 1, -6, 11, 15, -3, -9, -6, -8, 4, 3, 2, -1, 1, 1, -1, 0, 11, -4, -17, 3, -5, 4, 6, 2, 3, -3, -2, 1, -1, -1, 1, 1, -3, -6, 1, 5, 3, 7, -4, -2, -1, 1, -1, -2, 2, 0, 0, 1, -1, -2, 1, 4, -1, 1, -1, -2, -1, -2, 2, 1, -1, 1, 1, -1, 1, -1, -1, 1, 0, 1, -1, 0, -1, 1],
   [0, -1, 1, 16, -1, -25, 1, -60, 16, 9, -1, 105, -11, -14, 1, 98, -57, -53, 8, 9, 5, -1, -182, 33, 71, -7, 8, -6, -8, 1, -80, 87, 112, -22, -41, -22, 6, -16, 5, 5, 3, -1, 152, -43, -130, 16, -31, 26, 30, -5, 10, 10, -4, -4, -4, 1, 32, -62, -102, 25, 63, 33, -11, 49, -17, -17, -9, 4, 3, -6, -12, 3, -2, 3, 3, 1, -1, -59, 25, 95, -14, 34, -32, -34, 7, -23, -22, 10, 10, 10, -3, -4, 3, 6, 3, -2, 3, -2, -2, -2, 1, -5, 18, 37, -11, -35, -18, 7, -39, 15, 15, 7, -4, -4, 9, 18, -5, 3, -5, -5, -2, 2, 1, 1, -1, -2, -2, 1, -1, -1, 1, 1, 1, 1, -1, 8, -5, -22, 4, -11, 12, 12, -3, 13, 12, -6, -6, -6, 2, 4, -3, -6, -3, 2, -3, 2, 2, 2, -1, 0, -1, -3, 1, 4, 2, -1, 6, -3, -3, -1, 1, 1, -3, -6, 2, -1, 2, 2, 1, -1, -1, -1, 1, 2, 2, -1, 1, 1, -1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 5, 0, -1, -1, 0, 1, 0, -2, 0, -4, 1, 1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, -2, -4, 0, 0, 0, 0, 0, 0, -8, 0, 1, 0, 4, 0, 1, 0, 0, -1, 0, 3, 8, -1, 0, -2, -1, -2, 0, 0, 0, 3, 0, -1, 0, -6, 0, -4, 2, 1, 1, 1, 0, -1, -3, 1, 1, 1, 4, -1, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, -1, -3, 0, 0, 0, 0, 0, -5, 1, 0, 2, 0, 1, 0, -1, 0, 1, 4, 0, -2, 0, -1, 0, 2, -1, -2, 0, -1, 1, 1, 0, -1, 2, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 5, 0, -1, 0, -1, 0, 0, 0, 0, 0, -13, 0, 1, 0, 0, 1, 0, 0, 0, 0, -7, 0, 5, 0, 11, -1, 0, 0, -1, 0, 0, 0, 0, 19, 0, -4, 0, 0, -9, 1, 0, 0, 0, -3, 1, 0, 0, 3, 0, -6, 0, -18, 3, 0, 0, 7, 1, -1, 4, -1, 0, 0, 0, 0, 0, -7, 0, 3, 0, 0, 12, -2, 0, 0, 0, 7, -5, -2, 1, -3, -1, 1, 0, 1, 5, -1, -5, -1, 1, -7, 3, 1, 1, -1, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -8, 0, 0, 0, 0, -5, 3, 7, 0, 0, 0, 13, -1, -7, -2, 0, 0, 0, 2, -4, -11, 2, 2, 5, 0, 0, 0, -5, 1, 9, 3, -1, -1, -4, -1, 0, 0, 1, 4, -2, -2, -6, 0, 2, 1, 0, 2, 0, 0, -2, -1, 1, 1, 3, 1, -1, -1, -1, 0, 0, 1, -1, -1, 1]]

def v16S27 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -5, 0, 0, 0, -9, 2, 4, 0, 0, 0, 0, 25, -1, -4, 0, -1, 0, 0, 0, 12, -9, -25, 1, 2, 1, 0, 2, 0, 0, -34, 4, 22, -1, 11, -2, -1, 0, -1, -1, 0, 0, -6, 11, 35, -3, -9, -5, 1, -18, 2, 1, -2, 1, 1, 0, 0, 0, 16, -4, -26, 2, -16, 6, 4, -1, 7, 9, -2, -1, 5, -1, -1, 0, 0, 1, -4, -14, 2, 7, 4, -1, 20, -3, -2, 3, -4, -7, 2, -1, 1, -2, -4, 1, 1, -2, 1, 7, -1, 4, -3, -2, 1, -3, -6, 1, 1, -5, 1, 3, 1, -1, 0, 1, 3, -1, 1, -1, 1, -1, -3, 1, 0, 1, 2, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -8, 0, 0, 0, -11, 3, 7, 0, 0, 0, 0, 30, -2, -6, 0, -2, 0, 0, 12, -10, -28, 1, 4, 1, 0, 3, 0, 0, 0, -33, 6, 23, -1, 10, -2, -2, -2, -1, 0, 0, 0, -4, 8, 32, -2, -14, -4, 1, -16, 2, 1, 1, -1, 1, 2, 0, 0, 0, 11, -4, -19, 1, -13, 4, 5, 10, 7, -2, -1, -1, 3, -1, -1, -1, 0, 0, 0, -1, -11, 1, 10, 2, -1, 14, -2, -1, -2, 2, -2, -8, -1, 1, 1, -2, -3, 1, 1, 1, 0, 0, 2, 5, -2, -1, -8, -3, 2, 1, -3, 1, 1, 3, 1, -1, 3, 1, -1, -1, 0, 0, -1, -1, 1, 1, 2, 1, -1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, -13, 0, 0, 0, -12, 5, 11, 0, 0, 0, 33, -3, -10, 0, -3, 0, 0, 9, -11, -32, 2, 6, 2, 5, 0, 0, 0, -26, 5, 25, -1, 13, -4, -3, -3, -2, 0, 0, -2, 7, 30, -3, -12, -4, -17, 2, 2, 1, -2, 2, 3, 0, 0, 6, -2, -19, 1, -19, 8, 5, 9, 5, -1, -2, 3, -1, -2, -1, 0, 0, -1, -7, 1, 5, 2, 18, -3, -3, -1, 7, -7, -6, 1, 1, -2, -1, 1, 2, 0, 0, 2, 0, 4, -2, -1, -4, -3, 1, 1, -7, 3, 4, 1, -1, -1, 2, 1, -1, -1, 0, 0, -1, 0, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -12, 1, 1, 0, 31, -1, -1, 0, 31, -12, -26, 1, 1, 0, 0, -86, 8, 23, -1, 7, -1, 0, 0, -30, 29, 84, -6, -15, -4, 1, -11, 1, 0, 0, 0, 86, -16, -67, 5, -34, 11, 6, -1, 7, 4, -1, 0, 0, 0, 11, -24, -92, 10, 37, 11, -4, 48, -9, -4, -2, 1, 5, -5, -6, 1, 0, 0, 0, 0, 0, -30, 10, 59, -6, 47, -22, -13, 3, -27, -17, 7, 3, 3, -1, -10, 4, 4, 2, -1, 0, 0, 0, 0, 0, -1, 5, 29, -4, -22, -6, 3, -48, 12, 6, 3, -2, -12, 15, 19, -5, 1, -2, -2, -1, 1, 6, 6, -3, -3, -3, 1, 2, -1, -9, 1, -12, 7, 3, -1, 15, 9, -5, -2, -2, 1, 14, -7, -8, -4, 3, -1, 1, 1, 1, -1, 1, -3, -6, 2, -1, 2, 2, 1, -1, -1, 1, 4, -1, 2, -3, -3, 1, -3, -3, 2, 2, 2, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -5, 0, 0, 0, -11, 3, 2, 0, 0, 0, 0, 19, -1, -4, 0, 0, 0, 0, 12, -11, -9, 1, 1, 2, 0, 1, 0, 0, -21, 3, 17, -1, 1, -1, -1, 0, -2, 0, 0, -4, 11, 11, -2, -4, -8, 1, -7, 1, 1, 0, 0, 1, 1, 0, 7, -2, -17, 1, -2, 2, 3, 1, 10, -1, -1, 1, 0, -1, -1, 0, -3, -4, 1, 3, 7, -1, 7, -1, -2, 0, 0, -3, -4, 1, 0, -3, 0, 1, 1, 0, 0, 4, 0, 1, -1, -2, -1, -7, 1, 1, -1, 1, 2, 1, 3, -1, -1, 0, 0, 0, 0, 0, -1, 0, -1, 1, 1, 2, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, -17, 0, 0, 0, -25, 8, 11, 0, 0, 0, 53, -4, -13, 0, -2, 0, 0, 28, -23, -36, 2, 6, 4, 5, 0, 0, 0, -57, 10, 39, -2, 9, -3, -4, -2, -4, 0, 0, -13, 21, 37, -3, -15, -10, -19, 3, 2, 1, -1, 1, 4, 1, 0, 24, -8, -34, 3, -9, 4, 9, 6, 12, -2, -1, 3, -1, -2, -1, -2, 2, -6, -13, 1, 11, 6, 15, -4, -2, -2, 1, -1, -9, -2, 1, -1, -3, 2, 1, 1, 1, -3, 2, 8, -1, 2, -1, -5, -3, -6, 2, 1, -2, 1, 1, 1, 3, 2, 1, -1, -1, -1, 1, -2, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, -10, 0, 0, -10, 5, 6, 0, 0, 0, 22, -2, -8, -1, 0, 0, 6, -10, -17, 2, 3, 3, 3, 0, 0, -15, 3, 17, 6, -3, -2, -1, -3, 0, -1, 6, 15, -3, -5, -5, -9, 2, 0, -1, 1, 2, 1, 0, 3, -1, -11, -8, 5, 3, 3, 5, -1, 2, -2, 0, -1, 0, -1, -4, 1, 2, 2, 8, -3, 0, 2, -3, -3, -1, 1, -1, -1, 1, 1, 0, 0, 0, 2, 2, -2, -1, -1, -2, 1, -3, 3, 1, 0, 1, 1, -1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, -1, 1, -1, 0, -1, 1]]

def v16S28 : List (List ℤ) :=
  [[0, 0, 0, 2, 0, -3, 0, -19, 2, 1, 0, 37, -1, -2, 0, 47, -19, -23, 1, 1, 1, 0, -96, 7, 31, -1, 5, -1, -1, 0, -49, 46, 67, -6, -11, -12, 1, -13, 1, 1, 0, 0, 99, -16, -83, 5, -21, 9, 10, -1, 5, 11, -1, -1, 0, 0, 23, -44, -70, 11, 27, 27, -4, 47, -7, -8, -1, 1, 3, -4, -9, 1, -3, 1, 0, 0, 0, -43, 14, 75, -7, 24, -16, -20, 3, -15, -32, 5, 6, 2, -1, -9, 3, 7, 1, -1, 4, -1, -4, 16, 26, -7, -19, -18, 4, -39, 8, 11, 2, -2, -4, 7, 20, -3, 6, -4, -1, -1, 1, 3, 9, -2, -5, -2, 1, -3, -1, 1, 6, -4, -20, 3, -6, 7, 10, -2, 6, 17, -3, -5, -2, 1, 7, -2, -8, -1, 1, -6, 2, 0, -1, -5, 1, -3, 3, 1, 1, -1, 2, 2, -1, 0, -1, -2, 1, 3, 2, -1, 5, -2, -3, -1, 1, 0, -1, -5, 1, -1, 2, 1, 1, -1, -3, 2, 2, 1, -1, 0, 1, 2, -1, 0, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, -15, 0, 0, -15, 6, 12, 0, 0, 0, 35, -4, -11, -3, 0, 0, 12, -12, -27, 1, 7, 2, 5, 0, 0, -26, 7, 21, 8, -2, -4, -3, -2, 0, -3, 7, 19, -2, -12, -3, -10, 1, 2, -1, 1, 4, 0, 6, -3, -11, -6, 3, 5, 6, 3, -1, 1, -1, -2, -1, 0, -1, -4, 1, 5, 1, 5, -1, -2, 1, -1, -6, 0, -1, 0, 1, 0, 2, 0, 0, 1, 1, -1, -1, -3, -1, 1, -1, 1, 3, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -24, 3, 2, 0, 50, -2, -3, 0, 52, -23, -33, 1, 2, 1, 0, -111, 13, 37, -1, 7, -1, -2, 0, -46, 44, 79, -5, -21, -10, 1, -14, 1, 1, 1, 0, 96, -23, -78, 4, -22, 8, 15, -1, 8, 9, -1, -1, -1, 0, 17, -30, -69, 7, 42, 17, -3, 39, -6, -6, -6, 1, 2, -3, -13, 1, -2, 1, 1, -33, 14, 53, -4, 22, -12, -22, 2, -22, -20, 4, 4, 5, -1, -5, 2, 5, 5, -1, 5, -1, -1, -2, 6, 22, -3, -25, -7, 2, -27, 6, 5, 7, -1, -3, 5, 24, -2, 3, -2, -3, 3, 4, -1, -3, -4, 1, -2, -4, 1, 1, 3, -2, -9, 1, -7, 5, 7, -1, 13, 7, -3, -2, -4, 1, 4, -2, -4, -7, 1, -5, 1, 2, -4, -1, 1, 2, 1, 3, -1, 1, -1, -1, 2, 3, -1, -1, 1, -2, -5, 1, 1, -2, -1, 1, 1, 3, -1, 2, -1, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 5, 0, -8, 0, -25, 5, 3, 0, 52, -3, -5, 0, 41, -24, -35, 2, 3, 2, 0, -91, 13, 38, -1, 8, -2, -3, 0, -27, 37, 73, -9, -22, -10, 1, -14, 1, 2, 1, 0, 59, -16, -68, 3, -27, 15, 15, -1, 9, 7, -1, -1, -2, 6, -22, -54, 11, 32, 15, -2, 37, -5, -10, -5, 1, 4, -6, -11, 1, -1, 1, 1, 1, -12, 6, 43, -2, 30, -21, -17, 1, -20, -15, 3, 3, 7, -6, 2, 7, 4, -1, 3, -1, -1, -1, 0, 4, 11, -4, -12, -8, 1, -30, 5, 11, 4, -1, -9, 13, 17, -2, 2, -2, -2, -3, 4, 2, -1, -1, -5, -2, -3, 1, 1, 1, 0, 0, -6, 0, -6, 6, 4, 0, 8, 8, -2, -2, -4, 10, -4, -10, -4, 2, -3, 1, 1, 2, 1, -3, -3, 1, 1, 2, 3, 1, -1, -1, 0, 0, 0, 0, 0, 1, 0, 2, 0, -2, 0, 0, 1, -2, -2, -1, 1, 1, -2, -2, 1, 1, 2, 2, 1, -1, -1, -1, 1, 2, 1, -1, -1, -1, -1, 1],
   [0, 0, 0, 8, 0, -13, 0, -30, 8, 5, 0, 55, -5, -8, 0, 48, -28, -30, 3, 5, 3, 0, -96, 15, 38, -2, 5, -3, -5, 0, -40, 42, 65, -9, -21, -11, 1, -10, 2, 3, 2, 82, -19, -73, 7, -19, 13, 16, -1, 6, 6, -1, -2, -3, 17, -30, -61, 9, 33, 17, -2, 36, -10, -9, -5, 2, -4, -8, 1, -1, 1, 2, 1, -33, 12, 58, -7, 23, -17, -20, 2, -16, -18, 3, 7, 7, -5, 3, 5, 2, 2, -1, -1, -2, -3, 8, 20, -3, -18, -9, 1, -34, 11, 8, 4, -4, 9, 18, -3, 2, -2, -5, -2, 2, 4, -1, -4, -3, -1, -1, 1, 1, 1, 5, -3, -12, 2, -4, 4, 7, -1, 6, 10, -1, -5, -3, 6, -4, -7, -2, -3, 2, 1, 3, 0, -1, -3, 1, -1, 1, 2, 1, 1, 1, -1, -1, -2, 3, 4, -2, -1, 0, -1, -5, 1, 2, 0, -2, 3, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 5, 0, -8, 0, -16, 5, 3, 0, 27, -3, -5, 0, 23, -15, -12, 2, 3, 2, 0, -41, 8, 18, -1, 1, -2, -3, -17, 20, 22, -5, -10, -6, 1, -3, 1, 2, 1, 31, -10, -31, 3, -4, 6, 8, 2, 3, -1, -1, -2, 5, -12, -20, 5, 17, 9, -3, 13, -4, -5, -3, 0, -1, -3, -1, 1, 1, 1, -9, 5, 21, -2, 7, -7, -9, -8, -11, 4, 3, 4, -2, 1, 2, 1, 1, -1, -1, 0, 2, 7, -2, -10, -5, 2, -11, 3, 4, 3, -1, 2, 8, 3, -3, -2, -1, 1, 4, -1, -2, -1, -1, 1, 0, 0, 0, -3, 0, -4, 3, 2, 6, 5, -3, -1, -2, 2, -1, -2, -2, -2, 2, 1, -2, -2, 2, 1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 1, -1, -1, -1, 1, 0, -1, -1, 1, 1, 1, -1, 0, 1, -1, 0, -1, 1],
   [0, 1, -1, -25, 1, 40, -1, 94, -25, -15, 1, -178, 16, 24, -1, -153, 89, 104, -11, -15, -9, 1, 311, -47, -128, 8, -20, 10, 14, -1, 124, -136, -219, 30, 70, 38, -7, 40, -7, -9, -5, 1, -253, 63, 242, -21, 69, -44, -53, 6, -24, -25, 6, 6, 8, -1, -48, 96, 194, -35, -117, -60, 15, -127, 30, 32, 17, -5, -8, 15, 33, -5, 5, -5, -5, -3, 1, 91, -38, -180, 20, -81, 61, 68, -10, 65, 67, -20, -20, -22, 4, 20, -10, -20, -10, 4, -10, 4, 4, 4, -1, 7, -25, -61, 15, 64, 32, -10, 106, -30, -31, -16, 6, 17, -31, -66, 12, -10, 12, 12, 6, -3, -10, -16, 6, 12, 12, -3, 6, 6, -3, -3, -3, -1, 1, -11, 7, 35, -5, 21, -20, -21, 4, -31, -32, 12, 12, 12, -3, -22, 12, 25, 12, -6, 12, -6, -6, -6, 2, -1, 4, 12, -3, 4, -6, -6, -3, 2, -3, -6, 2, -1, 2, 2, 2, -1, 0, 1, 4, -1, -6, -3, 1, -11, 4, 4, 2, -1, -3, 6, 13, -3, 2, -3, -3, -1, 1, 4, 6, -3, -6, -6, 2, -3, -3, 2, 2, 2, 1, -1, 1, -1, -3, -1, 1, -3, 2, 2, 2, -1, 0, 1, 2, 1, -1, 1, -1, -1, -1, -1, 1]]

def v16S : List (List ℤ) :=
  v16S0 ++ v16S1 ++ v16S2 ++ v16S3 ++ v16S4 ++ v16S5 ++ v16S6 ++ v16S7 ++ v16S8 ++ v16S9 ++ v16S10 ++ v16S11 ++ v16S12 ++ v16S13 ++ v16S14 ++ v16S15 ++ v16S16 ++ v16S17 ++ v16S18 ++ v16S19 ++ v16S20 ++ v16S21 ++ v16S22 ++ v16S23 ++ v16S24 ++ v16S25 ++ v16S26 ++ v16S27 ++ v16S28

theorem v16ColsOk0 : ∀ j < 1, ColCheck v16E v16K (0 + j)
    (expandCol v16K (0 + j) (v16S.getD (0 + j) [])) := by
  decide +kernel

theorem v16ColsOk1 : ∀ j < 1, ColCheck v16E v16K (1 + j)
    (expandCol v16K (1 + j) (v16S.getD (1 + j) [])) := by
  decide +kernel

theorem v16ColsOk2 : ∀ j < 1, ColCheck v16E v16K (2 + j)
    (expandCol v16K (2 + j) (v16S.getD (2 + j) [])) := by
  decide +kernel

theorem v16ColsOk3 : ∀ j < 1, ColCheck v16E v16K (3 + j)
    (expandCol v16K (3 + j) (v16S.getD (3 + j) [])) := by
  decide +kernel

theorem v16ColsOk4 : ∀ j < 1, ColCheck v16E v16K (4 + j)
    (expandCol v16K (4 + j) (v16S.getD (4 + j) [])) := by
  decide +kernel

theorem v16ColsOk5 : ∀ j < 1, ColCheck v16E v16K (5 + j)
    (expandCol v16K (5 + j) (v16S.getD (5 + j) [])) := by
  decide +kernel

theorem v16ColsOk6 : ∀ j < 1, ColCheck v16E v16K (6 + j)
    (expandCol v16K (6 + j) (v16S.getD (6 + j) [])) := by
  decide +kernel

theorem v16ColsOk7 : ∀ j < 1, ColCheck v16E v16K (7 + j)
    (expandCol v16K (7 + j) (v16S.getD (7 + j) [])) := by
  decide +kernel

theorem v16ColsOk8 : ∀ j < 1, ColCheck v16E v16K (8 + j)
    (expandCol v16K (8 + j) (v16S.getD (8 + j) [])) := by
  decide +kernel

theorem v16ColsOk9 : ∀ j < 1, ColCheck v16E v16K (9 + j)
    (expandCol v16K (9 + j) (v16S.getD (9 + j) [])) := by
  decide +kernel

theorem v16ColsOk10 : ∀ j < 1, ColCheck v16E v16K (10 + j)
    (expandCol v16K (10 + j) (v16S.getD (10 + j) [])) := by
  decide +kernel

theorem v16ColsOk11 : ∀ j < 1, ColCheck v16E v16K (11 + j)
    (expandCol v16K (11 + j) (v16S.getD (11 + j) [])) := by
  decide +kernel

theorem v16ColsOk12 : ∀ j < 1, ColCheck v16E v16K (12 + j)
    (expandCol v16K (12 + j) (v16S.getD (12 + j) [])) := by
  decide +kernel

theorem v16ColsOk13 : ∀ j < 1, ColCheck v16E v16K (13 + j)
    (expandCol v16K (13 + j) (v16S.getD (13 + j) [])) := by
  decide +kernel

theorem v16ColsOk14 : ∀ j < 1, ColCheck v16E v16K (14 + j)
    (expandCol v16K (14 + j) (v16S.getD (14 + j) [])) := by
  decide +kernel

theorem v16ColsOk15 : ∀ j < 1, ColCheck v16E v16K (15 + j)
    (expandCol v16K (15 + j) (v16S.getD (15 + j) [])) := by
  decide +kernel

theorem v16ColsOk16 : ∀ j < 1, ColCheck v16E v16K (16 + j)
    (expandCol v16K (16 + j) (v16S.getD (16 + j) [])) := by
  decide +kernel

theorem v16ColsOk17 : ∀ j < 1, ColCheck v16E v16K (17 + j)
    (expandCol v16K (17 + j) (v16S.getD (17 + j) [])) := by
  decide +kernel

theorem v16ColsOk18 : ∀ j < 1, ColCheck v16E v16K (18 + j)
    (expandCol v16K (18 + j) (v16S.getD (18 + j) [])) := by
  decide +kernel

theorem v16ColsOk19 : ∀ j < 1, ColCheck v16E v16K (19 + j)
    (expandCol v16K (19 + j) (v16S.getD (19 + j) [])) := by
  decide +kernel

theorem v16ColsOk20 : ∀ j < 1, ColCheck v16E v16K (20 + j)
    (expandCol v16K (20 + j) (v16S.getD (20 + j) [])) := by
  decide +kernel

theorem v16ColsOk21 : ∀ j < 1, ColCheck v16E v16K (21 + j)
    (expandCol v16K (21 + j) (v16S.getD (21 + j) [])) := by
  decide +kernel

theorem v16ColsOk22 : ∀ j < 1, ColCheck v16E v16K (22 + j)
    (expandCol v16K (22 + j) (v16S.getD (22 + j) [])) := by
  decide +kernel

theorem v16ColsOk23 : ∀ j < 1, ColCheck v16E v16K (23 + j)
    (expandCol v16K (23 + j) (v16S.getD (23 + j) [])) := by
  decide +kernel

theorem v16ColsOk24 : ∀ j < 1, ColCheck v16E v16K (24 + j)
    (expandCol v16K (24 + j) (v16S.getD (24 + j) [])) := by
  decide +kernel

theorem v16ColsOk25 : ∀ j < 1, ColCheck v16E v16K (25 + j)
    (expandCol v16K (25 + j) (v16S.getD (25 + j) [])) := by
  decide +kernel

theorem v16ColsOk26 : ∀ j < 1, ColCheck v16E v16K (26 + j)
    (expandCol v16K (26 + j) (v16S.getD (26 + j) [])) := by
  decide +kernel

theorem v16ColsOk27 : ∀ j < 1, ColCheck v16E v16K (27 + j)
    (expandCol v16K (27 + j) (v16S.getD (27 + j) [])) := by
  decide +kernel

theorem v16ColsOk28 : ∀ j < 1, ColCheck v16E v16K (28 + j)
    (expandCol v16K (28 + j) (v16S.getD (28 + j) [])) := by
  decide +kernel

theorem v16ColsOk29 : ∀ j < 1, ColCheck v16E v16K (29 + j)
    (expandCol v16K (29 + j) (v16S.getD (29 + j) [])) := by
  decide +kernel

theorem v16ColsOk30 : ∀ j < 1, ColCheck v16E v16K (30 + j)
    (expandCol v16K (30 + j) (v16S.getD (30 + j) [])) := by
  decide +kernel

theorem v16ColsOk31 : ∀ j < 1, ColCheck v16E v16K (31 + j)
    (expandCol v16K (31 + j) (v16S.getD (31 + j) [])) := by
  decide +kernel

theorem v16ColsOk32 : ∀ j < 1, ColCheck v16E v16K (32 + j)
    (expandCol v16K (32 + j) (v16S.getD (32 + j) [])) := by
  decide +kernel

theorem v16ColsOk33 : ∀ j < 1, ColCheck v16E v16K (33 + j)
    (expandCol v16K (33 + j) (v16S.getD (33 + j) [])) := by
  decide +kernel

theorem v16ColsOk34 : ∀ j < 1, ColCheck v16E v16K (34 + j)
    (expandCol v16K (34 + j) (v16S.getD (34 + j) [])) := by
  decide +kernel

theorem v16ColsOk35 : ∀ j < 1, ColCheck v16E v16K (35 + j)
    (expandCol v16K (35 + j) (v16S.getD (35 + j) [])) := by
  decide +kernel

theorem v16ColsOk36 : ∀ j < 1, ColCheck v16E v16K (36 + j)
    (expandCol v16K (36 + j) (v16S.getD (36 + j) [])) := by
  decide +kernel

theorem v16ColsOk37 : ∀ j < 1, ColCheck v16E v16K (37 + j)
    (expandCol v16K (37 + j) (v16S.getD (37 + j) [])) := by
  decide +kernel

theorem v16ColsOk38 : ∀ j < 1, ColCheck v16E v16K (38 + j)
    (expandCol v16K (38 + j) (v16S.getD (38 + j) [])) := by
  decide +kernel

theorem v16ColsOk39 : ∀ j < 1, ColCheck v16E v16K (39 + j)
    (expandCol v16K (39 + j) (v16S.getD (39 + j) [])) := by
  decide +kernel

theorem v16ColsOk40 : ∀ j < 1, ColCheck v16E v16K (40 + j)
    (expandCol v16K (40 + j) (v16S.getD (40 + j) [])) := by
  decide +kernel

theorem v16ColsOk41 : ∀ j < 1, ColCheck v16E v16K (41 + j)
    (expandCol v16K (41 + j) (v16S.getD (41 + j) [])) := by
  decide +kernel

theorem v16ColsOk42 : ∀ j < 1, ColCheck v16E v16K (42 + j)
    (expandCol v16K (42 + j) (v16S.getD (42 + j) [])) := by
  decide +kernel

theorem v16ColsOk43 : ∀ j < 1, ColCheck v16E v16K (43 + j)
    (expandCol v16K (43 + j) (v16S.getD (43 + j) [])) := by
  decide +kernel

theorem v16ColsOk44 : ∀ j < 1, ColCheck v16E v16K (44 + j)
    (expandCol v16K (44 + j) (v16S.getD (44 + j) [])) := by
  decide +kernel

theorem v16ColsOk45 : ∀ j < 1, ColCheck v16E v16K (45 + j)
    (expandCol v16K (45 + j) (v16S.getD (45 + j) [])) := by
  decide +kernel

theorem v16ColsOk46 : ∀ j < 1, ColCheck v16E v16K (46 + j)
    (expandCol v16K (46 + j) (v16S.getD (46 + j) [])) := by
  decide +kernel

theorem v16ColsOk47 : ∀ j < 1, ColCheck v16E v16K (47 + j)
    (expandCol v16K (47 + j) (v16S.getD (47 + j) [])) := by
  decide +kernel

theorem v16ColsOk48 : ∀ j < 1, ColCheck v16E v16K (48 + j)
    (expandCol v16K (48 + j) (v16S.getD (48 + j) [])) := by
  decide +kernel

theorem v16ColsOk49 : ∀ j < 1, ColCheck v16E v16K (49 + j)
    (expandCol v16K (49 + j) (v16S.getD (49 + j) [])) := by
  decide +kernel

theorem v16ColsOk50 : ∀ j < 1, ColCheck v16E v16K (50 + j)
    (expandCol v16K (50 + j) (v16S.getD (50 + j) [])) := by
  decide +kernel

theorem v16ColsOk51 : ∀ j < 1, ColCheck v16E v16K (51 + j)
    (expandCol v16K (51 + j) (v16S.getD (51 + j) [])) := by
  decide +kernel

theorem v16ColsOk52 : ∀ j < 1, ColCheck v16E v16K (52 + j)
    (expandCol v16K (52 + j) (v16S.getD (52 + j) [])) := by
  decide +kernel

theorem v16ColsOk53 : ∀ j < 1, ColCheck v16E v16K (53 + j)
    (expandCol v16K (53 + j) (v16S.getD (53 + j) [])) := by
  decide +kernel

theorem v16ColsOk54 : ∀ j < 1, ColCheck v16E v16K (54 + j)
    (expandCol v16K (54 + j) (v16S.getD (54 + j) [])) := by
  decide +kernel

theorem v16ColsOk55 : ∀ j < 1, ColCheck v16E v16K (55 + j)
    (expandCol v16K (55 + j) (v16S.getD (55 + j) [])) := by
  decide +kernel

theorem v16ColsOk56 : ∀ j < 1, ColCheck v16E v16K (56 + j)
    (expandCol v16K (56 + j) (v16S.getD (56 + j) [])) := by
  decide +kernel

theorem v16ColsOk57 : ∀ j < 1, ColCheck v16E v16K (57 + j)
    (expandCol v16K (57 + j) (v16S.getD (57 + j) [])) := by
  decide +kernel

theorem v16ColsOk58 : ∀ j < 1, ColCheck v16E v16K (58 + j)
    (expandCol v16K (58 + j) (v16S.getD (58 + j) [])) := by
  decide +kernel

theorem v16ColsOk59 : ∀ j < 1, ColCheck v16E v16K (59 + j)
    (expandCol v16K (59 + j) (v16S.getD (59 + j) [])) := by
  decide +kernel

theorem v16ColsOk60 : ∀ j < 1, ColCheck v16E v16K (60 + j)
    (expandCol v16K (60 + j) (v16S.getD (60 + j) [])) := by
  decide +kernel

theorem v16ColsOk61 : ∀ j < 1, ColCheck v16E v16K (61 + j)
    (expandCol v16K (61 + j) (v16S.getD (61 + j) [])) := by
  decide +kernel

theorem v16ColsOk62 : ∀ j < 1, ColCheck v16E v16K (62 + j)
    (expandCol v16K (62 + j) (v16S.getD (62 + j) [])) := by
  decide +kernel

theorem v16ColsOk63 : ∀ j < 1, ColCheck v16E v16K (63 + j)
    (expandCol v16K (63 + j) (v16S.getD (63 + j) [])) := by
  decide +kernel

theorem v16ColsOk64 : ∀ j < 1, ColCheck v16E v16K (64 + j)
    (expandCol v16K (64 + j) (v16S.getD (64 + j) [])) := by
  decide +kernel

theorem v16ColsOk65 : ∀ j < 1, ColCheck v16E v16K (65 + j)
    (expandCol v16K (65 + j) (v16S.getD (65 + j) [])) := by
  decide +kernel

theorem v16ColsOk66 : ∀ j < 1, ColCheck v16E v16K (66 + j)
    (expandCol v16K (66 + j) (v16S.getD (66 + j) [])) := by
  decide +kernel

theorem v16ColsOk67 : ∀ j < 1, ColCheck v16E v16K (67 + j)
    (expandCol v16K (67 + j) (v16S.getD (67 + j) [])) := by
  decide +kernel

theorem v16ColsOk68 : ∀ j < 1, ColCheck v16E v16K (68 + j)
    (expandCol v16K (68 + j) (v16S.getD (68 + j) [])) := by
  decide +kernel

theorem v16ColsOk69 : ∀ j < 1, ColCheck v16E v16K (69 + j)
    (expandCol v16K (69 + j) (v16S.getD (69 + j) [])) := by
  decide +kernel

theorem v16ColsOk70 : ∀ j < 1, ColCheck v16E v16K (70 + j)
    (expandCol v16K (70 + j) (v16S.getD (70 + j) [])) := by
  decide +kernel

theorem v16ColsOk71 : ∀ j < 1, ColCheck v16E v16K (71 + j)
    (expandCol v16K (71 + j) (v16S.getD (71 + j) [])) := by
  decide +kernel

theorem v16ColsOk72 : ∀ j < 1, ColCheck v16E v16K (72 + j)
    (expandCol v16K (72 + j) (v16S.getD (72 + j) [])) := by
  decide +kernel

theorem v16ColsOk73 : ∀ j < 1, ColCheck v16E v16K (73 + j)
    (expandCol v16K (73 + j) (v16S.getD (73 + j) [])) := by
  decide +kernel

theorem v16ColsOk74 : ∀ j < 1, ColCheck v16E v16K (74 + j)
    (expandCol v16K (74 + j) (v16S.getD (74 + j) [])) := by
  decide +kernel

theorem v16ColsOk75 : ∀ j < 1, ColCheck v16E v16K (75 + j)
    (expandCol v16K (75 + j) (v16S.getD (75 + j) [])) := by
  decide +kernel

theorem v16ColsOk76 : ∀ j < 1, ColCheck v16E v16K (76 + j)
    (expandCol v16K (76 + j) (v16S.getD (76 + j) [])) := by
  decide +kernel

theorem v16ColsOk77 : ∀ j < 1, ColCheck v16E v16K (77 + j)
    (expandCol v16K (77 + j) (v16S.getD (77 + j) [])) := by
  decide +kernel

theorem v16ColsOk78 : ∀ j < 1, ColCheck v16E v16K (78 + j)
    (expandCol v16K (78 + j) (v16S.getD (78 + j) [])) := by
  decide +kernel

theorem v16ColsOk79 : ∀ j < 1, ColCheck v16E v16K (79 + j)
    (expandCol v16K (79 + j) (v16S.getD (79 + j) [])) := by
  decide +kernel

theorem v16ColsOk80 : ∀ j < 1, ColCheck v16E v16K (80 + j)
    (expandCol v16K (80 + j) (v16S.getD (80 + j) [])) := by
  decide +kernel

theorem v16ColsOk81 : ∀ j < 1, ColCheck v16E v16K (81 + j)
    (expandCol v16K (81 + j) (v16S.getD (81 + j) [])) := by
  decide +kernel

theorem v16ColsOk82 : ∀ j < 1, ColCheck v16E v16K (82 + j)
    (expandCol v16K (82 + j) (v16S.getD (82 + j) [])) := by
  decide +kernel

theorem v16ColsOk83 : ∀ j < 1, ColCheck v16E v16K (83 + j)
    (expandCol v16K (83 + j) (v16S.getD (83 + j) [])) := by
  decide +kernel

theorem v16ColsOk84 : ∀ j < 1, ColCheck v16E v16K (84 + j)
    (expandCol v16K (84 + j) (v16S.getD (84 + j) [])) := by
  decide +kernel

theorem v16ColsOk85 : ∀ j < 1, ColCheck v16E v16K (85 + j)
    (expandCol v16K (85 + j) (v16S.getD (85 + j) [])) := by
  decide +kernel

theorem v16ColsOk86 : ∀ j < 1, ColCheck v16E v16K (86 + j)
    (expandCol v16K (86 + j) (v16S.getD (86 + j) [])) := by
  decide +kernel

theorem v16ColsOk87 : ∀ j < 1, ColCheck v16E v16K (87 + j)
    (expandCol v16K (87 + j) (v16S.getD (87 + j) [])) := by
  decide +kernel

theorem v16ColsOk88 : ∀ j < 1, ColCheck v16E v16K (88 + j)
    (expandCol v16K (88 + j) (v16S.getD (88 + j) [])) := by
  decide +kernel

theorem v16ColsOk89 : ∀ j < 1, ColCheck v16E v16K (89 + j)
    (expandCol v16K (89 + j) (v16S.getD (89 + j) [])) := by
  decide +kernel

theorem v16ColsOk90 : ∀ j < 1, ColCheck v16E v16K (90 + j)
    (expandCol v16K (90 + j) (v16S.getD (90 + j) [])) := by
  decide +kernel

theorem v16ColsOk91 : ∀ j < 1, ColCheck v16E v16K (91 + j)
    (expandCol v16K (91 + j) (v16S.getD (91 + j) [])) := by
  decide +kernel

theorem v16ColsOk92 : ∀ j < 1, ColCheck v16E v16K (92 + j)
    (expandCol v16K (92 + j) (v16S.getD (92 + j) [])) := by
  decide +kernel

theorem v16ColsOk93 : ∀ j < 1, ColCheck v16E v16K (93 + j)
    (expandCol v16K (93 + j) (v16S.getD (93 + j) [])) := by
  decide +kernel

theorem v16ColsOk94 : ∀ j < 1, ColCheck v16E v16K (94 + j)
    (expandCol v16K (94 + j) (v16S.getD (94 + j) [])) := by
  decide +kernel

theorem v16ColsOk95 : ∀ j < 1, ColCheck v16E v16K (95 + j)
    (expandCol v16K (95 + j) (v16S.getD (95 + j) [])) := by
  decide +kernel

theorem v16ColsOk96 : ∀ j < 1, ColCheck v16E v16K (96 + j)
    (expandCol v16K (96 + j) (v16S.getD (96 + j) [])) := by
  decide +kernel

theorem v16ColsOk97 : ∀ j < 1, ColCheck v16E v16K (97 + j)
    (expandCol v16K (97 + j) (v16S.getD (97 + j) [])) := by
  decide +kernel

theorem v16ColsOk98 : ∀ j < 1, ColCheck v16E v16K (98 + j)
    (expandCol v16K (98 + j) (v16S.getD (98 + j) [])) := by
  decide +kernel

theorem v16ColsOk99 : ∀ j < 1, ColCheck v16E v16K (99 + j)
    (expandCol v16K (99 + j) (v16S.getD (99 + j) [])) := by
  decide +kernel

theorem v16ColsOk100 : ∀ j < 1, ColCheck v16E v16K (100 + j)
    (expandCol v16K (100 + j) (v16S.getD (100 + j) [])) := by
  decide +kernel

theorem v16ColsOk101 : ∀ j < 1, ColCheck v16E v16K (101 + j)
    (expandCol v16K (101 + j) (v16S.getD (101 + j) [])) := by
  decide +kernel

theorem v16ColsOk102 : ∀ j < 1, ColCheck v16E v16K (102 + j)
    (expandCol v16K (102 + j) (v16S.getD (102 + j) [])) := by
  decide +kernel

theorem v16ColsOk103 : ∀ j < 1, ColCheck v16E v16K (103 + j)
    (expandCol v16K (103 + j) (v16S.getD (103 + j) [])) := by
  decide +kernel

theorem v16ColsOk104 : ∀ j < 1, ColCheck v16E v16K (104 + j)
    (expandCol v16K (104 + j) (v16S.getD (104 + j) [])) := by
  decide +kernel

theorem v16ColsOk105 : ∀ j < 1, ColCheck v16E v16K (105 + j)
    (expandCol v16K (105 + j) (v16S.getD (105 + j) [])) := by
  decide +kernel

theorem v16ColsOk106 : ∀ j < 1, ColCheck v16E v16K (106 + j)
    (expandCol v16K (106 + j) (v16S.getD (106 + j) [])) := by
  decide +kernel

theorem v16ColsOk107 : ∀ j < 1, ColCheck v16E v16K (107 + j)
    (expandCol v16K (107 + j) (v16S.getD (107 + j) [])) := by
  decide +kernel

theorem v16ColsOk108 : ∀ j < 1, ColCheck v16E v16K (108 + j)
    (expandCol v16K (108 + j) (v16S.getD (108 + j) [])) := by
  decide +kernel

theorem v16ColsOk109 : ∀ j < 1, ColCheck v16E v16K (109 + j)
    (expandCol v16K (109 + j) (v16S.getD (109 + j) [])) := by
  decide +kernel

theorem v16ColsOk110 : ∀ j < 1, ColCheck v16E v16K (110 + j)
    (expandCol v16K (110 + j) (v16S.getD (110 + j) [])) := by
  decide +kernel

theorem v16ColsOk111 : ∀ j < 1, ColCheck v16E v16K (111 + j)
    (expandCol v16K (111 + j) (v16S.getD (111 + j) [])) := by
  decide +kernel

theorem v16ColsOk112 : ∀ j < 1, ColCheck v16E v16K (112 + j)
    (expandCol v16K (112 + j) (v16S.getD (112 + j) [])) := by
  decide +kernel

theorem v16ColsOk113 : ∀ j < 1, ColCheck v16E v16K (113 + j)
    (expandCol v16K (113 + j) (v16S.getD (113 + j) [])) := by
  decide +kernel

theorem v16ColsOk114 : ∀ j < 1, ColCheck v16E v16K (114 + j)
    (expandCol v16K (114 + j) (v16S.getD (114 + j) [])) := by
  decide +kernel

theorem v16ColsOk115 : ∀ j < 1, ColCheck v16E v16K (115 + j)
    (expandCol v16K (115 + j) (v16S.getD (115 + j) [])) := by
  decide +kernel

theorem v16ColsOk116 : ∀ j < 1, ColCheck v16E v16K (116 + j)
    (expandCol v16K (116 + j) (v16S.getD (116 + j) [])) := by
  decide +kernel

theorem v16ColsOk117 : ∀ j < 1, ColCheck v16E v16K (117 + j)
    (expandCol v16K (117 + j) (v16S.getD (117 + j) [])) := by
  decide +kernel

theorem v16ColsOk118 : ∀ j < 1, ColCheck v16E v16K (118 + j)
    (expandCol v16K (118 + j) (v16S.getD (118 + j) [])) := by
  decide +kernel

theorem v16ColsOk119 : ∀ j < 1, ColCheck v16E v16K (119 + j)
    (expandCol v16K (119 + j) (v16S.getD (119 + j) [])) := by
  decide +kernel

theorem v16ColsOk120 : ∀ j < 1, ColCheck v16E v16K (120 + j)
    (expandCol v16K (120 + j) (v16S.getD (120 + j) [])) := by
  decide +kernel

theorem v16ColsOk121 : ∀ j < 1, ColCheck v16E v16K (121 + j)
    (expandCol v16K (121 + j) (v16S.getD (121 + j) [])) := by
  decide +kernel

theorem v16ColsOk122 : ∀ j < 1, ColCheck v16E v16K (122 + j)
    (expandCol v16K (122 + j) (v16S.getD (122 + j) [])) := by
  decide +kernel

theorem v16ColsOk123 : ∀ j < 1, ColCheck v16E v16K (123 + j)
    (expandCol v16K (123 + j) (v16S.getD (123 + j) [])) := by
  decide +kernel

theorem v16ColsOk124 : ∀ j < 1, ColCheck v16E v16K (124 + j)
    (expandCol v16K (124 + j) (v16S.getD (124 + j) [])) := by
  decide +kernel

theorem v16ColsOk125 : ∀ j < 1, ColCheck v16E v16K (125 + j)
    (expandCol v16K (125 + j) (v16S.getD (125 + j) [])) := by
  decide +kernel

theorem v16ColsOk126 : ∀ j < 1, ColCheck v16E v16K (126 + j)
    (expandCol v16K (126 + j) (v16S.getD (126 + j) [])) := by
  decide +kernel

theorem v16ColsOk127 : ∀ j < 1, ColCheck v16E v16K (127 + j)
    (expandCol v16K (127 + j) (v16S.getD (127 + j) [])) := by
  decide +kernel

theorem v16ColsOk128 : ∀ j < 1, ColCheck v16E v16K (128 + j)
    (expandCol v16K (128 + j) (v16S.getD (128 + j) [])) := by
  decide +kernel

theorem v16ColsOk129 : ∀ j < 1, ColCheck v16E v16K (129 + j)
    (expandCol v16K (129 + j) (v16S.getD (129 + j) [])) := by
  decide +kernel

theorem v16ColsOk130 : ∀ j < 1, ColCheck v16E v16K (130 + j)
    (expandCol v16K (130 + j) (v16S.getD (130 + j) [])) := by
  decide +kernel

theorem v16ColsOk131 : ∀ j < 1, ColCheck v16E v16K (131 + j)
    (expandCol v16K (131 + j) (v16S.getD (131 + j) [])) := by
  decide +kernel

theorem v16ColsOk132 : ∀ j < 1, ColCheck v16E v16K (132 + j)
    (expandCol v16K (132 + j) (v16S.getD (132 + j) [])) := by
  decide +kernel

theorem v16ColsOk133 : ∀ j < 1, ColCheck v16E v16K (133 + j)
    (expandCol v16K (133 + j) (v16S.getD (133 + j) [])) := by
  decide +kernel

theorem v16ColsOk134 : ∀ j < 1, ColCheck v16E v16K (134 + j)
    (expandCol v16K (134 + j) (v16S.getD (134 + j) [])) := by
  decide +kernel

theorem v16ColsOk135 : ∀ j < 1, ColCheck v16E v16K (135 + j)
    (expandCol v16K (135 + j) (v16S.getD (135 + j) [])) := by
  decide +kernel

theorem v16ColsOk136 : ∀ j < 1, ColCheck v16E v16K (136 + j)
    (expandCol v16K (136 + j) (v16S.getD (136 + j) [])) := by
  decide +kernel

theorem v16ColsOk137 : ∀ j < 1, ColCheck v16E v16K (137 + j)
    (expandCol v16K (137 + j) (v16S.getD (137 + j) [])) := by
  decide +kernel

theorem v16ColsOk138 : ∀ j < 1, ColCheck v16E v16K (138 + j)
    (expandCol v16K (138 + j) (v16S.getD (138 + j) [])) := by
  decide +kernel

theorem v16ColsOk139 : ∀ j < 1, ColCheck v16E v16K (139 + j)
    (expandCol v16K (139 + j) (v16S.getD (139 + j) [])) := by
  decide +kernel

theorem v16ColsOk140 : ∀ j < 1, ColCheck v16E v16K (140 + j)
    (expandCol v16K (140 + j) (v16S.getD (140 + j) [])) := by
  decide +kernel

theorem v16ColsOk141 : ∀ j < 1, ColCheck v16E v16K (141 + j)
    (expandCol v16K (141 + j) (v16S.getD (141 + j) [])) := by
  decide +kernel

theorem v16ColsOk142 : ∀ j < 1, ColCheck v16E v16K (142 + j)
    (expandCol v16K (142 + j) (v16S.getD (142 + j) [])) := by
  decide +kernel

theorem v16ColsOk143 : ∀ j < 1, ColCheck v16E v16K (143 + j)
    (expandCol v16K (143 + j) (v16S.getD (143 + j) [])) := by
  decide +kernel

theorem v16ColsOk144 : ∀ j < 1, ColCheck v16E v16K (144 + j)
    (expandCol v16K (144 + j) (v16S.getD (144 + j) [])) := by
  decide +kernel

theorem v16ColsOk145 : ∀ j < 1, ColCheck v16E v16K (145 + j)
    (expandCol v16K (145 + j) (v16S.getD (145 + j) [])) := by
  decide +kernel

theorem v16ColsOk146 : ∀ j < 1, ColCheck v16E v16K (146 + j)
    (expandCol v16K (146 + j) (v16S.getD (146 + j) [])) := by
  decide +kernel

theorem v16ColsOk147 : ∀ j < 1, ColCheck v16E v16K (147 + j)
    (expandCol v16K (147 + j) (v16S.getD (147 + j) [])) := by
  decide +kernel

theorem v16ColsOk148 : ∀ j < 1, ColCheck v16E v16K (148 + j)
    (expandCol v16K (148 + j) (v16S.getD (148 + j) [])) := by
  decide +kernel

theorem v16ColsOk149 : ∀ j < 1, ColCheck v16E v16K (149 + j)
    (expandCol v16K (149 + j) (v16S.getD (149 + j) [])) := by
  decide +kernel

theorem v16ColsOk150 : ∀ j < 1, ColCheck v16E v16K (150 + j)
    (expandCol v16K (150 + j) (v16S.getD (150 + j) [])) := by
  decide +kernel

theorem v16ColsOk151 : ∀ j < 1, ColCheck v16E v16K (151 + j)
    (expandCol v16K (151 + j) (v16S.getD (151 + j) [])) := by
  decide +kernel

theorem v16ColsOk152 : ∀ j < 1, ColCheck v16E v16K (152 + j)
    (expandCol v16K (152 + j) (v16S.getD (152 + j) [])) := by
  decide +kernel

theorem v16ColsOk153 : ∀ j < 1, ColCheck v16E v16K (153 + j)
    (expandCol v16K (153 + j) (v16S.getD (153 + j) [])) := by
  decide +kernel

theorem v16ColsOk154 : ∀ j < 1, ColCheck v16E v16K (154 + j)
    (expandCol v16K (154 + j) (v16S.getD (154 + j) [])) := by
  decide +kernel

theorem v16ColsOk155 : ∀ j < 1, ColCheck v16E v16K (155 + j)
    (expandCol v16K (155 + j) (v16S.getD (155 + j) [])) := by
  decide +kernel

theorem v16ColsOk156 : ∀ j < 1, ColCheck v16E v16K (156 + j)
    (expandCol v16K (156 + j) (v16S.getD (156 + j) [])) := by
  decide +kernel

theorem v16ColsOk157 : ∀ j < 1, ColCheck v16E v16K (157 + j)
    (expandCol v16K (157 + j) (v16S.getD (157 + j) [])) := by
  decide +kernel

theorem v16ColsOk158 : ∀ j < 1, ColCheck v16E v16K (158 + j)
    (expandCol v16K (158 + j) (v16S.getD (158 + j) [])) := by
  decide +kernel

theorem v16ColsOk159 : ∀ j < 1, ColCheck v16E v16K (159 + j)
    (expandCol v16K (159 + j) (v16S.getD (159 + j) [])) := by
  decide +kernel

theorem v16ColsOk160 : ∀ j < 1, ColCheck v16E v16K (160 + j)
    (expandCol v16K (160 + j) (v16S.getD (160 + j) [])) := by
  decide +kernel

theorem v16ColsOk161 : ∀ j < 1, ColCheck v16E v16K (161 + j)
    (expandCol v16K (161 + j) (v16S.getD (161 + j) [])) := by
  decide +kernel

theorem v16ColsOk162 : ∀ j < 1, ColCheck v16E v16K (162 + j)
    (expandCol v16K (162 + j) (v16S.getD (162 + j) [])) := by
  decide +kernel

theorem v16ColsOk163 : ∀ j < 1, ColCheck v16E v16K (163 + j)
    (expandCol v16K (163 + j) (v16S.getD (163 + j) [])) := by
  decide +kernel

theorem v16ColsOk164 : ∀ j < 1, ColCheck v16E v16K (164 + j)
    (expandCol v16K (164 + j) (v16S.getD (164 + j) [])) := by
  decide +kernel

theorem v16ColsOk165 : ∀ j < 1, ColCheck v16E v16K (165 + j)
    (expandCol v16K (165 + j) (v16S.getD (165 + j) [])) := by
  decide +kernel

theorem v16ColsOk166 : ∀ j < 1, ColCheck v16E v16K (166 + j)
    (expandCol v16K (166 + j) (v16S.getD (166 + j) [])) := by
  decide +kernel

theorem v16ColsOk167 : ∀ j < 1, ColCheck v16E v16K (167 + j)
    (expandCol v16K (167 + j) (v16S.getD (167 + j) [])) := by
  decide +kernel

theorem v16ColsOk168 : ∀ j < 1, ColCheck v16E v16K (168 + j)
    (expandCol v16K (168 + j) (v16S.getD (168 + j) [])) := by
  decide +kernel

theorem v16ColsOk169 : ∀ j < 1, ColCheck v16E v16K (169 + j)
    (expandCol v16K (169 + j) (v16S.getD (169 + j) [])) := by
  decide +kernel

theorem v16ColsOk170 : ∀ j < 1, ColCheck v16E v16K (170 + j)
    (expandCol v16K (170 + j) (v16S.getD (170 + j) [])) := by
  decide +kernel

theorem v16ColsOk171 : ∀ j < 1, ColCheck v16E v16K (171 + j)
    (expandCol v16K (171 + j) (v16S.getD (171 + j) [])) := by
  decide +kernel

theorem v16ColsOk172 : ∀ j < 1, ColCheck v16E v16K (172 + j)
    (expandCol v16K (172 + j) (v16S.getD (172 + j) [])) := by
  decide +kernel

theorem v16ColsOk173 : ∀ j < 1, ColCheck v16E v16K (173 + j)
    (expandCol v16K (173 + j) (v16S.getD (173 + j) [])) := by
  decide +kernel

theorem v16ColsOk174 : ∀ j < 1, ColCheck v16E v16K (174 + j)
    (expandCol v16K (174 + j) (v16S.getD (174 + j) [])) := by
  decide +kernel

theorem v16ColsOk175 : ∀ j < 1, ColCheck v16E v16K (175 + j)
    (expandCol v16K (175 + j) (v16S.getD (175 + j) [])) := by
  decide +kernel

theorem v16ColsOk176 : ∀ j < 1, ColCheck v16E v16K (176 + j)
    (expandCol v16K (176 + j) (v16S.getD (176 + j) [])) := by
  decide +kernel

theorem v16ColsOk177 : ∀ j < 1, ColCheck v16E v16K (177 + j)
    (expandCol v16K (177 + j) (v16S.getD (177 + j) [])) := by
  decide +kernel

theorem v16ColsOk178 : ∀ j < 1, ColCheck v16E v16K (178 + j)
    (expandCol v16K (178 + j) (v16S.getD (178 + j) [])) := by
  decide +kernel

theorem v16ColsOk179 : ∀ j < 1, ColCheck v16E v16K (179 + j)
    (expandCol v16K (179 + j) (v16S.getD (179 + j) [])) := by
  decide +kernel

theorem v16ColsOk180 : ∀ j < 1, ColCheck v16E v16K (180 + j)
    (expandCol v16K (180 + j) (v16S.getD (180 + j) [])) := by
  decide +kernel

theorem v16ColsOk181 : ∀ j < 1, ColCheck v16E v16K (181 + j)
    (expandCol v16K (181 + j) (v16S.getD (181 + j) [])) := by
  decide +kernel

theorem v16ColsOk182 : ∀ j < 1, ColCheck v16E v16K (182 + j)
    (expandCol v16K (182 + j) (v16S.getD (182 + j) [])) := by
  decide +kernel

theorem v16ColsOk183 : ∀ j < 1, ColCheck v16E v16K (183 + j)
    (expandCol v16K (183 + j) (v16S.getD (183 + j) [])) := by
  decide +kernel

theorem v16ColsOk184 : ∀ j < 1, ColCheck v16E v16K (184 + j)
    (expandCol v16K (184 + j) (v16S.getD (184 + j) [])) := by
  decide +kernel

theorem v16ColsOk185 : ∀ j < 1, ColCheck v16E v16K (185 + j)
    (expandCol v16K (185 + j) (v16S.getD (185 + j) [])) := by
  decide +kernel

theorem v16ColsOk186 : ∀ j < 1, ColCheck v16E v16K (186 + j)
    (expandCol v16K (186 + j) (v16S.getD (186 + j) [])) := by
  decide +kernel

theorem v16ColsOk187 : ∀ j < 1, ColCheck v16E v16K (187 + j)
    (expandCol v16K (187 + j) (v16S.getD (187 + j) [])) := by
  decide +kernel

theorem v16ColsOk188 : ∀ j < 1, ColCheck v16E v16K (188 + j)
    (expandCol v16K (188 + j) (v16S.getD (188 + j) [])) := by
  decide +kernel

theorem v16ColsOk189 : ∀ j < 1, ColCheck v16E v16K (189 + j)
    (expandCol v16K (189 + j) (v16S.getD (189 + j) [])) := by
  decide +kernel

theorem v16ColsOk190 : ∀ j < 1, ColCheck v16E v16K (190 + j)
    (expandCol v16K (190 + j) (v16S.getD (190 + j) [])) := by
  decide +kernel

theorem v16ColsOk191 : ∀ j < 1, ColCheck v16E v16K (191 + j)
    (expandCol v16K (191 + j) (v16S.getD (191 + j) [])) := by
  decide +kernel

theorem v16ColsOk192 : ∀ j < 1, ColCheck v16E v16K (192 + j)
    (expandCol v16K (192 + j) (v16S.getD (192 + j) [])) := by
  decide +kernel

theorem v16ColsOk193 : ∀ j < 1, ColCheck v16E v16K (193 + j)
    (expandCol v16K (193 + j) (v16S.getD (193 + j) [])) := by
  decide +kernel

theorem v16ColsOk194 : ∀ j < 1, ColCheck v16E v16K (194 + j)
    (expandCol v16K (194 + j) (v16S.getD (194 + j) [])) := by
  decide +kernel

theorem v16ColsOk195 : ∀ j < 1, ColCheck v16E v16K (195 + j)
    (expandCol v16K (195 + j) (v16S.getD (195 + j) [])) := by
  decide +kernel

theorem v16ColsOk196 : ∀ j < 1, ColCheck v16E v16K (196 + j)
    (expandCol v16K (196 + j) (v16S.getD (196 + j) [])) := by
  decide +kernel

theorem v16ColsOk197 : ∀ j < 1, ColCheck v16E v16K (197 + j)
    (expandCol v16K (197 + j) (v16S.getD (197 + j) [])) := by
  decide +kernel

theorem v16ColsOk198 : ∀ j < 1, ColCheck v16E v16K (198 + j)
    (expandCol v16K (198 + j) (v16S.getD (198 + j) [])) := by
  decide +kernel

theorem v16ColsOk199 : ∀ j < 1, ColCheck v16E v16K (199 + j)
    (expandCol v16K (199 + j) (v16S.getD (199 + j) [])) := by
  decide +kernel

theorem v16ColsOk200 : ∀ j < 1, ColCheck v16E v16K (200 + j)
    (expandCol v16K (200 + j) (v16S.getD (200 + j) [])) := by
  decide +kernel

theorem v16ColsOk201 : ∀ j < 1, ColCheck v16E v16K (201 + j)
    (expandCol v16K (201 + j) (v16S.getD (201 + j) [])) := by
  decide +kernel

theorem v16ColsOk202 : ∀ j < 1, ColCheck v16E v16K (202 + j)
    (expandCol v16K (202 + j) (v16S.getD (202 + j) [])) := by
  decide +kernel

theorem v16ColsOk203 : ∀ j < 1, ColCheck v16E v16K (203 + j)
    (expandCol v16K (203 + j) (v16S.getD (203 + j) [])) := by
  decide +kernel

theorem v16ColsOk204 : ∀ j < 1, ColCheck v16E v16K (204 + j)
    (expandCol v16K (204 + j) (v16S.getD (204 + j) [])) := by
  decide +kernel

theorem v16ColsOk205 : ∀ j < 1, ColCheck v16E v16K (205 + j)
    (expandCol v16K (205 + j) (v16S.getD (205 + j) [])) := by
  decide +kernel

theorem v16ColsOk206 : ∀ j < 1, ColCheck v16E v16K (206 + j)
    (expandCol v16K (206 + j) (v16S.getD (206 + j) [])) := by
  decide +kernel

theorem v16ColsOk207 : ∀ j < 1, ColCheck v16E v16K (207 + j)
    (expandCol v16K (207 + j) (v16S.getD (207 + j) [])) := by
  decide +kernel

theorem v16ColsOk208 : ∀ j < 1, ColCheck v16E v16K (208 + j)
    (expandCol v16K (208 + j) (v16S.getD (208 + j) [])) := by
  decide +kernel

theorem v16ColsOk209 : ∀ j < 1, ColCheck v16E v16K (209 + j)
    (expandCol v16K (209 + j) (v16S.getD (209 + j) [])) := by
  decide +kernel

theorem v16ColsOk210 : ∀ j < 1, ColCheck v16E v16K (210 + j)
    (expandCol v16K (210 + j) (v16S.getD (210 + j) [])) := by
  decide +kernel

theorem v16ColsOk211 : ∀ j < 1, ColCheck v16E v16K (211 + j)
    (expandCol v16K (211 + j) (v16S.getD (211 + j) [])) := by
  decide +kernel

theorem v16ColsOk212 : ∀ j < 1, ColCheck v16E v16K (212 + j)
    (expandCol v16K (212 + j) (v16S.getD (212 + j) [])) := by
  decide +kernel

theorem v16ColsOk213 : ∀ j < 1, ColCheck v16E v16K (213 + j)
    (expandCol v16K (213 + j) (v16S.getD (213 + j) [])) := by
  decide +kernel

theorem v16ColsOk214 : ∀ j < 1, ColCheck v16E v16K (214 + j)
    (expandCol v16K (214 + j) (v16S.getD (214 + j) [])) := by
  decide +kernel

theorem v16ColsOk215 : ∀ j < 1, ColCheck v16E v16K (215 + j)
    (expandCol v16K (215 + j) (v16S.getD (215 + j) [])) := by
  decide +kernel

theorem v16ColsOk216 : ∀ j < 1, ColCheck v16E v16K (216 + j)
    (expandCol v16K (216 + j) (v16S.getD (216 + j) [])) := by
  decide +kernel

theorem v16ColsOk217 : ∀ j < 1, ColCheck v16E v16K (217 + j)
    (expandCol v16K (217 + j) (v16S.getD (217 + j) [])) := by
  decide +kernel

theorem v16ColsOk218 : ∀ j < 1, ColCheck v16E v16K (218 + j)
    (expandCol v16K (218 + j) (v16S.getD (218 + j) [])) := by
  decide +kernel

theorem v16ColsOk219 : ∀ j < 1, ColCheck v16E v16K (219 + j)
    (expandCol v16K (219 + j) (v16S.getD (219 + j) [])) := by
  decide +kernel

theorem v16ColsOk220 : ∀ j < 1, ColCheck v16E v16K (220 + j)
    (expandCol v16K (220 + j) (v16S.getD (220 + j) [])) := by
  decide +kernel

theorem v16ColsOk221 : ∀ j < 1, ColCheck v16E v16K (221 + j)
    (expandCol v16K (221 + j) (v16S.getD (221 + j) [])) := by
  decide +kernel

theorem v16ColsOk222 : ∀ j < 1, ColCheck v16E v16K (222 + j)
    (expandCol v16K (222 + j) (v16S.getD (222 + j) [])) := by
  decide +kernel

theorem v16ColsOk223 : ∀ j < 1, ColCheck v16E v16K (223 + j)
    (expandCol v16K (223 + j) (v16S.getD (223 + j) [])) := by
  decide +kernel

theorem v16ColsOk224 : ∀ j < 1, ColCheck v16E v16K (224 + j)
    (expandCol v16K (224 + j) (v16S.getD (224 + j) [])) := by
  decide +kernel

theorem v16ColsOk225 : ∀ j < 1, ColCheck v16E v16K (225 + j)
    (expandCol v16K (225 + j) (v16S.getD (225 + j) [])) := by
  decide +kernel

theorem v16ColsOk226 : ∀ j < 1, ColCheck v16E v16K (226 + j)
    (expandCol v16K (226 + j) (v16S.getD (226 + j) [])) := by
  decide +kernel

theorem v16ColsOk227 : ∀ j < 1, ColCheck v16E v16K (227 + j)
    (expandCol v16K (227 + j) (v16S.getD (227 + j) [])) := by
  decide +kernel

theorem v16ColsOk228 : ∀ j < 1, ColCheck v16E v16K (228 + j)
    (expandCol v16K (228 + j) (v16S.getD (228 + j) [])) := by
  decide +kernel

theorem v16ColsOk229 : ∀ j < 1, ColCheck v16E v16K (229 + j)
    (expandCol v16K (229 + j) (v16S.getD (229 + j) [])) := by
  decide +kernel

theorem v16ColsOk230 : ∀ j < 1, ColCheck v16E v16K (230 + j)
    (expandCol v16K (230 + j) (v16S.getD (230 + j) [])) := by
  decide +kernel

theorem v16ColsOk : ∀ t < v16E.length,
    ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])) := by
  intro i hi
  rw [v16Len] at hi
  rcases Nat.lt_or_ge i 1 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 3 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 4 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 5 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 6 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 7 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 8 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 9 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 10 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 11 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 14 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 15 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 17 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 18 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 19 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 20 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 21 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 22 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk21 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 23 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk22 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk23 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 25 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk24 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 26 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk25 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 27 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk26 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 28 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk27 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 29 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk28 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 30 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk29 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 31 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk30 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk31 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 33 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk32 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 34 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk33 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 35 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk34 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 36 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk35 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 37 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk36 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 38 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk37 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 39 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk38 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 40 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk39 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 41 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk40 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 42 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk41 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 43 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk42 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 44 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk43 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 45 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk44 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 46 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk45 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 47 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk46 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk47 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 49 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk48 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 50 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk49 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 51 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk50 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 52 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk51 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 53 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk52 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 54 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk53 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 55 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk54 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 56 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk55 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 57 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk56 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 58 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk57 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 59 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk58 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 60 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk59 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 61 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk60 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 62 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk61 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 63 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk62 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk63 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 65 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk64 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 66 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk65 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 67 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk66 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 68 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk67 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 69 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk68 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 70 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk69 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 71 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk70 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 72 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk71 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 73 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk72 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 74 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk73 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 75 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk74 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 76 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk75 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 77 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk76 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 78 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk77 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 79 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk78 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 80 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk79 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 81 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk80 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 82 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk81 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 83 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk82 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 84 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk83 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 85 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk84 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 86 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk85 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 87 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk86 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 88 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk87 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 89 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk88 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 90 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk89 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 91 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk90 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 92 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk91 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 93 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk92 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 94 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk93 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 95 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk94 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 96 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk95 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 97 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk96 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 98 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk97 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 99 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk98 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 100 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk99 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 101 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk100 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 102 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk101 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 103 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk102 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 104 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk103 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 105 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk104 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 106 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk105 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 107 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk106 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 108 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk107 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 109 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk108 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 110 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk109 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 111 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk110 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 112 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk111 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 113 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk112 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 114 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk113 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 115 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk114 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 116 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk115 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 117 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk116 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 118 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk117 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 119 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk118 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 120 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk119 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 121 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk120 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 122 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk121 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 123 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk122 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 124 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk123 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 125 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk124 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 126 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk125 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 127 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk126 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 128 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk127 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 129 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk128 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 130 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk129 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 131 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk130 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 132 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk131 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 133 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk132 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 134 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk133 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 135 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk134 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 136 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk135 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 137 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk136 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 138 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk137 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 139 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk138 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 140 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk139 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 141 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk140 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 142 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk141 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 143 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk142 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 144 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk143 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 145 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk144 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 146 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk145 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 147 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk146 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 148 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk147 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 149 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk148 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 150 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk149 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 151 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk150 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 152 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk151 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 153 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk152 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 154 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk153 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 155 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk154 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 156 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk155 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 157 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk156 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 158 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk157 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 159 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk158 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 160 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk159 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 161 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk160 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 162 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk161 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 163 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk162 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 164 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk163 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 165 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk164 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 166 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk165 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 167 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk166 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 168 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk167 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 169 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk168 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 170 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk169 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 171 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk170 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 172 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk171 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 173 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk172 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 174 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk173 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 175 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk174 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 176 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk175 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 177 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk176 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 178 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk177 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 179 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk178 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 180 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk179 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 181 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk180 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 182 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk181 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 183 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk182 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 184 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk183 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 185 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk184 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 186 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk185 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 187 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk186 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 188 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk187 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 189 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk188 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 190 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk189 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 191 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk190 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 192 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk191 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 193 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk192 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 194 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk193 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 195 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk194 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 196 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk195 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 197 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk196 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 198 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk197 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 199 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk198 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 200 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk199 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 201 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk200 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 202 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk201 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 203 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk202 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 204 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk203 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 205 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk204 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 206 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk205 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 207 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk206 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 208 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk207 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 209 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk208 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 210 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk209 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 211 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk210 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 212 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk211 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 213 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk212 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 214 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk213 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 215 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk214 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 216 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk215 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 217 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk216 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 218 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk217 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 219 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk218 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 220 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk219 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 221 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk220 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 222 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk221 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 223 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk222 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 224 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk223 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 225 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk224 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 226 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk225 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 227 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk226 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 228 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk227 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 229 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk228 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 230 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk229 i (by omega) (by omega)
  exact rows_of_block (P := (fun t => ColCheck v16E v16K t (expandCol v16K t (v16S.getD t [])))) v16ColsOk230 i (by omega) (by omega)

/-- Weak sign alternation holds on every interval of the factorization poset of `2 ^ 16`. -/
theorem intervalAlternating_2p16 : IntervalAlternating (2 ^ 16) := by
  have hv := certFast_valid v16Fast
  have hE0 : ∀ p ∈ certElem v16E 0, p = 2 := by decide +kernel
  have hT : certElem v16E 230 = {2 ^ 16} := by decide +kernel
  refine intervalAlternating_of_columns v16Fast (b := 0) (by decide +kernel) ?_ ?_
    (fun t => expandCol v16K t (v16S.getD t [])) v16ColsOk
  · exact refines_of_all_prime (by norm_num) _ (certElem_mem hv (by decide +kernel))
      (fun p hp => by rw [hE0 p hp]; exact Nat.prime_two)
  · intro z
    rw [hT]
    have := refines_singleton z.val
    rwa [factorization_prod z.property] at this


/-! ### One colour: positive range, and simple primes -/

/-- For every prime `p` and `k ≤ 16`, weak sign alternation holds on every interval of the
factorization poset of `p ^ k`. -/
theorem intervalAlternating_prime_pow_le_16 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 16) :
    IntervalAlternating (p ^ k) :=
  intervalAlternating_prime_pow_of hp Nat.prime_two
    (intervalAlternating_of_dvd (pow_dvd_pow 2 hk) (by positivity) intervalAlternating_2p16)

/-- Adjoining distinct simple primes keeps the positive range: for `k ≤ 16` and a squarefree
`m` not divisible by `p`, weak sign alternation holds for `p ^ k * m`. -/
theorem intervalAlternating_prime_pow_mul_squarefree_le_16 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 16) :
    ∀ m : ℕ, Squarefree m → ¬ p ∣ m → IntervalAlternating (p ^ k * m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hpm
    by_cases h1 : m = 1
    · subst h1; rw [mul_one]; exact intervalAlternating_prime_pow_le_16 hp hk
    have h0 : m ≠ 0 := hm.ne_zero
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m', rfl⟩ := hqm
    have hm' := Nat.squarefree_mul_iff.mp hm
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at h0
    have hqm' : ¬ q ∣ m' := by
      intro hd
      have := Nat.Coprime.eq_one_of_dvd hm'.1 hd
      exact hq.one_lt.ne' this
    have hqp : q ≠ p := by rintro rfl; exact hpm (dvd_mul_right q m')
    have hqN : ¬ q ∣ p ^ k * m' := by
      intro hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · exact hqp (prime_dvd_prime_pow_eq hq hp h)
      · exact hqm' h
    have hlt : m' < q * m' := by
      have := hq.one_lt
      nlinarith [Nat.pos_of_ne_zero hm'0]
    have hpm' : ¬ p ∣ m' := fun h => hpm (dvd_mul_of_dvd_right h q)
    have IH := ih m' hlt hm'.2.2 hpm'
    have he : p ^ k * (q * m') = q * (p ^ k * m') := by ring
    rw [he, intervalAlternating_simple_prime_iff hq hqN
      (Nat.mul_pos (pow_pos hp.pos k) (Nat.pos_of_ne_zero hm'0))]
    exact IH

/-- One colour summary: weak interval sign alternation holds for `p ^ k` with `k ≤ 16` and
fails for `k ≥ 20`. -/
theorem intervalAlternating_prime_pow_summary_le_16 {p k : ℕ} (hp : p.Prime) :
    (k ≤ 16 → IntervalAlternating (p ^ k)) ∧ (20 ≤ k → ¬ IntervalAlternating (p ^ k)) :=
  ⟨intervalAlternating_prime_pow_le_16 hp, fun hk =>
    not_intervalAlternating_of_prime_pow_twenty_dvd hp (pow_pos hp.pos k) (pow_dvd_pow p hk)⟩

#print axioms certFast_valid
#print axioms intervalMoebius_orderIso
#print axioms intervalAlternating_of_relabel
#print axioms bottomAlternating_of_relabel
#print axioms topAlternating_of_relabel
#print axioms intervalAlternating_prime_pow_of
#print axioms topAlternating_prime_pow_of
#print axioms intervalAlternating_two_pows_of
#print axioms bottomAlternating_two_pows_of
#print axioms certValid_card
#print axioms colValid_moebius
#print axioms intervalAlternating_of_columns
#print axioms a20Fast
#print axioms a20Cert_valid
#print axioms alternation_failure_2p20
#print axioms alternation_failure_2p20_card
#print axioms not_intervalAlternating_2p20
#print axioms not_intervalAlternating_of_prime_pow_twenty_dvd
#print axioms v16Fast
#print axioms v16Cert_valid
#print axioms v16ColsOk
#print axioms intervalAlternating_2p16
#print axioms intervalAlternating_prime_pow_le_16
#print axioms intervalAlternating_prime_pow_mul_squarefree_le_16
#print axioms intervalAlternating_prime_pow_summary_le_16

end OMA.S_oeis_a369713
