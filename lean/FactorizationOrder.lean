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

end OMA.S_oeis_a369713
