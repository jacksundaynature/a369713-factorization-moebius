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
