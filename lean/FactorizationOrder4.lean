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

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ### Certificate data (generated by exhaustive search; validated below by `decide +kernel`) -/

/-- Elements of the certified interval `alt`. -/
def altE : List (List ℕ) :=
  [[3, 3, 5, 5, 6, 6, 7, 10, 10, 14],
   [3, 3, 5, 5, 6, 6, 10, 14, 70],
   [3, 3, 5, 5, 6, 10, 10, 14, 42],
   [3, 3, 5, 6, 6, 7, 10, 10, 70],
   [3, 3, 5, 6, 7, 10, 10, 14, 30],
   [3, 5, 5, 6, 6, 7, 10, 10, 42],
   [3, 5, 5, 6, 6, 7, 10, 14, 30],
   [3, 3, 5, 6, 10, 10, 42, 70],
   [3, 3, 5, 6, 10, 14, 30, 70],
   [3, 3, 5, 10, 10, 14, 30, 42],
   [3, 3, 6, 7, 10, 10, 30, 70],
   [3, 3, 7, 10, 10, 14, 30, 30],
   [3, 5, 5, 6, 6, 10, 42, 70],
   [3, 5, 5, 6, 6, 14, 30, 70],
   [3, 5, 5, 6, 10, 14, 30, 42],
   [3, 5, 6, 6, 7, 10, 30, 70],
   [3, 5, 6, 7, 10, 10, 30, 42],
   [3, 5, 6, 7, 10, 14, 30, 30],
   [5, 5, 6, 6, 7, 10, 30, 42],
   [5, 5, 6, 6, 7, 14, 30, 30],
   [3, 3, 10, 10, 30, 42, 70],
   [3, 3, 10, 14, 30, 30, 70],
   [3, 5, 6, 10, 30, 42, 70],
   [3, 5, 6, 14, 30, 30, 70],
   [3, 5, 10, 14, 30, 30, 42],
   [3, 6, 7, 10, 30, 30, 70],
   [3, 7, 10, 10, 30, 30, 42],
   [3, 7, 10, 14, 30, 30, 30],
   [5, 5, 6, 6, 30, 42, 70],
   [5, 5, 6, 14, 30, 30, 42],
   [5, 6, 6, 7, 30, 30, 70],
   [5, 6, 7, 10, 30, 30, 42],
   [5, 6, 7, 14, 30, 30, 30],
   [3, 10, 30, 30, 42, 70],
   [3, 14, 30, 30, 30, 70],
   [5, 6, 30, 30, 42, 70],
   [5, 14, 30, 30, 30, 42],
   [6, 7, 30, 30, 30, 70],
   [7, 10, 30, 30, 30, 42],
   [30, 30, 30, 42, 70]]

def altC : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6], [8, 12, 13], [7, 9, 14], [7, 10, 15], [8, 9, 10, 11, 16, 17], [12, 16, 18], [13, 14, 15, 17, 18, 19], [20, 22], [21, 22, 23], [20, 24], [20, 25], [21, 26, 27], [22, 28], [23, 28], [22, 24, 29], [22, 25, 30], [22, 26, 31], [23, 24, 25, 27, 31, 32], [28, 31], [29, 30, 32], [33], [33, 34], [33, 35], [34, 35], [33, 36], [33, 37], [33, 38], [34, 38], [35], [35, 36], [35, 37], [35, 38], [36, 37], [39], [39], [39], [39], [39], [39], []]

def altU : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
   [8, 12, 13, 21, 22, 23, 28, 33, 34, 35, 39],
   [7, 9, 14, 20, 22, 24, 29, 33, 35, 36, 39],
   [7, 10, 15, 20, 22, 25, 30, 33, 35, 37, 39],
   [8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39],
   [12, 16, 18, 22, 26, 28, 31, 33, 35, 38, 39],
   [13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
   [20, 22, 33, 35, 39],
   [21, 22, 23, 33, 34, 35, 39],
   [20, 24, 33, 36, 39],
   [20, 25, 33, 37, 39],
   [21, 26, 27, 33, 34, 38, 39],
   [22, 28, 33, 35, 39],
   [23, 28, 34, 35, 39],
   [22, 24, 29, 33, 35, 36, 39],
   [22, 25, 30, 33, 35, 37, 39],
   [22, 26, 31, 33, 35, 38, 39],
   [23, 24, 25, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39],
   [28, 31, 35, 38, 39],
   [29, 30, 32, 35, 36, 37, 39],
   [33, 39],
   [33, 34, 39],
   [33, 35, 39],
   [34, 35, 39],
   [33, 36, 39],
   [33, 37, 39],
   [33, 38, 39],
   [34, 38, 39],
   [35, 39],
   [35, 36, 39],
   [35, 37, 39],
   [35, 38, 39],
   [36, 37, 39],
   [39],
   [39],
   [39],
   [39],
   [39],
   [39],
   []]

def altM : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1, 0, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1]


/-- Elements of the certified interval `bot`. -/
def botE : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 3, 3, 3, 3, 3],
   [2, 2, 2, 2, 2, 3, 3, 3, 9],
   [2, 2, 2, 2, 3, 3, 3, 3, 6],
   [2, 2, 2, 3, 3, 3, 3, 3, 4],
   [2, 2, 2, 2, 2, 3, 3, 27],
   [2, 2, 2, 2, 2, 3, 9, 9],
   [2, 2, 2, 2, 3, 3, 3, 18],
   [2, 2, 2, 2, 3, 3, 6, 9],
   [2, 2, 2, 3, 3, 3, 3, 12],
   [2, 2, 2, 3, 3, 3, 4, 9],
   [2, 2, 2, 3, 3, 3, 6, 6],
   [2, 2, 3, 3, 3, 3, 3, 8],
   [2, 2, 3, 3, 3, 3, 4, 6],
   [2, 3, 3, 3, 3, 3, 4, 4],
   [2, 2, 2, 2, 2, 9, 27],
   [2, 2, 2, 2, 3, 3, 54],
   [2, 2, 2, 2, 3, 6, 27],
   [2, 2, 2, 2, 3, 9, 18],
   [2, 2, 2, 2, 6, 9, 9],
   [2, 2, 2, 3, 3, 3, 36],
   [2, 2, 2, 3, 3, 4, 27],
   [2, 2, 2, 3, 3, 6, 18],
   [2, 2, 2, 3, 3, 9, 12],
   [2, 2, 2, 3, 4, 9, 9],
   [2, 2, 2, 3, 6, 6, 9],
   [2, 2, 3, 3, 3, 3, 24],
   [2, 2, 3, 3, 3, 4, 18],
   [2, 2, 3, 3, 3, 6, 12],
   [2, 2, 3, 3, 3, 8, 9],
   [2, 2, 3, 3, 4, 6, 9],
   [2, 2, 3, 3, 6, 6, 6],
   [2, 3, 3, 3, 3, 4, 12],
   [2, 3, 3, 3, 3, 6, 8],
   [2, 3, 3, 3, 4, 4, 9],
   [2, 3, 3, 3, 4, 6, 6],
   [3, 3, 3, 3, 3, 4, 8],
   [3, 3, 3, 3, 4, 4, 6],
   [2, 2, 2, 2, 9, 54],
   [2, 2, 2, 2, 18, 27],
   [2, 2, 2, 3, 3, 108],
   [2, 2, 2, 3, 6, 54],
   [2, 2, 2, 3, 9, 36],
   [2, 2, 2, 3, 12, 27],
   [2, 2, 2, 3, 18, 18],
   [2, 2, 2, 4, 9, 27],
   [2, 2, 2, 6, 6, 27],
   [2, 2, 2, 6, 9, 18],
   [2, 2, 2, 9, 9, 12],
   [2, 2, 3, 3, 3, 72],
   [2, 2, 3, 3, 4, 54],
   [2, 2, 3, 3, 6, 36],
   [2, 2, 3, 3, 8, 27],
   [2, 2, 3, 3, 9, 24],
   [2, 2, 3, 3, 12, 18],
   [2, 2, 3, 4, 6, 27],
   [2, 2, 3, 4, 9, 18],
   [2, 2, 3, 6, 6, 18],
   [2, 2, 3, 6, 9, 12],
   [2, 2, 3, 8, 9, 9],
   [2, 2, 4, 6, 9, 9],
   [2, 2, 6, 6, 6, 9],
   [2, 3, 3, 3, 4, 36],
   [2, 3, 3, 3, 6, 24],
   [2, 3, 3, 3, 8, 18],
   [2, 3, 3, 3, 12, 12],
   [2, 3, 3, 4, 4, 27],
   [2, 3, 3, 4, 6, 18],
   [2, 3, 3, 4, 9, 12],
   [2, 3, 3, 6, 6, 12],
   [2, 3, 3, 6, 8, 9],
   [2, 3, 4, 4, 9, 9],
   [2, 3, 4, 6, 6, 9],
   [2, 3, 6, 6, 6, 6],
   [3, 3, 3, 3, 4, 24],
   [3, 3, 3, 3, 8, 12],
   [3, 3, 3, 4, 4, 18],
   [3, 3, 3, 4, 6, 12],
   [3, 3, 3, 4, 8, 9],
   [3, 3, 3, 6, 6, 8],
   [3, 3, 4, 4, 6, 9],
   [3, 3, 4, 6, 6, 6],
   [2, 2, 2, 9, 108],
   [2, 2, 2, 18, 54],
   [2, 2, 2, 27, 36],
   [2, 2, 3, 3, 216],
   [2, 2, 3, 6, 108],
   [2, 2, 3, 9, 72],
   [2, 2, 3, 12, 54],
   [2, 2, 3, 18, 36],
   [2, 2, 4, 9, 54],
   [2, 2, 4, 18, 27],
   [2, 2, 6, 6, 54],
   [2, 2, 6, 9, 36],
   [2, 2, 6, 18, 18],
   [2, 2, 8, 9, 27],
   [2, 2, 9, 9, 24],
   [2, 2, 9, 12, 18],
   [2, 3, 3, 4, 108],
   [2, 3, 3, 6, 72],
   [2, 3, 3, 12, 36],
   [2, 3, 3, 18, 24],
   [2, 3, 4, 6, 54],
   [2, 3, 4, 9, 36],
   [2, 3, 4, 12, 27],
   [2, 3, 4, 18, 18],
   [2, 3, 6, 6, 36],
   [2, 3, 6, 8, 27],
   [2, 3, 6, 9, 24],
   [2, 3, 6, 12, 18],
   [2, 3, 8, 9, 18],
   [2, 3, 9, 12, 12],
   [2, 4, 4, 9, 27],
   [2, 4, 6, 6, 27],
   [2, 4, 6, 9, 18],
   [2, 4, 9, 9, 12],
   [2, 6, 6, 6, 18],
   [2, 6, 6, 9, 12],
   [3, 3, 3, 4, 72],
   [3, 3, 3, 8, 36],
   [3, 3, 3, 12, 24],
   [3, 3, 4, 4, 54],
   [3, 3, 4, 6, 36],
   [3, 3, 4, 8, 27],
   [3, 3, 4, 9, 24],
   [3, 3, 4, 12, 18],
   [3, 3, 6, 6, 24],
   [3, 3, 6, 12, 12],
   [3, 3, 8, 9, 12],
   [3, 4, 4, 9, 18],
   [3, 4, 6, 6, 18],
   [3, 4, 6, 9, 12],
   [3, 4, 8, 9, 9],
   [3, 6, 6, 6, 12],
   [3, 6, 6, 8, 9],
   [4, 4, 6, 9, 9],
   [4, 6, 6, 6, 9],
   [6, 6, 6, 6, 6],
   [2, 2, 9, 216],
   [2, 2, 18, 108],
   [2, 2, 36, 54],
   [2, 3, 6, 216],
   [2, 3, 12, 108],
   [2, 3, 18, 72],
   [2, 3, 36, 36],
   [2, 4, 9, 108],
   [2, 4, 18, 54],
   [2, 4, 27, 36],
   [2, 6, 6, 108],
   [2, 6, 18, 36],
   [2, 8, 18, 27],
   [2, 9, 12, 36],
   [2, 9, 18, 24],
   [2, 12, 18, 18],
   [3, 3, 4, 216],
   [3, 3, 12, 72],
   [3, 3, 24, 36],
   [3, 4, 9, 72],
   [3, 4, 12, 54],
   [3, 4, 18, 36],
   [3, 6, 6, 72],
   [3, 6, 12, 36],
   [3, 8, 9, 36],
   [3, 8, 12, 27],
   [3, 9, 12, 24],
   [3, 12, 12, 18],
   [4, 4, 9, 54],
   [4, 6, 6, 54],
   [4, 6, 9, 36],
   [4, 8, 9, 27],
   [4, 9, 9, 24],
   [4, 9, 12, 18],
   [6, 6, 6, 36],
   [6, 6, 8, 27],
   [6, 6, 9, 24],
   [6, 6, 12, 18],
   [2, 18, 216],
   [2, 36, 108],
   [3, 12, 216],
   [3, 36, 72],
   [4, 9, 216],
   [4, 36, 54],
   [6, 6, 216],
   [6, 36, 36],
   [8, 27, 36],
   [9, 24, 36],
   [12, 18, 36],
   [36, 216]]

def botC : List (List ℕ) :=
  [[1, 2, 3], [4, 5, 6, 7, 9], [6, 7, 8, 10, 12], [8, 9, 11, 12, 13], [14, 15, 16, 20], [14, 17, 18, 23], [15, 17, 19, 21, 26], [15, 16, 17, 18, 21, 22, 24, 29], [19, 22, 25, 27, 31], [19, 20, 22, 23, 26, 28, 29, 33], [19, 21, 24, 27, 30, 34], [25, 28, 32, 35], [25, 26, 27, 29, 31, 32, 34, 36], [31, 33, 35, 36], [37, 38, 44], [37, 39, 40, 49], [38, 40, 42, 45, 54], [37, 38, 41, 43, 46, 55], [37, 46, 47, 59], [39, 41, 48, 50, 61], [39, 42, 44, 49, 51, 54, 65], [39, 40, 43, 46, 50, 53, 56, 66], [39, 41, 42, 47, 52, 53, 57, 67], [41, 44, 47, 55, 58, 59, 70], [40, 41, 45, 46, 56, 57, 60, 71], [48, 52, 62, 73], [48, 49, 53, 55, 61, 63, 66, 75], [48, 50, 53, 57, 62, 64, 68, 76], [48, 51, 52, 58, 63, 69, 77], [49, 50, 52, 54, 55, 57, 59, 66, 67, 69, 71, 79], [50, 56, 60, 68, 72, 80], [61, 64, 67, 73, 74, 76], [62, 63, 69, 74, 78], [61, 65, 67, 70, 75, 77, 79], [61, 62, 66, 68, 71, 76, 78, 80], [73, 74, 77], [73, 75, 76, 79], [81, 82, 89], [82, 83, 90], [81, 84, 85, 97], [82, 85, 87, 91, 101], [81, 83, 86, 88, 92, 102], [83, 87, 103], [82, 88, 93, 104], [81, 83, 89, 90, 94, 111], [83, 91, 112], [81, 82, 92, 93, 96, 113], [81, 95, 96, 114], [84, 86, 98, 117], [84, 87, 89, 97, 101, 120], [84, 85, 88, 92, 98, 99, 105, 121], [84, 94, 106, 122], [84, 86, 95, 100, 107, 123], [84, 87, 88, 96, 99, 100, 108, 124], [85, 90, 101, 103, 106, 112], [86, 88, 89, 90, 96, 102, 104, 109, 113, 128], [85, 88, 91, 93, 105, 108, 115, 129], [85, 86, 87, 92, 96, 107, 108, 110, 116, 130], [86, 94, 95, 109, 131], [89, 92, 95, 113, 114, 134], [91, 92, 115, 116, 135], [97, 99, 102, 117, 118, 121], [98, 100, 107, 119, 125], [100, 109, 118], [99, 110, 119, 126], [97, 103, 111, 120, 122], [97, 98, 100, 101, 104, 108, 113, 121, 124, 129], [97, 99, 102, 103, 110, 114, 123, 124, 127, 130], [98, 99, 105, 108, 116, 125, 126, 132], [98, 106, 107, 109, 127, 133], [102, 111, 114, 128, 131, 134], [101, 102, 105, 107, 112, 113, 116, 129, 130, 133, 135], [105, 115, 132, 136], [117, 119, 123], [118, 119, 127], [117, 120, 124, 128], [117, 119, 121, 124, 126, 130], [117, 118, 122, 123, 127, 131], [118, 125, 133], [120, 121, 123, 128, 130, 134], [121, 125, 129, 132, 135], [137, 138, 144], [138, 139, 145], [139, 146], [137, 140, 153], [138, 140, 141, 147], [137, 142, 156], [139, 141, 157], [138, 139, 142, 143, 148, 158], [137, 139, 144, 145, 165], [138, 145, 146, 149], [139, 147, 166], [137, 139, 148, 150, 167], [138, 148, 152], [137, 149, 168], [137, 151, 169], [137, 138, 150, 151, 152, 170], [141, 144, 153], [140, 142, 154, 159], [141, 143, 150, 154, 155, 160], [142, 151, 155], [140, 145, 157, 166], [143, 144, 146, 150, 156, 158, 161, 167], [141, 146, 157, 162], [142, 145, 152, 158], [140, 143, 147, 148, 159, 160, 171], [140, 149, 162, 172], [140, 151, 163, 173], [140, 141, 142, 148, 152, 160, 164, 174], [142, 149, 151, 161], [141, 150, 163, 164], [144, 146, 165, 168], [146, 147, 166, 172], [144, 145, 148, 151, 167, 170], [144, 150, 169, 170], [147, 148, 171, 174], [147, 150, 173, 174], [153, 154, 156], [155, 161], [154, 155, 163], [153, 157, 165], [153, 155, 158, 160, 167], [153, 162, 168], [153, 155, 156, 163, 169], [153, 154, 157, 158, 164, 170], [155, 159, 173], [154, 160, 164], [154, 161, 162, 163], [156, 158, 165, 170], [158, 159, 166, 174], [156, 157, 160, 163, 167, 170], [156, 161, 168, 169], [159, 160, 171, 174], [159, 161, 172, 173], [165, 167, 169], [166, 167, 171, 173], [171], [175, 179], [175, 176], [176, 180], [175, 177, 181], [176, 177], [175, 178], [176, 178, 182], [176, 179], [175, 180], [176, 180, 183], [176, 181], [175, 176, 182, 185], [175, 183], [176, 184, 185], [175, 184], [175, 185], [177, 179], [177, 178], [178, 184], [178, 179], [177, 180], [178, 180, 185], [178, 181], [177, 178, 182, 185], [178, 183, 184], [177, 183], [177, 184], [177, 185], [179, 180], [180, 181], [179, 180, 182, 184], [179, 183], [179, 184], [179, 185], [181, 182], [181, 183], [181, 184], [181, 185], [186], [186], [186], [186], [186], [186], [186], [186], [186], [186], [186], []]

def botU : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 69, 70, 71, 75, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 127, 128, 129, 130, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [6, 7, 8, 10, 12, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [8, 9, 11, 12, 13, 19, 20, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 39, 41, 42, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [14, 15, 16, 20, 37, 38, 39, 40, 42, 44, 45, 49, 51, 54, 65, 81, 82, 83, 84, 85, 87, 89, 90, 91, 94, 97, 101, 103, 106, 111, 112, 120, 122, 137, 138, 139, 140, 141, 144, 145, 146, 147, 149, 153, 157, 162, 165, 166, 168, 172, 175, 176, 177, 179, 180, 181, 183, 186],
   [14, 17, 18, 23, 37, 38, 41, 43, 44, 46, 47, 55, 58, 59, 70, 81, 82, 83, 86, 88, 89, 90, 92, 93, 94, 95, 96, 102, 104, 109, 111, 113, 114, 128, 131, 134, 137, 138, 139, 142, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 158, 161, 165, 167, 168, 169, 170, 175, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [15, 17, 19, 21, 26, 37, 38, 39, 40, 41, 43, 46, 48, 49, 50, 53, 55, 56, 61, 63, 66, 75, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 104, 105, 108, 109, 113, 115, 117, 118, 120, 121, 124, 128, 129, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164, 165, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [15, 16, 17, 18, 21, 22, 24, 29, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 66, 67, 69, 71, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 120, 121, 123, 124, 127, 128, 129, 130, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [19, 22, 25, 27, 31, 39, 41, 42, 47, 48, 50, 52, 53, 57, 61, 62, 64, 67, 68, 73, 74, 76, 81, 83, 84, 85, 86, 87, 88, 92, 95, 96, 97, 98, 99, 100, 102, 103, 105, 107, 108, 110, 114, 116, 117, 118, 119, 121, 123, 124, 125, 126, 127, 130, 132, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 167, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [19, 20, 22, 23, 26, 28, 29, 33, 39, 41, 42, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 63, 65, 66, 67, 69, 70, 71, 75, 77, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 121, 122, 123, 124, 127, 128, 129, 130, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [19, 21, 24, 27, 30, 34, 39, 40, 41, 43, 45, 46, 48, 50, 53, 56, 57, 60, 61, 62, 64, 66, 68, 71, 72, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 110, 112, 113, 115, 116, 117, 118, 119, 121, 124, 125, 126, 129, 130, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [25, 28, 32, 35, 48, 51, 52, 58, 62, 63, 69, 73, 74, 77, 78, 84, 86, 94, 95, 98, 100, 106, 107, 109, 117, 118, 119, 122, 123, 125, 127, 131, 133, 137, 140, 142, 149, 151, 153, 154, 155, 156, 159, 161, 162, 163, 168, 169, 172, 173, 175, 177, 178, 179, 181, 183, 184, 186],
   [25, 26, 27, 29, 31, 32, 34, 36, 48, 49, 50, 52, 53, 54, 55, 57, 59, 61, 62, 63, 64, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 79, 80, 84, 85, 86, 87, 88, 89, 90, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [31, 33, 35, 36, 61, 64, 65, 67, 70, 73, 74, 75, 76, 77, 79, 97, 99, 102, 103, 110, 111, 114, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 130, 131, 134, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 164, 165, 167, 168, 169, 170, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186],
   [37, 38, 44, 81, 82, 83, 89, 90, 94, 111, 137, 138, 139, 144, 145, 146, 149, 165, 168, 175, 176, 179, 180, 183, 186],
   [37, 39, 40, 49, 81, 82, 84, 85, 87, 89, 91, 97, 101, 120, 137, 138, 139, 140, 141, 144, 145, 147, 153, 157, 165, 166, 175, 176, 177, 179, 180, 181, 186],
   [38, 40, 42, 45, 54, 82, 83, 85, 87, 90, 91, 101, 103, 106, 112, 138, 139, 140, 141, 145, 146, 147, 149, 157, 162, 166, 172, 175, 176, 177, 180, 181, 183, 186],
   [37, 38, 41, 43, 46, 55, 81, 82, 83, 86, 88, 89, 90, 92, 93, 96, 102, 104, 109, 113, 128, 137, 138, 139, 142, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 158, 161, 165, 167, 170, 175, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [37, 46, 47, 59, 81, 82, 89, 92, 93, 95, 96, 113, 114, 134, 137, 138, 139, 144, 145, 148, 150, 151, 152, 165, 167, 169, 170, 175, 176, 179, 180, 182, 184, 185, 186],
   [39, 41, 48, 50, 61, 81, 83, 84, 85, 86, 88, 92, 97, 98, 99, 102, 105, 117, 118, 121, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147, 148, 150, 153, 154, 155, 156, 158, 159, 160, 161, 167, 171, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [39, 42, 44, 49, 51, 54, 65, 81, 83, 84, 85, 87, 89, 90, 94, 97, 101, 103, 106, 111, 112, 120, 122, 137, 138, 139, 140, 141, 144, 145, 146, 147, 149, 153, 157, 162, 165, 166, 168, 172, 175, 176, 177, 179, 180, 181, 183, 186],
   [39, 40, 43, 46, 50, 53, 56, 66, 81, 82, 84, 85, 87, 88, 91, 92, 93, 96, 97, 98, 99, 100, 101, 104, 105, 108, 113, 115, 121, 124, 129, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 148, 150, 151, 152, 153, 154, 155, 157, 158, 159, 160, 164, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [39, 41, 42, 47, 52, 53, 57, 67, 81, 83, 84, 85, 86, 87, 88, 92, 95, 96, 97, 99, 100, 102, 103, 107, 108, 110, 114, 116, 123, 124, 127, 130, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 164, 167, 169, 170, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [41, 44, 47, 55, 58, 59, 70, 81, 83, 86, 88, 89, 90, 92, 94, 95, 96, 102, 104, 109, 111, 113, 114, 128, 131, 134, 137, 138, 139, 142, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 158, 161, 165, 167, 168, 169, 170, 175, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [40, 41, 45, 46, 56, 57, 60, 71, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 96, 101, 102, 105, 107, 108, 110, 112, 113, 115, 116, 129, 130, 133, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 156, 157, 158, 159, 160, 161, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [48, 52, 62, 73, 84, 86, 95, 98, 100, 107, 117, 119, 123, 125, 137, 140, 142, 151, 153, 154, 155, 156, 159, 163, 169, 173, 175, 177, 178, 179, 181, 184, 186],
   [48, 49, 53, 55, 61, 63, 66, 75, 84, 86, 87, 88, 89, 90, 96, 97, 98, 99, 100, 101, 102, 104, 108, 109, 113, 117, 118, 120, 121, 124, 128, 129, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164, 165, 166, 167, 170, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [48, 50, 53, 57, 62, 64, 68, 76, 84, 85, 86, 87, 88, 92, 96, 98, 99, 100, 105, 107, 108, 110, 116, 117, 119, 121, 124, 125, 126, 130, 132, 137, 138, 139, 140, 141, 142, 143, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 163, 164, 167, 170, 171, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [48, 51, 52, 58, 63, 69, 77, 84, 86, 94, 95, 98, 100, 106, 107, 109, 117, 118, 122, 123, 127, 131, 133, 137, 140, 142, 149, 151, 153, 154, 155, 156, 159, 161, 162, 163, 168, 169, 172, 173, 175, 177, 178, 179, 181, 183, 184, 186],
   [49, 50, 52, 54, 55, 57, 59, 66, 67, 69, 71, 79, 84, 85, 86, 87, 88, 89, 90, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 120, 121, 123, 124, 127, 128, 129, 130, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [50, 56, 60, 68, 72, 80, 84, 85, 88, 91, 92, 93, 98, 99, 105, 108, 115, 116, 121, 125, 126, 129, 132, 135, 136, 137, 138, 139, 140, 141, 142, 143, 147, 148, 150, 152, 153, 154, 155, 158, 159, 160, 164, 166, 167, 171, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [61, 64, 67, 73, 74, 76, 97, 99, 102, 103, 110, 114, 117, 118, 119, 121, 123, 124, 126, 127, 130, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 164, 167, 169, 170, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186],
   [62, 63, 69, 74, 78, 98, 100, 106, 107, 109, 118, 119, 125, 127, 133, 140, 142, 149, 151, 154, 155, 159, 161, 162, 163, 172, 173, 175, 177, 178, 181, 183, 184, 186],
   [61, 65, 67, 70, 75, 77, 79, 97, 99, 102, 103, 110, 111, 114, 117, 118, 120, 121, 122, 123, 124, 127, 128, 130, 131, 134, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 164, 165, 167, 168, 169, 170, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186],
   [61, 62, 66, 68, 71, 76, 78, 80, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 112, 113, 116, 117, 118, 119, 121, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [73, 74, 77, 117, 118, 119, 122, 123, 127, 131, 153, 154, 155, 156, 161, 162, 163, 168, 169, 177, 178, 179, 183, 184, 186],
   [73, 75, 76, 79, 117, 119, 120, 121, 123, 124, 126, 128, 130, 134, 153, 154, 155, 156, 157, 158, 160, 163, 164, 165, 167, 169, 170, 177, 178, 179, 180, 182, 184, 185, 186],
   [81, 82, 89, 137, 138, 139, 144, 145, 165, 175, 176, 179, 180, 186],
   [82, 83, 90, 138, 139, 145, 146, 149, 175, 176, 180, 183, 186],
   [81, 84, 85, 97, 137, 138, 140, 141, 144, 147, 153, 175, 176, 177, 179, 181, 186],
   [82, 85, 87, 91, 101, 138, 139, 140, 141, 145, 147, 157, 166, 175, 176, 177, 180, 181, 186],
   [81, 83, 86, 88, 92, 102, 137, 138, 139, 142, 143, 144, 146, 148, 150, 156, 158, 161, 167, 175, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [83, 87, 103, 139, 141, 146, 157, 162, 176, 177, 180, 183, 186],
   [82, 88, 93, 104, 138, 139, 142, 143, 145, 148, 152, 158, 175, 176, 178, 180, 182, 185, 186],
   [81, 83, 89, 90, 94, 111, 137, 138, 139, 144, 145, 146, 149, 165, 168, 175, 176, 179, 180, 183, 186],
   [83, 91, 112, 139, 146, 147, 166, 172, 176, 180, 181, 183, 186],
   [81, 82, 92, 93, 96, 113, 137, 138, 139, 144, 145, 148, 150, 151, 152, 167, 170, 175, 176, 179, 180, 182, 184, 185, 186],
   [81, 95, 96, 114, 137, 138, 144, 150, 151, 152, 169, 170, 175, 176, 179, 184, 185, 186],
   [84, 86, 98, 117, 137, 140, 142, 153, 154, 156, 159, 175, 177, 178, 179, 181, 186],
   [84, 87, 89, 97, 101, 120, 137, 139, 140, 141, 144, 145, 153, 157, 165, 166, 175, 176, 177, 179, 180, 181, 186],
   [84, 85, 88, 92, 98, 99, 105, 121, 137, 138, 139, 140, 141, 142, 143, 147, 148, 150, 153, 154, 155, 158, 159, 160, 167, 171, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [84, 94, 106, 122, 137, 140, 149, 153, 162, 168, 172, 175, 177, 179, 181, 183, 186],
   [84, 86, 95, 100, 107, 123, 137, 140, 142, 151, 153, 155, 156, 163, 169, 173, 175, 177, 178, 179, 181, 184, 186],
   [84, 87, 88, 96, 99, 100, 108, 124, 137, 138, 139, 140, 141, 142, 143, 148, 150, 151, 152, 153, 154, 155, 157, 158, 160, 164, 170, 174, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [85, 90, 101, 103, 106, 112, 138, 140, 141, 145, 146, 147, 149, 157, 162, 166, 172, 175, 176, 177, 180, 181, 183, 186],
   [86, 88, 89, 90, 96, 102, 104, 109, 113, 128, 137, 138, 139, 142, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 158, 161, 165, 167, 170, 175, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [85, 88, 91, 93, 105, 108, 115, 129, 138, 139, 140, 141, 142, 143, 147, 148, 152, 158, 159, 160, 164, 166, 171, 174, 175, 176, 177, 178, 180, 181, 182, 185, 186],
   [85, 86, 87, 92, 96, 107, 108, 110, 116, 130, 137, 138, 139, 140, 141, 142, 147, 148, 150, 151, 152, 156, 157, 160, 163, 164, 167, 170, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [86, 94, 95, 109, 131, 137, 142, 149, 151, 156, 161, 168, 169, 175, 178, 179, 183, 184, 186],
   [89, 92, 95, 113, 114, 134, 137, 139, 144, 145, 148, 150, 151, 165, 167, 169, 170, 175, 176, 179, 180, 182, 184, 185, 186],
   [91, 92, 115, 116, 135, 137, 139, 147, 148, 150, 166, 167, 171, 173, 174, 175, 176, 179, 180, 181, 182, 184, 185, 186],
   [97, 99, 102, 117, 118, 121, 141, 143, 144, 146, 150, 153, 154, 155, 156, 158, 160, 161, 167, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186],
   [98, 100, 107, 119, 125, 140, 142, 151, 154, 155, 159, 163, 173, 175, 177, 178, 181, 184, 186],
   [100, 109, 118, 142, 149, 151, 155, 161, 175, 178, 183, 184, 186],
   [99, 110, 119, 126, 141, 143, 150, 154, 155, 160, 163, 164, 176, 177, 178, 182, 184, 185, 186],
   [97, 103, 111, 120, 122, 141, 144, 146, 153, 157, 162, 165, 168, 176, 177, 179, 180, 183, 186],
   [97, 98, 100, 101, 104, 108, 113, 121, 124, 129, 140, 141, 142, 144, 145, 148, 151, 152, 153, 154, 155, 157, 158, 159, 160, 164, 166, 167, 170, 174, 175, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [97, 99, 102, 103, 110, 114, 123, 124, 127, 130, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 164, 167, 169, 170, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186],
   [98, 99, 105, 108, 116, 125, 126, 132, 140, 141, 142, 143, 147, 148, 150, 152, 154, 155, 159, 160, 164, 171, 173, 174, 175, 176, 177, 178, 181, 182, 184, 185, 186],
   [98, 106, 107, 109, 127, 133, 140, 142, 149, 151, 154, 159, 161, 162, 163, 172, 173, 175, 177, 178, 181, 183, 184, 186],
   [102, 111, 114, 128, 131, 134, 143, 144, 146, 150, 156, 158, 161, 165, 167, 168, 169, 170, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [101, 102, 105, 107, 112, 113, 116, 129, 130, 133, 135, 140, 143, 144, 145, 146, 147, 148, 150, 151, 156, 157, 158, 159, 160, 161, 163, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186],
   [105, 115, 132, 136, 140, 143, 147, 148, 159, 160, 171, 174, 175, 176, 177, 178, 181, 182, 185, 186],
   [117, 119, 123, 153, 154, 155, 156, 163, 169, 177, 178, 179, 184, 186],
   [118, 119, 127, 154, 155, 161, 162, 163, 177, 178, 183, 184, 186],
   [117, 120, 124, 128, 153, 154, 156, 157, 158, 164, 165, 170, 177, 178, 179, 180, 185, 186],
   [117, 119, 121, 124, 126, 130, 153, 154, 155, 156, 157, 158, 160, 163, 164, 167, 170, 177, 178, 179, 180, 182, 184, 185, 186],
   [117, 118, 122, 123, 127, 131, 153, 154, 155, 156, 161, 162, 163, 168, 169, 177, 178, 179, 183, 184, 186],
   [118, 125, 133, 155, 159, 161, 172, 173, 178, 181, 183, 184, 186],
   [120, 121, 123, 128, 130, 134, 153, 155, 156, 157, 158, 160, 163, 165, 167, 169, 170, 177, 178, 179, 180, 182, 184, 185, 186],
   [121, 125, 129, 132, 135, 153, 155, 158, 159, 160, 166, 167, 171, 173, 174, 177, 178, 179, 180, 181, 182, 184, 185, 186],
   [137, 138, 144, 175, 176, 179, 186],
   [138, 139, 145, 175, 176, 180, 186],
   [139, 146, 176, 180, 183, 186],
   [137, 140, 153, 175, 177, 179, 181, 186],
   [138, 140, 141, 147, 175, 176, 177, 181, 186],
   [137, 142, 156, 175, 178, 179, 186],
   [139, 141, 157, 176, 177, 180, 186],
   [138, 139, 142, 143, 148, 158, 175, 176, 178, 180, 182, 185, 186],
   [137, 139, 144, 145, 165, 175, 176, 179, 180, 186],
   [138, 145, 146, 149, 175, 176, 180, 183, 186],
   [139, 147, 166, 176, 180, 181, 186],
   [137, 139, 148, 150, 167, 175, 176, 179, 180, 182, 184, 185, 186],
   [138, 148, 152, 175, 176, 182, 185, 186],
   [137, 149, 168, 175, 179, 183, 186],
   [137, 151, 169, 175, 179, 184, 186],
   [137, 138, 150, 151, 152, 170, 175, 176, 179, 184, 185, 186],
   [141, 144, 153, 176, 177, 179, 186],
   [140, 142, 154, 159, 175, 177, 178, 181, 186],
   [141, 143, 150, 154, 155, 160, 176, 177, 178, 182, 184, 185, 186],
   [142, 151, 155, 175, 178, 184, 186],
   [140, 145, 157, 166, 175, 177, 180, 181, 186],
   [143, 144, 146, 150, 156, 158, 161, 167, 176, 178, 179, 180, 182, 183, 184, 185, 186],
   [141, 146, 157, 162, 176, 177, 180, 183, 186],
   [142, 145, 152, 158, 175, 178, 180, 185, 186],
   [140, 143, 147, 148, 159, 160, 171, 175, 176, 177, 178, 181, 182, 185, 186],
   [140, 149, 162, 172, 175, 177, 181, 183, 186],
   [140, 151, 163, 173, 175, 177, 181, 184, 186],
   [140, 141, 142, 148, 152, 160, 164, 174, 175, 176, 177, 178, 181, 182, 185, 186],
   [142, 149, 151, 161, 175, 178, 183, 184, 186],
   [141, 150, 163, 164, 176, 177, 184, 185, 186],
   [144, 146, 165, 168, 176, 179, 180, 183, 186],
   [146, 147, 166, 172, 176, 180, 181, 183, 186],
   [144, 145, 148, 151, 167, 170, 175, 176, 179, 180, 182, 184, 185, 186],
   [144, 150, 169, 170, 176, 179, 184, 185, 186],
   [147, 148, 171, 174, 175, 176, 181, 182, 185, 186],
   [147, 150, 173, 174, 176, 181, 184, 185, 186],
   [153, 154, 156, 177, 178, 179, 186],
   [155, 161, 178, 183, 184, 186],
   [154, 155, 163, 177, 178, 184, 186],
   [153, 157, 165, 177, 179, 180, 186],
   [153, 155, 158, 160, 167, 177, 178, 179, 180, 182, 184, 185, 186],
   [153, 162, 168, 177, 179, 183, 186],
   [153, 155, 156, 163, 169, 177, 178, 179, 184, 186],
   [153, 154, 157, 158, 164, 170, 177, 178, 179, 180, 185, 186],
   [155, 159, 173, 178, 181, 184, 186],
   [154, 160, 164, 177, 178, 182, 185, 186],
   [154, 161, 162, 163, 177, 178, 183, 184, 186],
   [156, 158, 165, 170, 178, 179, 180, 185, 186],
   [158, 159, 166, 174, 178, 180, 181, 185, 186],
   [156, 157, 160, 163, 167, 170, 177, 178, 179, 180, 182, 184, 185, 186],
   [156, 161, 168, 169, 178, 179, 183, 184, 186],
   [159, 160, 171, 174, 177, 178, 181, 182, 185, 186],
   [159, 161, 172, 173, 178, 181, 183, 184, 186],
   [165, 167, 169, 179, 180, 182, 184, 186],
   [166, 167, 171, 173, 179, 180, 181, 182, 184, 186],
   [171, 181, 182, 186],
   [175, 179, 186],
   [175, 176, 186],
   [176, 180, 186],
   [175, 177, 181, 186],
   [176, 177, 186],
   [175, 178, 186],
   [176, 178, 182, 186],
   [176, 179, 186],
   [175, 180, 186],
   [176, 180, 183, 186],
   [176, 181, 186],
   [175, 176, 182, 185, 186],
   [175, 183, 186],
   [176, 184, 185, 186],
   [175, 184, 186],
   [175, 185, 186],
   [177, 179, 186],
   [177, 178, 186],
   [178, 184, 186],
   [178, 179, 186],
   [177, 180, 186],
   [178, 180, 185, 186],
   [178, 181, 186],
   [177, 178, 182, 185, 186],
   [178, 183, 184, 186],
   [177, 183, 186],
   [177, 184, 186],
   [177, 185, 186],
   [179, 180, 186],
   [180, 181, 186],
   [179, 180, 182, 184, 186],
   [179, 183, 186],
   [179, 184, 186],
   [179, 185, 186],
   [181, 182, 186],
   [181, 183, 186],
   [181, 184, 186],
   [181, 185, 186],
   [186],
   [186],
   [186],
   [186],
   [186],
   [186],
   [186],
   [186],
   [186],
   [186],
   [186],
   []]

def botM : List ℤ :=
  [-2, -2, -5, -2, 1, 4, 5, 11, 5, 12, 19, 1, 11, 4, -1, -1, -2, -7, -3, -5, -3, -15, -8, -10, -12, -1, -8, -15, -3, -21, -15, -7, -2, -10, -12, -1, -3, 1, 1, 1, 2, 6, 1, 3, 3, 1, 5, 2, 1, 2, 11, 1, 2, 7, 4, 11, 12, 9, 2, 5, 3, 6, 2, 1, 3, 2, 9, 11, 12, 4, 6, 12, 3, 1, 1, 2, 5, 3, 1, 5, 3, -1, -1, -1, -1, -2, -1, -1, -5, -2, -2, -1, -4, -2, -1, -1, -3, -1, -2, -5, -1, -2, -8, -2, -2, -7, -2, -2, -7, -2, -2, -2, -2, -4, -2, -2, -2, -1, -1, -1, -1, -4, -1, -2, -3, -1, -2, -2, -2, -2, -4, -2, -2, -2, -2, -2, 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1]


/-- Elements of the certified interval `hex`. -/
def hexE : List (List ℕ) :=
  [[2, 3, 4, 4, 6, 8],
   [2, 3, 4, 8, 24],
   [2, 3, 6, 8, 16],
   [2, 4, 4, 6, 24],
   [2, 4, 6, 8, 12],
   [3, 4, 4, 6, 16],
   [3, 4, 4, 8, 12],
   [2, 6, 16, 24],
   [2, 8, 12, 24],
   [3, 4, 16, 24],
   [3, 8, 12, 16],
   [4, 4, 12, 24],
   [4, 6, 12, 16],
   [12, 16, 24]]

def hexC : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6], [8, 9], [7, 10], [7, 11], [8, 12], [9, 12], [10, 11], [13], [13], [13], [13], [13], [13], []]

def hexU : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
   [8, 9, 13],
   [7, 10, 13],
   [7, 11, 13],
   [8, 12, 13],
   [9, 12, 13],
   [10, 11, 13],
   [13],
   [13],
   [13],
   [13],
   [13],
   [13],
   []]

def hexM : List ℤ :=
  [-1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1]


/-- Elements of the certified interval `sq`. -/
def sqE : List (List ℕ) :=
  [[2, 2, 3, 3],
   [2, 2, 9],
   [2, 3, 6],
   [3, 3, 4],
   [2, 18],
   [3, 12],
   [4, 9],
   [6, 6],
   [36]]

def sqC : List (List ℕ) :=
  [[1, 2, 3], [4, 6], [4, 5, 7], [5, 6], [8], [8], [8], [8], []]

def sqU : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8],
   [4, 6, 8],
   [4, 5, 7, 8],
   [5, 6, 8],
   [8],
   [8],
   [8],
   [8],
   []]

def sqM : List ℤ :=
  [-1, 1, 2, 1, -1, -1, -1, -1, 1]


end OMA.S_oeis_a369713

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

/-! ### Failures of Möbius sign alternation -/

theorem altCert_valid : CertValid (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 := by
  decide +kernel

theorem botCert_valid : CertValid (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 := by
  decide +kernel

/-- Lower endpoint `b|b|ab|ab|c|c|ac|ac|d|ad` of the 40-element witness for shape (5,4,4,2). -/
def alternationLower : Factorization (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) :=
  goodFactorization {3, 3, 6, 6, 5, 5, 10, 10, 7, 14} (by simp)

/-- Upper endpoint `abc|abc|abc|abd|acd`. -/
def alternationUpper : Factorization (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) :=
  goodFactorization {30, 30, 30, 42, 70} (by simp)

/-- A rank-five interval with positive Möbius value: the sign predicted by the rank is wrong. -/
theorem alternation_failure_5442 :
    alternationLower ≤ alternationUpper ∧
    alternationLower.val.card - alternationUpper.val.card = 5 ∧
    intervalMoebius alternationLower alternationUpper = 1 := by
  have hx : alternationLower.val = certElem altE 0 := by decide +kernel
  have hy : alternationUpper.val = certElem altE 39 := by decide +kernel
  obtain ⟨hle, hmu⟩ := certValid_endpoints altCert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  exact ⟨hle, by decide +kernel, by rw [hmu]; decide +kernel⟩

/-- The interval in `alternation_failure_5442` has exactly forty elements. -/
theorem alternation_failure_5442_card :
    (strictIntervalAbove alternationLower alternationUpper).card = 39 := by
  classical
  have hv := altCert_valid
  have hx : alternationLower.val = certElem altE 0 := by decide +kernel
  have hy : alternationUpper.val = certElem altE 39 := by decide +kernel
  have hupset := certValid_upset hv 0 (by decide +kernel)
  have hU : (altU.getD 0 []).length = 39 := by decide +kernel
  rw [← hU, ← List.toFinset_card_of_nodup (hv.2.2.2.2.2.1 0 (by decide +kernel)).1]
  symm
  refine Finset.card_bij
    (fun k hk => (⟨certElem altE k, certElem_mem hv (i := k)
      ((hv.2.2.2.2.2.1 0 (by decide +kernel)).2 k (List.mem_toFinset.mp hk)).1⟩ :
        Factorization (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2))) ?_ ?_ ?_
  · intro k hk
    have hkU := List.mem_toFinset.mp hk
    have hkN := ((hv.2.2.2.2.2.1 0 (by decide +kernel)).2 k hkU).1
    obtain ⟨h1, h2, h3⟩ := (hupset _ (certElem_mem hv hkN)).mpr ⟨k, hkU, rfl⟩
    refine (mem_strictIntervalAbove _ _ _).mpr ⟨lt_of_le_of_ne
      (show Refines alternationLower.val (certElem altE k) by rw [hx]; exact h1) ?_,
      show Refines (certElem altE k) alternationUpper.val by rw [hy]; exact h3⟩
    intro he
    apply h2
    rw [← hx, he]
  · intro a ha b hb hab
    exact hv.2.2.1 a ((hv.2.2.2.2.2.1 0 (by decide +kernel)).2 a (List.mem_toFinset.mp ha)).1
      b ((hv.2.2.2.2.2.1 0 (by decide +kernel)).2 b (List.mem_toFinset.mp hb)).1
      (congrArg Subtype.val hab)
  · intro w hw
    have hw' := (mem_strictIntervalAbove _ _ w).mp hw
    obtain ⟨k, hk, hkw⟩ := (hupset w.val w.property).mp
      ⟨by rw [← hx]; exact hw'.1.le, by rw [← hx]; exact fun he => hw'.1.ne (Subtype.ext he),
        by rw [← hy]; exact hw'.2⟩
    exact ⟨k, List.mem_toFinset.mpr hk, Subtype.ext hkw⟩

/-- Weak interval sign alternation fails for `2^5 * 3^4 * 5^4 * 7^2`. -/
theorem not_intervalAlternating_5442 : ¬ IntervalAlternating (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) := by
  intro H
  obtain ⟨hle, hc, hmu⟩ := alternation_failure_5442
  have h := H _ _ hle
  rw [hc, hmu] at h
  norm_num at h

/-- The bottom element of the factorization poset of `2^5 * 3^5`. -/
def bottomFailureLower : Factorization (2 ^ 5 * 3 ^ 5) :=
  ⟨{2, 2, 2, 2, 2, 3, 3, 3, 3, 3}, (mem_factorizations_iff (n := 2 ^ 5 * 3 ^ 5)
    (x := {2, 2, 2, 2, 2, 3, 3, 3, 3, 3})).mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- The element `a^2 b^2 | a^3 b^3`, i.e. `36 | 216`. -/
def bottomFailureUpper : Factorization (2 ^ 5 * 3 ^ 5) :=
  ⟨{36, 216}, (mem_factorizations_iff (n := 2 ^ 5 * 3 ^ 5) (x := {36, 216})).mpr
    ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-eight lower interval of `2^5 * 3^5` with Möbius value `-2`. -/
theorem bottom_alternation_failure_7776 :
    bottomFailureLower ≤ bottomFailureUpper ∧
    bottomFailureLower.val.card - bottomFailureUpper.val.card = 8 ∧
    intervalMoebius bottomFailureLower bottomFailureUpper = -2 := by
  have hx : bottomFailureLower.val = certElem botE 0 := by decide +kernel
  have hy : bottomFailureUpper.val = certElem botE 186 := by decide +kernel
  obtain ⟨hle, hmu⟩ := certValid_endpoints botCert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  exact ⟨hle, by decide +kernel, by rw [hmu]; decide +kernel⟩

/-- Weak interval sign alternation fails for `7776 = 2^5 * 3^5`. -/
theorem not_intervalAlternating_7776 : ¬ IntervalAlternating (2 ^ 5 * 3 ^ 5) := by
  intro H
  obtain ⟨hle, hc, hmu⟩ := bottom_alternation_failure_7776
  have h := H _ _ hle
  rw [hc, hmu] at h
  norm_num at h

/-- Lower-column sign alternation fails for `7776 = 2^5 * 3^5`. -/
theorem not_bottomAlternating_7776 : ¬ BottomAlternating (2 ^ 5 * 3 ^ 5) := by
  intro H
  obtain ⟨_, hc, hmu⟩ := bottom_alternation_failure_7776
  have hp : ∀ p ∈ bottomFailureLower.val, p.Prime := by
    intro p hp
    have hp' : p = 2 ∨ p = 3 := by
      simpa [bottomFailureLower] using hp
    rcases hp' with rfl | rfl <;> norm_num
  have h := H _ bottomFailureUpper hp
  rw [hc, hmu] at h
  norm_num at h

#print axioms altCert_valid
#print axioms botCert_valid
#print axioms alternation_failure_5442
#print axioms alternation_failure_5442_card
#print axioms not_intervalAlternating_5442
#print axioms bottom_alternation_failure_7776
#print axioms not_intervalAlternating_7776
#print axioms not_bottomAlternating_7776

/-! ### Rank-three intervals -/

/-- The Möbius value of a rank-three interval: atoms plus coatoms minus one, minus the number
of comparable atom–coatom pairs (counted as middles of the rank-two intervals above atoms). -/
theorem intervalMoebius_rank_three {n : ℕ} (x y : Factorization n) (hxy : x ≤ y)
    (hr : y.val.card + 3 = x.val.card) :
    intervalMoebius x y =
      (((strictIntervalAbove x y).filter (fun z => z.val.card = y.val.card + 2)).card : ℤ) +
      (((strictIntervalAbove x y).filter (fun z => z.val.card = y.val.card + 1)).card : ℤ) - 1 -
      ∑ a ∈ (strictIntervalAbove x y).filter (fun z => z.val.card = y.val.card + 2),
        ((intervalMiddles a y).card : ℤ) := by
  classical
  have hne : x ≠ y := by
    intro he
    have h := congrArg Multiset.card (congrArg Subtype.val he)
    omega
  set S := strictIntervalAbove x y with hS
  set c := y.val.card with hc
  -- cardinalities of the elements of `S`
  have hcard : ∀ z ∈ S, c ≤ z.val.card ∧ z.val.card < c + 3 ∧ (z.val.card = c → z = y) := by
    intro z hz
    have hz' := (mem_strictIntervalAbove x y z).mp hz
    have h1 := refines_card_lt z.property (fun he => hz'.1.ne (Subtype.ext he)) hz'.1.le
    have h2 := refines_card y.property hz'.2
    refine ⟨h2.1, by omega, fun he => Subtype.ext (h2.2 he.symm)⟩
  have hval : ∀ z ∈ S, intervalMoebius z y =
      if z.val.card = c + 2 then ((intervalMiddles z y).card : ℤ) - 1
      else if z.val.card = c + 1 then -1 else 1 := by
    intro z hz
    have hz' := (mem_strictIntervalAbove x y z).mp hz
    obtain ⟨h1, h2, h3⟩ := hcard z hz
    split_ifs with ha hb
    · exact intervalMoebius_rank_two z y hz'.2 (by omega)
    · exact intervalMoebius_covBy (factorization_covBy_of_le_card hz'.2 (by omega))
    · rw [h3 (by omega), intervalMoebius_self]
  have hy : S.filter (fun z => ¬ z.val.card = c + 2 ∧ ¬ z.val.card = c + 1) = {y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, ha, hb⟩
      obtain ⟨h1, h2, h3⟩ := hcard z hz
      exact h3 (by omega)
    · intro hz
      rw [hz]
      refine ⟨(mem_strictIntervalAbove x y y).mpr ⟨lt_of_le_of_ne hxy hne, le_rfl⟩, ?_, ?_⟩ <;>
        omega
  have hb : (S.filter (fun z => ¬ z.val.card = c + 2)).filter (fun z => z.val.card = c + 1) =
      S.filter (fun z => z.val.card = c + 1) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro z _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [intervalMoebius_recurrence, if_neg hne,
    Finset.sum_coe_sort S (fun z => intervalMoebius z y), Finset.sum_congr rfl hval,
    Finset.sum_ite, Finset.sum_ite, hb, Finset.filter_filter, hy]
  simp only [Finset.sum_const, Finset.card_singleton, one_smul, Finset.sum_sub_distrib]
  simp
  ring

#print axioms intervalMoebius_rank_three

/-! ### A disconnected rank-three interval: two hexagons -/

theorem hexCert_valid : CertValid (2 ^ 9 * 3 ^ 2) hexE hexC hexU hexM 13 := by
  decide +kernel

/-- Indices of one connected component of the proper part. -/
def hexComponent : List ℕ := [1, 4, 5, 8, 9, 12]

private lemma hexComponent_iff (z : Factorization (2 ^ 9 * 3 ^ 2)) {i : ℕ} (hi : i < hexE.length)
    (hz : z.val = certElem hexE i) :
    (∃ j ∈ hexComponent, z.val = certElem hexE j) ↔ i ∈ hexComponent := by
  constructor
  · rintro ⟨j, hj, hzj⟩
    have hall : ∀ j ∈ hexComponent, j < hexE.length := by decide +kernel
    have hjN : j < hexE.length := hall j hj
    rw [hexCert_valid.2.2.1 i hi j hjN (hz.symm.trans hzj)]
    exact hj
  · intro h
    exact ⟨i, h, hz⟩

/-- The rank-three interval `[2|4|4|8|3|6, 16|12|24]` has Möbius value `-1`, and its proper
part splits into two nonempty parts with no comparabilities between them. -/
theorem hexagon_interval_disconnected :
    hexagonLower ≤ hexagonUpper ∧
    hexagonUpper.val.card + 3 = hexagonLower.val.card ∧
    intervalMoebius hexagonLower hexagonUpper = -1 ∧
    ∃ P : Factorization (2 ^ 9 * 3 ^ 2) → Prop,
      (∃ z, hexagonLower < z ∧ z < hexagonUpper ∧ P z) ∧
      (∃ z, hexagonLower < z ∧ z < hexagonUpper ∧ ¬ P z) ∧
      ∀ z w, hexagonLower < z → w < hexagonUpper → z ≤ w → (P z ↔ P w) := by
  have hv := hexCert_valid
  have hx : hexagonLower.val = certElem hexE 0 := by decide +kernel
  have hy : hexagonUpper.val = certElem hexE 13 := by decide +kernel
  obtain ⟨hle, hmu⟩ := certValid_endpoints hv (by decide +kernel) _ _ hx hy (by decide +kernel)
  refine ⟨hle, by decide +kernel, by rw [hmu]; decide +kernel,
    fun z => ∃ j ∈ hexComponent, z.val = certElem hexE j, ?_, ?_, ?_⟩
  · let z : Factorization (2 ^ 9 * 3 ^ 2) := ⟨certElem hexE 1, certElem_mem hv (i := 1) (by decide +kernel)⟩
    exact ⟨z, certValid_lt hv (by decide +kernel) (by decide +kernel) _ z hx rfl (by decide +kernel),
      certValid_lt hv (by decide +kernel) (by decide +kernel) z _ rfl hy (by decide +kernel),
      ⟨1, by decide, rfl⟩⟩
  · let z : Factorization (2 ^ 9 * 3 ^ 2) := ⟨certElem hexE 2, certElem_mem hv (i := 2) (by decide +kernel)⟩
    refine ⟨z, certValid_lt hv (by decide +kernel) (by decide +kernel) _ z hx rfl (by decide +kernel),
      certValid_lt hv (by decide +kernel) (by decide +kernel) z _ rfl hy (by decide +kernel), ?_⟩
    show ¬ ∃ j ∈ hexComponent, z.val = certElem hexE j
    rw [hexComponent_iff z (by decide +kernel) rfl]
    decide
  · intro z w hz hw hzw
    have hzy : z ≤ hexagonUpper := (hzw.trans hw.le)
    have hxw : hexagonLower ≤ w := (hz.le.trans hzw)
    obtain ⟨i, hi, hzi⟩ := certValid_index hv (b := 0) (by decide +kernel) z
      (by rw [← hx]; exact hz.le) (by rw [← hy]; exact hzy)
    obtain ⟨k, hk, hwk⟩ := certValid_index hv (b := 0) (by decide +kernel) w
      (by rw [← hx]; exact hxw) (by rw [← hy]; exact hw.le)
    show (∃ j ∈ hexComponent, z.val = certElem hexE j) ↔
      (∃ j ∈ hexComponent, w.val = certElem hexE j)
    rw [hexComponent_iff z hi hzi, hexComponent_iff w hk hwk]
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hz.ne (Subtype.ext (hx.trans hzi.symm))
    have hk13 : k ≠ 13 := by
      rintro rfl
      exact hw.ne (Subtype.ext (hwk.trans hy.symm))
    rcases certValid_le_index hv hi hk z w hzi hwk hzw with rfl | hkU
    · exact Iff.rfl
    · have key : ∀ i < hexE.length, ∀ k ∈ hexU.getD i [], i ≠ 0 → k ≠ 13 →
          (i ∈ hexComponent ↔ k ∈ hexComponent) := by decide +kernel
      exact key i hi k hkU hi0 hk13

#print axioms hexCert_valid
#print axioms hexagon_interval_disconnected

/-! ### Failure of lower semimodularity for `36 = 2^2 * 3^2` -/

theorem sqCert_valid : CertValid 36 sqE sqC sqU sqM 8 := by
  decide +kernel

/-- Two distinct elements covered by the top of the factorization poset of 36 have no common
lower cover: `6|6` and `4|9` lie under `36`, but no three-factor factorization lies under both. -/
theorem factorization_36_not_lower_semimodular :
    ∃ x y z : Factorization 36, x ≠ y ∧ x ⋖ z ∧ y ⋖ z ∧ ¬ ∃ w, w ⋖ x ∧ w ⋖ y := by
  have hv := sqCert_valid
  let x : Factorization 36 := ⟨certElem sqE 7, certElem_mem hv (i := 7) (by decide +kernel)⟩
  let y : Factorization 36 := ⟨certElem sqE 6, certElem_mem hv (i := 6) (by decide +kernel)⟩
  let z : Factorization 36 := ⟨certElem sqE 8, certElem_mem hv (i := 8) (by decide +kernel)⟩
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · intro he
    exact (by decide +kernel : certElem sqE 7 ≠ certElem sqE 6) (congrArg Subtype.val he)
  · exact factorization_covBy_of_le_card
      (certValid_lt hv (by decide +kernel) (by decide +kernel) x z rfl rfl (by decide +kernel)).le
      (by decide +kernel : (certElem sqE 8).card + 1 = (certElem sqE 7).card)
  · exact factorization_covBy_of_le_card
      (certValid_lt hv (by decide +kernel) (by decide +kernel) y z rfl rfl (by decide +kernel)).le
      (by decide +kernel : (certElem sqE 8).card + 1 = (certElem sqE 6).card)
  · rintro ⟨w, hwx, hwy⟩
    have hb : Refines (certElem sqE 0) w.val := by
      have h := factorizationBottom_le (by norm_num : 0 < 36) w
      have hp : (Nat.primeFactorsList 36 : Multiset ℕ) = certElem sqE 0 := by decide +kernel
      change Refines (Nat.primeFactorsList 36 : Multiset ℕ) w.val at h
      rw [hp] at h
      exact h
    have hwz : w ≤ z := hwx.le.trans
      (certValid_lt hv (by decide +kernel) (by decide +kernel) x z rfl rfl (by decide +kernel)).le
    obtain ⟨k, hk, hwk⟩ := certValid_index hv (b := 0) (by decide +kernel) w hb hwz
    have hcx := factorization_covBy_card hwx
    have h7 := certValid_le_index hv hk (by decide +kernel) w x hwk rfl hwx.le
    have h6 := certValid_le_index hv hk (by decide +kernel) w y hwk rfl hwy.le
    rw [hwk] at hcx
    have key : ∀ k < sqE.length, (certElem sqE 7).card + 1 = (certElem sqE k).card →
        (k = 7 ∨ 7 ∈ sqU.getD k []) → (k = 6 ∨ 6 ∈ sqU.getD k []) → False := by
      decide +kernel
    exact key k hk hcx h7 h6

#print axioms sqCert_valid
#print axioms factorization_36_not_lower_semimodular

end OMA.S_oeis_a369713
