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


/-! ### Row-by-row checking of certificates

The validity conditions of `CertValid` are checked row by row (in small blocks of rows),
which keeps the kernel's memory use small. -/

set_option Elab.async false
set_option maxHeartbeats 0

/-- The conditions of `CertValid` at a single row `i`. -/
def CertRow (n : ℕ) (E C U : List (List ℕ)) (M : List ℤ) (t : ℕ) (i : ℕ) : Prop :=
  ((E.getD i []).prod = n ∧ ∀ x ∈ E.getD i [], 2 ≤ x) ∧
  (∀ j < E.length, certElem E i = certElem E j → i = j) ∧
  (∀ j ∈ C.getD i [], j < E.length ∧
    ∃ m ∈ certMerges (E.getD i []), (m : Multiset ℕ) = certElem E j) ∧
  (∀ m ∈ certMerges (E.getD i []),
    (∃ j ∈ C.getD i [], (m : Multiset ℕ) = certElem E j) ∨ ¬ CertAssign m (certElem E t)) ∧
  ((U.getD i []).Nodup ∧ ∀ k ∈ U.getD i [], k < E.length ∧
    ∃ j ∈ C.getD i [], k = j ∨ k ∈ U.getD j []) ∧
  (∀ j ∈ C.getD i [], j ∈ U.getD i [] ∧ ∀ k ∈ U.getD j [], k ∈ U.getD i []) ∧
  (i = t ∨ t ∈ U.getD i []) ∧
  (M.getD i 0 = if i = t then 1 else -((U.getD i []).map (fun k => M.getD k 0)).sum)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
instance (n : ℕ) (E C U : List (List ℕ)) (M : List ℤ) (t i : ℕ) :
    Decidable (CertRow n E C U M t i) := by
  unfold CertRow certElem; infer_instance

lemma certValid_of_rows {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (h0 : t < E.length) (H : ∀ i < E.length, CertRow n E C U M t i) :
    CertValid n E C U M t :=
  ⟨h0, fun i hi => (H i hi).1, fun i hi => (H i hi).2.1, fun i hi => (H i hi).2.2.1,
    fun i hi => (H i hi).2.2.2.1, fun i hi => (H i hi).2.2.2.2.1,
    fun i hi => (H i hi).2.2.2.2.2.1, fun i hi => (H i hi).2.2.2.2.2.2.1,
    fun i hi => (H i hi).2.2.2.2.2.2.2⟩

lemma certRow_block {P : ℕ → Prop} {lo sz : ℕ} (h : ∀ j < sz, P (lo + j)) (i : ℕ)
    (h1 : lo ≤ i) (h2 : i < lo + sz) : P i := by
  have := h (i - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

#print axioms certValid_of_rows
#print axioms certRow_block
theorem altRows_0 : ∀ j < 1, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (0 + j) := by
  decide +kernel

theorem altRows_1 : ∀ j < 5, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (1 + j) := by
  decide +kernel

theorem altRows_2 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (6 + j) := by
  decide +kernel

theorem altRows_3 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (14 + j) := by
  decide +kernel

theorem altRows_4 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (22 + j) := by
  decide +kernel

theorem altRows_5 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (30 + j) := by
  decide +kernel

theorem altRows_6 : ∀ j < 2, CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 (38 + j) := by
  decide +kernel

theorem altCert_valid : CertValid (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39 := by
  have hl : altE.length = 40 := by decide +kernel
  refine certValid_of_rows (by rw [hl]; decide) ?_
  intro i hi
  rw [hl] at hi
  exact
    if h0 : i < 1 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_0 i (by omega) (by omega) else
    if h1 : i < 6 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_1 i (by omega) (by omega) else
    if h2 : i < 14 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_2 i (by omega) (by omega) else
    if h3 : i < 22 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_3 i (by omega) (by omega) else
    if h4 : i < 30 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_4 i (by omega) (by omega) else
    if h5 : i < 38 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_5 i (by omega) (by omega) else
    certRow_block (P := CertRow (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altE altC altU altM 39) altRows_6 i (by omega) (by omega)

theorem botRows_0 : ∀ j < 1, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (0 + j) := by
  decide +kernel

theorem botRows_1 : ∀ j < 1, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (1 + j) := by
  decide +kernel

theorem botRows_2 : ∀ j < 1, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (2 + j) := by
  decide +kernel

theorem botRows_3 : ∀ j < 2, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (3 + j) := by
  decide +kernel

theorem botRows_4 : ∀ j < 2, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (5 + j) := by
  decide +kernel

theorem botRows_5 : ∀ j < 2, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (7 + j) := by
  decide +kernel

theorem botRows_6 : ∀ j < 1, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (9 + j) := by
  decide +kernel

theorem botRows_7 : ∀ j < 2, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (10 + j) := by
  decide +kernel

theorem botRows_8 : ∀ j < 7, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (12 + j) := by
  decide +kernel

theorem botRows_9 : ∀ j < 7, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (19 + j) := by
  decide +kernel

theorem botRows_10 : ∀ j < 5, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (26 + j) := by
  decide +kernel

theorem botRows_11 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (31 + j) := by
  decide +kernel

theorem botRows_12 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (39 + j) := by
  decide +kernel

theorem botRows_13 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (47 + j) := by
  decide +kernel

theorem botRows_14 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (55 + j) := by
  decide +kernel

theorem botRows_15 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (63 + j) := by
  decide +kernel

theorem botRows_16 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (71 + j) := by
  decide +kernel

theorem botRows_17 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (79 + j) := by
  decide +kernel

theorem botRows_18 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (87 + j) := by
  decide +kernel

theorem botRows_19 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (95 + j) := by
  decide +kernel

theorem botRows_20 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (103 + j) := by
  decide +kernel

theorem botRows_21 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (111 + j) := by
  decide +kernel

theorem botRows_22 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (119 + j) := by
  decide +kernel

theorem botRows_23 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (127 + j) := by
  decide +kernel

theorem botRows_24 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (135 + j) := by
  decide +kernel

theorem botRows_25 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (143 + j) := by
  decide +kernel

theorem botRows_26 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (151 + j) := by
  decide +kernel

theorem botRows_27 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (159 + j) := by
  decide +kernel

theorem botRows_28 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (167 + j) := by
  decide +kernel

theorem botRows_29 : ∀ j < 8, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (175 + j) := by
  decide +kernel

theorem botRows_30 : ∀ j < 4, CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 (183 + j) := by
  decide +kernel

theorem botCert_valid : CertValid (2 ^ 5 * 3 ^ 5) botE botC botU botM 186 := by
  have hl : botE.length = 187 := by decide +kernel
  refine certValid_of_rows (by rw [hl]; decide) ?_
  intro i hi
  rw [hl] at hi
  exact
    if h0 : i < 1 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_0 i (by omega) (by omega) else
    if h1 : i < 2 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_1 i (by omega) (by omega) else
    if h2 : i < 3 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_2 i (by omega) (by omega) else
    if h3 : i < 5 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_3 i (by omega) (by omega) else
    if h4 : i < 7 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_4 i (by omega) (by omega) else
    if h5 : i < 9 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_5 i (by omega) (by omega) else
    if h6 : i < 10 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_6 i (by omega) (by omega) else
    if h7 : i < 12 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_7 i (by omega) (by omega) else
    if h8 : i < 19 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_8 i (by omega) (by omega) else
    if h9 : i < 26 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_9 i (by omega) (by omega) else
    if h10 : i < 31 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_10 i (by omega) (by omega) else
    if h11 : i < 39 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_11 i (by omega) (by omega) else
    if h12 : i < 47 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_12 i (by omega) (by omega) else
    if h13 : i < 55 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_13 i (by omega) (by omega) else
    if h14 : i < 63 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_14 i (by omega) (by omega) else
    if h15 : i < 71 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_15 i (by omega) (by omega) else
    if h16 : i < 79 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_16 i (by omega) (by omega) else
    if h17 : i < 87 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_17 i (by omega) (by omega) else
    if h18 : i < 95 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_18 i (by omega) (by omega) else
    if h19 : i < 103 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_19 i (by omega) (by omega) else
    if h20 : i < 111 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_20 i (by omega) (by omega) else
    if h21 : i < 119 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_21 i (by omega) (by omega) else
    if h22 : i < 127 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_22 i (by omega) (by omega) else
    if h23 : i < 135 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_23 i (by omega) (by omega) else
    if h24 : i < 143 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_24 i (by omega) (by omega) else
    if h25 : i < 151 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_25 i (by omega) (by omega) else
    if h26 : i < 159 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_26 i (by omega) (by omega) else
    if h27 : i < 167 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_27 i (by omega) (by omega) else
    if h28 : i < 175 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_28 i (by omega) (by omega) else
    if h29 : i < 183 then certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_29 i (by omega) (by omega) else
    certRow_block (P := CertRow (2 ^ 5 * 3 ^ 5) botE botC botU botM 186) botRows_30 i (by omega) (by omega)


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

-- Fifth batch: fast certificates, relabelling of primes, one-colour thresholds,
-- whole-poset certificates, rank-two widths, and the rank polynomial of p^3 q.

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

lemma prime_dvd_four_pows {t p q r s a b c d : ℕ} (ht : t.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (h : t ∣ p ^ a * q ^ b * r ^ c * s ^ d) :
    t = p ∨ t = q ∨ t = r ∨ t = s := by
  rcases (Nat.Prime.dvd_mul ht).mp h with h | h
  · rcases (Nat.Prime.dvd_mul ht).mp h with h | h
    · rcases (Nat.Prime.dvd_mul ht).mp h with h | h
      · exact Or.inl (prime_dvd_prime_pow_eq ht hp h)
      · exact Or.inr (Or.inl (prime_dvd_prime_pow_eq ht hq h))
    · exact Or.inr (Or.inr (Or.inl (prime_dvd_prime_pow_eq ht hr h)))
  · exact Or.inr (Or.inr (Or.inr (prime_dvd_prime_pow_eq ht hs h)))

lemma relabel_four_pows (σ : ℕ → ℕ) {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (a b c d : ℕ) :
    relabel σ (p ^ a * q ^ b * r ^ c * s ^ d) = σ p ^ a * σ q ^ b * σ r ^ c * σ s ^ d := by
  have h1 := pow_ne_zero a hp.ne_zero
  have h2 := pow_ne_zero b hq.ne_zero
  have h3 := pow_ne_zero c hr.ne_zero
  have h4 := pow_ne_zero d hs.ne_zero
  rw [relabel_mul σ (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    relabel_mul σ (mul_ne_zero h1 h2) h3, relabel_mul σ h1 h2,
    relabel_prime_pow σ hp, relabel_prime_pow σ hq, relabel_prime_pow σ hr,
    relabel_prime_pow σ hs]

/-- The relabelling `2, 3, 5, 7 ↦ p, q, r, s`. -/
def toFour (p q r s : ℕ) (t : ℕ) : ℕ :=
  if t = 2 then p else if t = 3 then q else if t = 5 then r else s

/-- The relabelling `p, q, r, s ↦ 2, 3, 5, 7`. -/
def fromFour (p q r : ℕ) (t : ℕ) : ℕ :=
  if t = p then 2 else if t = q then 3 else if t = r then 5 else 7

lemma relabelPair_four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) (a b c d : ℕ) :
    RelabelPair (toFour p q r s) (fromFour p q r) (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ∧
    RelabelPair (fromFour p q r) (toFour p q r s) (p ^ a * q ^ b * r ^ c * s ^ d) := by
  constructor
  · intro t ht htd
    rcases prime_dvd_four_pows ht Nat.prime_two Nat.prime_three Nat.prime_five
      (by norm_num : Nat.Prime 7) htd with rfl | rfl | rfl | rfl
    · simp [toFour, fromFour, hp]
    · simp [toFour, fromFour, hq, Ne.symm hpq]
    · simp [toFour, fromFour, hr, Ne.symm hpr, Ne.symm hqr]
    · simp [toFour, fromFour, hs, Ne.symm hps, Ne.symm hqs, Ne.symm hrs]
  · intro t ht htd
    rcases prime_dvd_four_pows ht hp hq hr hs htd with rfl | rfl | rfl | rfl
    · simp [toFour, fromFour, Nat.prime_two]
    · simp [toFour, fromFour, Ne.symm hpq, Nat.prime_three]
    · simp [toFour, fromFour, Ne.symm hpr, Ne.symm hqr, Nat.prime_five]
    · simp [toFour, fromFour, Ne.symm hps, Ne.symm hqs, Ne.symm hrs]
      norm_num

/-- For four distinct primes, interval sign alternation of `p^a q^b r^c s^d` implies that of
`2^a 3^b 5^c 7^d`. -/
theorem intervalAlternating_four_pows_of {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (H : IntervalAlternating (p ^ a * q ^ b * r ^ c * s ^ d)) :
    IntervalAlternating (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by
  have hm : relabel (toFour p q r s) (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) =
      p ^ a * q ^ b * r ^ c * s ^ d := by
    rw [relabel_four_pows _ Nat.prime_two Nat.prime_three Nat.prime_five (by norm_num)]
    simp [toFour]
  obtain ⟨h1, h2⟩ := relabelPair_four hp hq hr hs hpq hpr hps hqr hqs hrs a b c d
  exact intervalAlternating_of_relabel (by positivity) hm h1 h2 H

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


/-! Certificate `c22`:  (691 elements). -/

def c22E0 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 4, 4, 8, 8, 8, 8],
   [2, 2, 2, 2, 2, 2, 4, 4, 8, 8, 64],
   [2, 2, 2, 2, 2, 2, 4, 4, 8, 512],
   [2, 2, 2, 2, 2, 2, 4, 4, 64, 64],
   [2, 2, 2, 2, 2, 2, 4, 4, 4096],
   [2, 2, 2, 2, 2, 2, 4, 8, 8, 8, 32],
   [2, 2, 2, 2, 2, 2, 4, 8, 8, 256],
   [2, 2, 2, 2, 2, 2, 4, 8, 32, 64],
   [2, 2, 2, 2, 2, 2, 4, 8, 2048],
   [2, 2, 2, 2, 2, 2, 4, 32, 512],
   [2, 2, 2, 2, 2, 2, 4, 64, 256],
   [2, 2, 2, 2, 2, 2, 4, 16384],
   [2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 16],
   [2, 2, 2, 2, 2, 2, 8, 8, 8, 128],
   [2, 2, 2, 2, 2, 2, 8, 8, 16, 64],
   [2, 2, 2, 2, 2, 2, 8, 8, 32, 32],
   [2, 2, 2, 2, 2, 2, 8, 8, 1024],
   [2, 2, 2, 2, 2, 2, 8, 16, 512],
   [2, 2, 2, 2, 2, 2, 8, 32, 256],
   [2, 2, 2, 2, 2, 2, 8, 64, 128],
   [2, 2, 2, 2, 2, 2, 8, 8192],
   [2, 2, 2, 2, 2, 2, 16, 64, 64],
   [2, 2, 2, 2, 2, 2, 16, 4096],
   [2, 2, 2, 2, 2, 2, 32, 32, 64],
   [2, 2, 2, 2, 2, 2, 32, 2048],
   [2, 2, 2, 2, 2, 2, 64, 1024],
   [2, 2, 2, 2, 2, 2, 128, 512],
   [2, 2, 2, 2, 2, 2, 256, 256],
   [2, 2, 2, 2, 2, 2, 65536],
   [2, 2, 2, 2, 2, 4, 4, 8, 8, 8, 16],
   [2, 2, 2, 2, 2, 4, 4, 8, 8, 128],
   [2, 2, 2, 2, 2, 4, 4, 8, 16, 64],
   [2, 2, 2, 2, 2, 4, 4, 8, 1024],
   [2, 2, 2, 2, 2, 4, 4, 16, 512],
   [2, 2, 2, 2, 2, 4, 4, 64, 128],
   [2, 2, 2, 2, 2, 4, 4, 8192],
   [2, 2, 2, 2, 2, 4, 8, 8, 8, 8, 8],
   [2, 2, 2, 2, 2, 4, 8, 8, 8, 64],
   [2, 2, 2, 2, 2, 4, 8, 8, 16, 32],
   [2, 2, 2, 2, 2, 4, 8, 8, 512],
   [2, 2, 2, 2, 2, 4, 8, 16, 256],
   [2, 2, 2, 2, 2, 4, 8, 32, 128],
   [2, 2, 2, 2, 2, 4, 8, 64, 64],
   [2, 2, 2, 2, 2, 4, 8, 4096],
   [2, 2, 2, 2, 2, 4, 16, 32, 64],
   [2, 2, 2, 2, 2, 4, 16, 2048],
   [2, 2, 2, 2, 2, 4, 32, 1024],
   [2, 2, 2, 2, 2, 4, 64, 512],
   [2, 2, 2, 2, 2, 4, 128, 256],
   [2, 2, 2, 2, 2, 4, 32768],
   [2, 2, 2, 2, 2, 8, 8, 8, 8, 32],
   [2, 2, 2, 2, 2, 8, 8, 8, 16, 16],
   [2, 2, 2, 2, 2, 8, 8, 8, 256],
   [2, 2, 2, 2, 2, 8, 8, 16, 128],
   [2, 2, 2, 2, 2, 8, 8, 32, 64],
   [2, 2, 2, 2, 2, 8, 8, 2048],
   [2, 2, 2, 2, 2, 8, 16, 16, 64],
   [2, 2, 2, 2, 2, 8, 16, 32, 32],
   [2, 2, 2, 2, 2, 8, 16, 1024],
   [2, 2, 2, 2, 2, 8, 32, 512],
   [2, 2, 2, 2, 2, 8, 64, 256],
   [2, 2, 2, 2, 2, 8, 128, 128],
   [2, 2, 2, 2, 2, 8, 16384],
   [2, 2, 2, 2, 2, 16, 16, 512]]

def c22E1 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 16, 32, 256],
   [2, 2, 2, 2, 2, 16, 64, 128],
   [2, 2, 2, 2, 2, 16, 8192],
   [2, 2, 2, 2, 2, 32, 32, 128],
   [2, 2, 2, 2, 2, 32, 64, 64],
   [2, 2, 2, 2, 2, 32, 4096],
   [2, 2, 2, 2, 2, 64, 2048],
   [2, 2, 2, 2, 2, 128, 1024],
   [2, 2, 2, 2, 2, 256, 512],
   [2, 2, 2, 2, 2, 131072],
   [2, 2, 2, 2, 4, 4, 4, 8, 8, 8, 8],
   [2, 2, 2, 2, 4, 4, 4, 8, 8, 64],
   [2, 2, 2, 2, 4, 4, 4, 8, 512],
   [2, 2, 2, 2, 4, 4, 4, 64, 64],
   [2, 2, 2, 2, 4, 4, 4, 4096],
   [2, 2, 2, 2, 4, 4, 8, 8, 8, 32],
   [2, 2, 2, 2, 4, 4, 8, 8, 16, 16],
   [2, 2, 2, 2, 4, 4, 8, 8, 256],
   [2, 2, 2, 2, 4, 4, 8, 16, 128],
   [2, 2, 2, 2, 4, 4, 8, 32, 64],
   [2, 2, 2, 2, 4, 4, 8, 2048],
   [2, 2, 2, 2, 4, 4, 16, 16, 64],
   [2, 2, 2, 2, 4, 4, 16, 1024],
   [2, 2, 2, 2, 4, 4, 32, 512],
   [2, 2, 2, 2, 4, 4, 64, 256],
   [2, 2, 2, 2, 4, 4, 128, 128],
   [2, 2, 2, 2, 4, 4, 16384],
   [2, 2, 2, 2, 4, 8, 8, 8, 8, 16],
   [2, 2, 2, 2, 4, 8, 8, 8, 128],
   [2, 2, 2, 2, 4, 8, 8, 16, 64],
   [2, 2, 2, 2, 4, 8, 8, 32, 32],
   [2, 2, 2, 2, 4, 8, 8, 1024],
   [2, 2, 2, 2, 4, 8, 16, 16, 32],
   [2, 2, 2, 2, 4, 8, 16, 512],
   [2, 2, 2, 2, 4, 8, 32, 256],
   [2, 2, 2, 2, 4, 8, 64, 128],
   [2, 2, 2, 2, 4, 8, 8192],
   [2, 2, 2, 2, 4, 16, 16, 256],
   [2, 2, 2, 2, 4, 16, 32, 128],
   [2, 2, 2, 2, 4, 16, 64, 64],
   [2, 2, 2, 2, 4, 16, 4096],
   [2, 2, 2, 2, 4, 32, 32, 64],
   [2, 2, 2, 2, 4, 32, 2048],
   [2, 2, 2, 2, 4, 64, 1024],
   [2, 2, 2, 2, 4, 128, 512],
   [2, 2, 2, 2, 4, 256, 256],
   [2, 2, 2, 2, 4, 65536],
   [2, 2, 2, 2, 8, 8, 8, 8, 8, 8],
   [2, 2, 2, 2, 8, 8, 8, 8, 64],
   [2, 2, 2, 2, 8, 8, 8, 16, 32],
   [2, 2, 2, 2, 8, 8, 8, 512],
   [2, 2, 2, 2, 8, 8, 16, 16, 16],
   [2, 2, 2, 2, 8, 8, 16, 256],
   [2, 2, 2, 2, 8, 8, 32, 128],
   [2, 2, 2, 2, 8, 8, 64, 64],
   [2, 2, 2, 2, 8, 8, 4096],
   [2, 2, 2, 2, 8, 16, 16, 128],
   [2, 2, 2, 2, 8, 16, 32, 64],
   [2, 2, 2, 2, 8, 16, 2048],
   [2, 2, 2, 2, 8, 32, 32, 32],
   [2, 2, 2, 2, 8, 32, 1024],
   [2, 2, 2, 2, 8, 64, 512],
   [2, 2, 2, 2, 8, 128, 256],
   [2, 2, 2, 2, 8, 32768]]

def c22E2 : List (List ℕ) :=
  [[2, 2, 2, 2, 16, 16, 16, 64],
   [2, 2, 2, 2, 16, 16, 32, 32],
   [2, 2, 2, 2, 16, 16, 1024],
   [2, 2, 2, 2, 16, 32, 512],
   [2, 2, 2, 2, 16, 64, 256],
   [2, 2, 2, 2, 16, 128, 128],
   [2, 2, 2, 2, 16, 16384],
   [2, 2, 2, 2, 32, 32, 256],
   [2, 2, 2, 2, 32, 64, 128],
   [2, 2, 2, 2, 32, 8192],
   [2, 2, 2, 2, 64, 64, 64],
   [2, 2, 2, 2, 64, 4096],
   [2, 2, 2, 2, 128, 2048],
   [2, 2, 2, 2, 256, 1024],
   [2, 2, 2, 2, 512, 512],
   [2, 2, 2, 2, 262144],
   [2, 2, 2, 4, 4, 4, 8, 8, 8, 16],
   [2, 2, 2, 4, 4, 4, 8, 8, 128],
   [2, 2, 2, 4, 4, 4, 8, 16, 64],
   [2, 2, 2, 4, 4, 4, 8, 1024],
   [2, 2, 2, 4, 4, 4, 16, 512],
   [2, 2, 2, 4, 4, 4, 64, 128],
   [2, 2, 2, 4, 4, 4, 8192],
   [2, 2, 2, 4, 4, 8, 8, 8, 8, 8],
   [2, 2, 2, 4, 4, 8, 8, 8, 64],
   [2, 2, 2, 4, 4, 8, 8, 16, 32],
   [2, 2, 2, 4, 4, 8, 8, 512],
   [2, 2, 2, 4, 4, 8, 16, 16, 16],
   [2, 2, 2, 4, 4, 8, 16, 256],
   [2, 2, 2, 4, 4, 8, 32, 128],
   [2, 2, 2, 4, 4, 8, 64, 64],
   [2, 2, 2, 4, 4, 8, 4096],
   [2, 2, 2, 4, 4, 16, 16, 128],
   [2, 2, 2, 4, 4, 16, 32, 64],
   [2, 2, 2, 4, 4, 16, 2048],
   [2, 2, 2, 4, 4, 32, 1024],
   [2, 2, 2, 4, 4, 64, 512],
   [2, 2, 2, 4, 4, 128, 256],
   [2, 2, 2, 4, 4, 32768],
   [2, 2, 2, 4, 8, 8, 8, 8, 32],
   [2, 2, 2, 4, 8, 8, 8, 16, 16],
   [2, 2, 2, 4, 8, 8, 8, 256],
   [2, 2, 2, 4, 8, 8, 16, 128],
   [2, 2, 2, 4, 8, 8, 32, 64],
   [2, 2, 2, 4, 8, 8, 2048],
   [2, 2, 2, 4, 8, 16, 16, 64],
   [2, 2, 2, 4, 8, 16, 32, 32],
   [2, 2, 2, 4, 8, 16, 1024],
   [2, 2, 2, 4, 8, 32, 512],
   [2, 2, 2, 4, 8, 64, 256],
   [2, 2, 2, 4, 8, 128, 128],
   [2, 2, 2, 4, 8, 16384],
   [2, 2, 2, 4, 16, 16, 16, 32],
   [2, 2, 2, 4, 16, 16, 512],
   [2, 2, 2, 4, 16, 32, 256],
   [2, 2, 2, 4, 16, 64, 128],
   [2, 2, 2, 4, 16, 8192],
   [2, 2, 2, 4, 32, 32, 128],
   [2, 2, 2, 4, 32, 64, 64],
   [2, 2, 2, 4, 32, 4096],
   [2, 2, 2, 4, 64, 2048],
   [2, 2, 2, 4, 128, 1024],
   [2, 2, 2, 4, 256, 512],
   [2, 2, 2, 4, 131072]]

def c22E3 : List (List ℕ) :=
  [[2, 2, 2, 8, 8, 8, 8, 8, 16],
   [2, 2, 2, 8, 8, 8, 8, 128],
   [2, 2, 2, 8, 8, 8, 16, 64],
   [2, 2, 2, 8, 8, 8, 32, 32],
   [2, 2, 2, 8, 8, 8, 1024],
   [2, 2, 2, 8, 8, 16, 16, 32],
   [2, 2, 2, 8, 8, 16, 512],
   [2, 2, 2, 8, 8, 32, 256],
   [2, 2, 2, 8, 8, 64, 128],
   [2, 2, 2, 8, 8, 8192],
   [2, 2, 2, 8, 16, 16, 16, 16],
   [2, 2, 2, 8, 16, 16, 256],
   [2, 2, 2, 8, 16, 32, 128],
   [2, 2, 2, 8, 16, 64, 64],
   [2, 2, 2, 8, 16, 4096],
   [2, 2, 2, 8, 32, 32, 64],
   [2, 2, 2, 8, 32, 2048],
   [2, 2, 2, 8, 64, 1024],
   [2, 2, 2, 8, 128, 512],
   [2, 2, 2, 8, 256, 256],
   [2, 2, 2, 8, 65536],
   [2, 2, 2, 16, 16, 16, 128],
   [2, 2, 2, 16, 16, 32, 64],
   [2, 2, 2, 16, 16, 2048],
   [2, 2, 2, 16, 32, 32, 32],
   [2, 2, 2, 16, 32, 1024],
   [2, 2, 2, 16, 64, 512],
   [2, 2, 2, 16, 128, 256],
   [2, 2, 2, 16, 32768],
   [2, 2, 2, 32, 32, 512],
   [2, 2, 2, 32, 64, 256],
   [2, 2, 2, 32, 128, 128],
   [2, 2, 2, 32, 16384],
   [2, 2, 2, 64, 64, 128],
   [2, 2, 2, 64, 8192],
   [2, 2, 2, 128, 4096],
   [2, 2, 2, 256, 2048],
   [2, 2, 2, 512, 1024],
   [2, 2, 2, 524288],
   [2, 2, 4, 4, 4, 4, 8, 8, 8, 8],
   [2, 2, 4, 4, 4, 4, 8, 8, 64],
   [2, 2, 4, 4, 4, 4, 8, 512],
   [2, 2, 4, 4, 4, 4, 64, 64],
   [2, 2, 4, 4, 4, 4, 4096],
   [2, 2, 4, 4, 4, 8, 8, 8, 32],
   [2, 2, 4, 4, 4, 8, 8, 16, 16],
   [2, 2, 4, 4, 4, 8, 8, 256],
   [2, 2, 4, 4, 4, 8, 16, 128],
   [2, 2, 4, 4, 4, 8, 32, 64],
   [2, 2, 4, 4, 4, 8, 2048],
   [2, 2, 4, 4, 4, 16, 16, 64],
   [2, 2, 4, 4, 4, 16, 1024],
   [2, 2, 4, 4, 4, 32, 512],
   [2, 2, 4, 4, 4, 64, 256],
   [2, 2, 4, 4, 4, 128, 128],
   [2, 2, 4, 4, 4, 16384],
   [2, 2, 4, 4, 8, 8, 8, 8, 16],
   [2, 2, 4, 4, 8, 8, 8, 128],
   [2, 2, 4, 4, 8, 8, 16, 64],
   [2, 2, 4, 4, 8, 8, 32, 32],
   [2, 2, 4, 4, 8, 8, 1024],
   [2, 2, 4, 4, 8, 16, 16, 32],
   [2, 2, 4, 4, 8, 16, 512],
   [2, 2, 4, 4, 8, 32, 256]]

def c22E4 : List (List ℕ) :=
  [[2, 2, 4, 4, 8, 64, 128],
   [2, 2, 4, 4, 8, 8192],
   [2, 2, 4, 4, 16, 16, 16, 16],
   [2, 2, 4, 4, 16, 16, 256],
   [2, 2, 4, 4, 16, 32, 128],
   [2, 2, 4, 4, 16, 64, 64],
   [2, 2, 4, 4, 16, 4096],
   [2, 2, 4, 4, 32, 32, 64],
   [2, 2, 4, 4, 32, 2048],
   [2, 2, 4, 4, 64, 1024],
   [2, 2, 4, 4, 128, 512],
   [2, 2, 4, 4, 256, 256],
   [2, 2, 4, 4, 65536],
   [2, 2, 4, 8, 8, 8, 8, 8, 8],
   [2, 2, 4, 8, 8, 8, 8, 64],
   [2, 2, 4, 8, 8, 8, 16, 32],
   [2, 2, 4, 8, 8, 8, 512],
   [2, 2, 4, 8, 8, 16, 16, 16],
   [2, 2, 4, 8, 8, 16, 256],
   [2, 2, 4, 8, 8, 32, 128],
   [2, 2, 4, 8, 8, 64, 64],
   [2, 2, 4, 8, 8, 4096],
   [2, 2, 4, 8, 16, 16, 128],
   [2, 2, 4, 8, 16, 32, 64],
   [2, 2, 4, 8, 16, 2048],
   [2, 2, 4, 8, 32, 32, 32],
   [2, 2, 4, 8, 32, 1024],
   [2, 2, 4, 8, 64, 512],
   [2, 2, 4, 8, 128, 256],
   [2, 2, 4, 8, 32768],
   [2, 2, 4, 16, 16, 16, 64],
   [2, 2, 4, 16, 16, 32, 32],
   [2, 2, 4, 16, 16, 1024],
   [2, 2, 4, 16, 32, 512],
   [2, 2, 4, 16, 64, 256],
   [2, 2, 4, 16, 128, 128],
   [2, 2, 4, 16, 16384],
   [2, 2, 4, 32, 32, 256],
   [2, 2, 4, 32, 64, 128],
   [2, 2, 4, 32, 8192],
   [2, 2, 4, 64, 64, 64],
   [2, 2, 4, 64, 4096],
   [2, 2, 4, 128, 2048],
   [2, 2, 4, 256, 1024],
   [2, 2, 4, 512, 512],
   [2, 2, 4, 262144],
   [2, 2, 8, 8, 8, 8, 8, 32],
   [2, 2, 8, 8, 8, 8, 16, 16],
   [2, 2, 8, 8, 8, 8, 256],
   [2, 2, 8, 8, 8, 16, 128],
   [2, 2, 8, 8, 8, 32, 64],
   [2, 2, 8, 8, 8, 2048],
   [2, 2, 8, 8, 16, 16, 64],
   [2, 2, 8, 8, 16, 32, 32],
   [2, 2, 8, 8, 16, 1024],
   [2, 2, 8, 8, 32, 512],
   [2, 2, 8, 8, 64, 256],
   [2, 2, 8, 8, 128, 128],
   [2, 2, 8, 8, 16384],
   [2, 2, 8, 16, 16, 16, 32],
   [2, 2, 8, 16, 16, 512],
   [2, 2, 8, 16, 32, 256],
   [2, 2, 8, 16, 64, 128],
   [2, 2, 8, 16, 8192]]

def c22E5 : List (List ℕ) :=
  [[2, 2, 8, 32, 32, 128],
   [2, 2, 8, 32, 64, 64],
   [2, 2, 8, 32, 4096],
   [2, 2, 8, 64, 2048],
   [2, 2, 8, 128, 1024],
   [2, 2, 8, 256, 512],
   [2, 2, 8, 131072],
   [2, 2, 16, 16, 16, 16, 16],
   [2, 2, 16, 16, 16, 256],
   [2, 2, 16, 16, 32, 128],
   [2, 2, 16, 16, 64, 64],
   [2, 2, 16, 16, 4096],
   [2, 2, 16, 32, 32, 64],
   [2, 2, 16, 32, 2048],
   [2, 2, 16, 64, 1024],
   [2, 2, 16, 128, 512],
   [2, 2, 16, 256, 256],
   [2, 2, 16, 65536],
   [2, 2, 32, 32, 32, 32],
   [2, 2, 32, 32, 1024],
   [2, 2, 32, 64, 512],
   [2, 2, 32, 128, 256],
   [2, 2, 32, 32768],
   [2, 2, 64, 64, 256],
   [2, 2, 64, 128, 128],
   [2, 2, 64, 16384],
   [2, 2, 128, 8192],
   [2, 2, 256, 4096],
   [2, 2, 512, 2048],
   [2, 2, 1024, 1024],
   [2, 2, 1048576],
   [2, 4, 4, 4, 4, 8, 8, 8, 16],
   [2, 4, 4, 4, 4, 8, 8, 128],
   [2, 4, 4, 4, 4, 8, 16, 64],
   [2, 4, 4, 4, 4, 8, 1024],
   [2, 4, 4, 4, 4, 16, 512],
   [2, 4, 4, 4, 4, 64, 128],
   [2, 4, 4, 4, 4, 8192],
   [2, 4, 4, 4, 8, 8, 8, 8, 8],
   [2, 4, 4, 4, 8, 8, 8, 64],
   [2, 4, 4, 4, 8, 8, 16, 32],
   [2, 4, 4, 4, 8, 8, 512],
   [2, 4, 4, 4, 8, 16, 16, 16],
   [2, 4, 4, 4, 8, 16, 256],
   [2, 4, 4, 4, 8, 32, 128],
   [2, 4, 4, 4, 8, 64, 64],
   [2, 4, 4, 4, 8, 4096],
   [2, 4, 4, 4, 16, 16, 128],
   [2, 4, 4, 4, 16, 32, 64],
   [2, 4, 4, 4, 16, 2048],
   [2, 4, 4, 4, 32, 1024],
   [2, 4, 4, 4, 64, 512],
   [2, 4, 4, 4, 128, 256],
   [2, 4, 4, 4, 32768],
   [2, 4, 4, 8, 8, 8, 8, 32],
   [2, 4, 4, 8, 8, 8, 16, 16],
   [2, 4, 4, 8, 8, 8, 256],
   [2, 4, 4, 8, 8, 16, 128],
   [2, 4, 4, 8, 8, 32, 64],
   [2, 4, 4, 8, 8, 2048],
   [2, 4, 4, 8, 16, 16, 64],
   [2, 4, 4, 8, 16, 32, 32],
   [2, 4, 4, 8, 16, 1024],
   [2, 4, 4, 8, 32, 512]]

def c22E6 : List (List ℕ) :=
  [[2, 4, 4, 8, 64, 256],
   [2, 4, 4, 8, 128, 128],
   [2, 4, 4, 8, 16384],
   [2, 4, 4, 16, 16, 16, 32],
   [2, 4, 4, 16, 16, 512],
   [2, 4, 4, 16, 32, 256],
   [2, 4, 4, 16, 64, 128],
   [2, 4, 4, 16, 8192],
   [2, 4, 4, 32, 32, 128],
   [2, 4, 4, 32, 64, 64],
   [2, 4, 4, 32, 4096],
   [2, 4, 4, 64, 2048],
   [2, 4, 4, 128, 1024],
   [2, 4, 4, 256, 512],
   [2, 4, 4, 131072],
   [2, 4, 8, 8, 8, 8, 8, 16],
   [2, 4, 8, 8, 8, 8, 128],
   [2, 4, 8, 8, 8, 16, 64],
   [2, 4, 8, 8, 8, 32, 32],
   [2, 4, 8, 8, 8, 1024],
   [2, 4, 8, 8, 16, 16, 32],
   [2, 4, 8, 8, 16, 512],
   [2, 4, 8, 8, 32, 256],
   [2, 4, 8, 8, 64, 128],
   [2, 4, 8, 8, 8192],
   [2, 4, 8, 16, 16, 16, 16],
   [2, 4, 8, 16, 16, 256],
   [2, 4, 8, 16, 32, 128],
   [2, 4, 8, 16, 64, 64],
   [2, 4, 8, 16, 4096],
   [2, 4, 8, 32, 32, 64],
   [2, 4, 8, 32, 2048],
   [2, 4, 8, 64, 1024],
   [2, 4, 8, 128, 512],
   [2, 4, 8, 256, 256],
   [2, 4, 8, 65536],
   [2, 4, 16, 16, 16, 128],
   [2, 4, 16, 16, 32, 64],
   [2, 4, 16, 16, 2048],
   [2, 4, 16, 32, 32, 32],
   [2, 4, 16, 32, 1024],
   [2, 4, 16, 64, 512],
   [2, 4, 16, 128, 256],
   [2, 4, 16, 32768],
   [2, 4, 32, 32, 512],
   [2, 4, 32, 64, 256],
   [2, 4, 32, 128, 128],
   [2, 4, 32, 16384],
   [2, 4, 64, 64, 128],
   [2, 4, 64, 8192],
   [2, 4, 128, 4096],
   [2, 4, 256, 2048],
   [2, 4, 512, 1024],
   [2, 4, 524288],
   [2, 8, 8, 8, 8, 8, 8, 8],
   [2, 8, 8, 8, 8, 8, 64],
   [2, 8, 8, 8, 8, 16, 32],
   [2, 8, 8, 8, 8, 512],
   [2, 8, 8, 8, 16, 16, 16],
   [2, 8, 8, 8, 16, 256],
   [2, 8, 8, 8, 32, 128],
   [2, 8, 8, 8, 64, 64],
   [2, 8, 8, 8, 4096],
   [2, 8, 8, 16, 16, 128]]

def c22E7 : List (List ℕ) :=
  [[2, 8, 8, 16, 32, 64],
   [2, 8, 8, 16, 2048],
   [2, 8, 8, 32, 32, 32],
   [2, 8, 8, 32, 1024],
   [2, 8, 8, 64, 512],
   [2, 8, 8, 128, 256],
   [2, 8, 8, 32768],
   [2, 8, 16, 16, 16, 64],
   [2, 8, 16, 16, 32, 32],
   [2, 8, 16, 16, 1024],
   [2, 8, 16, 32, 512],
   [2, 8, 16, 64, 256],
   [2, 8, 16, 128, 128],
   [2, 8, 16, 16384],
   [2, 8, 32, 32, 256],
   [2, 8, 32, 64, 128],
   [2, 8, 32, 8192],
   [2, 8, 64, 64, 64],
   [2, 8, 64, 4096],
   [2, 8, 128, 2048],
   [2, 8, 256, 1024],
   [2, 8, 512, 512],
   [2, 8, 262144],
   [2, 16, 16, 16, 16, 32],
   [2, 16, 16, 16, 512],
   [2, 16, 16, 32, 256],
   [2, 16, 16, 64, 128],
   [2, 16, 16, 8192],
   [2, 16, 32, 32, 128],
   [2, 16, 32, 64, 64],
   [2, 16, 32, 4096],
   [2, 16, 64, 2048],
   [2, 16, 128, 1024],
   [2, 16, 256, 512],
   [2, 16, 131072],
   [2, 32, 32, 32, 64],
   [2, 32, 32, 2048],
   [2, 32, 64, 1024],
   [2, 32, 128, 512],
   [2, 32, 256, 256],
   [2, 32, 65536],
   [2, 64, 64, 512],
   [2, 64, 128, 256],
   [2, 64, 32768],
   [2, 128, 128, 128],
   [2, 128, 16384],
   [2, 256, 8192],
   [2, 512, 4096],
   [2, 1024, 2048],
   [2, 2097152],
   [4, 4, 4, 4, 4, 8, 8, 8, 8],
   [4, 4, 4, 4, 4, 8, 8, 64],
   [4, 4, 4, 4, 4, 8, 512],
   [4, 4, 4, 4, 4, 64, 64],
   [4, 4, 4, 4, 4, 4096],
   [4, 4, 4, 4, 8, 8, 8, 32],
   [4, 4, 4, 4, 8, 8, 16, 16],
   [4, 4, 4, 4, 8, 8, 256],
   [4, 4, 4, 4, 8, 16, 128],
   [4, 4, 4, 4, 8, 32, 64],
   [4, 4, 4, 4, 8, 2048],
   [4, 4, 4, 4, 16, 16, 64],
   [4, 4, 4, 4, 16, 1024],
   [4, 4, 4, 4, 32, 512]]

def c22E8 : List (List ℕ) :=
  [[4, 4, 4, 4, 64, 256],
   [4, 4, 4, 4, 128, 128],
   [4, 4, 4, 4, 16384],
   [4, 4, 4, 8, 8, 8, 8, 16],
   [4, 4, 4, 8, 8, 8, 128],
   [4, 4, 4, 8, 8, 16, 64],
   [4, 4, 4, 8, 8, 32, 32],
   [4, 4, 4, 8, 8, 1024],
   [4, 4, 4, 8, 16, 16, 32],
   [4, 4, 4, 8, 16, 512],
   [4, 4, 4, 8, 32, 256],
   [4, 4, 4, 8, 64, 128],
   [4, 4, 4, 8, 8192],
   [4, 4, 4, 16, 16, 16, 16],
   [4, 4, 4, 16, 16, 256],
   [4, 4, 4, 16, 32, 128],
   [4, 4, 4, 16, 64, 64],
   [4, 4, 4, 16, 4096],
   [4, 4, 4, 32, 32, 64],
   [4, 4, 4, 32, 2048],
   [4, 4, 4, 64, 1024],
   [4, 4, 4, 128, 512],
   [4, 4, 4, 256, 256],
   [4, 4, 4, 65536],
   [4, 4, 8, 8, 8, 8, 8, 8],
   [4, 4, 8, 8, 8, 8, 64],
   [4, 4, 8, 8, 8, 16, 32],
   [4, 4, 8, 8, 8, 512],
   [4, 4, 8, 8, 16, 16, 16],
   [4, 4, 8, 8, 16, 256],
   [4, 4, 8, 8, 32, 128],
   [4, 4, 8, 8, 64, 64],
   [4, 4, 8, 8, 4096],
   [4, 4, 8, 16, 16, 128],
   [4, 4, 8, 16, 32, 64],
   [4, 4, 8, 16, 2048],
   [4, 4, 8, 32, 32, 32],
   [4, 4, 8, 32, 1024],
   [4, 4, 8, 64, 512],
   [4, 4, 8, 128, 256],
   [4, 4, 8, 32768],
   [4, 4, 16, 16, 16, 64],
   [4, 4, 16, 16, 32, 32],
   [4, 4, 16, 16, 1024],
   [4, 4, 16, 32, 512],
   [4, 4, 16, 64, 256],
   [4, 4, 16, 128, 128],
   [4, 4, 16, 16384],
   [4, 4, 32, 32, 256],
   [4, 4, 32, 64, 128],
   [4, 4, 32, 8192],
   [4, 4, 64, 64, 64],
   [4, 4, 64, 4096],
   [4, 4, 128, 2048],
   [4, 4, 256, 1024],
   [4, 4, 512, 512],
   [4, 4, 262144],
   [4, 8, 8, 8, 8, 8, 32],
   [4, 8, 8, 8, 8, 16, 16],
   [4, 8, 8, 8, 8, 256],
   [4, 8, 8, 8, 16, 128],
   [4, 8, 8, 8, 32, 64],
   [4, 8, 8, 8, 2048],
   [4, 8, 8, 16, 16, 64]]

def c22E9 : List (List ℕ) :=
  [[4, 8, 8, 16, 32, 32],
   [4, 8, 8, 16, 1024],
   [4, 8, 8, 32, 512],
   [4, 8, 8, 64, 256],
   [4, 8, 8, 128, 128],
   [4, 8, 8, 16384],
   [4, 8, 16, 16, 16, 32],
   [4, 8, 16, 16, 512],
   [4, 8, 16, 32, 256],
   [4, 8, 16, 64, 128],
   [4, 8, 16, 8192],
   [4, 8, 32, 32, 128],
   [4, 8, 32, 64, 64],
   [4, 8, 32, 4096],
   [4, 8, 64, 2048],
   [4, 8, 128, 1024],
   [4, 8, 256, 512],
   [4, 8, 131072],
   [4, 16, 16, 16, 16, 16],
   [4, 16, 16, 16, 256],
   [4, 16, 16, 32, 128],
   [4, 16, 16, 64, 64],
   [4, 16, 16, 4096],
   [4, 16, 32, 32, 64],
   [4, 16, 32, 2048],
   [4, 16, 64, 1024],
   [4, 16, 128, 512],
   [4, 16, 256, 256],
   [4, 16, 65536],
   [4, 32, 32, 32, 32],
   [4, 32, 32, 1024],
   [4, 32, 64, 512],
   [4, 32, 128, 256],
   [4, 32, 32768],
   [4, 64, 64, 256],
   [4, 64, 128, 128],
   [4, 64, 16384],
   [4, 128, 8192],
   [4, 256, 4096],
   [4, 512, 2048],
   [4, 1024, 1024],
   [4, 1048576],
   [8, 8, 8, 8, 8, 8, 16],
   [8, 8, 8, 8, 8, 128],
   [8, 8, 8, 8, 16, 64],
   [8, 8, 8, 8, 32, 32],
   [8, 8, 8, 8, 1024],
   [8, 8, 8, 16, 16, 32],
   [8, 8, 8, 16, 512],
   [8, 8, 8, 32, 256],
   [8, 8, 8, 64, 128],
   [8, 8, 8, 8192],
   [8, 8, 16, 16, 16, 16],
   [8, 8, 16, 16, 256],
   [8, 8, 16, 32, 128],
   [8, 8, 16, 64, 64],
   [8, 8, 16, 4096],
   [8, 8, 32, 32, 64],
   [8, 8, 32, 2048],
   [8, 8, 64, 1024],
   [8, 8, 128, 512],
   [8, 8, 256, 256],
   [8, 8, 65536],
   [8, 16, 16, 16, 128]]

def c22E10 : List (List ℕ) :=
  [[8, 16, 16, 32, 64],
   [8, 16, 16, 2048],
   [8, 16, 32, 32, 32],
   [8, 16, 32, 1024],
   [8, 16, 64, 512],
   [8, 16, 128, 256],
   [8, 16, 32768],
   [8, 32, 32, 512],
   [8, 32, 64, 256],
   [8, 32, 128, 128],
   [8, 32, 16384],
   [8, 64, 64, 128],
   [8, 64, 8192],
   [8, 128, 4096],
   [8, 256, 2048],
   [8, 512, 1024],
   [8, 524288],
   [16, 16, 16, 16, 64],
   [16, 16, 16, 32, 32],
   [16, 16, 16, 1024],
   [16, 16, 32, 512],
   [16, 16, 64, 256],
   [16, 16, 128, 128],
   [16, 16, 16384],
   [16, 32, 32, 256],
   [16, 32, 64, 128],
   [16, 32, 8192],
   [16, 64, 64, 64],
   [16, 64, 4096],
   [16, 128, 2048],
   [16, 256, 1024],
   [16, 512, 512],
   [16, 262144],
   [32, 32, 32, 128],
   [32, 32, 64, 64],
   [32, 32, 4096],
   [32, 64, 2048],
   [32, 128, 1024],
   [32, 256, 512],
   [32, 131072],
   [64, 64, 1024],
   [64, 128, 512],
   [64, 256, 256],
   [64, 65536],
   [128, 128, 256],
   [128, 32768],
   [256, 16384],
   [512, 8192],
   [1024, 4096],
   [2048, 2048],
   [4194304]]

def c22E : List (List ℕ) :=
  c22E0 ++ c22E1 ++ c22E2 ++ c22E3 ++ c22E4 ++ c22E5 ++ c22E6 ++ c22E7 ++ c22E8 ++ c22E9 ++ c22E10

def c22T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 8, 8), (5, 4, 8), (12, 4, 4), (29, 2, 8), (36, 2, 4), (74, 2, 2)],
   [(2, 8, 64), (3, 8, 8), (6, 4, 64), (7, 4, 8), (14, 4, 4), (30, 2, 64), (31, 2, 8), (37, 2, 4), (75, 2, 2)],
   [(4, 8, 512), (8, 4, 512), (9, 4, 8), (17, 4, 4), (32, 2, 512), (33, 2, 8), (39, 2, 4), (76, 2, 2)],
   [(4, 64, 64), (10, 4, 64), (21, 4, 4), (34, 2, 64), (42, 2, 4), (77, 2, 2)],
   [(11, 4, 4096), (22, 4, 4), (35, 2, 4096), (43, 2, 4), (78, 2, 2)],
   [(6, 8, 32), (7, 8, 8), (13, 4, 32), (15, 4, 8), (37, 2, 32), (38, 2, 8), (50, 2, 4), (79, 2, 2)],
   [(8, 8, 256), (10, 8, 8), (16, 4, 256), (18, 4, 8), (39, 2, 256), (40, 2, 8), (52, 2, 4), (81, 2, 2)],
   [(8, 32, 64), (9, 8, 64), (10, 8, 32), (18, 4, 64), (19, 4, 32), (23, 4, 8), (41, 2, 64), (42, 2, 32), (44, 2, 8), (54, 2, 4), (83, 2, 2)],
   [(11, 8, 2048), (20, 4, 2048), (24, 4, 8), (43, 2, 2048), (45, 2, 8), (55, 2, 4), (84, 2, 2)],
   [(11, 32, 512), (24, 4, 512), (26, 4, 32), (46, 2, 512), (47, 2, 32), (59, 2, 4), (87, 2, 2)],
   [(11, 64, 256), (25, 4, 256), (27, 4, 64), (47, 2, 256), (48, 2, 64), (60, 2, 4), (88, 2, 2)],
   [(28, 4, 16384), (49, 2, 16384), (62, 2, 4), (90, 2, 2)],
   [(13, 8, 16), (14, 8, 8), (50, 2, 16), (51, 2, 8), (91, 2, 2)],
   [(16, 8, 128), (19, 8, 8), (52, 2, 128), (53, 2, 8), (92, 2, 2)],
   [(16, 16, 64), (17, 8, 64), (19, 8, 16), (21, 8, 8), (53, 2, 64), (54, 2, 16), (56, 2, 8), (93, 2, 2)],
   [(16, 32, 32), (18, 8, 32), (23, 8, 8), (54, 2, 32), (57, 2, 8), (94, 2, 2)],
   [(20, 8, 1024), (25, 8, 8), (55, 2, 1024), (58, 2, 8), (95, 2, 2)],
   [(20, 16, 512), (22, 8, 512), (26, 8, 16), (58, 2, 512), (59, 2, 16), (63, 2, 8), (97, 2, 2)],
   [(20, 32, 256), (24, 8, 256), (27, 8, 32), (59, 2, 256), (60, 2, 32), (64, 2, 8), (98, 2, 2)],
   [(20, 64, 128), (25, 8, 128), (26, 8, 64), (60, 2, 128), (61, 2, 64), (65, 2, 8), (99, 2, 2)],
   [(28, 8, 8192), (62, 2, 8192), (66, 2, 8), (100, 2, 2)],
   [(22, 64, 64), (25, 16, 64), (65, 2, 64), (68, 2, 16), (103, 2, 2)],
   [(28, 16, 4096), (66, 2, 4096), (69, 2, 16), (104, 2, 2)],
   [(24, 32, 64), (25, 32, 32), (67, 2, 64), (68, 2, 32), (105, 2, 2)],
   [(28, 32, 2048), (69, 2, 2048), (70, 2, 32), (106, 2, 2)],
   [(28, 64, 1024), (70, 2, 1024), (71, 2, 64), (107, 2, 2)],
   [(28, 128, 512), (71, 2, 512), (72, 2, 128), (108, 2, 2)],
   [(28, 256, 256), (72, 2, 256), (109, 2, 2)],
   [(73, 2, 65536), (110, 2, 2)],
   [(30, 8, 16), (31, 8, 8), (37, 4, 16), (38, 4, 8), (51, 4, 4), (79, 2, 16), (80, 2, 8), (91, 2, 4), (144, 2, 2)],
   [(32, 8, 128), (34, 8, 8), (39, 4, 128), (41, 4, 8), (53, 4, 4), (81, 2, 128), (82, 2, 8), (92, 2, 4), (145, 2, 2)],
   [(32, 16, 64), (33, 8, 64), (34, 8, 16), (40, 4, 64), (42, 4, 16), (44, 4, 8), (56, 4, 4), (82, 2, 64), (83, 2, 16), (85, 2, 8), (93, 2, 4), (146, 2, 2)],
   [(35, 8, 1024), (43, 4, 1024), (46, 4, 8), (58, 4, 4), (84, 2, 1024), (86, 2, 8), (95, 2, 4), (147, 2, 2)],
   [(35, 16, 512), (45, 4, 512), (47, 4, 16), (63, 4, 4), (86, 2, 512), (87, 2, 16), (97, 2, 4), (148, 2, 2)],
   [(35, 64, 128), (47, 4, 128), (48, 4, 64), (65, 4, 4), (88, 2, 128), (89, 2, 64), (99, 2, 4), (149, 2, 2)],
   [(49, 4, 8192), (66, 4, 4), (90, 2, 8192), (100, 2, 4), (150, 2, 2)],
   [(37, 8, 8), (50, 4, 8), (91, 2, 8), (111, 2, 4), (151, 2, 2)],
   [(39, 8, 64), (42, 8, 8), (52, 4, 64), (54, 4, 8), (92, 2, 64), (93, 2, 8), (112, 2, 4), (152, 2, 2)],
   [(39, 16, 32), (40, 8, 32), (41, 8, 16), (44, 8, 8), (53, 4, 32), (54, 4, 16), (57, 4, 8), (93, 2, 32), (94, 2, 16), (96, 2, 8), (113, 2, 4), (153, 2, 2)],
   [(43, 8, 512), (47, 8, 8), (55, 4, 512), (59, 4, 8), (95, 2, 512), (97, 2, 8), (114, 2, 4), (154, 2, 2)],
   [(43, 16, 256), (45, 8, 256), (48, 8, 16), (58, 4, 256), (60, 4, 16), (64, 4, 8), (97, 2, 256), (98, 2, 16), (101, 2, 8), (116, 2, 4), (156, 2, 2)],
   [(43, 32, 128), (46, 8, 128), (48, 8, 32), (59, 4, 128), (61, 4, 32), (67, 4, 8), (98, 2, 128), (99, 2, 32), (102, 2, 8), (117, 2, 4), (157, 2, 2)],
   [(43, 64, 64), (47, 8, 64), (60, 4, 64), (68, 4, 8), (99, 2, 64), (103, 2, 8), (118, 2, 4), (158, 2, 2)],
   [(49, 8, 4096), (62, 4, 4096), (69, 4, 8), (100, 2, 4096), (104, 2, 8), (119, 2, 4), (159, 2, 2)],
   [(45, 32, 64), (46, 16, 64), (47, 16, 32), (64, 4, 64), (65, 4, 32), (68, 4, 16), (102, 2, 64), (103, 2, 32), (105, 2, 16), (121, 2, 4), (161, 2, 2)],
   [(49, 16, 2048), (66, 4, 2048), (70, 4, 16), (104, 2, 2048), (106, 2, 16), (122, 2, 4), (162, 2, 2)],
   [(49, 32, 1024), (69, 4, 1024), (71, 4, 32), (106, 2, 1024), (107, 2, 32), (124, 2, 4), (163, 2, 2)],
   [(49, 64, 512), (70, 4, 512), (72, 4, 64), (107, 2, 512), (108, 2, 64), (125, 2, 4), (164, 2, 2)],
   [(49, 128, 256), (71, 4, 256), (72, 4, 128), (108, 2, 256), (109, 2, 128), (126, 2, 4), (165, 2, 2)],
   [(73, 4, 32768), (110, 2, 32768), (127, 2, 4), (166, 2, 2)],
   [(52, 8, 32), (54, 8, 8), (112, 2, 32), (113, 2, 8), (167, 2, 2)],
   [(52, 16, 16), (53, 8, 16), (56, 8, 8), (113, 2, 16), (115, 2, 8), (168, 2, 2)],
   [(55, 8, 256), (60, 8, 8), (114, 2, 256), (116, 2, 8), (169, 2, 2)],
   [(55, 16, 128), (58, 8, 128), (61, 8, 16), (65, 8, 8), (116, 2, 128), (117, 2, 16), (120, 2, 8), (170, 2, 2)],
   [(55, 32, 64), (59, 8, 64), (60, 8, 32), (68, 8, 8), (117, 2, 64), (118, 2, 32), (121, 2, 8), (171, 2, 2)],
   [(62, 8, 2048), (70, 8, 8), (119, 2, 2048), (122, 2, 8), (172, 2, 2)],
   [(58, 16, 64), (60, 16, 16), (63, 8, 64), (65, 8, 16), (120, 2, 64), (121, 2, 16), (128, 2, 8), (173, 2, 2)],
   [(58, 32, 32), (59, 16, 32), (64, 8, 32), (67, 8, 16), (121, 2, 32), (123, 2, 16), (129, 2, 8), (174, 2, 2)],
   [(62, 16, 1024), (66, 8, 1024), (71, 8, 16), (122, 2, 1024), (124, 2, 16), (130, 2, 8), (175, 2, 2)],
   [(62, 32, 512), (69, 8, 512), (72, 8, 32), (124, 2, 512), (125, 2, 32), (131, 2, 8), (176, 2, 2)],
   [(62, 64, 256), (70, 8, 256), (72, 8, 64), (125, 2, 256), (126, 2, 64), (132, 2, 8), (177, 2, 2)],
   [(62, 128, 128), (71, 8, 128), (126, 2, 128), (133, 2, 8), (178, 2, 2)],
   [(73, 8, 16384), (127, 2, 16384), (134, 2, 8), (179, 2, 2)],
   [(66, 16, 512), (72, 16, 16), (130, 2, 512), (131, 2, 16), (181, 2, 2)]]

def c22T1 : List (List (ℕ × ℕ × ℕ)) :=
  [[(66, 32, 256), (69, 16, 256), (72, 16, 32), (131, 2, 256), (132, 2, 32), (135, 2, 16), (182, 2, 2)],
   [(66, 64, 128), (70, 16, 128), (71, 16, 64), (132, 2, 128), (133, 2, 64), (136, 2, 16), (183, 2, 2)],
   [(73, 16, 8192), (134, 2, 8192), (137, 2, 16), (184, 2, 2)],
   [(69, 32, 128), (71, 32, 32), (135, 2, 128), (136, 2, 32), (185, 2, 2)],
   [(69, 64, 64), (70, 32, 64), (136, 2, 64), (138, 2, 32), (186, 2, 2)],
   [(73, 32, 4096), (137, 2, 4096), (139, 2, 32), (187, 2, 2)],
   [(73, 64, 2048), (139, 2, 2048), (140, 2, 64), (188, 2, 2)],
   [(73, 128, 1024), (140, 2, 1024), (141, 2, 128), (189, 2, 2)],
   [(73, 256, 512), (141, 2, 512), (142, 2, 256), (190, 2, 2)],
   [(143, 2, 131072), (191, 2, 2)],
   [(75, 8, 8), (79, 4, 8), (91, 4, 4), (144, 2, 8), (151, 2, 4), (231, 2, 2)],
   [(76, 8, 64), (77, 8, 8), (81, 4, 64), (83, 4, 8), (93, 4, 4), (145, 2, 64), (146, 2, 8), (152, 2, 4), (232, 2, 2)],
   [(78, 8, 512), (84, 4, 512), (87, 4, 8), (97, 4, 4), (147, 2, 512), (148, 2, 8), (154, 2, 4), (233, 2, 2)],
   [(78, 64, 64), (88, 4, 64), (103, 4, 4), (149, 2, 64), (158, 2, 4), (234, 2, 2)],
   [(90, 4, 4096), (104, 4, 4), (150, 2, 4096), (159, 2, 4), (235, 2, 2)],
   [(81, 8, 32), (83, 8, 8), (92, 4, 32), (94, 4, 8), (113, 4, 4), (152, 2, 32), (153, 2, 8), (167, 2, 4), (236, 2, 2)],
   [(81, 16, 16), (82, 8, 16), (85, 8, 8), (93, 4, 16), (96, 4, 8), (115, 4, 4), (153, 2, 16), (155, 2, 8), (168, 2, 4), (237, 2, 2)],
   [(84, 8, 256), (88, 8, 8), (95, 4, 256), (98, 4, 8), (116, 4, 4), (154, 2, 256), (156, 2, 8), (169, 2, 4), (238, 2, 2)],
   [(84, 16, 128), (86, 8, 128), (89, 8, 16), (97, 4, 128), (99, 4, 16), (102, 4, 8), (120, 4, 4), (156, 2, 128), (157, 2, 16), (160, 2, 8), (170, 2, 4), (239, 2, 2)],
   [(84, 32, 64), (87, 8, 64), (88, 8, 32), (98, 4, 64), (99, 4, 32), (105, 4, 8), (121, 4, 4), (157, 2, 64), (158, 2, 32), (161, 2, 8), (171, 2, 4), (240, 2, 2)],
   [(90, 8, 2048), (100, 4, 2048), (106, 4, 8), (122, 4, 4), (159, 2, 2048), (162, 2, 8), (172, 2, 4), (241, 2, 2)],
   [(86, 16, 64), (88, 16, 16), (101, 4, 64), (103, 4, 16), (128, 4, 4), (160, 2, 64), (161, 2, 16), (173, 2, 4), (242, 2, 2)],
   [(90, 16, 1024), (104, 4, 1024), (107, 4, 16), (130, 4, 4), (162, 2, 1024), (163, 2, 16), (175, 2, 4), (243, 2, 2)],
   [(90, 32, 512), (106, 4, 512), (108, 4, 32), (131, 4, 4), (163, 2, 512), (164, 2, 32), (176, 2, 4), (244, 2, 2)],
   [(90, 64, 256), (107, 4, 256), (109, 4, 64), (132, 4, 4), (164, 2, 256), (165, 2, 64), (177, 2, 4), (245, 2, 2)],
   [(90, 128, 128), (108, 4, 128), (133, 4, 4), (165, 2, 128), (178, 2, 4), (246, 2, 2)],
   [(110, 4, 16384), (134, 4, 4), (166, 2, 16384), (179, 2, 4), (247, 2, 2)],
   [(92, 8, 16), (93, 8, 8), (112, 4, 16), (113, 4, 8), (167, 2, 16), (168, 2, 8), (192, 2, 4), (248, 2, 2)],
   [(95, 8, 128), (99, 8, 8), (114, 4, 128), (117, 4, 8), (169, 2, 128), (170, 2, 8), (193, 2, 4), (249, 2, 2)],
   [(95, 16, 64), (97, 8, 64), (99, 8, 16), (103, 8, 8), (116, 4, 64), (118, 4, 16), (121, 4, 8), (170, 2, 64), (171, 2, 16), (173, 2, 8), (194, 2, 4), (250, 2, 2)],
   [(95, 32, 32), (98, 8, 32), (105, 8, 8), (117, 4, 32), (123, 4, 8), (171, 2, 32), (174, 2, 8), (195, 2, 4), (251, 2, 2)],
   [(100, 8, 1024), (107, 8, 8), (119, 4, 1024), (124, 4, 8), (172, 2, 1024), (175, 2, 8), (196, 2, 4), (252, 2, 2)],
   [(97, 16, 32), (98, 16, 16), (101, 8, 32), (102, 8, 16), (120, 4, 32), (121, 4, 16), (129, 4, 8), (173, 2, 32), (174, 2, 16), (180, 2, 8), (197, 2, 4), (253, 2, 2)],
   [(100, 16, 512), (104, 8, 512), (108, 8, 16), (122, 4, 512), (125, 4, 16), (131, 4, 8), (175, 2, 512), (176, 2, 16), (181, 2, 8), (198, 2, 4), (254, 2, 2)],
   [(100, 32, 256), (106, 8, 256), (109, 8, 32), (124, 4, 256), (126, 4, 32), (135, 4, 8), (176, 2, 256), (177, 2, 32), (182, 2, 8), (199, 2, 4), (255, 2, 2)],
   [(100, 64, 128), (107, 8, 128), (108, 8, 64), (125, 4, 128), (126, 4, 64), (136, 4, 8), (177, 2, 128), (178, 2, 64), (183, 2, 8), (200, 2, 4), (256, 2, 2)],
   [(110, 8, 8192), (127, 4, 8192), (137, 4, 8), (179, 2, 8192), (184, 2, 8), (201, 2, 4), (257, 2, 2)],
   [(104, 16, 256), (109, 16, 16), (130, 4, 256), (132, 4, 16), (181, 2, 256), (182, 2, 16), (203, 2, 4), (259, 2, 2)],
   [(104, 32, 128), (106, 16, 128), (108, 16, 32), (131, 4, 128), (133, 4, 32), (136, 4, 16), (182, 2, 128), (183, 2, 32), (185, 2, 16), (204, 2, 4), (260, 2, 2)],
   [(104, 64, 64), (107, 16, 64), (132, 4, 64), (138, 4, 16), (183, 2, 64), (186, 2, 16), (205, 2, 4), (261, 2, 2)],
   [(110, 16, 4096), (134, 4, 4096), (139, 4, 16), (184, 2, 4096), (187, 2, 16), (206, 2, 4), (262, 2, 2)],
   [(106, 32, 64), (107, 32, 32), (135, 4, 64), (136, 4, 32), (185, 2, 64), (186, 2, 32), (207, 2, 4), (263, 2, 2)],
   [(110, 32, 2048), (137, 4, 2048), (140, 4, 32), (187, 2, 2048), (188, 2, 32), (208, 2, 4), (264, 2, 2)],
   [(110, 64, 1024), (139, 4, 1024), (141, 4, 64), (188, 2, 1024), (189, 2, 64), (209, 2, 4), (265, 2, 2)],
   [(110, 128, 512), (140, 4, 512), (142, 4, 128), (189, 2, 512), (190, 2, 128), (210, 2, 4), (266, 2, 2)],
   [(110, 256, 256), (141, 4, 256), (190, 2, 256), (211, 2, 4), (267, 2, 2)],
   [(143, 4, 65536), (191, 2, 65536), (212, 2, 4), (268, 2, 2)],
   [(112, 8, 8), (192, 2, 8), (269, 2, 2)],
   [(114, 8, 64), (118, 8, 8), (193, 2, 64), (194, 2, 8), (270, 2, 2)],
   [(114, 16, 32), (116, 8, 32), (117, 8, 16), (121, 8, 8), (194, 2, 32), (195, 2, 16), (197, 2, 8), (271, 2, 2)],
   [(119, 8, 512), (125, 8, 8), (196, 2, 512), (198, 2, 8), (272, 2, 2)],
   [(116, 16, 16), (120, 8, 16), (128, 8, 8), (197, 2, 16), (202, 2, 8), (273, 2, 2)],
   [(119, 16, 256), (122, 8, 256), (126, 8, 16), (132, 8, 8), (198, 2, 256), (199, 2, 16), (203, 2, 8), (274, 2, 2)],
   [(119, 32, 128), (124, 8, 128), (126, 8, 32), (136, 8, 8), (199, 2, 128), (200, 2, 32), (204, 2, 8), (275, 2, 2)],
   [(119, 64, 64), (125, 8, 64), (138, 8, 8), (200, 2, 64), (205, 2, 8), (276, 2, 2)],
   [(127, 8, 4096), (139, 8, 8), (201, 2, 4096), (206, 2, 8), (277, 2, 2)],
   [(122, 16, 128), (126, 16, 16), (130, 8, 128), (133, 8, 16), (203, 2, 128), (204, 2, 16), (213, 2, 8), (278, 2, 2)],
   [(122, 32, 64), (124, 16, 64), (125, 16, 32), (131, 8, 64), (132, 8, 32), (136, 8, 16), (204, 2, 64), (205, 2, 32), (207, 2, 16), (214, 2, 8), (279, 2, 2)],
   [(127, 16, 2048), (134, 8, 2048), (140, 8, 16), (206, 2, 2048), (208, 2, 16), (215, 2, 8), (280, 2, 2)],
   [(124, 32, 32), (135, 8, 32), (207, 2, 32), (216, 2, 8), (281, 2, 2)],
   [(127, 32, 1024), (137, 8, 1024), (141, 8, 32), (208, 2, 1024), (209, 2, 32), (217, 2, 8), (282, 2, 2)],
   [(127, 64, 512), (139, 8, 512), (142, 8, 64), (209, 2, 512), (210, 2, 64), (218, 2, 8), (283, 2, 2)],
   [(127, 128, 256), (140, 8, 256), (141, 8, 128), (210, 2, 256), (211, 2, 128), (219, 2, 8), (284, 2, 2)],
   [(143, 8, 32768), (212, 2, 32768), (220, 2, 8), (285, 2, 2)]]

def c22T2 : List (List (ℕ × ℕ × ℕ)) :=
  [[(130, 16, 64), (132, 16, 16), (213, 2, 64), (214, 2, 16), (286, 2, 2)],
   [(130, 32, 32), (131, 16, 32), (135, 16, 16), (214, 2, 32), (216, 2, 16), (287, 2, 2)],
   [(134, 16, 1024), (141, 16, 16), (215, 2, 1024), (217, 2, 16), (288, 2, 2)],
   [(134, 32, 512), (137, 16, 512), (142, 16, 32), (217, 2, 512), (218, 2, 32), (221, 2, 16), (289, 2, 2)],
   [(134, 64, 256), (139, 16, 256), (141, 16, 64), (218, 2, 256), (219, 2, 64), (222, 2, 16), (290, 2, 2)],
   [(134, 128, 128), (140, 16, 128), (219, 2, 128), (223, 2, 16), (291, 2, 2)],
   [(143, 16, 16384), (220, 2, 16384), (224, 2, 16), (292, 2, 2)],
   [(137, 32, 256), (141, 32, 32), (221, 2, 256), (222, 2, 32), (293, 2, 2)],
   [(137, 64, 128), (139, 32, 128), (140, 32, 64), (222, 2, 128), (223, 2, 64), (225, 2, 32), (294, 2, 2)],
   [(143, 32, 8192), (224, 2, 8192), (226, 2, 32), (295, 2, 2)],
   [(139, 64, 64), (225, 2, 64), (296, 2, 2)],
   [(143, 64, 4096), (226, 2, 4096), (227, 2, 64), (297, 2, 2)],
   [(143, 128, 2048), (227, 2, 2048), (228, 2, 128), (298, 2, 2)],
   [(143, 256, 1024), (228, 2, 1024), (229, 2, 256), (299, 2, 2)],
   [(143, 512, 512), (229, 2, 512), (300, 2, 2)],
   [(230, 2, 262144), (301, 2, 2)],
   [(145, 8, 16), (146, 8, 8), (152, 4, 16), (153, 4, 8), (168, 4, 4), (236, 2, 16), (237, 2, 8), (248, 2, 4), (351, 2, 2)],
   [(147, 8, 128), (149, 8, 8), (154, 4, 128), (157, 4, 8), (170, 4, 4), (238, 2, 128), (239, 2, 8), (249, 2, 4), (352, 2, 2)],
   [(147, 16, 64), (148, 8, 64), (149, 8, 16), (156, 4, 64), (158, 4, 16), (161, 4, 8), (173, 4, 4), (239, 2, 64), (240, 2, 16), (242, 2, 8), (250, 2, 4), (353, 2, 2)],
   [(150, 8, 1024), (159, 4, 1024), (163, 4, 8), (175, 4, 4), (241, 2, 1024), (243, 2, 8), (252, 2, 4), (354, 2, 2)],
   [(150, 16, 512), (162, 4, 512), (164, 4, 16), (181, 4, 4), (243, 2, 512), (244, 2, 16), (254, 2, 4), (355, 2, 2)],
   [(150, 64, 128), (164, 4, 128), (165, 4, 64), (183, 4, 4), (245, 2, 128), (246, 2, 64), (256, 2, 4), (356, 2, 2)],
   [(166, 4, 8192), (184, 4, 4), (247, 2, 8192), (257, 2, 4), (357, 2, 2)],
   [(152, 8, 8), (167, 4, 8), (192, 4, 4), (248, 2, 8), (269, 2, 4), (358, 2, 2)],
   [(154, 8, 64), (158, 8, 8), (169, 4, 64), (171, 4, 8), (194, 4, 4), (249, 2, 64), (250, 2, 8), (270, 2, 4), (359, 2, 2)],
   [(154, 16, 32), (156, 8, 32), (157, 8, 16), (161, 8, 8), (170, 4, 32), (171, 4, 16), (174, 4, 8), (197, 4, 4), (250, 2, 32), (251, 2, 16), (253, 2, 8), (271, 2, 4), (360, 2, 2)],
   [(159, 8, 512), (164, 8, 8), (172, 4, 512), (176, 4, 8), (198, 4, 4), (252, 2, 512), (254, 2, 8), (272, 2, 4), (361, 2, 2)],
   [(156, 16, 16), (160, 8, 16), (173, 4, 16), (180, 4, 8), (202, 4, 4), (253, 2, 16), (258, 2, 8), (273, 2, 4), (362, 2, 2)],
   [(159, 16, 256), (162, 8, 256), (165, 8, 16), (175, 4, 256), (177, 4, 16), (182, 4, 8), (203, 4, 4), (254, 2, 256), (255, 2, 16), (259, 2, 8), (274, 2, 4), (363, 2, 2)],
   [(159, 32, 128), (163, 8, 128), (165, 8, 32), (176, 4, 128), (178, 4, 32), (185, 4, 8), (204, 4, 4), (255, 2, 128), (256, 2, 32), (260, 2, 8), (275, 2, 4), (364, 2, 2)],
   [(159, 64, 64), (164, 8, 64), (177, 4, 64), (186, 4, 8), (205, 4, 4), (256, 2, 64), (261, 2, 8), (276, 2, 4), (365, 2, 2)],
   [(166, 8, 4096), (179, 4, 4096), (187, 4, 8), (206, 4, 4), (257, 2, 4096), (262, 2, 8), (277, 2, 4), (366, 2, 2)],
   [(162, 16, 128), (165, 16, 16), (181, 4, 128), (183, 4, 16), (213, 4, 4), (259, 2, 128), (260, 2, 16), (278, 2, 4), (367, 2, 2)],
   [(162, 32, 64), (163, 16, 64), (164, 16, 32), (182, 4, 64), (183, 4, 32), (186, 4, 16), (214, 4, 4), (260, 2, 64), (261, 2, 32), (263, 2, 16), (279, 2, 4), (368, 2, 2)],
   [(166, 16, 2048), (184, 4, 2048), (188, 4, 16), (215, 4, 4), (262, 2, 2048), (264, 2, 16), (280, 2, 4), (369, 2, 2)],
   [(166, 32, 1024), (187, 4, 1024), (189, 4, 32), (217, 4, 4), (264, 2, 1024), (265, 2, 32), (282, 2, 4), (370, 2, 2)],
   [(166, 64, 512), (188, 4, 512), (190, 4, 64), (218, 4, 4), (265, 2, 512), (266, 2, 64), (283, 2, 4), (371, 2, 2)],
   [(166, 128, 256), (189, 4, 256), (190, 4, 128), (219, 4, 4), (266, 2, 256), (267, 2, 128), (284, 2, 4), (372, 2, 2)],
   [(191, 4, 32768), (220, 4, 4), (268, 2, 32768), (285, 2, 4), (373, 2, 2)],
   [(169, 8, 32), (171, 8, 8), (193, 4, 32), (195, 4, 8), (270, 2, 32), (271, 2, 8), (302, 2, 4), (374, 2, 2)],
   [(169, 16, 16), (170, 8, 16), (173, 8, 8), (194, 4, 16), (197, 4, 8), (271, 2, 16), (273, 2, 8), (303, 2, 4), (375, 2, 2)],
   [(172, 8, 256), (177, 8, 8), (196, 4, 256), (199, 4, 8), (272, 2, 256), (274, 2, 8), (304, 2, 4), (376, 2, 2)],
   [(172, 16, 128), (175, 8, 128), (178, 8, 16), (183, 8, 8), (198, 4, 128), (200, 4, 16), (204, 4, 8), (274, 2, 128), (275, 2, 16), (278, 2, 8), (305, 2, 4), (377, 2, 2)],
   [(172, 32, 64), (176, 8, 64), (177, 8, 32), (186, 8, 8), (199, 4, 64), (200, 4, 32), (207, 4, 8), (275, 2, 64), (276, 2, 32), (279, 2, 8), (306, 2, 4), (378, 2, 2)],
   [(179, 8, 2048), (188, 8, 8), (201, 4, 2048), (208, 4, 8), (277, 2, 2048), (280, 2, 8), (307, 2, 4), (379, 2, 2)],
   [(175, 16, 64), (177, 16, 16), (181, 8, 64), (183, 8, 16), (203, 4, 64), (205, 4, 16), (214, 4, 8), (278, 2, 64), (279, 2, 16), (286, 2, 8), (308, 2, 4), (380, 2, 2)],
   [(175, 32, 32), (176, 16, 32), (182, 8, 32), (185, 8, 16), (204, 4, 32), (207, 4, 16), (216, 4, 8), (279, 2, 32), (281, 2, 16), (287, 2, 8), (309, 2, 4), (381, 2, 2)],
   [(179, 16, 1024), (184, 8, 1024), (189, 8, 16), (206, 4, 1024), (209, 4, 16), (217, 4, 8), (280, 2, 1024), (282, 2, 16), (288, 2, 8), (310, 2, 4), (382, 2, 2)],
   [(179, 32, 512), (187, 8, 512), (190, 8, 32), (208, 4, 512), (210, 4, 32), (221, 4, 8), (282, 2, 512), (283, 2, 32), (289, 2, 8), (311, 2, 4), (383, 2, 2)],
   [(179, 64, 256), (188, 8, 256), (190, 8, 64), (209, 4, 256), (211, 4, 64), (222, 4, 8), (283, 2, 256), (284, 2, 64), (290, 2, 8), (312, 2, 4), (384, 2, 2)],
   [(179, 128, 128), (189, 8, 128), (210, 4, 128), (223, 4, 8), (284, 2, 128), (291, 2, 8), (313, 2, 4), (385, 2, 2)],
   [(191, 8, 16384), (212, 4, 16384), (224, 4, 8), (285, 2, 16384), (292, 2, 8), (314, 2, 4), (386, 2, 2)],
   [(181, 16, 32), (182, 16, 16), (213, 4, 32), (214, 4, 16), (286, 2, 32), (287, 2, 16), (315, 2, 4), (387, 2, 2)],
   [(184, 16, 512), (190, 16, 16), (215, 4, 512), (218, 4, 16), (288, 2, 512), (289, 2, 16), (316, 2, 4), (388, 2, 2)],
   [(184, 32, 256), (187, 16, 256), (190, 16, 32), (217, 4, 256), (219, 4, 32), (222, 4, 16), (289, 2, 256), (290, 2, 32), (293, 2, 16), (317, 2, 4), (389, 2, 2)],
   [(184, 64, 128), (188, 16, 128), (189, 16, 64), (218, 4, 128), (219, 4, 64), (225, 4, 16), (290, 2, 128), (291, 2, 64), (294, 2, 16), (318, 2, 4), (390, 2, 2)],
   [(191, 16, 8192), (220, 4, 8192), (226, 4, 16), (292, 2, 8192), (295, 2, 16), (319, 2, 4), (391, 2, 2)],
   [(187, 32, 128), (189, 32, 32), (221, 4, 128), (223, 4, 32), (293, 2, 128), (294, 2, 32), (320, 2, 4), (392, 2, 2)],
   [(187, 64, 64), (188, 32, 64), (222, 4, 64), (225, 4, 32), (294, 2, 64), (296, 2, 32), (321, 2, 4), (393, 2, 2)],
   [(191, 32, 4096), (224, 4, 4096), (227, 4, 32), (295, 2, 4096), (297, 2, 32), (322, 2, 4), (394, 2, 2)],
   [(191, 64, 2048), (226, 4, 2048), (228, 4, 64), (297, 2, 2048), (298, 2, 64), (323, 2, 4), (395, 2, 2)],
   [(191, 128, 1024), (227, 4, 1024), (229, 4, 128), (298, 2, 1024), (299, 2, 128), (324, 2, 4), (396, 2, 2)],
   [(191, 256, 512), (228, 4, 512), (229, 4, 256), (299, 2, 512), (300, 2, 256), (325, 2, 4), (397, 2, 2)],
   [(230, 4, 131072), (301, 2, 131072), (326, 2, 4), (398, 2, 2)]]

def c22T3 : List (List (ℕ × ℕ × ℕ)) :=
  [[(193, 8, 16), (194, 8, 8), (302, 2, 16), (303, 2, 8), (399, 2, 2)],
   [(196, 8, 128), (200, 8, 8), (304, 2, 128), (305, 2, 8), (400, 2, 2)],
   [(196, 16, 64), (198, 8, 64), (200, 8, 16), (205, 8, 8), (305, 2, 64), (306, 2, 16), (308, 2, 8), (401, 2, 2)],
   [(196, 32, 32), (199, 8, 32), (207, 8, 8), (306, 2, 32), (309, 2, 8), (402, 2, 2)],
   [(201, 8, 1024), (209, 8, 8), (307, 2, 1024), (310, 2, 8), (403, 2, 2)],
   [(198, 16, 32), (199, 16, 16), (203, 8, 32), (204, 8, 16), (214, 8, 8), (308, 2, 32), (309, 2, 16), (315, 2, 8), (404, 2, 2)],
   [(201, 16, 512), (206, 8, 512), (210, 8, 16), (218, 8, 8), (310, 2, 512), (311, 2, 16), (316, 2, 8), (405, 2, 2)],
   [(201, 32, 256), (208, 8, 256), (211, 8, 32), (222, 8, 8), (311, 2, 256), (312, 2, 32), (317, 2, 8), (406, 2, 2)],
   [(201, 64, 128), (209, 8, 128), (210, 8, 64), (225, 8, 8), (312, 2, 128), (313, 2, 64), (318, 2, 8), (407, 2, 2)],
   [(212, 8, 8192), (226, 8, 8), (314, 2, 8192), (319, 2, 8), (408, 2, 2)],
   [(203, 16, 16), (213, 8, 16), (315, 2, 16), (327, 2, 8), (409, 2, 2)],
   [(206, 16, 256), (211, 16, 16), (215, 8, 256), (219, 8, 16), (316, 2, 256), (317, 2, 16), (328, 2, 8), (410, 2, 2)],
   [(206, 32, 128), (208, 16, 128), (210, 16, 32), (217, 8, 128), (219, 8, 32), (223, 8, 16), (317, 2, 128), (318, 2, 32), (320, 2, 16), (329, 2, 8), (411, 2, 2)],
   [(206, 64, 64), (209, 16, 64), (218, 8, 64), (225, 8, 16), (318, 2, 64), (321, 2, 16), (330, 2, 8), (412, 2, 2)],
   [(212, 16, 4096), (220, 8, 4096), (227, 8, 16), (319, 2, 4096), (322, 2, 16), (331, 2, 8), (413, 2, 2)],
   [(208, 32, 64), (209, 32, 32), (221, 8, 64), (222, 8, 32), (320, 2, 64), (321, 2, 32), (332, 2, 8), (414, 2, 2)],
   [(212, 32, 2048), (224, 8, 2048), (228, 8, 32), (322, 2, 2048), (323, 2, 32), (333, 2, 8), (415, 2, 2)],
   [(212, 64, 1024), (226, 8, 1024), (229, 8, 64), (323, 2, 1024), (324, 2, 64), (334, 2, 8), (416, 2, 2)],
   [(212, 128, 512), (227, 8, 512), (229, 8, 128), (324, 2, 512), (325, 2, 128), (335, 2, 8), (417, 2, 2)],
   [(212, 256, 256), (228, 8, 256), (325, 2, 256), (336, 2, 8), (418, 2, 2)],
   [(230, 8, 65536), (326, 2, 65536), (337, 2, 8), (419, 2, 2)],
   [(215, 16, 128), (219, 16, 16), (328, 2, 128), (329, 2, 16), (420, 2, 2)],
   [(215, 32, 64), (217, 16, 64), (218, 16, 32), (222, 16, 16), (329, 2, 64), (330, 2, 32), (332, 2, 16), (421, 2, 2)],
   [(220, 16, 2048), (228, 16, 16), (331, 2, 2048), (333, 2, 16), (422, 2, 2)],
   [(217, 32, 32), (221, 16, 32), (332, 2, 32), (338, 2, 16), (423, 2, 2)],
   [(220, 32, 1024), (224, 16, 1024), (229, 16, 32), (333, 2, 1024), (334, 2, 32), (339, 2, 16), (424, 2, 2)],
   [(220, 64, 512), (226, 16, 512), (229, 16, 64), (334, 2, 512), (335, 2, 64), (340, 2, 16), (425, 2, 2)],
   [(220, 128, 256), (227, 16, 256), (228, 16, 128), (335, 2, 256), (336, 2, 128), (341, 2, 16), (426, 2, 2)],
   [(230, 16, 32768), (337, 2, 32768), (342, 2, 16), (427, 2, 2)],
   [(224, 32, 512), (229, 32, 32), (339, 2, 512), (340, 2, 32), (428, 2, 2)],
   [(224, 64, 256), (226, 32, 256), (228, 32, 64), (340, 2, 256), (341, 2, 64), (343, 2, 32), (429, 2, 2)],
   [(224, 128, 128), (227, 32, 128), (341, 2, 128), (344, 2, 32), (430, 2, 2)],
   [(230, 32, 16384), (342, 2, 16384), (345, 2, 32), (431, 2, 2)],
   [(226, 64, 128), (227, 64, 64), (343, 2, 128), (344, 2, 64), (432, 2, 2)],
   [(230, 64, 8192), (345, 2, 8192), (346, 2, 64), (433, 2, 2)],
   [(230, 128, 4096), (346, 2, 4096), (347, 2, 128), (434, 2, 2)],
   [(230, 256, 2048), (347, 2, 2048), (348, 2, 256), (435, 2, 2)],
   [(230, 512, 1024), (348, 2, 1024), (349, 2, 512), (436, 2, 2)],
   [(350, 2, 524288), (437, 2, 2)],
   [(232, 8, 8), (236, 4, 8), (248, 4, 4), (351, 2, 8), (358, 2, 4), (498, 2, 2)],
   [(233, 8, 64), (234, 8, 8), (238, 4, 64), (240, 4, 8), (250, 4, 4), (352, 2, 64), (353, 2, 8), (359, 2, 4), (499, 2, 2)],
   [(235, 8, 512), (241, 4, 512), (244, 4, 8), (254, 4, 4), (354, 2, 512), (355, 2, 8), (361, 2, 4), (500, 2, 2)],
   [(235, 64, 64), (245, 4, 64), (261, 4, 4), (356, 2, 64), (365, 2, 4), (501, 2, 2)],
   [(247, 4, 4096), (262, 4, 4), (357, 2, 4096), (366, 2, 4), (502, 2, 2)],
   [(238, 8, 32), (240, 8, 8), (249, 4, 32), (251, 4, 8), (271, 4, 4), (359, 2, 32), (360, 2, 8), (374, 2, 4), (503, 2, 2)],
   [(238, 16, 16), (239, 8, 16), (242, 8, 8), (250, 4, 16), (253, 4, 8), (273, 4, 4), (360, 2, 16), (362, 2, 8), (375, 2, 4), (504, 2, 2)],
   [(241, 8, 256), (245, 8, 8), (252, 4, 256), (255, 4, 8), (274, 4, 4), (361, 2, 256), (363, 2, 8), (376, 2, 4), (505, 2, 2)],
   [(241, 16, 128), (243, 8, 128), (246, 8, 16), (254, 4, 128), (256, 4, 16), (260, 4, 8), (278, 4, 4), (363, 2, 128), (364, 2, 16), (367, 2, 8), (377, 2, 4), (506, 2, 2)],
   [(241, 32, 64), (244, 8, 64), (245, 8, 32), (255, 4, 64), (256, 4, 32), (263, 4, 8), (279, 4, 4), (364, 2, 64), (365, 2, 32), (368, 2, 8), (378, 2, 4), (507, 2, 2)],
   [(247, 8, 2048), (257, 4, 2048), (264, 4, 8), (280, 4, 4), (366, 2, 2048), (369, 2, 8), (379, 2, 4), (508, 2, 2)],
   [(243, 16, 64), (245, 16, 16), (259, 4, 64), (261, 4, 16), (286, 4, 4), (367, 2, 64), (368, 2, 16), (380, 2, 4), (509, 2, 2)],
   [(247, 16, 1024), (262, 4, 1024), (265, 4, 16), (288, 4, 4), (369, 2, 1024), (370, 2, 16), (382, 2, 4), (510, 2, 2)],
   [(247, 32, 512), (264, 4, 512), (266, 4, 32), (289, 4, 4), (370, 2, 512), (371, 2, 32), (383, 2, 4), (511, 2, 2)],
   [(247, 64, 256), (265, 4, 256), (267, 4, 64), (290, 4, 4), (371, 2, 256), (372, 2, 64), (384, 2, 4), (512, 2, 2)],
   [(247, 128, 128), (266, 4, 128), (291, 4, 4), (372, 2, 128), (385, 2, 4), (513, 2, 2)],
   [(268, 4, 16384), (292, 4, 4), (373, 2, 16384), (386, 2, 4), (514, 2, 2)],
   [(249, 8, 16), (250, 8, 8), (270, 4, 16), (271, 4, 8), (303, 4, 4), (374, 2, 16), (375, 2, 8), (399, 2, 4), (515, 2, 2)],
   [(252, 8, 128), (256, 8, 8), (272, 4, 128), (275, 4, 8), (305, 4, 4), (376, 2, 128), (377, 2, 8), (400, 2, 4), (516, 2, 2)],
   [(252, 16, 64), (254, 8, 64), (256, 8, 16), (261, 8, 8), (274, 4, 64), (276, 4, 16), (279, 4, 8), (308, 4, 4), (377, 2, 64), (378, 2, 16), (380, 2, 8), (401, 2, 4), (517, 2, 2)],
   [(252, 32, 32), (255, 8, 32), (263, 8, 8), (275, 4, 32), (281, 4, 8), (309, 4, 4), (378, 2, 32), (381, 2, 8), (402, 2, 4), (518, 2, 2)],
   [(257, 8, 1024), (265, 8, 8), (277, 4, 1024), (282, 4, 8), (310, 4, 4), (379, 2, 1024), (382, 2, 8), (403, 2, 4), (519, 2, 2)],
   [(254, 16, 32), (255, 16, 16), (259, 8, 32), (260, 8, 16), (278, 4, 32), (279, 4, 16), (287, 4, 8), (315, 4, 4), (380, 2, 32), (381, 2, 16), (387, 2, 8), (404, 2, 4), (520, 2, 2)],
   [(257, 16, 512), (262, 8, 512), (266, 8, 16), (280, 4, 512), (283, 4, 16), (289, 4, 8), (316, 4, 4), (382, 2, 512), (383, 2, 16), (388, 2, 8), (405, 2, 4), (521, 2, 2)],
   [(257, 32, 256), (264, 8, 256), (267, 8, 32), (282, 4, 256), (284, 4, 32), (293, 4, 8), (317, 4, 4), (383, 2, 256), (384, 2, 32), (389, 2, 8), (406, 2, 4), (522, 2, 2)]]

def c22T4 : List (List (ℕ × ℕ × ℕ)) :=
  [[(257, 64, 128), (265, 8, 128), (266, 8, 64), (283, 4, 128), (284, 4, 64), (294, 4, 8), (318, 4, 4), (384, 2, 128), (385, 2, 64), (390, 2, 8), (407, 2, 4), (523, 2, 2)],
   [(268, 8, 8192), (285, 4, 8192), (295, 4, 8), (319, 4, 4), (386, 2, 8192), (391, 2, 8), (408, 2, 4), (524, 2, 2)],
   [(259, 16, 16), (286, 4, 16), (327, 4, 4), (387, 2, 16), (409, 2, 4), (525, 2, 2)],
   [(262, 16, 256), (267, 16, 16), (288, 4, 256), (290, 4, 16), (328, 4, 4), (388, 2, 256), (389, 2, 16), (410, 2, 4), (526, 2, 2)],
   [(262, 32, 128), (264, 16, 128), (266, 16, 32), (289, 4, 128), (291, 4, 32), (294, 4, 16), (329, 4, 4), (389, 2, 128), (390, 2, 32), (392, 2, 16), (411, 2, 4), (527, 2, 2)],
   [(262, 64, 64), (265, 16, 64), (290, 4, 64), (296, 4, 16), (330, 4, 4), (390, 2, 64), (393, 2, 16), (412, 2, 4), (528, 2, 2)],
   [(268, 16, 4096), (292, 4, 4096), (297, 4, 16), (331, 4, 4), (391, 2, 4096), (394, 2, 16), (413, 2, 4), (529, 2, 2)],
   [(264, 32, 64), (265, 32, 32), (293, 4, 64), (294, 4, 32), (332, 4, 4), (392, 2, 64), (393, 2, 32), (414, 2, 4), (530, 2, 2)],
   [(268, 32, 2048), (295, 4, 2048), (298, 4, 32), (333, 4, 4), (394, 2, 2048), (395, 2, 32), (415, 2, 4), (531, 2, 2)],
   [(268, 64, 1024), (297, 4, 1024), (299, 4, 64), (334, 4, 4), (395, 2, 1024), (396, 2, 64), (416, 2, 4), (532, 2, 2)],
   [(268, 128, 512), (298, 4, 512), (300, 4, 128), (335, 4, 4), (396, 2, 512), (397, 2, 128), (417, 2, 4), (533, 2, 2)],
   [(268, 256, 256), (299, 4, 256), (336, 4, 4), (397, 2, 256), (418, 2, 4), (534, 2, 2)],
   [(301, 4, 65536), (337, 4, 4), (398, 2, 65536), (419, 2, 4), (535, 2, 2)],
   [(270, 8, 8), (302, 4, 8), (399, 2, 8), (438, 2, 4), (536, 2, 2)],
   [(272, 8, 64), (276, 8, 8), (304, 4, 64), (306, 4, 8), (400, 2, 64), (401, 2, 8), (439, 2, 4), (537, 2, 2)],
   [(272, 16, 32), (274, 8, 32), (275, 8, 16), (279, 8, 8), (305, 4, 32), (306, 4, 16), (309, 4, 8), (401, 2, 32), (402, 2, 16), (404, 2, 8), (440, 2, 4), (538, 2, 2)],
   [(277, 8, 512), (283, 8, 8), (307, 4, 512), (311, 4, 8), (403, 2, 512), (405, 2, 8), (441, 2, 4), (539, 2, 2)],
   [(274, 16, 16), (278, 8, 16), (286, 8, 8), (308, 4, 16), (315, 4, 8), (404, 2, 16), (409, 2, 8), (442, 2, 4), (540, 2, 2)],
   [(277, 16, 256), (280, 8, 256), (284, 8, 16), (290, 8, 8), (310, 4, 256), (312, 4, 16), (317, 4, 8), (405, 2, 256), (406, 2, 16), (410, 2, 8), (443, 2, 4), (541, 2, 2)],
   [(277, 32, 128), (282, 8, 128), (284, 8, 32), (294, 8, 8), (311, 4, 128), (313, 4, 32), (320, 4, 8), (406, 2, 128), (407, 2, 32), (411, 2, 8), (444, 2, 4), (542, 2, 2)],
   [(277, 64, 64), (283, 8, 64), (296, 8, 8), (312, 4, 64), (321, 4, 8), (407, 2, 64), (412, 2, 8), (445, 2, 4), (543, 2, 2)],
   [(285, 8, 4096), (297, 8, 8), (314, 4, 4096), (322, 4, 8), (408, 2, 4096), (413, 2, 8), (446, 2, 4), (544, 2, 2)],
   [(280, 16, 128), (284, 16, 16), (288, 8, 128), (291, 8, 16), (316, 4, 128), (318, 4, 16), (329, 4, 8), (410, 2, 128), (411, 2, 16), (420, 2, 8), (447, 2, 4), (545, 2, 2)],
   [(280, 32, 64), (282, 16, 64), (283, 16, 32), (289, 8, 64), (290, 8, 32), (294, 8, 16), (317, 4, 64), (318, 4, 32), (321, 4, 16), (332, 4, 8), (411, 2, 64), (412, 2, 32), (414, 2, 16), (421, 2, 8), (448, 2, 4), (546, 2, 2)],
   [(285, 16, 2048), (292, 8, 2048), (298, 8, 16), (319, 4, 2048), (323, 4, 16), (333, 4, 8), (413, 2, 2048), (415, 2, 16), (422, 2, 8), (449, 2, 4), (547, 2, 2)],
   [(282, 32, 32), (293, 8, 32), (320, 4, 32), (338, 4, 8), (414, 2, 32), (423, 2, 8), (450, 2, 4), (548, 2, 2)],
   [(285, 32, 1024), (295, 8, 1024), (299, 8, 32), (322, 4, 1024), (324, 4, 32), (339, 4, 8), (415, 2, 1024), (416, 2, 32), (424, 2, 8), (451, 2, 4), (549, 2, 2)],
   [(285, 64, 512), (297, 8, 512), (300, 8, 64), (323, 4, 512), (325, 4, 64), (340, 4, 8), (416, 2, 512), (417, 2, 64), (425, 2, 8), (452, 2, 4), (550, 2, 2)],
   [(285, 128, 256), (298, 8, 256), (299, 8, 128), (324, 4, 256), (325, 4, 128), (341, 4, 8), (417, 2, 256), (418, 2, 128), (426, 2, 8), (453, 2, 4), (551, 2, 2)],
   [(301, 8, 32768), (326, 4, 32768), (342, 4, 8), (419, 2, 32768), (427, 2, 8), (454, 2, 4), (552, 2, 2)],
   [(288, 16, 64), (290, 16, 16), (328, 4, 64), (330, 4, 16), (420, 2, 64), (421, 2, 16), (455, 2, 4), (553, 2, 2)],
   [(288, 32, 32), (289, 16, 32), (293, 16, 16), (329, 4, 32), (332, 4, 16), (421, 2, 32), (423, 2, 16), (456, 2, 4), (554, 2, 2)],
   [(292, 16, 1024), (299, 16, 16), (331, 4, 1024), (334, 4, 16), (422, 2, 1024), (424, 2, 16), (457, 2, 4), (555, 2, 2)],
   [(292, 32, 512), (295, 16, 512), (300, 16, 32), (333, 4, 512), (335, 4, 32), (340, 4, 16), (424, 2, 512), (425, 2, 32), (428, 2, 16), (458, 2, 4), (556, 2, 2)],
   [(292, 64, 256), (297, 16, 256), (299, 16, 64), (334, 4, 256), (336, 4, 64), (343, 4, 16), (425, 2, 256), (426, 2, 64), (429, 2, 16), (459, 2, 4), (557, 2, 2)],
   [(292, 128, 128), (298, 16, 128), (335, 4, 128), (344, 4, 16), (426, 2, 128), (430, 2, 16), (460, 2, 4), (558, 2, 2)],
   [(301, 16, 16384), (337, 4, 16384), (345, 4, 16), (427, 2, 16384), (431, 2, 16), (461, 2, 4), (559, 2, 2)],
   [(295, 32, 256), (299, 32, 32), (339, 4, 256), (341, 4, 32), (428, 2, 256), (429, 2, 32), (462, 2, 4), (560, 2, 2)],
   [(295, 64, 128), (297, 32, 128), (298, 32, 64), (340, 4, 128), (341, 4, 64), (344, 4, 32), (429, 2, 128), (430, 2, 64), (432, 2, 32), (463, 2, 4), (561, 2, 2)],
   [(301, 32, 8192), (342, 4, 8192), (346, 4, 32), (431, 2, 8192), (433, 2, 32), (464, 2, 4), (562, 2, 2)],
   [(297, 64, 64), (343, 4, 64), (432, 2, 64), (465, 2, 4), (563, 2, 2)],
   [(301, 64, 4096), (345, 4, 4096), (347, 4, 64), (433, 2, 4096), (434, 2, 64), (466, 2, 4), (564, 2, 2)],
   [(301, 128, 2048), (346, 4, 2048), (348, 4, 128), (434, 2, 2048), (435, 2, 128), (467, 2, 4), (565, 2, 2)],
   [(301, 256, 1024), (347, 4, 1024), (349, 4, 256), (435, 2, 1024), (436, 2, 256), (468, 2, 4), (566, 2, 2)],
   [(301, 512, 512), (348, 4, 512), (436, 2, 512), (469, 2, 4), (567, 2, 2)],
   [(350, 4, 262144), (437, 2, 262144), (470, 2, 4), (568, 2, 2)],
   [(304, 8, 32), (306, 8, 8), (439, 2, 32), (440, 2, 8), (569, 2, 2)],
   [(304, 16, 16), (305, 8, 16), (308, 8, 8), (440, 2, 16), (442, 2, 8), (570, 2, 2)],
   [(307, 8, 256), (312, 8, 8), (441, 2, 256), (443, 2, 8), (571, 2, 2)],
   [(307, 16, 128), (310, 8, 128), (313, 8, 16), (318, 8, 8), (443, 2, 128), (444, 2, 16), (447, 2, 8), (572, 2, 2)],
   [(307, 32, 64), (311, 8, 64), (312, 8, 32), (321, 8, 8), (444, 2, 64), (445, 2, 32), (448, 2, 8), (573, 2, 2)],
   [(314, 8, 2048), (323, 8, 8), (446, 2, 2048), (449, 2, 8), (574, 2, 2)],
   [(310, 16, 64), (312, 16, 16), (316, 8, 64), (318, 8, 16), (330, 8, 8), (447, 2, 64), (448, 2, 16), (455, 2, 8), (575, 2, 2)],
   [(310, 32, 32), (311, 16, 32), (317, 8, 32), (320, 8, 16), (332, 8, 8), (448, 2, 32), (450, 2, 16), (456, 2, 8), (576, 2, 2)],
   [(314, 16, 1024), (319, 8, 1024), (324, 8, 16), (334, 8, 8), (449, 2, 1024), (451, 2, 16), (457, 2, 8), (577, 2, 2)],
   [(314, 32, 512), (322, 8, 512), (325, 8, 32), (340, 8, 8), (451, 2, 512), (452, 2, 32), (458, 2, 8), (578, 2, 2)],
   [(314, 64, 256), (323, 8, 256), (325, 8, 64), (343, 8, 8), (452, 2, 256), (453, 2, 64), (459, 2, 8), (579, 2, 2)],
   [(314, 128, 128), (324, 8, 128), (344, 8, 8), (453, 2, 128), (460, 2, 8), (580, 2, 2)],
   [(326, 8, 16384), (345, 8, 8), (454, 2, 16384), (461, 2, 8), (581, 2, 2)],
   [(316, 16, 32), (317, 16, 16), (328, 8, 32), (329, 8, 16), (455, 2, 32), (456, 2, 16), (471, 2, 8), (582, 2, 2)],
   [(319, 16, 512), (325, 16, 16), (331, 8, 512), (335, 8, 16), (457, 2, 512), (458, 2, 16), (472, 2, 8), (583, 2, 2)],
   [(319, 32, 256), (322, 16, 256), (325, 16, 32), (333, 8, 256), (336, 8, 32), (341, 8, 16), (458, 2, 256), (459, 2, 32), (462, 2, 16), (473, 2, 8), (584, 2, 2)],
   [(319, 64, 128), (323, 16, 128), (324, 16, 64), (334, 8, 128), (335, 8, 64), (344, 8, 16), (459, 2, 128), (460, 2, 64), (463, 2, 16), (474, 2, 8), (585, 2, 2)],
   [(326, 16, 8192), (337, 8, 8192), (346, 8, 16), (461, 2, 8192), (464, 2, 16), (475, 2, 8), (586, 2, 2)]]

def c22T5 : List (List (ℕ × ℕ × ℕ)) :=
  [[(322, 32, 128), (324, 32, 32), (339, 8, 128), (341, 8, 32), (462, 2, 128), (463, 2, 32), (476, 2, 8), (587, 2, 2)],
   [(322, 64, 64), (323, 32, 64), (340, 8, 64), (343, 8, 32), (463, 2, 64), (465, 2, 32), (477, 2, 8), (588, 2, 2)],
   [(326, 32, 4096), (342, 8, 4096), (347, 8, 32), (464, 2, 4096), (466, 2, 32), (478, 2, 8), (589, 2, 2)],
   [(326, 64, 2048), (345, 8, 2048), (348, 8, 64), (466, 2, 2048), (467, 2, 64), (479, 2, 8), (590, 2, 2)],
   [(326, 128, 1024), (346, 8, 1024), (349, 8, 128), (467, 2, 1024), (468, 2, 128), (480, 2, 8), (591, 2, 2)],
   [(326, 256, 512), (347, 8, 512), (348, 8, 256), (468, 2, 512), (469, 2, 256), (481, 2, 8), (592, 2, 2)],
   [(350, 8, 131072), (470, 2, 131072), (482, 2, 8), (593, 2, 2)],
   [(328, 16, 16), (471, 2, 16), (594, 2, 2)],
   [(331, 16, 256), (336, 16, 16), (472, 2, 256), (473, 2, 16), (595, 2, 2)],
   [(331, 32, 128), (333, 16, 128), (335, 16, 32), (341, 16, 16), (473, 2, 128), (474, 2, 32), (476, 2, 16), (596, 2, 2)],
   [(331, 64, 64), (334, 16, 64), (343, 16, 16), (474, 2, 64), (477, 2, 16), (597, 2, 2)],
   [(337, 16, 4096), (347, 16, 16), (475, 2, 4096), (478, 2, 16), (598, 2, 2)],
   [(333, 32, 64), (334, 32, 32), (339, 16, 64), (340, 16, 32), (476, 2, 64), (477, 2, 32), (483, 2, 16), (599, 2, 2)],
   [(337, 32, 2048), (342, 16, 2048), (348, 16, 32), (478, 2, 2048), (479, 2, 32), (484, 2, 16), (600, 2, 2)],
   [(337, 64, 1024), (345, 16, 1024), (349, 16, 64), (479, 2, 1024), (480, 2, 64), (485, 2, 16), (601, 2, 2)],
   [(337, 128, 512), (346, 16, 512), (348, 16, 128), (480, 2, 512), (481, 2, 128), (486, 2, 16), (602, 2, 2)],
   [(337, 256, 256), (347, 16, 256), (481, 2, 256), (487, 2, 16), (603, 2, 2)],
   [(350, 16, 65536), (482, 2, 65536), (488, 2, 16), (604, 2, 2)],
   [(339, 32, 32), (483, 2, 32), (605, 2, 2)],
   [(342, 32, 1024), (349, 32, 32), (484, 2, 1024), (485, 2, 32), (606, 2, 2)],
   [(342, 64, 512), (345, 32, 512), (348, 32, 64), (485, 2, 512), (486, 2, 64), (489, 2, 32), (607, 2, 2)],
   [(342, 128, 256), (346, 32, 256), (347, 32, 128), (486, 2, 256), (487, 2, 128), (490, 2, 32), (608, 2, 2)],
   [(350, 32, 32768), (488, 2, 32768), (491, 2, 32), (609, 2, 2)],
   [(345, 64, 256), (347, 64, 64), (489, 2, 256), (490, 2, 64), (610, 2, 2)],
   [(345, 128, 128), (346, 64, 128), (490, 2, 128), (492, 2, 64), (611, 2, 2)],
   [(350, 64, 16384), (491, 2, 16384), (493, 2, 64), (612, 2, 2)],
   [(350, 128, 8192), (493, 2, 8192), (494, 2, 128), (613, 2, 2)],
   [(350, 256, 4096), (494, 2, 4096), (495, 2, 256), (614, 2, 2)],
   [(350, 512, 2048), (495, 2, 2048), (496, 2, 512), (615, 2, 2)],
   [(350, 1024, 1024), (496, 2, 1024), (616, 2, 2)],
   [(497, 2, 1048576), (617, 2, 2)],
   [(352, 8, 16), (353, 8, 8), (359, 4, 16), (360, 4, 8), (375, 4, 4), (503, 2, 16), (504, 2, 8), (515, 2, 4)],
   [(354, 8, 128), (356, 8, 8), (361, 4, 128), (364, 4, 8), (377, 4, 4), (505, 2, 128), (506, 2, 8), (516, 2, 4)],
   [(354, 16, 64), (355, 8, 64), (356, 8, 16), (363, 4, 64), (365, 4, 16), (368, 4, 8), (380, 4, 4), (506, 2, 64), (507, 2, 16), (509, 2, 8), (517, 2, 4)],
   [(357, 8, 1024), (366, 4, 1024), (370, 4, 8), (382, 4, 4), (508, 2, 1024), (510, 2, 8), (519, 2, 4)],
   [(357, 16, 512), (369, 4, 512), (371, 4, 16), (388, 4, 4), (510, 2, 512), (511, 2, 16), (521, 2, 4)],
   [(357, 64, 128), (371, 4, 128), (372, 4, 64), (390, 4, 4), (512, 2, 128), (513, 2, 64), (523, 2, 4)],
   [(373, 4, 8192), (391, 4, 4), (514, 2, 8192), (524, 2, 4)],
   [(359, 8, 8), (374, 4, 8), (399, 4, 4), (515, 2, 8), (536, 2, 4)],
   [(361, 8, 64), (365, 8, 8), (376, 4, 64), (378, 4, 8), (401, 4, 4), (516, 2, 64), (517, 2, 8), (537, 2, 4)],
   [(361, 16, 32), (363, 8, 32), (364, 8, 16), (368, 8, 8), (377, 4, 32), (378, 4, 16), (381, 4, 8), (404, 4, 4), (517, 2, 32), (518, 2, 16), (520, 2, 8), (538, 2, 4)],
   [(366, 8, 512), (371, 8, 8), (379, 4, 512), (383, 4, 8), (405, 4, 4), (519, 2, 512), (521, 2, 8), (539, 2, 4)],
   [(363, 16, 16), (367, 8, 16), (380, 4, 16), (387, 4, 8), (409, 4, 4), (520, 2, 16), (525, 2, 8), (540, 2, 4)],
   [(366, 16, 256), (369, 8, 256), (372, 8, 16), (382, 4, 256), (384, 4, 16), (389, 4, 8), (410, 4, 4), (521, 2, 256), (522, 2, 16), (526, 2, 8), (541, 2, 4)],
   [(366, 32, 128), (370, 8, 128), (372, 8, 32), (383, 4, 128), (385, 4, 32), (392, 4, 8), (411, 4, 4), (522, 2, 128), (523, 2, 32), (527, 2, 8), (542, 2, 4)],
   [(366, 64, 64), (371, 8, 64), (384, 4, 64), (393, 4, 8), (412, 4, 4), (523, 2, 64), (528, 2, 8), (543, 2, 4)],
   [(373, 8, 4096), (386, 4, 4096), (394, 4, 8), (413, 4, 4), (524, 2, 4096), (529, 2, 8), (544, 2, 4)],
   [(369, 16, 128), (372, 16, 16), (388, 4, 128), (390, 4, 16), (420, 4, 4), (526, 2, 128), (527, 2, 16), (545, 2, 4)],
   [(369, 32, 64), (370, 16, 64), (371, 16, 32), (389, 4, 64), (390, 4, 32), (393, 4, 16), (421, 4, 4), (527, 2, 64), (528, 2, 32), (530, 2, 16), (546, 2, 4)],
   [(373, 16, 2048), (391, 4, 2048), (395, 4, 16), (422, 4, 4), (529, 2, 2048), (531, 2, 16), (547, 2, 4)],
   [(373, 32, 1024), (394, 4, 1024), (396, 4, 32), (424, 4, 4), (531, 2, 1024), (532, 2, 32), (549, 2, 4)],
   [(373, 64, 512), (395, 4, 512), (397, 4, 64), (425, 4, 4), (532, 2, 512), (533, 2, 64), (550, 2, 4)],
   [(373, 128, 256), (396, 4, 256), (397, 4, 128), (426, 4, 4), (533, 2, 256), (534, 2, 128), (551, 2, 4)],
   [(398, 4, 32768), (427, 4, 4), (535, 2, 32768), (552, 2, 4)],
   [(376, 8, 32), (378, 8, 8), (400, 4, 32), (402, 4, 8), (440, 4, 4), (537, 2, 32), (538, 2, 8), (569, 2, 4)],
   [(376, 16, 16), (377, 8, 16), (380, 8, 8), (401, 4, 16), (404, 4, 8), (442, 4, 4), (538, 2, 16), (540, 2, 8), (570, 2, 4)],
   [(379, 8, 256), (384, 8, 8), (403, 4, 256), (406, 4, 8), (443, 4, 4), (539, 2, 256), (541, 2, 8), (571, 2, 4)],
   [(379, 16, 128), (382, 8, 128), (385, 8, 16), (390, 8, 8), (405, 4, 128), (407, 4, 16), (411, 4, 8), (447, 4, 4), (541, 2, 128), (542, 2, 16), (545, 2, 8), (572, 2, 4)],
   [(379, 32, 64), (383, 8, 64), (384, 8, 32), (393, 8, 8), (406, 4, 64), (407, 4, 32), (414, 4, 8), (448, 4, 4), (542, 2, 64), (543, 2, 32), (546, 2, 8), (573, 2, 4)],
   [(386, 8, 2048), (395, 8, 8), (408, 4, 2048), (415, 4, 8), (449, 4, 4), (544, 2, 2048), (547, 2, 8), (574, 2, 4)],
   [(382, 16, 64), (384, 16, 16), (388, 8, 64), (390, 8, 16), (410, 4, 64), (412, 4, 16), (421, 4, 8), (455, 4, 4), (545, 2, 64), (546, 2, 16), (553, 2, 8), (575, 2, 4)],
   [(382, 32, 32), (383, 16, 32), (389, 8, 32), (392, 8, 16), (411, 4, 32), (414, 4, 16), (423, 4, 8), (456, 4, 4), (546, 2, 32), (548, 2, 16), (554, 2, 8), (576, 2, 4)],
   [(386, 16, 1024), (391, 8, 1024), (396, 8, 16), (413, 4, 1024), (416, 4, 16), (424, 4, 8), (457, 4, 4), (547, 2, 1024), (549, 2, 16), (555, 2, 8), (577, 2, 4)],
   [(386, 32, 512), (394, 8, 512), (397, 8, 32), (415, 4, 512), (417, 4, 32), (428, 4, 8), (458, 4, 4), (549, 2, 512), (550, 2, 32), (556, 2, 8), (578, 2, 4)]]

def c22T6 : List (List (ℕ × ℕ × ℕ)) :=
  [[(386, 64, 256), (395, 8, 256), (397, 8, 64), (416, 4, 256), (418, 4, 64), (429, 4, 8), (459, 4, 4), (550, 2, 256), (551, 2, 64), (557, 2, 8), (579, 2, 4)],
   [(386, 128, 128), (396, 8, 128), (417, 4, 128), (430, 4, 8), (460, 4, 4), (551, 2, 128), (558, 2, 8), (580, 2, 4)],
   [(398, 8, 16384), (419, 4, 16384), (431, 4, 8), (461, 4, 4), (552, 2, 16384), (559, 2, 8), (581, 2, 4)],
   [(388, 16, 32), (389, 16, 16), (420, 4, 32), (421, 4, 16), (471, 4, 4), (553, 2, 32), (554, 2, 16), (582, 2, 4)],
   [(391, 16, 512), (397, 16, 16), (422, 4, 512), (425, 4, 16), (472, 4, 4), (555, 2, 512), (556, 2, 16), (583, 2, 4)],
   [(391, 32, 256), (394, 16, 256), (397, 16, 32), (424, 4, 256), (426, 4, 32), (429, 4, 16), (473, 4, 4), (556, 2, 256), (557, 2, 32), (560, 2, 16), (584, 2, 4)],
   [(391, 64, 128), (395, 16, 128), (396, 16, 64), (425, 4, 128), (426, 4, 64), (432, 4, 16), (474, 4, 4), (557, 2, 128), (558, 2, 64), (561, 2, 16), (585, 2, 4)],
   [(398, 16, 8192), (427, 4, 8192), (433, 4, 16), (475, 4, 4), (559, 2, 8192), (562, 2, 16), (586, 2, 4)],
   [(394, 32, 128), (396, 32, 32), (428, 4, 128), (430, 4, 32), (476, 4, 4), (560, 2, 128), (561, 2, 32), (587, 2, 4)],
   [(394, 64, 64), (395, 32, 64), (429, 4, 64), (432, 4, 32), (477, 4, 4), (561, 2, 64), (563, 2, 32), (588, 2, 4)],
   [(398, 32, 4096), (431, 4, 4096), (434, 4, 32), (478, 4, 4), (562, 2, 4096), (564, 2, 32), (589, 2, 4)],
   [(398, 64, 2048), (433, 4, 2048), (435, 4, 64), (479, 4, 4), (564, 2, 2048), (565, 2, 64), (590, 2, 4)],
   [(398, 128, 1024), (434, 4, 1024), (436, 4, 128), (480, 4, 4), (565, 2, 1024), (566, 2, 128), (591, 2, 4)],
   [(398, 256, 512), (435, 4, 512), (436, 4, 256), (481, 4, 4), (566, 2, 512), (567, 2, 256), (592, 2, 4)],
   [(437, 4, 131072), (482, 4, 4), (568, 2, 131072), (593, 2, 4)],
   [(400, 8, 16), (401, 8, 8), (439, 4, 16), (440, 4, 8), (569, 2, 16), (570, 2, 8), (618, 2, 4)],
   [(403, 8, 128), (407, 8, 8), (441, 4, 128), (444, 4, 8), (571, 2, 128), (572, 2, 8), (619, 2, 4)],
   [(403, 16, 64), (405, 8, 64), (407, 8, 16), (412, 8, 8), (443, 4, 64), (445, 4, 16), (448, 4, 8), (572, 2, 64), (573, 2, 16), (575, 2, 8), (620, 2, 4)],
   [(403, 32, 32), (406, 8, 32), (414, 8, 8), (444, 4, 32), (450, 4, 8), (573, 2, 32), (576, 2, 8), (621, 2, 4)],
   [(408, 8, 1024), (416, 8, 8), (446, 4, 1024), (451, 4, 8), (574, 2, 1024), (577, 2, 8), (622, 2, 4)],
   [(405, 16, 32), (406, 16, 16), (410, 8, 32), (411, 8, 16), (421, 8, 8), (447, 4, 32), (448, 4, 16), (456, 4, 8), (575, 2, 32), (576, 2, 16), (582, 2, 8), (623, 2, 4)],
   [(408, 16, 512), (413, 8, 512), (417, 8, 16), (425, 8, 8), (449, 4, 512), (452, 4, 16), (458, 4, 8), (577, 2, 512), (578, 2, 16), (583, 2, 8), (624, 2, 4)],
   [(408, 32, 256), (415, 8, 256), (418, 8, 32), (429, 8, 8), (451, 4, 256), (453, 4, 32), (462, 4, 8), (578, 2, 256), (579, 2, 32), (584, 2, 8), (625, 2, 4)],
   [(408, 64, 128), (416, 8, 128), (417, 8, 64), (432, 8, 8), (452, 4, 128), (453, 4, 64), (463, 4, 8), (579, 2, 128), (580, 2, 64), (585, 2, 8), (626, 2, 4)],
   [(419, 8, 8192), (433, 8, 8), (454, 4, 8192), (464, 4, 8), (581, 2, 8192), (586, 2, 8), (627, 2, 4)],
   [(410, 16, 16), (420, 8, 16), (455, 4, 16), (471, 4, 8), (582, 2, 16), (594, 2, 8), (628, 2, 4)],
   [(413, 16, 256), (418, 16, 16), (422, 8, 256), (426, 8, 16), (457, 4, 256), (459, 4, 16), (473, 4, 8), (583, 2, 256), (584, 2, 16), (595, 2, 8), (629, 2, 4)],
   [(413, 32, 128), (415, 16, 128), (417, 16, 32), (424, 8, 128), (426, 8, 32), (430, 8, 16), (458, 4, 128), (460, 4, 32), (463, 4, 16), (476, 4, 8), (584, 2, 128), (585, 2, 32), (587, 2, 16), (596, 2, 8), (630, 2, 4)],
   [(413, 64, 64), (416, 16, 64), (425, 8, 64), (432, 8, 16), (459, 4, 64), (465, 4, 16), (477, 4, 8), (585, 2, 64), (588, 2, 16), (597, 2, 8), (631, 2, 4)],
   [(419, 16, 4096), (427, 8, 4096), (434, 8, 16), (461, 4, 4096), (466, 4, 16), (478, 4, 8), (586, 2, 4096), (589, 2, 16), (598, 2, 8), (632, 2, 4)],
   [(415, 32, 64), (416, 32, 32), (428, 8, 64), (429, 8, 32), (462, 4, 64), (463, 4, 32), (483, 4, 8), (587, 2, 64), (588, 2, 32), (599, 2, 8), (633, 2, 4)],
   [(419, 32, 2048), (431, 8, 2048), (435, 8, 32), (464, 4, 2048), (467, 4, 32), (484, 4, 8), (589, 2, 2048), (590, 2, 32), (600, 2, 8), (634, 2, 4)],
   [(419, 64, 1024), (433, 8, 1024), (436, 8, 64), (466, 4, 1024), (468, 4, 64), (485, 4, 8), (590, 2, 1024), (591, 2, 64), (601, 2, 8), (635, 2, 4)],
   [(419, 128, 512), (434, 8, 512), (436, 8, 128), (467, 4, 512), (469, 4, 128), (486, 4, 8), (591, 2, 512), (592, 2, 128), (602, 2, 8), (636, 2, 4)],
   [(419, 256, 256), (435, 8, 256), (468, 4, 256), (487, 4, 8), (592, 2, 256), (603, 2, 8), (637, 2, 4)],
   [(437, 8, 65536), (470, 4, 65536), (488, 4, 8), (593, 2, 65536), (604, 2, 8), (638, 2, 4)],
   [(422, 16, 128), (426, 16, 16), (472, 4, 128), (474, 4, 16), (595, 2, 128), (596, 2, 16), (639, 2, 4)],
   [(422, 32, 64), (424, 16, 64), (425, 16, 32), (429, 16, 16), (473, 4, 64), (474, 4, 32), (477, 4, 16), (596, 2, 64), (597, 2, 32), (599, 2, 16), (640, 2, 4)],
   [(427, 16, 2048), (435, 16, 16), (475, 4, 2048), (479, 4, 16), (598, 2, 2048), (600, 2, 16), (641, 2, 4)],
   [(424, 32, 32), (428, 16, 32), (476, 4, 32), (483, 4, 16), (599, 2, 32), (605, 2, 16), (642, 2, 4)],
   [(427, 32, 1024), (431, 16, 1024), (436, 16, 32), (478, 4, 1024), (480, 4, 32), (485, 4, 16), (600, 2, 1024), (601, 2, 32), (606, 2, 16), (643, 2, 4)],
   [(427, 64, 512), (433, 16, 512), (436, 16, 64), (479, 4, 512), (481, 4, 64), (489, 4, 16), (601, 2, 512), (602, 2, 64), (607, 2, 16), (644, 2, 4)],
   [(427, 128, 256), (434, 16, 256), (435, 16, 128), (480, 4, 256), (481, 4, 128), (490, 4, 16), (602, 2, 256), (603, 2, 128), (608, 2, 16), (645, 2, 4)],
   [(437, 16, 32768), (482, 4, 32768), (491, 4, 16), (604, 2, 32768), (609, 2, 16), (646, 2, 4)],
   [(431, 32, 512), (436, 32, 32), (484, 4, 512), (486, 4, 32), (606, 2, 512), (607, 2, 32), (647, 2, 4)],
   [(431, 64, 256), (433, 32, 256), (435, 32, 64), (485, 4, 256), (487, 4, 64), (490, 4, 32), (607, 2, 256), (608, 2, 64), (610, 2, 32), (648, 2, 4)],
   [(431, 128, 128), (434, 32, 128), (486, 4, 128), (492, 4, 32), (608, 2, 128), (611, 2, 32), (649, 2, 4)],
   [(437, 32, 16384), (488, 4, 16384), (493, 4, 32), (609, 2, 16384), (612, 2, 32), (650, 2, 4)],
   [(433, 64, 128), (434, 64, 64), (489, 4, 128), (490, 4, 64), (610, 2, 128), (611, 2, 64), (651, 2, 4)],
   [(437, 64, 8192), (491, 4, 8192), (494, 4, 64), (612, 2, 8192), (613, 2, 64), (652, 2, 4)],
   [(437, 128, 4096), (493, 4, 4096), (495, 4, 128), (613, 2, 4096), (614, 2, 128), (653, 2, 4)],
   [(437, 256, 2048), (494, 4, 2048), (496, 4, 256), (614, 2, 2048), (615, 2, 256), (654, 2, 4)],
   [(437, 512, 1024), (495, 4, 1024), (496, 4, 512), (615, 2, 1024), (616, 2, 512), (655, 2, 4)],
   [(497, 4, 524288), (617, 2, 524288), (656, 2, 4)],
   [(439, 8, 8), (618, 2, 8)],
   [(441, 8, 64), (445, 8, 8), (619, 2, 64), (620, 2, 8)],
   [(441, 16, 32), (443, 8, 32), (444, 8, 16), (448, 8, 8), (620, 2, 32), (621, 2, 16), (623, 2, 8)],
   [(446, 8, 512), (452, 8, 8), (622, 2, 512), (624, 2, 8)],
   [(443, 16, 16), (447, 8, 16), (455, 8, 8), (623, 2, 16), (628, 2, 8)],
   [(446, 16, 256), (449, 8, 256), (453, 8, 16), (459, 8, 8), (624, 2, 256), (625, 2, 16), (629, 2, 8)],
   [(446, 32, 128), (451, 8, 128), (453, 8, 32), (463, 8, 8), (625, 2, 128), (626, 2, 32), (630, 2, 8)],
   [(446, 64, 64), (452, 8, 64), (465, 8, 8), (626, 2, 64), (631, 2, 8)],
   [(454, 8, 4096), (466, 8, 8), (627, 2, 4096), (632, 2, 8)],
   [(449, 16, 128), (453, 16, 16), (457, 8, 128), (460, 8, 16), (474, 8, 8), (629, 2, 128), (630, 2, 16), (639, 2, 8)]]

def c22T7 : List (List (ℕ × ℕ × ℕ)) :=
  [[(449, 32, 64), (451, 16, 64), (452, 16, 32), (458, 8, 64), (459, 8, 32), (463, 8, 16), (477, 8, 8), (630, 2, 64), (631, 2, 32), (633, 2, 16), (640, 2, 8)],
   [(454, 16, 2048), (461, 8, 2048), (467, 8, 16), (479, 8, 8), (632, 2, 2048), (634, 2, 16), (641, 2, 8)],
   [(451, 32, 32), (462, 8, 32), (483, 8, 8), (633, 2, 32), (642, 2, 8)],
   [(454, 32, 1024), (464, 8, 1024), (468, 8, 32), (485, 8, 8), (634, 2, 1024), (635, 2, 32), (643, 2, 8)],
   [(454, 64, 512), (466, 8, 512), (469, 8, 64), (489, 8, 8), (635, 2, 512), (636, 2, 64), (644, 2, 8)],
   [(454, 128, 256), (467, 8, 256), (468, 8, 128), (490, 8, 8), (636, 2, 256), (637, 2, 128), (645, 2, 8)],
   [(470, 8, 32768), (491, 8, 8), (638, 2, 32768), (646, 2, 8)],
   [(457, 16, 64), (459, 16, 16), (472, 8, 64), (474, 8, 16), (639, 2, 64), (640, 2, 16), (657, 2, 8)],
   [(457, 32, 32), (458, 16, 32), (462, 16, 16), (473, 8, 32), (476, 8, 16), (640, 2, 32), (642, 2, 16), (658, 2, 8)],
   [(461, 16, 1024), (468, 16, 16), (475, 8, 1024), (480, 8, 16), (641, 2, 1024), (643, 2, 16), (659, 2, 8)],
   [(461, 32, 512), (464, 16, 512), (469, 16, 32), (478, 8, 512), (481, 8, 32), (486, 8, 16), (643, 2, 512), (644, 2, 32), (647, 2, 16), (660, 2, 8)],
   [(461, 64, 256), (466, 16, 256), (468, 16, 64), (479, 8, 256), (481, 8, 64), (490, 8, 16), (644, 2, 256), (645, 2, 64), (648, 2, 16), (661, 2, 8)],
   [(461, 128, 128), (467, 16, 128), (480, 8, 128), (492, 8, 16), (645, 2, 128), (649, 2, 16), (662, 2, 8)],
   [(470, 16, 16384), (482, 8, 16384), (493, 8, 16), (646, 2, 16384), (650, 2, 16), (663, 2, 8)],
   [(464, 32, 256), (468, 32, 32), (484, 8, 256), (487, 8, 32), (647, 2, 256), (648, 2, 32), (664, 2, 8)],
   [(464, 64, 128), (466, 32, 128), (467, 32, 64), (485, 8, 128), (486, 8, 64), (490, 8, 32), (648, 2, 128), (649, 2, 64), (651, 2, 32), (665, 2, 8)],
   [(470, 32, 8192), (488, 8, 8192), (494, 8, 32), (650, 2, 8192), (652, 2, 32), (666, 2, 8)],
   [(466, 64, 64), (489, 8, 64), (651, 2, 64), (667, 2, 8)],
   [(470, 64, 4096), (491, 8, 4096), (495, 8, 64), (652, 2, 4096), (653, 2, 64), (668, 2, 8)],
   [(470, 128, 2048), (493, 8, 2048), (496, 8, 128), (653, 2, 2048), (654, 2, 128), (669, 2, 8)],
   [(470, 256, 1024), (494, 8, 1024), (496, 8, 256), (654, 2, 1024), (655, 2, 256), (670, 2, 8)],
   [(470, 512, 512), (495, 8, 512), (655, 2, 512), (671, 2, 8)],
   [(497, 8, 262144), (656, 2, 262144), (672, 2, 8)],
   [(472, 16, 32), (473, 16, 16), (657, 2, 32), (658, 2, 16)],
   [(475, 16, 512), (481, 16, 16), (659, 2, 512), (660, 2, 16)],
   [(475, 32, 256), (478, 16, 256), (481, 16, 32), (487, 16, 16), (660, 2, 256), (661, 2, 32), (664, 2, 16)],
   [(475, 64, 128), (479, 16, 128), (480, 16, 64), (490, 16, 16), (661, 2, 128), (662, 2, 64), (665, 2, 16)],
   [(482, 16, 8192), (494, 16, 16), (663, 2, 8192), (666, 2, 16)],
   [(478, 32, 128), (480, 32, 32), (484, 16, 128), (486, 16, 32), (664, 2, 128), (665, 2, 32), (673, 2, 16)],
   [(478, 64, 64), (479, 32, 64), (485, 16, 64), (489, 16, 32), (665, 2, 64), (667, 2, 32), (674, 2, 16)],
   [(482, 32, 4096), (488, 16, 4096), (495, 16, 32), (666, 2, 4096), (668, 2, 32), (675, 2, 16)],
   [(482, 64, 2048), (491, 16, 2048), (496, 16, 64), (668, 2, 2048), (669, 2, 64), (676, 2, 16)],
   [(482, 128, 1024), (493, 16, 1024), (496, 16, 128), (669, 2, 1024), (670, 2, 128), (677, 2, 16)],
   [(482, 256, 512), (494, 16, 512), (495, 16, 256), (670, 2, 512), (671, 2, 256), (678, 2, 16)],
   [(497, 16, 131072), (672, 2, 131072), (679, 2, 16)],
   [(484, 32, 64), (485, 32, 32), (673, 2, 64), (674, 2, 32)],
   [(488, 32, 2048), (496, 32, 32), (675, 2, 2048), (676, 2, 32)],
   [(488, 64, 1024), (491, 32, 1024), (496, 32, 64), (676, 2, 1024), (677, 2, 64), (680, 2, 32)],
   [(488, 128, 512), (493, 32, 512), (495, 32, 128), (677, 2, 512), (678, 2, 128), (681, 2, 32)],
   [(488, 256, 256), (494, 32, 256), (678, 2, 256), (682, 2, 32)],
   [(497, 32, 65536), (679, 2, 65536), (683, 2, 32)],
   [(491, 64, 512), (495, 64, 64), (680, 2, 512), (681, 2, 64)],
   [(491, 128, 256), (493, 64, 256), (494, 64, 128), (681, 2, 256), (682, 2, 128), (684, 2, 64)],
   [(497, 64, 32768), (683, 2, 32768), (685, 2, 64)],
   [(493, 128, 128), (684, 2, 128)],
   [(497, 128, 16384), (685, 2, 16384), (686, 2, 128)],
   [(497, 256, 8192), (686, 2, 8192), (687, 2, 256)],
   [(497, 512, 4096), (687, 2, 4096), (688, 2, 512)],
   [(497, 1024, 2048), (688, 2, 2048), (689, 2, 1024)],
   [(690, 2, 2097152)],
   [(499, 8, 8), (503, 4, 8), (515, 4, 4)],
   [(500, 8, 64), (501, 8, 8), (505, 4, 64), (507, 4, 8), (517, 4, 4)],
   [(502, 8, 512), (508, 4, 512), (511, 4, 8), (521, 4, 4)],
   [(502, 64, 64), (512, 4, 64), (528, 4, 4)],
   [(514, 4, 4096), (529, 4, 4)],
   [(505, 8, 32), (507, 8, 8), (516, 4, 32), (518, 4, 8), (538, 4, 4)],
   [(505, 16, 16), (506, 8, 16), (509, 8, 8), (517, 4, 16), (520, 4, 8), (540, 4, 4)],
   [(508, 8, 256), (512, 8, 8), (519, 4, 256), (522, 4, 8), (541, 4, 4)],
   [(508, 16, 128), (510, 8, 128), (513, 8, 16), (521, 4, 128), (523, 4, 16), (527, 4, 8), (545, 4, 4)],
   [(508, 32, 64), (511, 8, 64), (512, 8, 32), (522, 4, 64), (523, 4, 32), (530, 4, 8), (546, 4, 4)],
   [(514, 8, 2048), (524, 4, 2048), (531, 4, 8), (547, 4, 4)],
   [(510, 16, 64), (512, 16, 16), (526, 4, 64), (528, 4, 16), (553, 4, 4)],
   [(514, 16, 1024), (529, 4, 1024), (532, 4, 16), (555, 4, 4)],
   [(514, 32, 512), (531, 4, 512), (533, 4, 32), (556, 4, 4)]]

def c22T8 : List (List (ℕ × ℕ × ℕ)) :=
  [[(514, 64, 256), (532, 4, 256), (534, 4, 64), (557, 4, 4)],
   [(514, 128, 128), (533, 4, 128), (558, 4, 4)],
   [(535, 4, 16384), (559, 4, 4)],
   [(516, 8, 16), (517, 8, 8), (537, 4, 16), (538, 4, 8), (570, 4, 4)],
   [(519, 8, 128), (523, 8, 8), (539, 4, 128), (542, 4, 8), (572, 4, 4)],
   [(519, 16, 64), (521, 8, 64), (523, 8, 16), (528, 8, 8), (541, 4, 64), (543, 4, 16), (546, 4, 8), (575, 4, 4)],
   [(519, 32, 32), (522, 8, 32), (530, 8, 8), (542, 4, 32), (548, 4, 8), (576, 4, 4)],
   [(524, 8, 1024), (532, 8, 8), (544, 4, 1024), (549, 4, 8), (577, 4, 4)],
   [(521, 16, 32), (522, 16, 16), (526, 8, 32), (527, 8, 16), (545, 4, 32), (546, 4, 16), (554, 4, 8), (582, 4, 4)],
   [(524, 16, 512), (529, 8, 512), (533, 8, 16), (547, 4, 512), (550, 4, 16), (556, 4, 8), (583, 4, 4)],
   [(524, 32, 256), (531, 8, 256), (534, 8, 32), (549, 4, 256), (551, 4, 32), (560, 4, 8), (584, 4, 4)],
   [(524, 64, 128), (532, 8, 128), (533, 8, 64), (550, 4, 128), (551, 4, 64), (561, 4, 8), (585, 4, 4)],
   [(535, 8, 8192), (552, 4, 8192), (562, 4, 8), (586, 4, 4)],
   [(526, 16, 16), (553, 4, 16), (594, 4, 4)],
   [(529, 16, 256), (534, 16, 16), (555, 4, 256), (557, 4, 16), (595, 4, 4)],
   [(529, 32, 128), (531, 16, 128), (533, 16, 32), (556, 4, 128), (558, 4, 32), (561, 4, 16), (596, 4, 4)],
   [(529, 64, 64), (532, 16, 64), (557, 4, 64), (563, 4, 16), (597, 4, 4)],
   [(535, 16, 4096), (559, 4, 4096), (564, 4, 16), (598, 4, 4)],
   [(531, 32, 64), (532, 32, 32), (560, 4, 64), (561, 4, 32), (599, 4, 4)],
   [(535, 32, 2048), (562, 4, 2048), (565, 4, 32), (600, 4, 4)],
   [(535, 64, 1024), (564, 4, 1024), (566, 4, 64), (601, 4, 4)],
   [(535, 128, 512), (565, 4, 512), (567, 4, 128), (602, 4, 4)],
   [(535, 256, 256), (566, 4, 256), (603, 4, 4)],
   [(568, 4, 65536), (604, 4, 4)],
   [(537, 8, 8), (569, 4, 8), (618, 4, 4)],
   [(539, 8, 64), (543, 8, 8), (571, 4, 64), (573, 4, 8), (620, 4, 4)],
   [(539, 16, 32), (541, 8, 32), (542, 8, 16), (546, 8, 8), (572, 4, 32), (573, 4, 16), (576, 4, 8), (623, 4, 4)],
   [(544, 8, 512), (550, 8, 8), (574, 4, 512), (578, 4, 8), (624, 4, 4)],
   [(541, 16, 16), (545, 8, 16), (553, 8, 8), (575, 4, 16), (582, 4, 8), (628, 4, 4)],
   [(544, 16, 256), (547, 8, 256), (551, 8, 16), (557, 8, 8), (577, 4, 256), (579, 4, 16), (584, 4, 8), (629, 4, 4)],
   [(544, 32, 128), (549, 8, 128), (551, 8, 32), (561, 8, 8), (578, 4, 128), (580, 4, 32), (587, 4, 8), (630, 4, 4)],
   [(544, 64, 64), (550, 8, 64), (563, 8, 8), (579, 4, 64), (588, 4, 8), (631, 4, 4)],
   [(552, 8, 4096), (564, 8, 8), (581, 4, 4096), (589, 4, 8), (632, 4, 4)],
   [(547, 16, 128), (551, 16, 16), (555, 8, 128), (558, 8, 16), (583, 4, 128), (585, 4, 16), (596, 4, 8), (639, 4, 4)],
   [(547, 32, 64), (549, 16, 64), (550, 16, 32), (556, 8, 64), (557, 8, 32), (561, 8, 16), (584, 4, 64), (585, 4, 32), (588, 4, 16), (599, 4, 8), (640, 4, 4)],
   [(552, 16, 2048), (559, 8, 2048), (565, 8, 16), (586, 4, 2048), (590, 4, 16), (600, 4, 8), (641, 4, 4)],
   [(549, 32, 32), (560, 8, 32), (587, 4, 32), (605, 4, 8), (642, 4, 4)],
   [(552, 32, 1024), (562, 8, 1024), (566, 8, 32), (589, 4, 1024), (591, 4, 32), (606, 4, 8), (643, 4, 4)],
   [(552, 64, 512), (564, 8, 512), (567, 8, 64), (590, 4, 512), (592, 4, 64), (607, 4, 8), (644, 4, 4)],
   [(552, 128, 256), (565, 8, 256), (566, 8, 128), (591, 4, 256), (592, 4, 128), (608, 4, 8), (645, 4, 4)],
   [(568, 8, 32768), (593, 4, 32768), (609, 4, 8), (646, 4, 4)],
   [(555, 16, 64), (557, 16, 16), (595, 4, 64), (597, 4, 16), (657, 4, 4)],
   [(555, 32, 32), (556, 16, 32), (560, 16, 16), (596, 4, 32), (599, 4, 16), (658, 4, 4)],
   [(559, 16, 1024), (566, 16, 16), (598, 4, 1024), (601, 4, 16), (659, 4, 4)],
   [(559, 32, 512), (562, 16, 512), (567, 16, 32), (600, 4, 512), (602, 4, 32), (607, 4, 16), (660, 4, 4)],
   [(559, 64, 256), (564, 16, 256), (566, 16, 64), (601, 4, 256), (603, 4, 64), (610, 4, 16), (661, 4, 4)],
   [(559, 128, 128), (565, 16, 128), (602, 4, 128), (611, 4, 16), (662, 4, 4)],
   [(568, 16, 16384), (604, 4, 16384), (612, 4, 16), (663, 4, 4)],
   [(562, 32, 256), (566, 32, 32), (606, 4, 256), (608, 4, 32), (664, 4, 4)],
   [(562, 64, 128), (564, 32, 128), (565, 32, 64), (607, 4, 128), (608, 4, 64), (611, 4, 32), (665, 4, 4)],
   [(568, 32, 8192), (609, 4, 8192), (613, 4, 32), (666, 4, 4)],
   [(564, 64, 64), (610, 4, 64), (667, 4, 4)],
   [(568, 64, 4096), (612, 4, 4096), (614, 4, 64), (668, 4, 4)],
   [(568, 128, 2048), (613, 4, 2048), (615, 4, 128), (669, 4, 4)],
   [(568, 256, 1024), (614, 4, 1024), (616, 4, 256), (670, 4, 4)],
   [(568, 512, 512), (615, 4, 512), (671, 4, 4)],
   [(617, 4, 262144), (672, 4, 4)],
   [(571, 8, 32), (573, 8, 8), (619, 4, 32), (621, 4, 8)],
   [(571, 16, 16), (572, 8, 16), (575, 8, 8), (620, 4, 16), (623, 4, 8)],
   [(574, 8, 256), (579, 8, 8), (622, 4, 256), (625, 4, 8)],
   [(574, 16, 128), (577, 8, 128), (580, 8, 16), (585, 8, 8), (624, 4, 128), (626, 4, 16), (630, 4, 8)],
   [(574, 32, 64), (578, 8, 64), (579, 8, 32), (588, 8, 8), (625, 4, 64), (626, 4, 32), (633, 4, 8)],
   [(581, 8, 2048), (590, 8, 8), (627, 4, 2048), (634, 4, 8)],
   [(577, 16, 64), (579, 16, 16), (583, 8, 64), (585, 8, 16), (597, 8, 8), (629, 4, 64), (631, 4, 16), (640, 4, 8)]]

def c22T9 : List (List (ℕ × ℕ × ℕ)) :=
  [[(577, 32, 32), (578, 16, 32), (584, 8, 32), (587, 8, 16), (599, 8, 8), (630, 4, 32), (633, 4, 16), (642, 4, 8)],
   [(581, 16, 1024), (586, 8, 1024), (591, 8, 16), (601, 8, 8), (632, 4, 1024), (635, 4, 16), (643, 4, 8)],
   [(581, 32, 512), (589, 8, 512), (592, 8, 32), (607, 8, 8), (634, 4, 512), (636, 4, 32), (647, 4, 8)],
   [(581, 64, 256), (590, 8, 256), (592, 8, 64), (610, 8, 8), (635, 4, 256), (637, 4, 64), (648, 4, 8)],
   [(581, 128, 128), (591, 8, 128), (611, 8, 8), (636, 4, 128), (649, 4, 8)],
   [(593, 8, 16384), (612, 8, 8), (638, 4, 16384), (650, 4, 8)],
   [(583, 16, 32), (584, 16, 16), (595, 8, 32), (596, 8, 16), (639, 4, 32), (640, 4, 16), (658, 4, 8)],
   [(586, 16, 512), (592, 16, 16), (598, 8, 512), (602, 8, 16), (641, 4, 512), (644, 4, 16), (660, 4, 8)],
   [(586, 32, 256), (589, 16, 256), (592, 16, 32), (600, 8, 256), (603, 8, 32), (608, 8, 16), (643, 4, 256), (645, 4, 32), (648, 4, 16), (664, 4, 8)],
   [(586, 64, 128), (590, 16, 128), (591, 16, 64), (601, 8, 128), (602, 8, 64), (611, 8, 16), (644, 4, 128), (645, 4, 64), (651, 4, 16), (665, 4, 8)],
   [(593, 16, 8192), (604, 8, 8192), (613, 8, 16), (646, 4, 8192), (652, 4, 16), (666, 4, 8)],
   [(589, 32, 128), (591, 32, 32), (606, 8, 128), (608, 8, 32), (647, 4, 128), (649, 4, 32), (673, 4, 8)],
   [(589, 64, 64), (590, 32, 64), (607, 8, 64), (610, 8, 32), (648, 4, 64), (651, 4, 32), (674, 4, 8)],
   [(593, 32, 4096), (609, 8, 4096), (614, 8, 32), (650, 4, 4096), (653, 4, 32), (675, 4, 8)],
   [(593, 64, 2048), (612, 8, 2048), (615, 8, 64), (652, 4, 2048), (654, 4, 64), (676, 4, 8)],
   [(593, 128, 1024), (613, 8, 1024), (616, 8, 128), (653, 4, 1024), (655, 4, 128), (677, 4, 8)],
   [(593, 256, 512), (614, 8, 512), (615, 8, 256), (654, 4, 512), (655, 4, 256), (678, 4, 8)],
   [(617, 8, 131072), (656, 4, 131072), (679, 4, 8)],
   [(595, 16, 16), (657, 4, 16)],
   [(598, 16, 256), (603, 16, 16), (659, 4, 256), (661, 4, 16)],
   [(598, 32, 128), (600, 16, 128), (602, 16, 32), (608, 16, 16), (660, 4, 128), (662, 4, 32), (665, 4, 16)],
   [(598, 64, 64), (601, 16, 64), (610, 16, 16), (661, 4, 64), (667, 4, 16)],
   [(604, 16, 4096), (614, 16, 16), (663, 4, 4096), (668, 4, 16)],
   [(600, 32, 64), (601, 32, 32), (606, 16, 64), (607, 16, 32), (664, 4, 64), (665, 4, 32), (674, 4, 16)],
   [(604, 32, 2048), (609, 16, 2048), (615, 16, 32), (666, 4, 2048), (669, 4, 32), (676, 4, 16)],
   [(604, 64, 1024), (612, 16, 1024), (616, 16, 64), (668, 4, 1024), (670, 4, 64), (680, 4, 16)],
   [(604, 128, 512), (613, 16, 512), (615, 16, 128), (669, 4, 512), (671, 4, 128), (681, 4, 16)],
   [(604, 256, 256), (614, 16, 256), (670, 4, 256), (682, 4, 16)],
   [(617, 16, 65536), (672, 4, 65536), (683, 4, 16)],
   [(606, 32, 32), (673, 4, 32)],
   [(609, 32, 1024), (616, 32, 32), (675, 4, 1024), (677, 4, 32)],
   [(609, 64, 512), (612, 32, 512), (615, 32, 64), (676, 4, 512), (678, 4, 64), (681, 4, 32)],
   [(609, 128, 256), (613, 32, 256), (614, 32, 128), (677, 4, 256), (678, 4, 128), (684, 4, 32)],
   [(617, 32, 32768), (679, 4, 32768), (685, 4, 32)],
   [(612, 64, 256), (614, 64, 64), (680, 4, 256), (682, 4, 64)],
   [(612, 128, 128), (613, 64, 128), (681, 4, 128), (684, 4, 64)],
   [(617, 64, 16384), (683, 4, 16384), (686, 4, 64)],
   [(617, 128, 8192), (685, 4, 8192), (687, 4, 128)],
   [(617, 256, 4096), (686, 4, 4096), (688, 4, 256)],
   [(617, 512, 2048), (687, 4, 2048), (689, 4, 512)],
   [(617, 1024, 1024), (688, 4, 1024)],
   [(690, 4, 1048576)],
   [(619, 8, 16), (620, 8, 8)],
   [(622, 8, 128), (626, 8, 8)],
   [(622, 16, 64), (624, 8, 64), (626, 8, 16), (631, 8, 8)],
   [(622, 32, 32), (625, 8, 32), (633, 8, 8)],
   [(627, 8, 1024), (635, 8, 8)],
   [(624, 16, 32), (625, 16, 16), (629, 8, 32), (630, 8, 16), (640, 8, 8)],
   [(627, 16, 512), (632, 8, 512), (636, 8, 16), (644, 8, 8)],
   [(627, 32, 256), (634, 8, 256), (637, 8, 32), (648, 8, 8)],
   [(627, 64, 128), (635, 8, 128), (636, 8, 64), (651, 8, 8)],
   [(638, 8, 8192), (652, 8, 8)],
   [(629, 16, 16), (639, 8, 16), (657, 8, 8)],
   [(632, 16, 256), (637, 16, 16), (641, 8, 256), (645, 8, 16), (661, 8, 8)],
   [(632, 32, 128), (634, 16, 128), (636, 16, 32), (643, 8, 128), (645, 8, 32), (649, 8, 16), (665, 8, 8)],
   [(632, 64, 64), (635, 16, 64), (644, 8, 64), (651, 8, 16), (667, 8, 8)],
   [(638, 16, 4096), (646, 8, 4096), (653, 8, 16), (668, 8, 8)],
   [(634, 32, 64), (635, 32, 32), (647, 8, 64), (648, 8, 32), (674, 8, 8)],
   [(638, 32, 2048), (650, 8, 2048), (654, 8, 32), (676, 8, 8)],
   [(638, 64, 1024), (652, 8, 1024), (655, 8, 64), (680, 8, 8)],
   [(638, 128, 512), (653, 8, 512), (655, 8, 128), (681, 8, 8)],
   [(638, 256, 256), (654, 8, 256), (682, 8, 8)],
   [(656, 8, 65536), (683, 8, 8)],
   [(641, 16, 128), (645, 16, 16), (659, 8, 128), (662, 8, 16)]]

def c22T10 : List (List (ℕ × ℕ × ℕ)) :=
  [[(641, 32, 64), (643, 16, 64), (644, 16, 32), (648, 16, 16), (660, 8, 64), (661, 8, 32), (665, 8, 16)],
   [(646, 16, 2048), (654, 16, 16), (663, 8, 2048), (669, 8, 16)],
   [(643, 32, 32), (647, 16, 32), (664, 8, 32), (673, 8, 16)],
   [(646, 32, 1024), (650, 16, 1024), (655, 16, 32), (666, 8, 1024), (670, 8, 32), (677, 8, 16)],
   [(646, 64, 512), (652, 16, 512), (655, 16, 64), (668, 8, 512), (671, 8, 64), (681, 8, 16)],
   [(646, 128, 256), (653, 16, 256), (654, 16, 128), (669, 8, 256), (670, 8, 128), (684, 8, 16)],
   [(656, 16, 32768), (672, 8, 32768), (685, 8, 16)],
   [(650, 32, 512), (655, 32, 32), (675, 8, 512), (678, 8, 32)],
   [(650, 64, 256), (652, 32, 256), (654, 32, 64), (676, 8, 256), (678, 8, 64), (682, 8, 32)],
   [(650, 128, 128), (653, 32, 128), (677, 8, 128), (684, 8, 32)],
   [(656, 32, 16384), (679, 8, 16384), (686, 8, 32)],
   [(652, 64, 128), (653, 64, 64), (680, 8, 128), (681, 8, 64)],
   [(656, 64, 8192), (683, 8, 8192), (687, 8, 64)],
   [(656, 128, 4096), (685, 8, 4096), (688, 8, 128)],
   [(656, 256, 2048), (686, 8, 2048), (689, 8, 256)],
   [(656, 512, 1024), (687, 8, 1024), (688, 8, 512)],
   [(690, 8, 524288)],
   [(659, 16, 64), (661, 16, 16)],
   [(659, 32, 32), (660, 16, 32), (664, 16, 16)],
   [(663, 16, 1024), (670, 16, 16)],
   [(663, 32, 512), (666, 16, 512), (671, 16, 32), (678, 16, 16)],
   [(663, 64, 256), (668, 16, 256), (670, 16, 64), (682, 16, 16)],
   [(663, 128, 128), (669, 16, 128), (684, 16, 16)],
   [(672, 16, 16384), (686, 16, 16)],
   [(666, 32, 256), (670, 32, 32), (675, 16, 256), (678, 16, 32)],
   [(666, 64, 128), (668, 32, 128), (669, 32, 64), (676, 16, 128), (677, 16, 64), (681, 16, 32)],
   [(672, 32, 8192), (679, 16, 8192), (687, 16, 32)],
   [(668, 64, 64), (680, 16, 64)],
   [(672, 64, 4096), (683, 16, 4096), (688, 16, 64)],
   [(672, 128, 2048), (685, 16, 2048), (689, 16, 128)],
   [(672, 256, 1024), (686, 16, 1024), (688, 16, 256)],
   [(672, 512, 512), (687, 16, 512)],
   [(690, 16, 262144)],
   [(675, 32, 128), (677, 32, 32)],
   [(675, 64, 64), (676, 32, 64), (680, 32, 32)],
   [(679, 32, 4096), (688, 32, 32)],
   [(679, 64, 2048), (683, 32, 2048), (689, 32, 64)],
   [(679, 128, 1024), (685, 32, 1024), (688, 32, 128)],
   [(679, 256, 512), (686, 32, 512), (687, 32, 256)],
   [(690, 32, 131072)],
   [(683, 64, 1024), (688, 64, 64)],
   [(683, 128, 512), (685, 64, 512), (687, 64, 128)],
   [(683, 256, 256), (686, 64, 256)],
   [(690, 64, 65536)],
   [(685, 128, 256), (686, 128, 128)],
   [(690, 128, 32768)],
   [(690, 256, 16384)],
   [(690, 512, 8192)],
   [(690, 1024, 4096)],
   [(690, 2048, 2048)],
   []]

def c22T : List (List (ℕ × ℕ × ℕ)) :=
  c22T0 ++ c22T1 ++ c22T2 ++ c22T3 ++ c22T4 ++ c22T5 ++ c22T6 ++ c22T7 ++ c22T8 ++ c22T9 ++ c22T10

def c22K0 : List ℕ :=
  [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
   0x7fffffffbfffbffef5bffdffbffbef9fffbefeaffdeb7fe7bffffff7ffefbfabfff7ffdeb7ff7df3ffabf7ffbff7ff7df3fff7dfd5ffbd6ffcf7ffefffbd6ffefbe7ff57efffdf7f57ffeb7fe7bfffdf3ffafdfff4fdc,
   0x7ebf9f499f4da5d0943f2d743e4a641f4996908ba1284d053eb77c97d265a423e9b4ba1287c94c82e422c7e5ae87c94c83e932d211742509a0a7d36974250f929905c8458fa4cb4845d1284d053e4cc82e88b15520b10,
   0x7fffdfee1ff70798c03ff9e63f63801fee1c180f318070063ffe7ec7fb870603fee0f31807ec7003860307ff3cc7ec7003fdc38301e6300e00c7fdc1e6300fd8e0070c060ff70e0c07998070063f650038c0c1a600c10,
   0x5e88914813440410802721042242001148101008210040042e904484520404026880821004484002040204e42084484002290202010420080084d101042008908004080408a4080804110040042244002080810400800,
   0x7ffffffffffffffeffbfffffbfffffbffffffeeffdff59a83fffffffffffffbbffffffdff7fffff7f7b807fffff7fffff7ffffffddffbfeb3507ffffffbfefffffefef700fffefff77ffff59a83ff7ef7ffe01f9dafc0,
   0x7fff9f5b9f5fa7d2b43f7df4be5ae49f5b9e928fa56851203eff7cb7d6e7a4a3ebf4fa5687cb5c93a4a007efbe97cb5c93eb73d251f4ad0a2407d7e9f4ad0f96b92749400fadcf4947d36851203e55c93a9801b150d00,
   0x7fffffff1fffb7fce03ffdff3ff3c61fff1edc0ff9c059803fffffe7ffc7b703fff6ff9c07fe78c3f70007ffbfe7fe78c3ffe3db81ff380b3007ffedff380ffcf187ee000fff8f6e07fdc059803ff78c3fe001f9c0f00,
   0x7e89934817442450802f21142642041348109008a10041003e914c84d2042402e8848a1004c84082240005e42284c84082690212011420082005d109142009908104480009a4084804510041002644082280011100800,
   0x7ebf9f491f4d85c0003f2d703e02401f4916000b800048003eb77c07d2458003e9b0b80007c04802c00007e5ae07c04803e922c0017000090007d36170000f80900580000fa48b0005c00048003e04802c00015000800,
   0x7fff1f0a1f570780003f79e03c02801f0a1c000f000050003efe7807c2870003eae0f00007805003800007ef3c07805003e1438001e0000a0007d5c1e0000f00a00700000f850e0007800050003c0500380001a000800,
   0x46881008104404000021210020020010081000080000400022904004020400020880800004004002000004242004004002010200010000080004110100000800800400000804080004000040002004002000010000000,
   0x7ffffffffffffffffffffdffffffffffefbeffeb31ab80003ffffffffffffffbfff7ffffffed7dfc000007ffbffffffffffdf7dffd6635700007ffefffffffdafbf800000ff7df7ff599ab80003f6fdfc0000167b6000,
   0x7fffbf7f9fffafd6f4bffdf5befbe59f6e9eb68b018900003fff7df7dfe7ada3fef5fade978c74b0000007ffbeb7df7cb3edd3d6d16031200007fdebf5bd2f18e96000000fb74f5b45818900003c674b0000016190000,
   0x7fffffffbfffbffef53ffdffbffbef1fefbefe0b31aa00003ffffff7ffefbf83fff7ffdea7ed7de0000007ffbff7ff7de3fdf7dfc16635400007ffefffbd4fdafbc000000ff7df7f0599aa00003f6fde00000167b0000,
   0x7fffffffdffff7fce63fffff3ff3f61ffbdfdc0dc14c00003fffffe7fff7f703fffeff9cc7fa5ec0000007ffffe7fe7ec3ff7bfb81b829800007fffdff398ff4bd8000000ffdefee06e14c00003fd5ec000001b950000,
   0x7e9b97489f44a4d0843f25342e42241748929009010800003e935c85d224a403e8949a1085884480000007e4a685c84482e91252012021000007d12934210b10890000000ba4494804810800002c44480000012100000,
   0x7ebf9f499f4da5d0903f2d743e4a601f4996800a212000003eb77c97d265a003e9b4ba1207494c00000007e5ae87c94c03e932d0014424000007d36974240e92980000000fa4cb4005112000003a4cc00000014500000,
   0x7fff9f5b1f5f87c0a03f7df03e52c01f5b1e000c814000003eff7ca7d6c78003ebf0f81406ca5800000007efbe07ca5803eb63c0019028000007d7e1f0280d94b00000000fad8f0006414000003655800000019100000,
   0x7fff1f6e1ff70780c03ff9e03c63801f6e1c000b018000003ffe78c7db870003fee0f018078c7000000007ff3c078c7003edc380016030000007fdc1e0300f18e00000000fb70e0005818000003c67000000016100000,
   0x4e881048114404008023210020420010481000080100000026904084120400022880801004084000000004642004084002090200010020000004510100200810800000000824080004010000002044000000010000000,
   0x7fffdfee1ff70498003ff9e62f600017ee000009300000003ffe7ec5fb800003fee0930005ec0000000007ff3cc5ec0002fdc000012600000007fdc126000bd8000000000bf7000004980000002f60000000012400000,
   0x5e88914813440410002721042240001148000008200000002e904484520000026880820004480000000004e42084480002290000010400000004d101040008900000000008a4000004100000002240000000010000000,
   0x7ffff7f01ff804e0003ffd382f800017f0000009c00000003fffdf05fc000003ff009c0005f00000000007ffa705f00002fe0000013800000007fe0138000be0000000000bf8000004e00000002f80000000013000000,
   0x7e89934017400440002f21102600001340000008800000003e914c04d0000002e800880004c00000000005e42204c00002680000011000000005d001100009800000000009a0000004400000002600000000010000000,
   0x7e9b17001f000480003f01202c00001700000009000000003e925805c0000003e000900005800000000007e02405800002e00000012000000007c00120000b00000000000b80000004800000002c00000000010000000,
   0x7eae1e001e000500003e01403800001e0000000a000000003e14700780000003c000a00007000000000007c02807000003c00000014000000007800140000e00000000000f00000005000000003800000000010000000,
   0x7ccc1c001c000600003c01803000001c0000000c000000003c186007000000038000c00006000000000007803006000003800000018000000007000180000c00000000000e00000006000000003000000000010000000,
   0x40881000100004000020010020000010000000080000000020104004000000020000800004000000000004002004000002000000010000000004000100000800000000000800000004000000002000000000000000000,
   0x7fffffffffffffffffffffffffffffffffffffeffffffff83ffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffdffffffff07fffffffffffffffffff7fffffffff7fffffff83fffffbffefc0000000,
   0x7fffbf7f9fffafd6f4bffdf5befbe59f7f9eb68fade975603fff7df7dfe7ada3fff5fade97df7cb3eda357ffbeb7df7cb3eff3d6d1f5bd2eac07ffebf5bd2fbef967db46afbfcf5b47d5e975603ee6ca3ca8d00000000,
   0x7fffffffbfffbffef53ffdffbffbef1fffbefe0ffdea7fc03ffffff7ffefbf83fff7ffdea7ff7de3ff83e7ffbff7ff7de3fff7dfc1ffbd4ff807ffefffbd4ffefbc7ff07cfffdf7d07ffea7fc03f7d503fd0f00000000,
   0x7e9b97489f44a4d0843f25342e42241748929009a10845003e935c85d224a403e8949a1085c84482640247e4a685c84482e9125201342108a007d12934210b908904c8048ba4494804d10845002a44402480800000000,
   0x7ebf9f499f4da5d0903f2d743e4a601f4996800ba1204c003eb77c97d265a003e9b4ba1207c94c02e00287e5ae87c94c03e932d0017424098007d36974240f929805c0050fa4ca4005d1204c003448002a00800000000,
   0x7fff1f6e1ff70780c03ff9e03c63801f6e1c000f018070003ffe78c7db870003fee0f018078c7003800307ff3c078c7003edc38001e0300e0007fdc1e0300f18e00700060fb70e0007818070003c60003800800000000,
   0x4e881048114404008023210020420010481000080100400026904084120400022880801004084002000204642004084002090200010020080004510100200810800400040824080004010040002040002000000000000,
   0x7ffffffffffffffffffffdffffffffffefbefffb31ab80003ffffffffffffffffff7ffffffed7dfe862c07ffbff7fffffffdf7dfff6635700007ffedffbfffdafbfd0c580ff58f6f7d99ab800037058d68ca000000000,
   0x7fffffffbfffbffef5bffdffbffbef9fefbefeab31ab00003ffffff7ffefbfabfff7ffdeb7ed7df2862807ffbff7ff7df3fdf7dfd56635600007ffedffbd6fdafbe50c500ff58f6f5599ab000037058d28c8000000000,
   0x7ffffffffffffffeff3fffffbfffff1ffffffecffdfe00003fffffffffffffb3ffffffdfe7ffffe3f5b007fffff7ffffe3ffffffd9ffbfc00007ffffffbfcfffffc7eb600fffefff67fffe00003ff7ee3fb8000000000,
   0x7ebf9f499f4da5d0943f2d743e4a641f4996908b212800003eb77c97d265a423e9b4ba1287c94c82842007e5ae87c94c83e932d2116425000007d36974250f92990508400fa48b4845912800003604882880000000000,
   0x7fff9f5b9f5fa7d2b03f7df4be5ae01f5b9e920ea56000003eff7cb7d6e7a483ebf4fa5607cb5c03248007efbe97cb5c03eb73d241d4ac000007d7e9f4ac0f96b80649000fadcf4907536000003e55403280000000000,
   0x7fffbf7f1fff87d4e03ffdf53ef3c01f7f1e140fa9c000003fff7de7dfc78503fff0fa9c07de7803450007ffbea7de7803efe3c281f538000007ffe1f5380fbcf0068a000fbe8f0a07d5c000003a86803480000000000,
   0x7fffdfee1ff70798c03ff9e63f63801fee1c180b318000003ffe7ec7fb870603fee0f31807ec7002860007ff3cc7ec7003fdc383016630000007fdc1e6300fd8e0050c000ff50e0c05998000003705002880000000000,
   0x5e88914813440410802721042242001148101008210000002e904484520404026880821004484002040004e42084484002290202010420000004d101042008908004080008a4080804110000002204002000000000000,
   0x7fffffff1fffb5fc003ffdff3ff0001fff16c00bf80000003fffffe7ffc5b003fff6bf8007fe0002f00007ffbfe7fe0003ffe2d8017f00000007ffed7f000ffc0005e0000fff8b6005fc0000003f70002e00000000000,
   0x7e89934817442450002f21142640001348108008a00000003e914c84d2042002e8848a0004c80002200005e42284c80002690210011400000005d109140009900004400009a4084004500000002440002000000000000,
   0x7e9b97401f4484c0003f25302e00001740120009800000003e935c05d0048003e890980005c00002400007e4a605c00002e80240013000000007d12130000b80000480000ba0090004c00000002a00002000000000000,
   0x7ebf1f001f050580003f29603c00001f0014000b000000003eb67807c0050003e0a0b00007800002800007e52c07800003e00280016000000007c14160000f00000500000f800a0005800000003400002000000000000,
   0x7fee1e001e060700003e31c03800001e0018000e000000003edc700780060003c0c0e00007000003000007c63807000003c0030001c0000000078181c0000e00000600000f000c0007000000003800002000000000000,
   0x42881000100404000020210020000010001000080000000020904004000400020080800004000002000004042004000002000200010000000004010100000800000400000800080004000000002000000000000000000,
   0x7ffffffffffffffeffbffdffbfffffbfeb1edee0000000003fffffffffffffbbfff6ffdff6e058d4000007ffbff7fffff7fd63dbdc0000000007ffedffbfedc0b1a800000ff58f6f700000000037058d0000000000000,
   0x7fffffffffffffffff3ffdffffffffdf6fbef7c0000000003ffffffffffffff3fff7ffffe78d75b8000007ffbffffffffbedf7def80000000007ffefffffcf1aeb7000000fb7df7be0000000003c6f5b0000000000000,
   0x7fff9f5b9f5fa7d2b43f79f4be5ae49f0a1c9280000000003eff7cb7d6e7a4a3eae4fa5686805090000007ef3e97cb5c93e14392500000000007d5c9f4ad0d00a12000000f850e4940000000003405080000000000000,
   0x7fffbf7f9fffafd6f03ffdf5befbe5176e9ab600000000003fff7df7dfe7ad83fef5fade058c64a0000007ffbeb7df7ca2edd356c00000000007fdebf5bc0b18c94000000bb74d5b00000000002c66480000000000000,
   0x7fffffff1fffb7fce03ffdff3ff3c61feb1edc00000000003fffffe7ffc7b703fff6ff9c06e058c0000007ffbfe7fe78c3fd63db800000000007ffedff380dc0b18000000ff58f6e00000000003705880000000000000,
   0x7e89934817442450802f21142642041308109000000000003e914c84d2042402e8848a1004804080000005e42284c84082610212000000000005d10914200900810000000984084800000000002404000000000000000,
   0x7fffffffbfffbffe003ffdffbffaa81f6fbee000000000003ffffff7ffefb803fff7ffc0078d5500000007ffbff7ff5503edf7dc000000000007ffefff800f1aaa0000000fb7df7000000000003c6d400000000000000,
   0x7fffffffdffff5fc003fffff3ff2701f7bd7c000000000003fffffe7fff5f003fffebf80075a4e00000007ffffe7fe4e03ef7af8000000000007fffd7f000eb49c0000000fbdebe000000000003ad4c00000000000000,
   0x7e9b97489f44a4d0003f25342e42201648928000000000003e935c85d224a003e8949a0005084400000007e4a685c84402c91250000000000007d12934000a10880000000b24494000000000002844000000000000000,
   0x7ebf9f491f4d85c0003f2d703e02401d49160000000000003eb77c07d2458003e9b0b80006404800000007e5ae07c04803a922c0000000000007d36170000c80900000000ea48b0000000000003204000000000000000,
   0x7fff1f0a1f570780003f79e03c02801f0a1c0000000000003efe7807c2870003eae0f00006805000000007ef3c07805003e14380000000000007d5c1e0000d00a00000000f850e0000000000003404000000000000000,
   0x7fee1e0c1e660700003fb1c0380300160c180000000000003fdc700783060003ccc0e00005006000000007f63807006002c183000000000000079981c0000a00c00000000b060c0000000000002804000000000000000,
   0x46881008104404000021210020020010081000000000000022904004020400020880800004004000000004242004004002010200000000000004110100000800800000000804080000000000002000000000000000000,
   0x7ebf9f499d4da000003f2d743048001c49800000000000003eb77c9712600003a9b4000006090000000007e5ae86090003893000000000000007536800000c12000000000e24c00000000000003040000000000000000]

def c22K1 : List ℕ :=
  [0x7fff9f5b1f5f8000003f7df03250001d5b000000000000003eff7ca756c00003ebf00000064a0000000007efbe064a0003ab6000000000000007d7e000000c94000000000ead800000000000003240000000000000000,
   0x7fff1f6e1ff70000003ff9e02c6000176e000000000000003ffe78c5db800003fee00000058c0000000007ff3c058c0002edc000000000000007fdc000000b18000000000bb7000000000000002c40000000000000000,
   0x4e881048114400000023210020400010480000000000000026904084120000022880000004080000000004642004080002090000000000000004510000000810000000000824000000000000002000000000000000000,
   0x7fffb7701ff80000003ffc002a80001770000000000000003fff5505dc000003ff00000005500000000007ff8005500002ee0000000000000007fe0000000aa0000000000bb8000000000000002a00000000000000000,
   0x7fffd3e017f00000002ff80027000013e0000000000000003ffe4e04f8000002fe00000004e00000000005ff0004e000027c0000000000000005fc00000009c00000000009f0000000000000002600000000000000000,
   0x5e88914013400000002720002200001140000000000000002e904404500000026800000004400000000004e40004400002280000000000000004d000000008800000000008a0000000000000002000000000000000000,
   0x7e89130017000000002f00002400001300000000000000003e804804c0000002e000000004800000000005e00004800002600000000000000005c00000000900000000000980000000000000002000000000000000000,
   0x7e0a16001e000000003e00002800001600000000000000003e00500580000003c000000005000000000007c00005000002c00000000000000007800000000a00000000000b00000000000000002000000000000000000,
   0x7c0c1c001c000000003c00003000001c00000000000000003c006007000000038000000006000000000007800006000003800000000000000007000000000c00000000000e00000000000000002000000000000000000,
   0x40081000100000000020000020000010000000000000000020004004000000020000000004000000000004000004000002000000000000000004000000000800000000000800000000000000000000000000000000000,
   0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffdffbffffeffffef7ffffd8fef77f9efd9af8000000000000000000,
   0x7fffffffbfffbffef5bffdffbffbef9fffbefeaffdeb7fe7bffffff7ffefbfabfff7ffdeb7ff7df3ffabf7ffbff7ff7df3fff7dfd5ffbd6ffcf7ffedffbd4ffefbe7ef57effd8f6d07f9ea59a70000000000000000000,
   0x7ebf9f499f4da5d0943f2d743e4a641f4996908ba1284d053eb77c97d265a423e9b4ba1287c94c82e422c7e5ae87c94c83e932d211742509a0a7d36974240f929905c8458da48a4005512049040000000000000000000,
   0x7fffdfee1ff70798c03ff9e63f63801fee1c180f318070063ffe7ec7fb870603fee0f31807ec7003860307ff3cc7ec5003fdc38301e6300e00c7f5c1a6000fd8a0070c060ac5000006980050040000000000000000000,
   0x5e88914813440410802721042242001148101008210040042e904484520404026880821004484002040204e42084484002290202010420080084d10104000890800408040884000004100040000000000000000000000,
   0x7ffffffffffffffeffbfffffbfffffbffffffeeffdff59a83fffffffffffffbbffffffdff7fffff7f7b807fffff7fffff7fffbffddffbfeb3507fffdffbfeffcfdefef700fbd8feb67e1cd59a00000000000000000000,
   0x7fffffffffffffffff3fffffffffffdfffffffcffffe77703ffffffffffffff3ffffffffe7fffffbfdf007fffffffffffbfffffff9ffffceee07ffffffff4ffffff7fbe00fffff7d87dffa77600000000000000000000,
   0x7fff9f5b9f5fa7d2b43f7df4be5ae49f5b9e928fa56851203eff7cb7d6e7a4a3ebf4fa5687cb5c93a4a007efbe97cb5c93eb73d251f4ad0a2407d7e9f4ad0f94b92749400bad0d4906c14851000000000000000000000,
   0x7fffbf7f9fffafd6f03ffdf5befbe51f7f9eb60fade065403fff7df7dfe7ad83fff5fade07df7ca36d8007ffbeb7df7ca3eff3d6c1f5bc0ca807ffebf5b40fbef946db000fb6ce5005d5a065000000000000000000000,
   0x7fffffff1fffb7fce03ffdff3ff3c61fff1edc0ff9c059803fffffe7ffc7b703fff6ff9c07fe78c3f70007ffbfe7fe78c3ffe3db81ff380b3007ffedff380ffcf187ee000fbd8f6007e1c059000000000000000000000,
   0x7e89934817442450802f21142642041348109008a10041003e914c84d2042402e8848a1004c84082240005e42284c84082690212011420082005d10914200990810448000924084004410040000000000000000000000,
   0x7fffffffbfffbffe003ffdffbffaa81fffbee00ffc0056003ffffff7ffefb803fff7ffc007ff5503f80007ffbff7ef5503fff7dc01ff800ac007f5efa6800fdeaa07f0000ac55000069a0054000000000000000000000,
   0x7e9b97489f44a4d0003f25342e42201748928009a00044003e935c85d224a003e8949a0005c84402600007e4a685c84402e91250013400088007d12924000b908804c0000a84400004900040000000000000000000000,
   0x7ebf9f491f4d85c0003f2d703e02401f4916000b800048003eb77c07d2458003e9b0b80007c04802c00007e5ae07c04803e922c0017000090007d36150000f80900580000d24800005400040000000000000000000000,
   0x7fff1f0a1f570780003f79e03c02801f0a1c000f000050003efe7807c2870003eae0f00007805003800007ef3c07805003e1438001e0000a0007d5c1a0000f00a00700000a85000006800040000000000000000000000,
   0x7fee1e0c1e660700003fb1c03803001e0c18000e000060003fdc700783060003ccc0e00007006003000007f63807006003c1830001c0000c0007998140000e00c00600000d06000005000040000000000000000000000,
   0x46881008104404000021210020020010081000080000400022904004020400020880800004004002000004242004004002010200010000080004110100000800800400000804000004000000000000000000000000000,
   0x7ffffffffffffffffffffdffffffffffefbeffeb31ab80003ffffffffffffffbfff7ffffffed7dfc000007ffbff7fffffffdf7dffd6635700007ffedffbfffdafbf800000ff58f6f7599ab00000000000000000000000,
   0x7fffbf7f9fffafd6f4bffdf5befbe59f6e9eb68b018900003fff7df7dfe7ada3fef5fade978c74b0000007ffbea7df7cb3edd3d6d16031200007fde1f53d2f18e96000000fb00f0a45818800000000000000000000000,
   0x7fffffffbfffbffef53ffdffbffbef1fefbefe0b31aa00003ffffff7ffefbf83fff7ffdea7ed7de0000007ffbff7ff7de3fdf7dfc16635400007ffedffbd4fdafbc000000ff58f6d0599a800000000000000000000000,
   0x7fffffffdffff7fce63fffff3ff3f61ffbdfdc0dc14c00003fffffe7fff7f703fffeff9cc7fa5ec0000007ffffa7fe7ec3ff7bfb81b829800007ffb1fd398ff4bd8000000bb80d8a06e14800000000000000000000000,
   0x7e9b97489f44a4d0843f25342e42241748929009010800003e935c85d224a403e8949a1085884480000007e4a685c84482e91252012021000007d12134210b10890000000aa0090804810000000000000000000000000,
   0x7ffffffffffffffeb83fffffbffef81f7fffe00ead7000003ffffffffffff803ffffffd707dfdf00000007fffff7ffdf03effffc01d5ae000007ffffffae0fbfbe0000000fbfef7007576000000000000000000000000,
   0x7ebf9f499f4da5d0903f2d743e4a601f4996800a212000003eb77c97d265a003e9b4ba1207494c00000007e5ae87c94c03e932d0014424000007d36974240e92980000000da48a4005110000000000000000000000000,
   0x7fff9f5b1f5f87c0a03f7df03e52c01f5b1e000c814000003eff7ca7d6c78003ebf0f81406ca5800000007efbe07ca5803eb63c0019028000007d7a1f0280d94b00000000b280d0006410000000000000000000000000,
   0x7fff1f6e1ff70780c03ff9e03c63801f6e1c000b018000003ffe78c7db870003fee0f018078c7000000007ff3c078c7003edc380016030000007fdc1e0300f18e00000000fb00e0005810000000000000000000000000,
   0x4e881048114404008023210020420010481000080100000026904084120400022880801004084000000004642004084002090200010020000004510100200810800000000820080004000000000000000000000000000,
   0x7fff9f5b9f5fa612003f7df4b258001d5b80000c240000003eff7cb756e00003ebf4c240064b0000000007efbe964b0003ab7000018480000007d5e984800c96000000000a85400006100000000000000000000000000,
   0x7fffbf7f1fff8554003ffdf53ef0001f7f00000aa80000003fff7de7dfc00003fff0aa8007de0000000007ffbea7de0003efe000015500000007ffe155000fbc000000000db6800005500000000000000000000000000,
   0x7fffdfee1ff70498003ff9e62f600017ee000009300000003ffe7ec5fb800003fee0930005ec0000000007ff3cc5ec0002fdc000012600000007f5c126000bd8000000000ac5000004900000000000000000000000000,
   0x5e88914813440410002721042240001148000008200000002e904484520000026880820004480000000004e42084480002290000010400000004d10104000890000000000884000004000000000000000000000000000,
   0x7ffff7f01ff804e0003ffd382f800017f0000009c00000003fffdf05fc000003ff009c0005f00000000007ffa705f00002fe0000013800000007fe0138000be0000000000bb8000004c00000000000000000000000000,
   0x7e89934017400440002f21102600001340000008800000003e914c04d0000002e800880004c00000000005e42204c00002680000011000000005d00110000980000000000920000004000000000000000000000000000,
   0x7e9b17001f000480003f01202c00001700000009000000003e925805c0000003e000900005800000000007e02405800002e00000012000000007c00120000b00000000000a80000004000000000000000000000000000,
   0x7eae1e001e000500003e01403800001e0000000a000000003e14700780000003c000a00007000000000007c02807000003c00000014000000007800140000e00000000000d00000004000000000000000000000000000,
   0x7ccc1c001c000600003c01803000001c0000000c000000003c186007000000038000c00006000000000007803006000003800000018000000007000180000c00000000000a00000004000000000000000000000000000,
   0x40881000100004000020010020000010000000080000000020104004000000020000800004000000000004002004000002000000010000000004000100000800000000000800000000000000000000000000000000000,
   0x7fffdfefbfffbfffffffe9663f6beff9801418b0000000003ff67ed7fbefbfff70a0b31ab8000000000007fd2cc7ed7dff300283160000000006e14166357000000000000cc00a0c50000000000000000000000000000,
   0x7fffdfefbfffbffef5bfe9663f6bef99801418a0000000003ff67ed7fbefbfab70a0b31ab0000000000007fd2cc7ed7df3300283140000000006e14166356000000000000cc00a0c40000000000000000000000000000,
   0x7ffffffffffffffeff3ffdffbfffff1f6b1ed6c0000000003fffffffffffffb3fff6ffdfe0000000000007ffbff7ffffe3ed63dad80000000007ffedffbfc000000000000fb58f6b40000000000000000000000000000,
   0x7ebf9f499f4da5d0943f29643e4a641900141080000000003eb67c97d265a42360a0b21280000000000007e52c87c94c83200282100000000006c14164250000000000000c800a0800000000000000000000000000000,
   0x7fffffffffffffffb83ffdfffefef8170eb8b300000000003fffffffdffffcc3eef7eaf700000000000007ffbfffdfdf02e1d716600000000007ddefd5ee0000000000000b875c5900000000000000000000000000000,
   0x7fff9f5b9f5fa7d2b03f79f4be5ae0170a189200000000003eff7cb7d6e7a483eae4ea5600000000000007ef3e97cb5c02e14312400000000007d5c9d4ac0000000000000b850c4800000000000000000000000000000,
   0x7fffbf7f1fff87d4e03ffdf53ef3c017601a1400000000003fff7de7dfc78503fed0fa9c00000000000007ffbea7de7802ec0342800000000007fda1f5380000000000000bb00d0800000000000000000000000000000,
   0x7fffdfee1ff70798c03fe9663f63801980141800000000003ff67ec7fb87060370a0b31800000000000007fd2cc7ec7003300283000000000006e14166300000000000000cc00a0800000000000000000000000000000,
   0x5e88914813440410802721042242001100101000000000002e904484520404026080821000000000000004e42084484002200202000000000004c10104200000000000000880080000000000000000000000000000000,
   0x7fffbf7f9fffaf56003fb5f5bef800160c98a000000000003fdf7df7dfe62803ccd5eac000000000000007f6beb7df0002c1931400000000000799abd5800000000000000b064c4000000000000000000000000000000,
   0x7fffffff1fffb5fc003ffdff3ff0001f6b16c000000000003fffffe7ffc5b003fff6bf8000000000000007ffbfe7fe0003ed62d8000000000007ffed7f000000000000000fb58b4000000000000000000000000000000,
   0x7e89934817442450002f21142640001208108000000000003e914c84d2042002c8848a0000000000000005e42284c80002410210000000000005910914000000000000000904080000000000000000000000000000000,
   0x7ffff7f01ffcc4e0003f7f382f80001450130000000000003effdf05fc04c003ab989c0000000000000007efe705f000028a0260000000000007573138000000000000000a28090000000000000000000000000000000,
   0x7e9b97401f4484c0003f25302e00001440120000000000003e935c05d0048003a890980000000000000007e4a605c00002880240000000000007512130000000000000000a20080000000000000000000000000000000,
   0x7ebf1f001f050580003f29603c00001900140000000000003eb67807c005000360a0b00000000000000007e52c07800003200280000000000006c14160000000000000000c80080000000000000000000000000000000,
   0x7fee1e001e060700003e31c03800001600180000000000003edc700780060003c0c0e00000000000000007c63807000002c003000000000000078181c0000000000000000b00080000000000000000000000000000000,
   0x42881000100404000020210020000010001000000000000020904004000400020080800000000000000004042004000002000200000000000004010100000000000000000800000000000000000000000000000000000]

def c22K2 : List ℕ :=
  [0x7fffffffbf57b800003f7dff800000150aa00000000000003efffff542a80003eaf7000000000000000007efbff0000002a15400000000000007d5ee00000000000000000a85400000000000000000000000000000000,
   0x7fffffffdd5df000003f7f7f0000001c59c00000000000003effffe716700003abbe000000000000000007efefe00000038b3800000000000007577c00000000000000000e2cc00000000000000000000000000000000,
   0x7e9b97489c44a000003d25340000001408800000000000003e935c85022000038894000000000000000007a4a680000002811000000000000007112800000000000000000a04000000000000000000000000000000000,
   0x7ebf9f49194d8000003b2d700000001849000000000000003eb77c061240000329b000000000000000000765ae00000003092000000000000006536000000000000000000c24000000000000000000000000000000000,
   0x7fff1f0a1f570000003f79e0000000150a000000000000003efe780542800003eae0000000000000000007ef3c00000002a14000000000000007d5c000000000000000000a84000000000000000000000000000000000,
   0x7fee1e0c16660000002fb1c0000000120c000000000000003fdc700483000002ccc0000000000000000005f63800000002418000000000000005998000000000000000000904000000000000000000000000000000000,
   0x46881008104400000021210000000010080000000000000022904004020000020880000000000000000004242000000002010000000000000004110000000000000000000800000000000000000000000000000000000,
   0x7fff94501d580000003f7c000000001450000000000000003eff000514000003ab00000000000000000007ef80000000028a0000000000000007560000000000000000000a20000000000000000000000000000000000,
   0x7fff136017f00000002ff8000000001360000000000000003ffe0004d8000002fe00000000000000000005ff00000000026c0000000000000005fc00000000000000000009a0000000000000000000000000000000000,
   0x4e881040114000000023200000000010400000000000000026900004100000022800000000000000000004640000000002080000000000000004500000000000000000000800000000000000000000000000000000000,
   0x5ff01180138000000027c0000000001180000000000000002fe00004600000027000000000000000000004f80000000002300000000000000004e00000000000000000000880000000000000000000000000000000000,
   0x5e80110013000000002700000000001100000000000000002e800004400000026000000000000000000004e00000000002200000000000000004c00000000000000000000800000000000000000000000000000000000,
   0x7e00120016000000002e00000000001200000000000000003e00000480000002c000000000000000000005c00000000002400000000000000005800000000000000000000800000000000000000000000000000000000,
   0x7c0014001c000000003c00000000001400000000000000003c000005000000038000000000000000000007800000000002800000000000000007000000000000000000000800000000000000000000000000000000000,
   0x78001800180000000038000000000018000000000000000038000006000000030000000000000000000007000000000003000000000000000006000000000000000000000800000000000000000000000000000000000,
   0x40001000100000000020000000000010000000000000000020000004000000020000000000000000000004000000000002000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x7fffffffffffffffffffffffffffffffffffffeffffffff83ffffffffffffffbfffffffffffffffffffbfffffff7fffffbfffffffdffbfffff07fffdffbf4ffefff7ef77e000000000000000000000000000000000000,
   0x7fffbf7f9fffafd6f4bffdf5befbe59f7f9eb68fade975603fff7df7dfe7ada3fff5fade97df7cb3eda357ffbea7df7ca3eff3d6d1f53d2eac07fbe175340fb8d9478a468000000000000000000000000000000000000,
   0x7fffffffbfffbffef53ffdffbffbef1fffbefe0ffdea7fc03ffffff7ffefbe83fff7ffdea7ff7de3ff83e7ffbff7ef5503fff7df41ffbd4ff807f5eda6800fdeaa07ed078000000000000000000000000000000000000,
   0x7e9b97489f44a4d0843f25342e42241748929009a10845003e935c85d224a403e8949a1085c84482640247e4a685c84402e9125201342108a006d12124000a90880488040000000000000000000000000000000000000,
   0x7ebf9f499f4da5d0903f2d743e4a601f4996800ba1204c003eb77c97d2652003e9b4ba1207c94c02e00287e52e86890003e93290017424098007414800000d12000540040000000000000000000000000000000000000,
   0x7fff1f6e1ff70780c03ff9e03c63801f6e1c000f018070003ffe78c7db870003fee0f018078c7003800307ff3c078c0003edc38001e0300e0007e1c000000f18000700040000000000000000000000000000000000000,
   0x4e881048114404008023210020420010481000080100400026904084120400022880801004084002000204642004080002090200010020080004410000000810000400000000000000000000000000000000000000000,
   0x7ffffffffffffffffffffdffbfffffffefbefffb31ab80003ffffff7fffffffffff6ffdfffed7dfe862c07ffbfc7ff7ffffd63dbdf6635700007f741fe3dfdc0b1ad0c500000000000000000000000000000000000000,
   0x7fffffffbfffbffef5bffdffbffbef9fefbefeab31ab00003ffffff7ffefbfabfff6ffdeb7ed7df2862807ffbfc7ff7df3fd63dbd56635600007f741fe3d4dc0b1a50c400000000000000000000000000000000000000,
   0x7ffffffffffffffeff3fffffbfffff1ffffffecffdfe00003fffffffffffffb3ffffffdfe7ffffe3f5b007fffff7ffffe3fffbffd9ffbfc00007fffdfdbe0ffcfdc7eb400000000000000000000000000000000000000,
   0x7ebf9f499f4da5d0943f2d743e4a641f4996908b212800003eb77c97d265a423e9b4ba1287c94c82842007e5ae87c94c83e922d2116425000007d34154240d80910508000000000000000000000000000000000000000,
   0x7fffffffffffffffb83ffffffffef81f7ffff30eaf7000003fffffffffffbcc3fffffff707dfdf032cc007ffbfffefd503efffde61d5ee000007f5efa6c00f9faa0659000000000000000000000000000000000000000,
   0x7fff9f5b9f5fa7d2b03f7df4be5ae01f5b9e920ea56000003eff7cb7d6e7a483ebf4fa5607cb5c03248007efbe97cb5403eb73d241d4ac000007d5a9a4800f94a80648000000000000000000000000000000000000000,
   0x7fffbf7f1fff87d4e03ffdf53ef3c01f7f1e140fa9c000003fff7de7dfc78503fff0fa9c07de7803450007f7bea7de6803efa3c281f5380000079ba155000ea0d00688000000000000000000000000000000000000000,
   0x7fffdfee1ff70798c03ff9e63f63801fee1c180b318000003ffe7ec7fb870603fee0f31807ec7002860007ff3cc7ec5003fd4383016630000007f541a6000dc0a00508000000000000000000000000000000000000000,
   0x5e88914813440410802721042242001148101008210000002e904484520404026880821004484002040004e42084484002290202010420000004910104000880800400000000000000000000000000000000000000000,
   0x7fffbf7f9fffaf56003ffdf5bef8001f7f98a00eac0000003fff7df7dbe62803fff5eac007df0003280007ff3eb78d0003edf31401d580000007e1ca00000f1a000640000000000000000000000000000000000000000,
   0x7fffffff1fffb5fc003ffdff3ff0001fff16c00bf80000003fffffe7ffc5b003fff6bf8007fe0002f00007ffbfe7ee0003ffe2d8017f00000007f5ec00000fdc0005c0000000000000000000000000000000000000000,
   0x7e89934817442450002f21142640001348108008a00000003e914c84d2042002e8848a0004c80002200005e42284880002690210011400000005410800000910000400000000000000000000000000000000000000000,
   0x7e9b97401f4484c0003f25302e00001740120009800000003e935c05d0048003e890980005c00002400007e4a605400002e80240013000000006912000000a80000400000000000000000000000000000000000000000,
   0x7ebf1f001f050580003f29603c00001f0014000b000000003eb67807c0050003e0a0b00007800002800007e52c06800003e00280016000000007414000000d00000400000000000000000000000000000000000000000,
   0x7fee1e001e060700003e31c03800001e0018000e000000003edc700780060003c0c0e00007000003000007c63807000003c0030001c000000007818000000e00000400000000000000000000000000000000000000000,
   0x42881000100404000020210020000010001000080000000020904004000400020080800004000002000004042004000002000200010000000004010000000800000000000000000000000000000000000000000000000,
   0x7fffffffdffffffeffbffdffbfffffbfeb1edee0000000003fffffe7fff7ffbbfff6ffdff6e058d4000007ffbf07fe7ef7fd63dbdc0000000007f601f839adc0b1a000000000000000000000000000000000000000000,
   0x7fffffffffffffffff3ffdffffffffdf6fbef7c0000000003ffffffffffffff3fff7ffffe78d75b8000007ffbff7fffffbedf7def80000000007fdedf7bf4f1aeb6000000000000000000000000000000000000000000,
   0x7fff9f5b9f5fa7d2b43f79f4be5ae49f0a1c9280000000003eff7ca7d6e7a4a3eae4fa5686805090000007ef3607ca5c93e143925000000000075401b0290d00a10000000000000000000000000000000000000000000,
   0x7fffbf7f9fffafd6f03ffdf5befbe5176e9ab600000000003fff7df7dfe7ad83fef5fade058c64a0000007ffbea7df7ca2edd356c00000000007f9e175340b18c90000000000000000000000000000000000000000000,
   0x7fffffff1fffb7fce03ffdff3ff3c61feb1edc00000000003fffffe7ffc7b703fff6ff9c06e058c0000007ffbf07fe78c3fd63db800000000007f601f8380dc0b10000000000000000000000000000000000000000000,
   0x7e89934817442450802f21142642041308109000000000003e914c84d2042402e8848a1004804080000005e42204c84082610212000000000005500110200900800000000000000000000000000000000000000000000,
   0x7fffffffbfffbffe003ffdffbffaa81f6fbee000000000003ffffff7ffefb803fff7ffc0078d5500000007ffbff7ef5503edf7dc000000000007f5eda6800f1aa80000000000000000000000000000000000000000000,
   0x7fffffffdffff5fc003fffff3ff2701f7bd7c000000000003fffffe7fff5f003fffebf80075a4e00000007ffffa7fe4e03ef7af8000000000007dfb17d000eb4980000000000000000000000000000000000000000000,
   0x7e9b97489f44a4d0003f25342e42201648928000000000003e935c85d224a003e8949a0005084400000007e4a685c84402c91250000000000006d12124000a10800000000000000000000000000000000000000000000,
   0x7ebf9f491f4d85c0003f2d703e02401d49160000000000003eb77c07d2458003e9b0b80006404800000007e5aa07c04803a922c0000000000007920150000c80800000000000000000000000000000000000000000000,
   0x7fff1f0a1f570780003f79e03c02801f0a1c0000000000003efe7807c2870003eae0f00006805000000007ef3407805003e143800000000000075401a0000d00800000000000000000000000000000000000000000000,
   0x7fee1e0c1e660700003fb1c0380300160c180000000000003fdc700783060003ccc0e00005006000000007f62807006002c18300000000000006980140000a00800000000000000000000000000000000000000000000,
   0x46881008104404000021210020020010081000000000000022904004020400020880800004004000000004242004004002010200000000000004100100000800000000000000000000000000000000000000000000000,
   0x7fffffffff5ff800003f7fffb25c001d5be00000000000003effffff56f80003ebff0000064b8000000007efbff64b8003ab7c00000000000007d5ee00000c96000000000000000000000000000000000000000000000,
   0x7ebf9f499d4da000003f2d743048001c49800000000000003eb77c9712600003a9b4000006090000000007e52e86090003893000000000000007414800000c10000000000000000000000000000000000000000000000,
   0x7fff9f5b1f5f8000003f7df03250001d5b000000000000003eff7ca756c00003ebf00000064a0000000007efbe064a0003ab6000000000000007d5a000000c90000000000000000000000000000000000000000000000,
   0x7fff1f6e1ff70000003ff9e02c6000176e000000000000003ffe78c5db800003fee00000058c0000000007ff3c058c0002edc000000000000007e1c000000b10000000000000000000000000000000000000000000000,
   0x4e881048114400000023210020400010480000000000000026904084120000022880000004080000000004642004080002090000000000000004410000000800000000000000000000000000000000000000000000000,
   0x7fffb7701ff80000003ffc002a80001770000000000000003fff5505dc000003ff00000005500000000007f78005500002ee00000000000000069a0000000a80000000000000000000000000000000000000000000000,
   0x7fffd3e017f00000002ff80027000013e0000000000000003ffe4e04f8000002fe00000004e00000000005ff0004e000027c0000000000000005f40000000980000000000000000000000000000000000000000000000,
   0x5e88914013400000002720002200001140000000000000002e904404500000026800000004400000000004e40004400002280000000000000004900000000800000000000000000000000000000000000000000000000,
   0x7e89130017000000002f00002400001300000000000000003e804804c0000002e000000004800000000005e00004800002600000000000000005400000000800000000000000000000000000000000000000000000000,
   0x7e0a16001e000000003e00002800001600000000000000003e00500580000003c000000005000000000007c00005000002c00000000000000006800000000800000000000000000000000000000000000000000000000,
   0x7c0c1c001c000000003c00003000001c00000000000000003c006007000000038000000006000000000007800006000003800000000000000007000000000800000000000000000000000000000000000000000000000,
   0x40081000100000000020000020000010000000000000000020004004000000020000000004000000000004000004000002000000000000000004000000000000000000000000000000000000000000000000000000000]

def c22K3 : List ℕ :=
  [0x7fffdfefbfffbfffffffe9663f6befe000000000000000003ff67ed7fbefbffb70a0b31ab8000000000007fd2cc7ed7dfc000000000000000006e14166356000000000000000000000000000000000000000000000000,
   0x7fff1f6e9ff7afd6f4bfc1603c63a58000000000000000003ff678c7dba7ada37000b01890000000000007f82c078c74b0000000000000000006e00160310000000000000000000000000000000000000000000000000,
   0x7fffdfefbfffbffef53fe9663f6bef0000000000000000003ff67ed7fbefbf8370a0b31aa0000000000007fd2cc7ed7de0000000000000000006e14166350000000000000000000000000000000000000000000000000,
   0x7ffffffbdffff7fce63f7db83fd2f60000000000000000003effffa7fef7f703ab00dc14c0000000000007efb707fa5ec00000000000000000075601b8290000000000000000000000000000000000000000000000000,
   0x7e9b17489f44a4d0843b01202c42240000000000000000003e925885d224a4032000901080000000000007602405884480000000000000000006400120200000000000000000000000000000000000000000000000000,
   0x7ffffffffffffffeb83ffdffbefef80000000000000000003fffffffdffff803eef6ead700000000000007ffbff7dfdf00000000000000000007ddedd5ac0000000000000000000000000000000000000000000000000,
   0x7ebf9f499f4da5d0903f29643a4a600000000000000000003eb67c97d265a00360a0a21200000000000007e52c87494c00000000000000000006c14144200000000000000000000000000000000000000000000000000,
   0x7fff9f5b1f5f87c0a02f79903652c00000000000000000003eff6ca7d6c78002aa00c81400000000000005ef3206ca5800000000000000000005540190200000000000000000000000000000000000000000000000000,
   0x7fff1f6e1ff70780c03fc1603c63800000000000000000003ff678c7db8700037000b01800000000000007f82c078c7000000000000000000006e00160200000000000000000000000000000000000000000000000000,
   0x4e881048114404008023010020420000000000000000000026904084120400022000801000000000000004602004084000000000000000000004400100000000000000000000000000000000000000000000000000000,
   0x7fefbf7fff5ffe13002e31d5f25c000000000000000000003edd7dff56f80002c0c5c26000000000000005c63abe4b8000000000000000000005818b84800000000000000000000000000000000000000000000000000,
   0x7fef9f5b9f5fa612002e31d4b258000000000000000000003edd7cb756e00002c0c4c24000000000000005c63a964b0000000000000000000005818984000000000000000000000000000000000000000000000000000,
   0x7fffbf7f1fff8554003fb5f53ef0000000000000000000003fdf7de7dfc00003ccd0aa8000000000000007f6bea7de000000000000000000000799a154000000000000000000000000000000000000000000000000000,
   0x7fffdfee1ff70498003fe9662f60000000000000000000003ff67ec5fb80000370a0930000000000000007fd2cc5ec0000000000000000000006e14124000000000000000000000000000000000000000000000000000,
   0x5e88914813440410002621042240000000000000000000002e904484520000024080820000000000000004c42084480000000000000000000004810100000000000000000000000000000000000000000000000000000,
   0x7ffff7f01ff804e0003f7d382f80000000000000000000003effdf05fc000003ab009c0000000000000007efa705f00000000000000000000007560130000000000000000000000000000000000000000000000000000,
   0x7e89934017400440002d21102600000000000000000000003e914c04d00000028800880000000000000005a42204c00000000000000000000005100100000000000000000000000000000000000000000000000000000,
   0x7e9b17001f000480003b01202c00000000000000000000003e925805c00000032000900000000000000007602405800000000000000000000006400100000000000000000000000000000000000000000000000000000,
   0x7eae1e001e000500003e01403800000000000000000000003e147007800000034000a00000000000000007c02807000000000000000000000006800100000000000000000000000000000000000000000000000000000,
   0x7ccc1c001c000600002c01803000000000000000000000003c186007000000028000c00000000000000005803006000000000000000000000005000100000000000000000000000000000000000000000000000000000,
   0x40881000100004000020010020000000000000000000000020104004000000020000800000000000000004002004000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x7fefbf7f96062800002e31d58000000000000000000000003edd7df000000002c0c5000000000000000005c63ab0000000000000000000000005818800000000000000000000000000000000000000000000000000000,
   0x7fffffff1d55b000003f7d7f0000000000000000000000003effffe000000003aab6000000000000000007efafe0000000000000000000000007556800000000000000000000000000000000000000000000000000000,
   0x7e89934814042000002c21140000000000000000000000003c914c80000000028084000000000000000005842280000000000000000000000005010000000000000000000000000000000000000000000000000000000,
   0x7ebff7f0184cc00000392f380000000000000000000000003ab7df0000000003099800000000000000000725e700000000000000000000000006132000000000000000000000000000000000000000000000000000000,
   0x7e9b974018448000003925300000000000000000000000003a935c0000000003089000000000000000000724a600000000000000000000000006110000000000000000000000000000000000000000000000000000000,
   0x7ebf1f0019050000003b29600000000000000000000000003eb678000000000320a0000000000000000007652c00000000000000000000000006410000000000000000000000000000000000000000000000000000000,
   0x7fee1e0016060000002e31c00000000000000000000000003edc700000000002c0c0000000000000000005c63800000000000000000000000005810000000000000000000000000000000000000000000000000000000,
   0x42881000100400000020210000000000000000000000000020904000000000020080000000000000000004042000000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x7ebf80001848000000392c000000000000000000000000003ab70000000000030900000000000000000007258000000000000000000000000006100000000000000000000000000000000000000000000000000000000,
   0x7fff000015500000002f78000000000000000000000000003efe000000000002aa00000000000000000005ef0000000000000000000000000005500000000000000000000000000000000000000000000000000000000,
   0x5fee0000126000000027b0000000000000000000000000002fdc0000000000024c00000000000000000004f60000000000000000000000000004900000000000000000000000000000000000000000000000000000000,
   0x46880000104000000021200000000000000000000000000022900000000000020800000000000000000004240000000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x5ff00000138000000027c0000000000000000000000000002fe00000000000027000000000000000000004f80000000000000000000000000004c00000000000000000000000000000000000000000000000000000000,
   0x4e800000110000000023000000000000000000000000000026800000000000022000000000000000000004600000000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x5e00000012000000002600000000000000000000000000002e000000000000024000000000000000000004c00000000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x7c00000014000000002c00000000000000000000000000003c000000000000028000000000000000000005800000000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x78000000180000000038000000000000000000000000000038000000000000030000000000000000000007000000000000000000000000000004000000000000000000000000000000000000000000000000000000000,
   0x40000000100000000020000000000000000000000000000020000000000000020000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffffffffffffffffffbffffffffffffffffdfffffffffffff7fffffffbfffeffdfffff7ffff7bfffffffc7ff7ffbff63fbddfe3dfb35f0000000000000000000000000000000000000000000000000000000000,
   0x7fffffffbfffbffef53ffdffbffbef9fffbefeaffdeb7fe7bffffff7ffefbe83fff6ffdea7ff7df3f7abf7ffbfc7ef5503ff63db41fe3d4b34e0000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f499f4da5d0903f2d743e4a641f4996908ba1284d053eb77c97d2652003e9b4ba1207c94c82e422c5e52a86890003692290015424092080000000000000000000000000000000000000000000000000000000000,
   0x7fffdfee1fd70698003ff9e63f62801fee1c180f318070063efa7ec562800003fae0d30007ec5003860306a834c0000002b1400001a6000a0080000000000000000000000000000000000000000000000000000000000,
   0x5e88914813440410002721042242001148101008210040042e904484420000026880820004484002040204a02080000002210000010400080000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffdffffffeffbfffffbfffffbfffdffeeffdff59a83fffffe7fff7ffb3fffeffdff7fe7ef7f7b807ffff07fe7ee3ef63fad9f839ab3400000000000000000000000000000000000000000000000000000000000,
   0x7ffffffffffffffffd3fffffffffffdfffffffcffffe77703fffffffffffbec3ffffffffa7fffffbfdf007ffbff7efd503ffffdf61f7bf4eec00000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5b9f5fa7d2b43f7df4be5ae49f5b9e928fa56851203eff7ca7d6e7a483ebf4fa5687ca5c93a4a007eeb607ca5402eb435241b0290a2000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7f9fffafd6d03ffdf5befbe51f7f9eb60fade065403fff7df7dbe72803fff5fada07df7ca36d8007f72ea78d0003edb3940175340ca000000000000000000000000000000000000000000000000000000000000,
   0x7fffffff1fffb7fce03ffdff3ff3c61fff1edc0ff9c059803fffffe7ffc7b003fff6ff9c07fe78c3f70007ffbf07ee0003ef63d801f8380b2000000000000000000000000000000000000000000000000000000000000,
   0x7e89934817442450802f21142642041348109008a10041003e914c84d2042002e8848a1004c84082240005642204880002490210011020080000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffbfd7be9a003ffdffbf7aa81fffbee00ffc0056003efa7ef562a80003faf7d34007ef5503f80006a834d0000002b1540001a6800a8000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97489f44a490003f25342e42201748928009a00044003e925c8542200003e894920005c84402600006a02480000002a11000012400080000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f491f4d8540003f2d703e02401f4916000b800048003eb77c0692400003e9b0a80007c04802c00005652a00000003492000015000080000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f0a1f570680003f79e03c02801f0a1c000f000050003efa780542800003eae0d00007805003800006a83400000002a1400001a000080000000000000000000000000000000000000000000000000000000000000,
   0x7fee1e0c1e660500003fb1c03803001e0c18000e000060003fd4700683000003ccc0a00007006003000005702800000003418000014000080000000000000000000000000000000000000000000000000000000000000,
   0x46881008104404000021210020020010081000080000400022904004020000020880800004004002000004202000000002010000010000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffffffffffffffffdffbfffffffefbeffeb31ab80003ffffff7fffffffbfff6ffdfffed7dfc000007ffbfc7ff7ffbfd63dbdd6635600000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7f9fffafd6f4bffdf53efbe59f6e9eb68b018900003fff7dc7dfe7ada3fef0fa9e978c74b0000007f7ac07dc6ca3ec03c2916031000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffbfffbffef53ffdffbffbef1fefbefe0b31aa00003ffffff7ffefbe83fff6ffdea7ed7de0000007ffbfc7ef5503fd63db416635000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffdffff7fce63ffffd3ff3f61ffbdfdc0dc14c00003fffffa7dff7f503ffd8fe9cc7fa5ec0000007f7f7075a6e02ee036281b829000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97489f44a4d0843f25342e42241748929009010800003e935c85d224a403e8909a1085884480000006e4a405484402a80242012020000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffffffffffeb83fffffbffef81f7fffe00ead7000003fffffffffffb803ffffffd707dfdf00000007ffbfb7ef8003effbdc01d5ac000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f499f4da5d0903f2d743e4a601f4996800a212000003eb77c97d2652003e9b4ba1207494c00000005e52a86890003692290014420000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5b1f5f87c0a03f7df03e52c01f5b1e000c814000003edf7ca7d6c68003ebd0f81406ca5800000007c6b2074a0002ca0340019020000000000000000000000000000000000000000000000000000000000000000]

def c22K4 : List ℕ :=
  [0x7fff1f6e1ff70780c03ff9e03c63801f6e1c000b018000003ffe78c7db870003fee0f018078c7000000007f72c078c0003ec0380016020000000000000000000000000000000000000000000000000000000000000000,
   0x4e881048114404008023210020420010481000080100000026904084120400022880801004084000000004442004080002080200010000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffff57be13003f7dfff25c001d5be0000c260000003efa7efd42a80003eaf7c260064b8000000006a834d8000002a15400018480000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5b9f57a612003f7df4b258001d5b80000c240000003efa7cb542a00003eaf4c240064b0000000006a83490000002a15000018400000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7f1fff8554003ffdf53ef0001f7f00000aa80000003fff7de6db400003fff0aa8007de0000000005f72aa00000036da000015400000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfee1fd70498003ff9e62f600017ee000009300000003efa7ec562800003fae0930005ec0000000006a834c0000002b14000012400000000000000000000000000000000000000000000000000000000000000000,
   0x5e88914813440410002721042240001148000008200000002e904484420000026880820004480000000004a02080000002210000010000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffff7f01ff804e0003ffd382f800017f0000009c00000003fffdf05dc000003ff009c0005f00000000007f7a700000002ee0000013000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89934017400440002f21102600001340000008800000003e914c0490000002e800880004c00000000005442200000002480000010000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b17001f000480003f01202c00001700000009000000003e92580540000003e000900005800000000006a02400000002a00000010000000000000000000000000000000000000000000000000000000000000000000,
   0x7eae1e001e000500003e01403800001e0000000a000000003e14700680000003c000a00007000000000005402800000003400000010000000000000000000000000000000000000000000000000000000000000000000,
   0x7ccc1c001c000600003c01803000001c0000000c000000003c186005000000038000c00006000000000006803000000002800000010000000000000000000000000000000000000000000000000000000000000000000,
   0x40881000100004000020010020000010000000080000000020104004000000020000800004000000000004002000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7feffffe9663f6beff9801418b0000000003ef66e07fac7b7bf70a0b31ab8000000000005ad0006e058d7300283140000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7fef5bfe9663f6bef99801418a0000000003ef66e07fac7b7ab70a0b31ab0000000000005ad0006e058d3300283100000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffdffffffeff3ffdffbfffff1f6b1ed6c0000000003fffffe7fff7ffb3fff6ffdfe0000000000007ffbf07fe7ee3ed63dad00000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f491f4da5d0943f29643e4a641900141080000000003eb66c07d245a42360a0b21280000000000005a50006c04883200282000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffffffffffb83ffdfffefef8170eb8b300000000003fff7fffdfffbcc3eef7eaf700000000000007fe3ef7cfd502e1d716400000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5b9f5fa7d2b03f79f4be5ae0170a189200000000003eff7ca7d6e7a483eae4ea5600000000000007ee3607ca5402e14312000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7d1fff87d4e03ffdf53ef3c017601a1400000000003fff7507df478503fed0fa9c00000000000007f78007506802ec0342000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfea1ff70798c03fe9663f63801980141800000000003ef66e07fa87060370a0b31800000000000005ad0006e05003300282000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e88914813440410802721042242001100101000000000002e904404520404026080821000000000000004a40004404002200200000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7f9fffaf56003fb5f5bef800160c98a000000000003fdf7df7dbe62803ccd5eac000000000000007f62ea78d0002c19310000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffff1fffb5fc003ffdff3ff0001f6b16c000000000003fffffe7ffc5b003fff6bf8000000000000007ffbf07ee0003ed62d0000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89934817442450002f21142640001208108000000000003e914c84d2042002c8848a0000000000000005642204880002410200000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffff7701ffcc4e0003f7f382f80001450130000000000003edfd505dc04c003ab989c0000000000000006c6c0055000028a0240000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97401f4484c0003f25302e00001440120000000000003e935405d0048003a890980000000000000006c48005400002880200000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf1f001f050580003f29603c00001900140000000000003eb66807c005000360a0b00000000000000005a50006800003200200000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fee1e001e060700003e31c03800001600180000000000003edc700780060003c0c0e00000000000000007c60007000002c00200000000000000000000000000000000000000000000000000000000000000000000000,
   0x42881000100404000020210020000010001000000000000020904004000400020080800000000000000004040004000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffbf57b800003f7dff800000150aa00000000000003efa7ef542a80003eaf7000000000000000006a834d0000002a15000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffdd5df000003f7f7f0000001c59c00000000000003effffe716700003abbe000000000000000007e7afa00000038b3000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97489c44a000003d25340000001408800000000000003e925c85022000038894000000000000000006a02480000002810000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f49194d8000003b2d700000001849000000000000003eb77c061240000329b0000000000000000005652a00000003090000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f0a1f570000003f79e0000000150a000000000000003efa780542800003eae0000000000000000006a83400000002a10000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fee1e0c16660000002fb1c0000000120c000000000000003fd4700483000002ccc0000000000000000005702800000002410000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46881008104400000021210000000010080000000000000022904004020000020880000000000000000004202000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff94501d580000003f7c000000001450000000000000003edf000514000003ab00000000000000000006c68000000002880000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff136017f00000002ff8000000001360000000000000003ffe0004d8000002fe00000000000000000005f70000000002680000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e881040114000000023200000000010400000000000000026900004100000022800000000000000000004440000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ff01180138000000027c0000000001180000000000000002ee00004600000027000000000000000000004a80000000002200000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e80110013000000002700000000001100000000000000002e800004400000026000000000000000000004a00000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e00120016000000002e00000000001200000000000000003e00000480000002c000000000000000000005400000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c0014001c000000003c00000000001400000000000000003c000005000000038000000000000000000006800000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x78001800180000000038000000000018000000000000000038000006000000030000000000000000000005000000000002000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40001000100000000020000000000010000000000000000020000004000000020000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7feffad68003702c6a000000000000000003ef66e07fac7b7b80000000000000000000005ad0006e058d0000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfefbfffbfffff3fc1663c6badc000000000000000003ff67ed7dbefbdf00000000000000000000007f82cc78d75b0000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffd1f0a1f5727d2b42d40003402848000000000000000003ee06807c28724a00000000000000000000005a80006805080000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f6e9ff7afd6f03b81602c63250000000000000000003fd678c5dba6ad800000000000000000000007702c058c6480000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7fce02d68003702c60000000000000000003ef66e07fac7b7000000000000000000000005ad0006e05880000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89130817442450802900002402040000000000000000003a804804c20424000000000000000000000005200004804000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfefbfffbffe003fc1663c6aa80000000000000000003ff67ed7dbefb8000000000000000000000007f82cc78d5400000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffbdffff5fc003f3db83ad2700000000000000000003effffa7def5f0000000000000000000000007e7b7075a4c00000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b17489f44a4d000330120284220000000000000000000369258859224a0000000000000000000000006602405084000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9d491f4d85c0002d28003202400000000000000000003eb66407524580000000000000000000000005a50006404000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffd1f0a1f570780002d40003402800000000000000000003ee06807c28700000000000000000000000005a80006804000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fea160c1e6607000033800028030000000000000000000037c05005830600000000000000000000000006700005004000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46881008104404000021000020020000000000000000000022804004020400000000000000000000000004200004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fefbf7fff5ff800002e31d5b25c000000000000000000003edd7dff56f800000000000000000000000005c63ab64b0000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eae9f499d4da000002e01443048000000000000000000003e147497126000000000000000000000000005c02886080000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef9f5b1f5f8000002e31903250000000000000000000003edd6ca756c000000000000000000000000005c63206480000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f6e1ff70000003b81602c60000000000000000000003fd678c5db8000000000000000000000000007702c05880000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e881048114400000022010020400000000000000000000026104084120000000000000000000000000004402004000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c22K5 : List ℕ :=
  [0x7fffb7701ff80000003634002a80000000000000000000003edf5505dc0000000000000000000000000006c68005400000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffd3e017f00000002d68002700000000000000000000003ef64e04f80000000000000000000000000005ad0004c00000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e88914013400000002420002200000000000000000000002c904404500000000000000000000000000004840004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89130017000000002900002400000000000000000000003a804804c00000000000000000000000000005200004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e0a16001e0000000032000028000000000000000000000036005005800000000000000000000000000006400004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c0c1c001c000000002c00003000000000000000000000003c006007000000000000000000000000000005800004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40081000100000000020000020000000000000000000000020004004000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ccc9d5be000000000240184c000000000000000000000002c1864b8000000000000000000000000000004803090000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ccc9d5b80000000002401848000000000000000000000002c1864b0000000000000000000000000000004803080000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fefbf7f00000000002e31550000000000000000000000003edd7de0000000000000000000000000000005c62a80000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffbd7ee00000000003541260000000000000000000000003ef25ec0000000000000000000000000000006a82480000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c88914800000000002401040000000000000000000000002c104480000000000000000000000000000004802000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebff7f00000000000392d380000000000000000000000003ab7df0000000000000000000000000000000725a600000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7a899340000000000028211000000000000000000000000038914c00000000000000000000000000000005042000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x769b1700000000000031012000000000000000000000000032925800000000000000000000000000000006202000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eae1e0000000000002a01400000000000000000000000003e147000000000000000000000000000000005402000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ccc1c0000000000002401800000000000000000000000002c186000000000000000000000000000000004802000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40881000000000000020010000000000000000000000000020104000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x729be000000000000030260000000000000000000000000030938000000000000000000000000000000006048000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x729b8000000000000030240000000000000000000000000030930000000000000000000000000000000006040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf000000000000002928000000000000000000000000003ab60000000000000000000000000000000005240000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5fee000000000000002630000000000000000000000000002edc0000000000000000000000000000000004c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42880000000000000020200000000000000000000000000020900000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ff0000000000000002540000000000000000000000000002ee00000000000000000000000000000000004a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4fe00000000000000023800000000000000000000000000027c00000000000000000000000000000000004600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46800000000000000021000000000000000000000000000022800000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e000000000000000022000000000000000000000000000026000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c00000000000000002400000000000000000000000000002c000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x78000000000000000028000000000000000000000000000038000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x70000000000000000030000000000000000000000000000030000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000020000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffffffffffffd3fffffbfffffdfffffffeffdfffff83ffffff7ffffbec3fffeffdfa7ff7ffbf7bbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7f9fffafd6d03ffdf53efbe51f7f9eb68fa9e975603ff77dc7db672803fdf0ba9a07dc6ca3c52340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffbfd7be9a003ffdffbf7aa81fffbefa0ffdea7fc03efa7ef562a80003faf6d34007ef5503f683c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97489f44a490003f25342e42201748929009a10845003e925485422000036890920005484402440200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebd1f499d052000003f29743448001f4994800ba1204c003ca0689000000003a0a4000006890002a00200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f6e1f870000003ff9e03c60001f6e1c000f018070003ee078c000000003f0e00000078c0003800200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e881048110400000023210020400010481000080100400024804080000000022080000004080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffb1ffff7fefffffdfe3ffbffffeb1edefb31ab80003effee07fec7f7bbfba0ff1efee058d6862800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffb1fffb7fef53ffdfe3ffbef9feb1edeab31ab00003effee07fec7b683fba0ff1ea6e058d2862000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffdffffffef83fffffbfffff1fffdffecffdfe00003fffffe7dff7b803fffefedf07fe7ee3f5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f491f4da5d0903f2d743e4a641f4916908b212800003eb56c06d2452003e9a0aa1206c04882840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffffd7be9b003ffdffff7ea81f7ffef30eaf7000003efa7efd62a80003faf7d36007cfd5032c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5b9f57a692003f7df4be5aa01f5b9e920ea56000003eda7ca542a00003ead4d24007ca5403240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7d1fff8554003fbdf53ef3401f7d1e140fa9c000003fd77506db400003cdd0aa8007506803440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfea1fd70698003ff9e63f62801fea1c180b318000003efa6e0562800003faa0d30006e05002840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e88914813440410002721042242001148101008210000002a904404420000024880820004404002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f6f9f872800003ff9f5bc68001f6f98a00eac0000003ee078d000000003f0e50000078d0003200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfff1fd7b000003ffdff3f70001fff16c00bf80000003efa7ee000000003faf6000007ee0002e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89134815042000002f21142440001348108008a00000003480488000000002a084000004880002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97401a448000003f25302a00001740120009800000003a925400000000034890000005400002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebd1f001d050000003f29603400001f0014000b000000003ca0680000000003a0a0000006800002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fee1e001e060000003e31c03800001e0018000e000000003ec0700000000003c0c0000007000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42881000100400000020210020000010001000080000000020804000000000020080000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffb1ffff7feffbffdf83ff3f7bfeb1edee0000000003effee07dec7f5b3fb00fc1cd6e058d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffffffffffffd3ffdffbfffffdf6fbef7c0000000003fff7ff7ffffbec3fef6fbdfa78d75b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5a1f5fa7d2b43f79b03e52e49f0a1c9280000000003edb6805d686a483aa00d81486805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7f9fffafd6d03ffdf53efbe5176e9ab600000000003ff77dc7db672803fcf0ba9a058c6480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffb1fffb7fce03ffdf83ff3c61feb1edc00000000003effee07dec7b003fb00fc1c06e05880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89934817442450802f21102642041308109000000000003691480492042002a800881004804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffbfd7be9a003ffdffbf7aa81f6fbee000000000003efa7ef562a80003faf6d340078d5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffff7fdffff5f4003ffffd3ff2701f7bd7c000000000003fdff5a7df700003efd8be80075a4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b97489f44a490003f25342e42201648928000000000003e925485422000036890920005084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eaf9f491f4d8540003f2d503e02401d49160000000000003e15640692400003c900a80006404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c22K6 : List ℕ :=
  [0x7fff1f0a1f570680003f79a03c02801f0a1c0000000000003eda680542800003aa00d00006804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fae1e0c1e660500003fb140380300160c180000000000003b145006830000034c00a00005004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46881008104404000021210020020010081000000000000022104004020000020800800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffff57b800003f7dffb25c001d5be00000000000003efa7ef800000003eaf70000064b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebd1f499d052000003f29743048001c49800000000000003ca0689000000003a0a4000006080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9f5b1f568000003f7df03250001d5b000000000000003eda74a000000003ead0000006480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f6e1f870000003ff9e02c6000176e000000000000003ee078c000000003f0e0000005880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e881048110400000023210020400010480000000000000024804080000000022080000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fafb7701a680000003fbc002a80001770000000000000003b155500000000034d00000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffd3e017d00000002ff80027000013e0000000000000003efa4e0000000002fa00000004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e88914012400000002720002200001140000000000000002a104400000000024800000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89130015000000002f00002400001300000000000000003480480000000002a000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e0a16001a000000003e00002800001600000000000000003a005000000000034000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c0c1c001c000000003c00003000001c00000000000000003c006000000000038000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40081000100000000020000020000010000000000000000020004000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7feffffe9663f6befe000000000000000003ef66e07fac7b7bb70a0b31ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f601ff787d4f4bfc1603c63a58000000000000000003ef60007d80785237000b01880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7fef53fe9663f6bef0000000000000000003ef66e07fac7b68370a0b31a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffff7701ffec7f4e63f7db83fd2f60000000000000000003edf8005dc06c503ab00dc1480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b15401f4484d0843b01202c42240000000000000000003c920005500484032000901000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffffffdffffffeb83ffdffbefef80000000000000000003fff7fe7dff7b803eef6ead600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebf9f491f4da5d0903f29643a4a600000000000000000003eb46c06d245200360a0a21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff96501f5e87c0a02f79903652c000000000000000000036db000594068002aa00c81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1f601ff70780c03fc1603c63800000000000000000003ef60007d80700037000b01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e881040114404008023010020420000000000000000000024900004100400022000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef9f7fff57be13002e31d5f25c000000000000000000003ed87cfd42a80002c0c5c24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef9f5b9f57a612002e31d4b258000000000000000000003ed87ca542a00002c0c4c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffbf7d1fff8554003fb5f53ef0000000000000000000003fd77506db400003ccd0aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfea1fd70498003fe9662f60000000000000000000003ef26e056280000370a0920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e88914813440410002621042240000000000000000000002a904404420000024080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffff7701ff804e0003f7d382f80000000000000000000003edf8005dc000003ab00980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89924017400440002d211026000000000000000000000036110004900000028800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b15001f000480003b01202c00000000000000000000003c920005400000032000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eae1a001e000500003e01403800000000000000000000003a140006800000034000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ccc14001c000600002c018030000000000000000000000034180005000000028000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40881000100004000020010020000000000000000000000020100004000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef1f6f96062800002e31d58000000000000000000000003ec078d000000002c0c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfff1d55b000003f7d7f0000000000000000000000003efa7ee000000003aab4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e89134814042000002c211400000000000000000000000034804880000000028080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebff770184cc00000392f380000000000000000000000003a97d500000000030990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b974018448000003925300000000000000000000000003a925400000000030880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebd1f0019050000003b29600000000000000000000000003ca06800000000032080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fee1e0016060000002e31c00000000000000000000000003ec0700000000002c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42881000100400000020210000000000000000000000000020804000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eaf80001848000000392c000000000000000000000000003a150000000000030800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff000015500000002f780000000000000000000000000036da000000000002a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5fae0000126000000027b0000000000000000000000000002b140000000000024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46880000104000000021200000000000000000000000000022100000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ff00000138000000027c0000000000000000000000000002ee00000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4e800000110000000023000000000000000000000000000024800000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e00000012000000002600000000000000000000000000002a000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c00000014000000002c000000000000000000000000000034000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x78000000180000000038000000000000000000000000000038000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000100000000020000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019801b850598d5c0000000000000000000000000000028a00006600506280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019801b850598d580000000000000000000000000000028a00006600506200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfeb1fffb7feff0000000000000000000000000000003ef66e07dac7b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019001b0505909400000000000000000000000000000028a00006400504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef1f6fbf77bf57b80000000000000000000000000000003fc078d5c3ae2c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fed1f0a1f572752b00000000000000000000000000000003ec06805c28624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff17601ff687d4e00000000000000000000000000000003ed60005d80684000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019801b850598c000000000000000000000000000000028a00006600504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5a801100130404108000000000000000000000000000000028800004400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7feb176e9e66af560000000000000000000000000000000037c058c5832620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c22K7 : List ℕ :=
  [0x7fffdfeb1fffb5fc000000000000000000000000000000003ef66e07dac5a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x76891308164424500000000000000000000000000000000032804804820400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7edff4501d5cc4e000000000000000000000000000000000349b8005140480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e9b14401d4484c00000000000000000000000000000000034920005100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019001b0505800000000000000000000000000000000028a00006400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fe016001e0607000000000000000000000000000000000036c00005800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42801000100404000000000000000000000000000000000020800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef1f6fbf57b800000000000000000000000000000000003ec078d542a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eefbf7bdd5df000000000000000000000000000000000003e1d75a7166000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7e0a16489c44a0000000000000000000000000000000000036005085020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5eae9d49194d8000000000000000000000000000000000002e146406120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fed1f0a1f570000000000000000000000000000000000003ec06805420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x770a160c166600000000000000000000000000000000000033005004820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46081008104400000000000000000000000000000000000022004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ccd94501d5800000000000000000000000000000000000034190005100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff136017f00000000000000000000000000000000000003ed60004d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4c881040114000000000000000000000000000000000000024100004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab01180138000000000000000000000000000000000000028a00004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5a801100130000000000000000000000000000000000000028800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x76001200160000000000000000000000000000000000000032000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c0014001c0000000000000000000000000000000000000034000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58001800180000000000000000000000000000000000000028000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40001000100000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ccc9d5be0000000000000000000000000000000000000002c1864b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c0c1c4980000000000000000000000000000000000000002c006080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ccc9d5b00000000000000000000000000000000000000002c186480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7feb176e000000000000000000000000000000000000000036c05880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4c081048000000000000000000000000000000000000000024004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eafb77000000000000000000000000000000000000000003a155400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7abbd3e0000000000000000000000000000000000000000038b24c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58889140000000000000000000000000000000000000000028104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x72891300000000000000000000000000000000000000000030804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x760a1600000000000000000000000000000000000000000032004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c0c1c0000000000000000000000000000000000000000002c004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40081000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x729be000000000000000000000000000000000000000000030930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x70898000000000000000000000000000000000000000000030100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x729b0000000000000000000000000000000000000000000030900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5eae000000000000000000000000000000000000000000002a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4ccc0000000000000000000000000000000000000000000024100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40880000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab00000000000000000000000000000000000000000000028800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4fe00000000000000000000000000000000000000000000026800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42800000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x47000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4c000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x70000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffb1ffff7fefd3ffffe3ffbffdffb1fdeeff1efd9af80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdffb1fd7b69a003ffdfe3f7aa81ffb1eda0ff1ea59a700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ead1b491d052000002f29543448001b4914800aa120490400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0158a00000000003541a6000000158a00000d3000500400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54801108000000000025010400000011080000082000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffff7b1ffff7f6f83ffff83ff3f71f7b1fd6cfc1cd59a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdfffffd7be9b003ffdffbf7ea81ffffefb0fbdfa776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fdf975a1f56a692003f75b03e52a0175a1a920d8148510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbf1f6d9f872800003fb9753c68001f6d9ca00ba9a0650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdf7b1fd7b000003ffdf83f70001f7b1ec00fc1c0590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6e89124815042000002b211024400012481080088100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0158aa0000000003541a6800000158aa0000d3400540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54901508800000000035012400000015088000092000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6ead1a4900000000002b29500000001a4900000a8000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c22K8 : List ℕ :=
  [0x54d0150a00000000003541a0000000150a00000d0000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6fa01a0c00000000002b81400000001a0c00000a0000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44801008000000000021010000000010080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffffffb1ffff7fefd3ffdfe3ffbffdfeb1edeeb31ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbfbf601fef85d4d03fbd603ee3651f601e148b0188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdffb1fd7b69a003ffdfe3f7aa81feb1eda0b31a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ffff7701f7ec5f4003fbfb83ad37017701b140dc148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e9a95401b448490003725202a422015401210090100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdf7fdfd7b800003ffdfdbf7c001f7fdee00ead60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ead1b491d052000002f29543448001b4914800a2100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fcf96501f568000003e35903a500016501a000c8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbf1f601f870000003fb9603c60001f601c000b0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a881040110400000022210020400010401000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0158aa0000000003541a6c00000150aa0000c2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0150a80000000003541a4800000150a80000c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7faf1b6d00000000002fb9550000001b6d00000aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0158a00000000003541a6000000158a0000092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54801108000000000025010400000011080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbfd77000000000003fbd3800000017700000098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6a89124000000000002a211000000012400000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54901500000000000035012000000015000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6aa01a0000000000002a01400000001a000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54c01400000000000034018000000014000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40801000000000000020010000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7efdd9801fdd07f8f7ed68003702c6b9801418a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7efdd9801fdd07f8f52d68003702c699801418800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffff7b1ffff7f6f83ffdf83ff3f71f6b1ed6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ead99001f4d0550902d280036024419001410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff9fffffd7be9b003ff1f7be7ea8170eb8b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fdf975a1f56a692003f71b03e52a0170a1890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fafb7601e6e8554003fbc003a834017601a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7efdd9801fd50698002d680037028019801410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x56889100124404100025200022020011001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbf1f6d9f872800003fb1753c6800160c9880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fffdf7b1fd7b000003ffdf83f70001f6b1680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6e89124815042000002b211024400012081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5f0eb4501a6cc000003636002a800014501200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e0a94401a448000003624002a000014401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ead19001d050000002d280034000019001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7f0e16001e060000003e300038000016001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42081000100400000020200020000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0158aa0000000003541a6800000150a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbfdf7dc0000000003f3d7d0000001c598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54901508800000000035012400000014080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6ead1a4900000000002b295000000018480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0150a00000000003541a000000015080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6fa01a0c00000000002b814000000012080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44801008000000000021010000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5f0e9450000000000036340000000014400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7faf136000000000002fb80000000013400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a081040000000000022200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d01180000000000025400000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54801100000000000025000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6a00120000000000002a000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54001400000000000034000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x68001800000000000028000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40001000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7efdc0001fd807e0e6ad68003702c680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1feb1ff7b7defd3fc1663c6bad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7cdd00001d5006c0a42d400034028400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbb1f601fe785d4d03b81602c632400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7efdc0001fd807e0e02d68003702c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6c890000154004408029000024020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fff1feb1fd7b69a003fc1663c6aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c22K9 : List ℕ :=
  [0x7ffff7701f7ec5f4003f3db83ad26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e9a15401b4484900033012028420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ead80001e480540002d280032020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7cdd00001d500680002d400034020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5faa00001a6005000033800028020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44880000104004000021000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef9f7fdf57b800002e31d5b2580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7eac1b491d052000002e014430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fcf96501f568000002e319032400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fbb1f601f870000003b81602c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a881040110400000022010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5f0ea0001a680000003634002a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7efdc00017d00000002d680026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x56088000124000000024200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6c890000150000000029000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5a0a00001a0000000032000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c0c00001c000000002c000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40080000100000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54c0150aa00000000024018480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54c0150a800000000024018400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7faf1b6d00000000002e315400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d0158a000000000035412400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54801108000000000024010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ebfd7700000000000392d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6a891240000000000028210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54901500000000000031010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6aa01a0000000000002a010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54c01400000000000024010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40801000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x520aa000000000000030240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x520a8000000000000030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6ead0000000000000029200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5f0e0000000000000026200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42080000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54d00000000000000025000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4fa00000000000000023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x68000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x50000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019801b850598d580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab000001b800580c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019801b850598d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7cddc0001d5806e0a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58900000190004808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fef1f6b1f77b756b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5aa019001b0505108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6ccd0000155006408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab000001b8005808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x48800000110004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x77c0170eb6062e120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x77c0170a160626100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fab17601e6685500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab019801b8504900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x52801100120404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7cddc0001d5804c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x64890000144004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58900000190004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5aa000001a0004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x64c00000140004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40800000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7700160c960620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c22K10 : List ℕ :=
  [0x7eef1f6b1d55a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x66001208140400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e0eb450184c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5e0a1440184400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5aa01900190400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x77001600160400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c0c8000184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6ccd0000154000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x570a0000124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44080000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ab00000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x48800000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x52000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x64000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54c0150a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c0c9c59800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54001408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4c0c1848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54c01508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x67001208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5c0c9440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7aab1340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x48081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x50901100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x50801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x62001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x54001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x48001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x520a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x70998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x50080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x60880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x52080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x50800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x44800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0]

def c22K : List ℕ :=
  c22K0 ++ c22K1 ++ c22K2 ++ c22K3 ++ c22K4 ++ c22K5 ++ c22K6 ++ c22K7 ++ c22K8 ++ c22K9 ++ c22K10

def c22M0 : List ℤ :=
  [148,
   528,
   -252,
   -122,
   28,
   503,
   -239,
   -441,
   56,
   58,
   64,
   -7,
   88,
   -71,
   -190,
   -120,
   28,
   56,
   56,
   59,
   -7,
   32,
   -7,
   40,
   -7,
   -7,
   -9,
   -5,
   1,
   1038,
   -587,
   -1067,
   168,
   168,
   167,
   -21,
   137,
   -393,
   -1256,
   168,
   324,
   306,
   157,
   -42,
   371,
   -42,
   -42,
   -44,
   -50,
   6,
   -101,
   -160,
   54,
   148,
   160,
   -21,
   143,
   166,
   -42,
   -42,
   -42,
   -21,
   6,
   -21]

def c22M1 : List ℤ :=
  [-42,
   -45,
   6,
   -24,
   -25,
   6,
   6,
   6,
   8,
   -1,
   143,
   -686,
   281,
   127,
   -35,
   -853,
   -1286,
   402,
   749,
   689,
   -105,
   373,
   -105,
   -105,
   -108,
   -55,
   15,
   -440,
   257,
   719,
   399,
   -105,
   784,
   -210,
   -207,
   -202,
   30,
   -104,
   -210,
   -108,
   30,
   -120,
   30,
   30,
   32,
   17,
   -5,
   -22,
   72,
   246,
   -35,
   125,
   -104,
   -101,
   -52,
   15,
   -98,
   -209,
   30,
   -34,
   30,
   30,
   30,
   -5]

def c22M2 : List ℤ :=
  [-36,
   -52,
   15,
   30,
   30,
   15,
   -5,
   15,
   33,
   -5,
   5,
   -5,
   -5,
   -5,
   -3,
   1,
   -1045,
   490,
   894,
   -140,
   -141,
   -131,
   20,
   -202,
   500,
   1530,
   -211,
   463,
   -408,
   -400,
   -201,
   60,
   -198,
   -431,
   60,
   60,
   61,
   64,
   -10,
   266,
   454,
   -137,
   -407,
   -416,
   60,
   -383,
   -426,
   120,
   120,
   121,
   62,
   -20,
   -139,
   60,
   119,
   122,
   -20,
   63,
   64,
   -20,
   -20,
   -20,
   -22,
   4]

def c22M3 : List ℤ :=
  [56,
   -36,
   -142,
   -71,
   20,
   -206,
   60,
   61,
   61,
   -10,
   -40,
   62,
   119,
   61,
   -20,
   59,
   -20,
   -20,
   -20,
   -10,
   4,
   20,
   62,
   -10,
   21,
   -20,
   -20,
   -20,
   4,
   -10,
   -20,
   -10,
   4,
   -10,
   4,
   4,
   4,
   4,
   -1,
   -150,
   305,
   -105,
   -52,
   15,
   443,
   677,
   -205,
   -407,
   -359,
   60,
   -200,
   60,
   60,
   61,
   31,
   -10,
   372,
   -202,
   -598,
   -308,
   90,
   -612,
   181,
   179]

def c22M4 : List ℤ :=
  [175,
   -30,
   -52,
   90,
   181,
   91,
   -30,
   94,
   -30,
   -30,
   -31,
   -16,
   6,
   32,
   -110,
   -411,
   60,
   -193,
   177,
   183,
   92,
   -30,
   178,
   372,
   -60,
   61,
   -60,
   -61,
   -62,
   12,
   61,
   90,
   -30,
   -60,
   -60,
   -30,
   12,
   -30,
   -63,
   12,
   -10,
   12,
   12,
   12,
   6,
   -3,
   -21,
   -52,
   15,
   62,
   61,
   -10,
   90,
   92,
   -30,
   -30,
   -30,
   -16,
   6,
   66,
   -30,
   -62,
   -61,
   12]

def c22M5 : List ℤ :=
  [-30,
   -30,
   12,
   12,
   12,
   12,
   -3,
   4,
   -11,
   -30,
   -16,
   6,
   -31,
   12,
   12,
   12,
   6,
   -3,
   -3,
   6,
   12,
   12,
   -3,
   6,
   6,
   -3,
   -3,
   -3,
   -3,
   -1,
   1,
   244,
   -105,
   -199,
   30,
   30,
   30,
   -5,
   57,
   -140,
   -414,
   60,
   -131,
   119,
   123,
   61,
   -20,
   61,
   121,
   -20,
   -20,
   -20,
   -20,
   4,
   -109,
   -190,
   60,
   183,
   181,
   -30,
   174,
   184,
   -60,
   -60]

def c22M6 : List ℤ :=
  [-61,
   -31,
   12,
   61,
   -30,
   -60,
   -61,
   12,
   -30,
   -30,
   12,
   12,
   12,
   12,
   -3,
   -46,
   30,
   126,
   63,
   -20,
   176,
   -60,
   -60,
   -62,
   12,
   30,
   -60,
   -124,
   -61,
   24,
   -61,
   24,
   24,
   25,
   12,
   -6,
   -20,
   -61,
   12,
   -20,
   24,
   24,
   24,
   -6,
   12,
   24,
   12,
   -6,
   12,
   -6,
   -6,
   -6,
   -6,
   2,
   -1,
   6,
   30,
   -5,
   21,
   -20,
   -20,
   -10,
   4,
   -31]

def c22M7 : List ℤ :=
  [-61,
   12,
   -10,
   12,
   12,
   12,
   -3,
   -20,
   -31,
   12,
   24,
   24,
   12,
   -6,
   12,
   24,
   -6,
   4,
   -6,
   -6,
   -6,
   -3,
   2,
   -6,
   4,
   13,
   12,
   -3,
   12,
   12,
   -6,
   -6,
   -6,
   -6,
   2,
   4,
   -3,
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
   2,
   -1,
   13,
   -21,
   6,
   4,
   -1,
   -34,
   -55,
   15,
   32,
   30,
   -5,
   21,
   -5,
   -5]

def c22M8 : List ℤ :=
  [-6,
   -3,
   1,
   -34,
   20,
   62,
   31,
   -10,
   64,
   -20,
   -20,
   -20,
   4,
   7,
   -11,
   -22,
   -11,
   4,
   -10,
   4,
   4,
   4,
   2,
   -1,
   -5,
   17,
   59,
   -10,
   31,
   -30,
   -31,
   -16,
   6,
   -31,
   -62,
   12,
   -11,
   12,
   12,
   12,
   -3,
   -12,
   -16,
   6,
   12,
   13,
   6,
   -3,
   6,
   12,
   -3,
   2,
   -3,
   -3,
   -3,
   -1,
   1,
   8,
   15,
   -5,
   -20,
   -22,
   4,
   -31]

def c22M9 : List ℤ :=
  [-30,
   12,
   12,
   12,
   6,
   -3,
   -20,
   12,
   24,
   25,
   -6,
   13,
   12,
   -6,
   -6,
   -6,
   -6,
   2,
   -1,
   4,
   12,
   6,
   -3,
   12,
   -6,
   -6,
   -6,
   -3,
   2,
   1,
   -3,
   -6,
   -6,
   2,
   -3,
   -3,
   2,
   2,
   2,
   2,
   1,
   -1,
   1,
   -1,
   -5,
   -3,
   1,
   -10,
   4,
   4,
   4,
   -1,
   -3,
   6,
   12,
   6,
   -3,
   6,
   -3,
   -3,
   -3,
   -1,
   1,
   4]

def c22M10 : List ℤ :=
  [12,
   -3,
   4,
   -6,
   -6,
   -6,
   2,
   -3,
   -6,
   -3,
   2,
   -3,
   2,
   2,
   2,
   2,
   -1,
   1,
   2,
   -1,
   -3,
   -3,
   -1,
   1,
   -3,
   -6,
   2,
   -1,
   2,
   2,
   2,
   1,
   -1,
   -1,
   -1,
   1,
   2,
   2,
   2,
   -1,
   1,
   2,
   1,
   -1,
   1,
   -1,
   -1,
   -1,
   -1,
   -1,
   1]

def c22M : List ℤ :=
  c22M0 ++ c22M1 ++ c22M2 ++ c22M3 ++ c22M4 ++ c22M5 ++ c22M6 ++ c22M7 ++ c22M8 ++ c22M9 ++ c22M10

theorem c22Head : 690 < c22E.length ∧ c22M.length = c22E.length ∧
    List.IsChain (fun a b => lexLT a b = true) c22E := by
  decide +kernel

theorem c22Len : c22E.length = 691 := by
  decide +kernel

theorem c22Rows0 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (0 + j) := by
  decide +kernel

theorem c22Rows1 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (8 + j) := by
  decide +kernel

theorem c22Rows2 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (16 + j) := by
  decide +kernel

theorem c22Rows3 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (24 + j) := by
  decide +kernel

theorem c22Rows4 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (32 + j) := by
  decide +kernel

theorem c22Rows5 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (40 + j) := by
  decide +kernel

theorem c22Rows6 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (48 + j) := by
  decide +kernel

theorem c22Rows7 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (56 + j) := by
  decide +kernel

theorem c22Rows8 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (64 + j) := by
  decide +kernel

theorem c22Rows9 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (72 + j) := by
  decide +kernel

theorem c22Rows10 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (80 + j) := by
  decide +kernel

theorem c22Rows11 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (88 + j) := by
  decide +kernel

theorem c22Rows12 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (96 + j) := by
  decide +kernel

theorem c22Rows13 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (104 + j) := by
  decide +kernel

theorem c22Rows14 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (112 + j) := by
  decide +kernel

theorem c22Rows15 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (120 + j) := by
  decide +kernel

theorem c22Rows16 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (128 + j) := by
  decide +kernel

theorem c22Rows17 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (136 + j) := by
  decide +kernel

theorem c22Rows18 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (144 + j) := by
  decide +kernel

theorem c22Rows19 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (152 + j) := by
  decide +kernel

theorem c22Rows20 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (160 + j) := by
  decide +kernel

theorem c22Rows21 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (168 + j) := by
  decide +kernel

theorem c22Rows22 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (176 + j) := by
  decide +kernel

theorem c22Rows23 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (184 + j) := by
  decide +kernel

theorem c22Rows24 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (192 + j) := by
  decide +kernel

theorem c22Rows25 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (200 + j) := by
  decide +kernel

theorem c22Rows26 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (208 + j) := by
  decide +kernel

theorem c22Rows27 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (216 + j) := by
  decide +kernel

theorem c22Rows28 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (224 + j) := by
  decide +kernel

theorem c22Rows29 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (232 + j) := by
  decide +kernel

theorem c22Rows30 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (240 + j) := by
  decide +kernel

theorem c22Rows31 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (248 + j) := by
  decide +kernel

theorem c22Rows32 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (256 + j) := by
  decide +kernel

theorem c22Rows33 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (264 + j) := by
  decide +kernel

theorem c22Rows34 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (272 + j) := by
  decide +kernel

theorem c22Rows35 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (280 + j) := by
  decide +kernel

theorem c22Rows36 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (288 + j) := by
  decide +kernel

theorem c22Rows37 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (296 + j) := by
  decide +kernel

theorem c22Rows38 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (304 + j) := by
  decide +kernel

theorem c22Rows39 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (312 + j) := by
  decide +kernel

theorem c22Rows40 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (320 + j) := by
  decide +kernel

theorem c22Rows41 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (328 + j) := by
  decide +kernel

theorem c22Rows42 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (336 + j) := by
  decide +kernel

theorem c22Rows43 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (344 + j) := by
  decide +kernel

theorem c22Rows44 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (352 + j) := by
  decide +kernel

theorem c22Rows45 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (360 + j) := by
  decide +kernel

theorem c22Rows46 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (368 + j) := by
  decide +kernel

theorem c22Rows47 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (376 + j) := by
  decide +kernel

theorem c22Rows48 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (384 + j) := by
  decide +kernel

theorem c22Rows49 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (392 + j) := by
  decide +kernel

theorem c22Rows50 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (400 + j) := by
  decide +kernel

theorem c22Rows51 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (408 + j) := by
  decide +kernel

theorem c22Rows52 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (416 + j) := by
  decide +kernel

theorem c22Rows53 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (424 + j) := by
  decide +kernel

theorem c22Rows54 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (432 + j) := by
  decide +kernel

theorem c22Rows55 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (440 + j) := by
  decide +kernel

theorem c22Rows56 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (448 + j) := by
  decide +kernel

theorem c22Rows57 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (456 + j) := by
  decide +kernel

theorem c22Rows58 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (464 + j) := by
  decide +kernel

theorem c22Rows59 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (472 + j) := by
  decide +kernel

theorem c22Rows60 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (480 + j) := by
  decide +kernel

theorem c22Rows61 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (488 + j) := by
  decide +kernel

theorem c22Rows62 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (496 + j) := by
  decide +kernel

theorem c22Rows63 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (504 + j) := by
  decide +kernel

theorem c22Rows64 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (512 + j) := by
  decide +kernel

theorem c22Rows65 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (520 + j) := by
  decide +kernel

theorem c22Rows66 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (528 + j) := by
  decide +kernel

theorem c22Rows67 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (536 + j) := by
  decide +kernel

theorem c22Rows68 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (544 + j) := by
  decide +kernel

theorem c22Rows69 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (552 + j) := by
  decide +kernel

theorem c22Rows70 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (560 + j) := by
  decide +kernel

theorem c22Rows71 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (568 + j) := by
  decide +kernel

theorem c22Rows72 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (576 + j) := by
  decide +kernel

theorem c22Rows73 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (584 + j) := by
  decide +kernel

theorem c22Rows74 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (592 + j) := by
  decide +kernel

theorem c22Rows75 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (600 + j) := by
  decide +kernel

theorem c22Rows76 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (608 + j) := by
  decide +kernel

theorem c22Rows77 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (616 + j) := by
  decide +kernel

theorem c22Rows78 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (624 + j) := by
  decide +kernel

theorem c22Rows79 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (632 + j) := by
  decide +kernel

theorem c22Rows80 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (640 + j) := by
  decide +kernel

theorem c22Rows81 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (648 + j) := by
  decide +kernel

theorem c22Rows82 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (656 + j) := by
  decide +kernel

theorem c22Rows83 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (664 + j) := by
  decide +kernel

theorem c22Rows84 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (672 + j) := by
  decide +kernel

theorem c22Rows85 : ∀ j < 8, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (680 + j) := by
  decide +kernel

theorem c22Rows86 : ∀ j < 3, FastRowAt (2 ^ 22) 690 c22E c22T c22K c22M (688 + j) := by
  decide +kernel

theorem c22Fast : CertFast (2 ^ 22) c22E c22T c22K c22M 690 := by
  refine ⟨c22Head.1, c22Head.2.1, c22Head.2.2, fun i hi => ?_⟩
  rw [c22Len] at hi
  rcases Nat.lt_or_ge i 8 with h | h
  · exact rows_of_block c22Rows0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block c22Rows1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h
  · exact rows_of_block c22Rows2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block c22Rows3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 40 with h | h
  · exact rows_of_block c22Rows4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block c22Rows5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 56 with h | h
  · exact rows_of_block c22Rows6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block c22Rows7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 72 with h | h
  · exact rows_of_block c22Rows8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 80 with h | h
  · exact rows_of_block c22Rows9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 88 with h | h
  · exact rows_of_block c22Rows10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 96 with h | h
  · exact rows_of_block c22Rows11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 104 with h | h
  · exact rows_of_block c22Rows12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 112 with h | h
  · exact rows_of_block c22Rows13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 120 with h | h
  · exact rows_of_block c22Rows14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 128 with h | h
  · exact rows_of_block c22Rows15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 136 with h | h
  · exact rows_of_block c22Rows16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 144 with h | h
  · exact rows_of_block c22Rows17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 152 with h | h
  · exact rows_of_block c22Rows18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 160 with h | h
  · exact rows_of_block c22Rows19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 168 with h | h
  · exact rows_of_block c22Rows20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 176 with h | h
  · exact rows_of_block c22Rows21 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 184 with h | h
  · exact rows_of_block c22Rows22 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 192 with h | h
  · exact rows_of_block c22Rows23 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 200 with h | h
  · exact rows_of_block c22Rows24 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 208 with h | h
  · exact rows_of_block c22Rows25 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 216 with h | h
  · exact rows_of_block c22Rows26 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 224 with h | h
  · exact rows_of_block c22Rows27 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 232 with h | h
  · exact rows_of_block c22Rows28 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 240 with h | h
  · exact rows_of_block c22Rows29 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 248 with h | h
  · exact rows_of_block c22Rows30 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 256 with h | h
  · exact rows_of_block c22Rows31 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 264 with h | h
  · exact rows_of_block c22Rows32 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 272 with h | h
  · exact rows_of_block c22Rows33 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 280 with h | h
  · exact rows_of_block c22Rows34 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 288 with h | h
  · exact rows_of_block c22Rows35 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 296 with h | h
  · exact rows_of_block c22Rows36 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 304 with h | h
  · exact rows_of_block c22Rows37 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 312 with h | h
  · exact rows_of_block c22Rows38 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 320 with h | h
  · exact rows_of_block c22Rows39 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 328 with h | h
  · exact rows_of_block c22Rows40 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 336 with h | h
  · exact rows_of_block c22Rows41 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 344 with h | h
  · exact rows_of_block c22Rows42 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 352 with h | h
  · exact rows_of_block c22Rows43 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 360 with h | h
  · exact rows_of_block c22Rows44 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 368 with h | h
  · exact rows_of_block c22Rows45 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 376 with h | h
  · exact rows_of_block c22Rows46 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 384 with h | h
  · exact rows_of_block c22Rows47 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 392 with h | h
  · exact rows_of_block c22Rows48 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 400 with h | h
  · exact rows_of_block c22Rows49 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 408 with h | h
  · exact rows_of_block c22Rows50 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 416 with h | h
  · exact rows_of_block c22Rows51 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 424 with h | h
  · exact rows_of_block c22Rows52 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 432 with h | h
  · exact rows_of_block c22Rows53 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 440 with h | h
  · exact rows_of_block c22Rows54 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 448 with h | h
  · exact rows_of_block c22Rows55 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 456 with h | h
  · exact rows_of_block c22Rows56 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 464 with h | h
  · exact rows_of_block c22Rows57 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 472 with h | h
  · exact rows_of_block c22Rows58 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 480 with h | h
  · exact rows_of_block c22Rows59 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 488 with h | h
  · exact rows_of_block c22Rows60 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 496 with h | h
  · exact rows_of_block c22Rows61 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 504 with h | h
  · exact rows_of_block c22Rows62 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 512 with h | h
  · exact rows_of_block c22Rows63 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 520 with h | h
  · exact rows_of_block c22Rows64 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 528 with h | h
  · exact rows_of_block c22Rows65 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 536 with h | h
  · exact rows_of_block c22Rows66 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 544 with h | h
  · exact rows_of_block c22Rows67 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 552 with h | h
  · exact rows_of_block c22Rows68 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 560 with h | h
  · exact rows_of_block c22Rows69 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 568 with h | h
  · exact rows_of_block c22Rows70 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 576 with h | h
  · exact rows_of_block c22Rows71 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 584 with h | h
  · exact rows_of_block c22Rows72 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 592 with h | h
  · exact rows_of_block c22Rows73 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 600 with h | h
  · exact rows_of_block c22Rows74 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 608 with h | h
  · exact rows_of_block c22Rows75 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 616 with h | h
  · exact rows_of_block c22Rows76 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 624 with h | h
  · exact rows_of_block c22Rows77 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 632 with h | h
  · exact rows_of_block c22Rows78 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 640 with h | h
  · exact rows_of_block c22Rows79 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 648 with h | h
  · exact rows_of_block c22Rows80 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 656 with h | h
  · exact rows_of_block c22Rows81 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 664 with h | h
  · exact rows_of_block c22Rows82 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 672 with h | h
  · exact rows_of_block c22Rows83 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 680 with h | h
  · exact rows_of_block c22Rows84 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 688 with h | h
  · exact rows_of_block c22Rows85 i (by omega) (by omega)
  exact rows_of_block c22Rows86 i (by omega) (by omega)

theorem c22Cert_valid :
    CertValid (2 ^ 22) c22E (fastC c22T) (fastU c22E.length c22K) c22M 690 :=
  certFast_valid c22Fast


/-! Certificate `botF`:  (187 elements). -/

def botFE0 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 3, 3, 3, 3, 3],
   [2, 2, 2, 2, 2, 3, 3, 3, 9],
   [2, 2, 2, 2, 2, 3, 3, 27],
   [2, 2, 2, 2, 2, 3, 9, 9],
   [2, 2, 2, 2, 2, 9, 27],
   [2, 2, 2, 2, 3, 3, 3, 3, 6],
   [2, 2, 2, 2, 3, 3, 3, 18],
   [2, 2, 2, 2, 3, 3, 6, 9],
   [2, 2, 2, 2, 3, 3, 54],
   [2, 2, 2, 2, 3, 6, 27],
   [2, 2, 2, 2, 3, 9, 18],
   [2, 2, 2, 2, 6, 9, 9],
   [2, 2, 2, 2, 9, 54],
   [2, 2, 2, 2, 18, 27],
   [2, 2, 2, 3, 3, 3, 3, 3, 4],
   [2, 2, 2, 3, 3, 3, 3, 12],
   [2, 2, 2, 3, 3, 3, 4, 9],
   [2, 2, 2, 3, 3, 3, 6, 6],
   [2, 2, 2, 3, 3, 3, 36],
   [2, 2, 2, 3, 3, 4, 27],
   [2, 2, 2, 3, 3, 6, 18],
   [2, 2, 2, 3, 3, 9, 12],
   [2, 2, 2, 3, 3, 108],
   [2, 2, 2, 3, 4, 9, 9],
   [2, 2, 2, 3, 6, 6, 9],
   [2, 2, 2, 3, 6, 54],
   [2, 2, 2, 3, 9, 36],
   [2, 2, 2, 3, 12, 27],
   [2, 2, 2, 3, 18, 18],
   [2, 2, 2, 4, 9, 27],
   [2, 2, 2, 6, 6, 27],
   [2, 2, 2, 6, 9, 18],
   [2, 2, 2, 9, 9, 12],
   [2, 2, 2, 9, 108],
   [2, 2, 2, 18, 54],
   [2, 2, 2, 27, 36],
   [2, 2, 3, 3, 3, 3, 3, 8],
   [2, 2, 3, 3, 3, 3, 4, 6],
   [2, 2, 3, 3, 3, 3, 24],
   [2, 2, 3, 3, 3, 4, 18],
   [2, 2, 3, 3, 3, 6, 12],
   [2, 2, 3, 3, 3, 8, 9],
   [2, 2, 3, 3, 3, 72],
   [2, 2, 3, 3, 4, 6, 9],
   [2, 2, 3, 3, 4, 54],
   [2, 2, 3, 3, 6, 6, 6],
   [2, 2, 3, 3, 6, 36],
   [2, 2, 3, 3, 8, 27],
   [2, 2, 3, 3, 9, 24],
   [2, 2, 3, 3, 12, 18],
   [2, 2, 3, 3, 216],
   [2, 2, 3, 4, 6, 27],
   [2, 2, 3, 4, 9, 18],
   [2, 2, 3, 6, 6, 18],
   [2, 2, 3, 6, 9, 12],
   [2, 2, 3, 6, 108],
   [2, 2, 3, 8, 9, 9],
   [2, 2, 3, 9, 72],
   [2, 2, 3, 12, 54],
   [2, 2, 3, 18, 36],
   [2, 2, 4, 6, 9, 9],
   [2, 2, 4, 9, 54],
   [2, 2, 4, 18, 27],
   [2, 2, 6, 6, 6, 9]]

def botFE1 : List (List ℕ) :=
  [[2, 2, 6, 6, 54],
   [2, 2, 6, 9, 36],
   [2, 2, 6, 18, 18],
   [2, 2, 8, 9, 27],
   [2, 2, 9, 9, 24],
   [2, 2, 9, 12, 18],
   [2, 2, 9, 216],
   [2, 2, 18, 108],
   [2, 2, 36, 54],
   [2, 3, 3, 3, 3, 3, 4, 4],
   [2, 3, 3, 3, 3, 4, 12],
   [2, 3, 3, 3, 3, 6, 8],
   [2, 3, 3, 3, 4, 4, 9],
   [2, 3, 3, 3, 4, 6, 6],
   [2, 3, 3, 3, 4, 36],
   [2, 3, 3, 3, 6, 24],
   [2, 3, 3, 3, 8, 18],
   [2, 3, 3, 3, 12, 12],
   [2, 3, 3, 4, 4, 27],
   [2, 3, 3, 4, 6, 18],
   [2, 3, 3, 4, 9, 12],
   [2, 3, 3, 4, 108],
   [2, 3, 3, 6, 6, 12],
   [2, 3, 3, 6, 8, 9],
   [2, 3, 3, 6, 72],
   [2, 3, 3, 12, 36],
   [2, 3, 3, 18, 24],
   [2, 3, 4, 4, 9, 9],
   [2, 3, 4, 6, 6, 9],
   [2, 3, 4, 6, 54],
   [2, 3, 4, 9, 36],
   [2, 3, 4, 12, 27],
   [2, 3, 4, 18, 18],
   [2, 3, 6, 6, 6, 6],
   [2, 3, 6, 6, 36],
   [2, 3, 6, 8, 27],
   [2, 3, 6, 9, 24],
   [2, 3, 6, 12, 18],
   [2, 3, 6, 216],
   [2, 3, 8, 9, 18],
   [2, 3, 9, 12, 12],
   [2, 3, 12, 108],
   [2, 3, 18, 72],
   [2, 3, 36, 36],
   [2, 4, 4, 9, 27],
   [2, 4, 6, 6, 27],
   [2, 4, 6, 9, 18],
   [2, 4, 9, 9, 12],
   [2, 4, 9, 108],
   [2, 4, 18, 54],
   [2, 4, 27, 36],
   [2, 6, 6, 6, 18],
   [2, 6, 6, 9, 12],
   [2, 6, 6, 108],
   [2, 6, 18, 36],
   [2, 8, 18, 27],
   [2, 9, 12, 36],
   [2, 9, 18, 24],
   [2, 12, 18, 18],
   [2, 18, 216],
   [2, 36, 108],
   [3, 3, 3, 3, 3, 4, 8],
   [3, 3, 3, 3, 4, 4, 6],
   [3, 3, 3, 3, 4, 24]]

def botFE2 : List (List ℕ) :=
  [[3, 3, 3, 3, 8, 12],
   [3, 3, 3, 4, 4, 18],
   [3, 3, 3, 4, 6, 12],
   [3, 3, 3, 4, 8, 9],
   [3, 3, 3, 4, 72],
   [3, 3, 3, 6, 6, 8],
   [3, 3, 3, 8, 36],
   [3, 3, 3, 12, 24],
   [3, 3, 4, 4, 6, 9],
   [3, 3, 4, 4, 54],
   [3, 3, 4, 6, 6, 6],
   [3, 3, 4, 6, 36],
   [3, 3, 4, 8, 27],
   [3, 3, 4, 9, 24],
   [3, 3, 4, 12, 18],
   [3, 3, 4, 216],
   [3, 3, 6, 6, 24],
   [3, 3, 6, 12, 12],
   [3, 3, 8, 9, 12],
   [3, 3, 12, 72],
   [3, 3, 24, 36],
   [3, 4, 4, 9, 18],
   [3, 4, 6, 6, 18],
   [3, 4, 6, 9, 12],
   [3, 4, 8, 9, 9],
   [3, 4, 9, 72],
   [3, 4, 12, 54],
   [3, 4, 18, 36],
   [3, 6, 6, 6, 12],
   [3, 6, 6, 8, 9],
   [3, 6, 6, 72],
   [3, 6, 12, 36],
   [3, 8, 9, 36],
   [3, 8, 12, 27],
   [3, 9, 12, 24],
   [3, 12, 12, 18],
   [3, 12, 216],
   [3, 36, 72],
   [4, 4, 6, 9, 9],
   [4, 4, 9, 54],
   [4, 6, 6, 6, 9],
   [4, 6, 6, 54],
   [4, 6, 9, 36],
   [4, 8, 9, 27],
   [4, 9, 9, 24],
   [4, 9, 12, 18],
   [4, 9, 216],
   [4, 36, 54],
   [6, 6, 6, 6, 6],
   [6, 6, 6, 36],
   [6, 6, 8, 27],
   [6, 6, 9, 24],
   [6, 6, 12, 18],
   [6, 6, 216],
   [6, 36, 36],
   [8, 27, 36],
   [9, 24, 36],
   [12, 18, 36],
   [36, 216]]

def botFE : List (List ℕ) :=
  botFE0 ++ botFE1 ++ botFE2

def botFT0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 3, 3), (5, 2, 3), (14, 2, 2)],
   [(2, 3, 9), (3, 3, 3), (6, 2, 9), (7, 2, 3), (16, 2, 2)],
   [(4, 3, 3), (8, 2, 27), (9, 2, 3), (19, 2, 2)],
   [(4, 3, 9), (10, 2, 9), (11, 2, 3), (23, 2, 2)],
   [(12, 2, 27), (13, 2, 9), (29, 2, 2)],
   [(6, 3, 6), (7, 3, 3), (15, 2, 6), (17, 2, 3), (37, 2, 2)],
   [(8, 3, 18), (10, 3, 3), (18, 2, 18), (20, 2, 3), (39, 2, 2)],
   [(8, 6, 9), (9, 3, 9), (10, 3, 6), (11, 3, 3), (20, 2, 9), (21, 2, 6), (24, 2, 3), (43, 2, 2)],
   [(12, 3, 3), (22, 2, 54), (25, 2, 3), (44, 2, 2)],
   [(13, 3, 6), (25, 2, 27), (27, 2, 6), (30, 2, 3), (51, 2, 2)],
   [(12, 3, 18), (13, 3, 9), (26, 2, 18), (28, 2, 9), (31, 2, 3), (52, 2, 2)],
   [(12, 6, 9), (31, 2, 9), (32, 2, 6), (60, 2, 2)],
   [(33, 2, 54), (34, 2, 9), (61, 2, 2)],
   [(34, 2, 27), (35, 2, 18), (62, 2, 2)],
   [(15, 3, 4), (16, 3, 3), (36, 2, 4), (37, 2, 3), (73, 2, 2)],
   [(18, 3, 12), (21, 3, 3), (38, 2, 12), (40, 2, 3), (74, 2, 2)],
   [(18, 4, 9), (19, 3, 9), (21, 3, 4), (23, 3, 3), (39, 2, 9), (41, 2, 4), (43, 2, 3), (76, 2, 2)],
   [(18, 6, 6), (20, 3, 6), (24, 3, 3), (40, 2, 6), (45, 2, 3), (77, 2, 2)],
   [(22, 3, 36), (26, 3, 3), (42, 2, 36), (46, 2, 3), (78, 2, 2)],
   [(22, 4, 27), (27, 3, 4), (29, 3, 3), (44, 2, 27), (47, 2, 4), (51, 2, 3), (82, 2, 2)],
   [(22, 6, 18), (25, 3, 18), (28, 3, 6), (31, 3, 3), (46, 2, 18), (49, 2, 6), (53, 2, 3), (83, 2, 2)],
   [(22, 9, 12), (26, 3, 12), (27, 3, 9), (32, 3, 3), (48, 2, 12), (49, 2, 9), (54, 2, 3), (84, 2, 2)],
   [(33, 3, 3), (50, 2, 108), (55, 2, 3), (85, 2, 2)],
   [(26, 4, 9), (29, 3, 9), (32, 3, 4), (52, 2, 9), (56, 2, 4), (60, 2, 3), (91, 2, 2)],
   [(25, 6, 9), (26, 6, 6), (30, 3, 9), (31, 3, 6), (53, 2, 9), (54, 2, 6), (63, 2, 3), (92, 2, 2)],
   [(34, 3, 6), (55, 2, 54), (58, 2, 6), (64, 2, 3), (93, 2, 2)],
   [(33, 3, 36), (35, 3, 9), (57, 2, 36), (59, 2, 9), (65, 2, 3), (94, 2, 2)],
   [(35, 3, 12), (58, 2, 27), (95, 2, 2)],
   [(34, 3, 18), (59, 2, 18), (66, 2, 3), (96, 2, 2)],
   [(33, 4, 27), (35, 4, 9), (61, 2, 27), (62, 2, 9), (67, 2, 4), (108, 2, 2)],
   [(35, 6, 6), (64, 2, 27), (109, 2, 2)],
   [(33, 6, 18), (34, 6, 9), (65, 2, 18), (66, 2, 9), (69, 2, 6), (110, 2, 2)],
   [(33, 9, 12), (68, 2, 12), (69, 2, 9), (111, 2, 2)],
   [(70, 2, 108), (71, 2, 9), (112, 2, 2)],
   [(71, 2, 54), (72, 2, 18), (113, 2, 2)],
   [(72, 2, 27), (114, 2, 2)],
   [(38, 3, 8), (41, 3, 3), (75, 2, 3), (125, 2, 2)],
   [(38, 4, 6), (39, 3, 6), (40, 3, 4), (43, 3, 3), (74, 2, 6), (75, 2, 4), (77, 2, 3), (126, 2, 2)],
   [(42, 3, 24), (48, 3, 3), (79, 2, 3), (127, 2, 2)],
   [(42, 4, 18), (44, 3, 18), (49, 3, 4), (52, 3, 3), (78, 2, 18), (80, 2, 4), (83, 2, 3), (129, 2, 2)],
   [(42, 6, 12), (46, 3, 12), (49, 3, 6), (54, 3, 3), (79, 2, 12), (81, 2, 6), (86, 2, 3), (130, 2, 2)],
   [(42, 8, 9), (47, 3, 9), (48, 3, 8), (56, 3, 3), (80, 2, 9), (87, 2, 3), (131, 2, 2)],
   [(50, 3, 72), (57, 3, 3), (88, 2, 3), (132, 2, 2)],
   [(44, 6, 9), (46, 4, 9), (48, 4, 6), (51, 3, 9), (52, 3, 6), (54, 3, 4), (60, 3, 3), (83, 2, 9), (84, 2, 6), (87, 2, 4), (92, 2, 3), (136, 2, 2)],
   [(50, 4, 54), (58, 3, 4), (61, 3, 3), (85, 2, 54), (93, 2, 3), (137, 2, 2)],
   [(46, 6, 6), (53, 3, 6), (63, 3, 3), (86, 2, 6), (97, 2, 3), (138, 2, 2)],
   [(50, 6, 36), (55, 3, 36), (59, 3, 6), (65, 3, 3), (88, 2, 36), (89, 2, 6), (98, 2, 3), (139, 2, 2)],
   [(50, 8, 27), (67, 3, 3), (99, 2, 3), (140, 2, 2)],
   [(50, 9, 24), (57, 3, 24), (68, 3, 3), (90, 2, 9), (100, 2, 3), (141, 2, 2)],
   [(50, 12, 18), (58, 3, 18), (59, 3, 12), (69, 3, 3), (89, 2, 18), (90, 2, 12), (101, 2, 3), (142, 2, 2)],
   [(70, 3, 3), (102, 2, 3), (143, 2, 2)],
   [(55, 4, 27), (62, 3, 6), (93, 2, 27), (95, 2, 6), (99, 2, 4), (109, 2, 3)],
   [(57, 4, 18), (59, 4, 9), (61, 3, 18), (62, 3, 9), (69, 3, 4), (94, 2, 18), (96, 2, 9), (103, 2, 4), (110, 2, 3), (149, 2, 2)],
   [(55, 6, 18), (59, 6, 6), (64, 3, 18), (66, 3, 6), (98, 2, 18), (101, 2, 6), (115, 2, 3), (150, 2, 2)],
   [(55, 9, 12), (57, 6, 12), (58, 6, 9), (65, 3, 12), (69, 3, 6), (100, 2, 12), (101, 2, 9), (104, 2, 6), (116, 2, 3), (151, 2, 2)],
   [(71, 3, 6), (102, 2, 108), (105, 2, 6), (117, 2, 3)],
   [(57, 8, 9), (67, 3, 9), (68, 3, 8), (103, 2, 9), (152, 2, 2)],
   [(70, 3, 72), (106, 2, 9), (153, 2, 2)],
   [(72, 3, 12), (105, 2, 54), (154, 2, 2)],
   [(71, 3, 36), (72, 3, 18), (106, 2, 36), (107, 2, 18), (118, 2, 3), (155, 2, 2)],
   [(61, 6, 9), (65, 4, 9), (68, 4, 6), (110, 2, 9), (111, 2, 6), (166, 2, 2)],
   [(70, 4, 54), (72, 4, 9), (112, 2, 54), (113, 2, 9), (167, 2, 2)],
   [(71, 4, 27), (113, 2, 27), (114, 2, 18), (119, 2, 4)],
   [(64, 6, 9), (65, 6, 6), (115, 2, 9), (116, 2, 6), (168, 2, 2)]]

def botFT1 : List (List (ℕ × ℕ × ℕ)) :=
  [[(72, 6, 6), (117, 2, 54), (169, 2, 2)],
   [(70, 6, 36), (72, 6, 9), (118, 2, 9), (120, 2, 6), (170, 2, 2)],
   [(71, 6, 18), (118, 2, 18), (122, 2, 6)],
   [(70, 8, 27), (119, 2, 9), (171, 2, 2)],
   [(70, 9, 24), (121, 2, 9), (172, 2, 2)],
   [(70, 12, 18), (71, 9, 12), (120, 2, 18), (121, 2, 12), (122, 2, 9), (173, 2, 2)],
   [(123, 2, 9), (174, 2, 2)],
   [(123, 2, 108), (124, 2, 18)],
   [(124, 2, 54), (175, 2, 2)],
   [(74, 3, 4), (76, 3, 3), (125, 2, 4), (126, 2, 3)],
   [(78, 3, 12), (81, 3, 4), (84, 3, 3), (127, 2, 12), (128, 2, 4), (130, 2, 3)],
   [(79, 3, 8), (80, 3, 6), (87, 3, 3), (128, 2, 6), (133, 2, 3)],
   [(78, 4, 9), (82, 3, 9), (84, 3, 4), (91, 3, 3), (129, 2, 9), (131, 2, 4), (136, 2, 3)],
   [(78, 6, 6), (79, 4, 6), (83, 3, 6), (86, 3, 4), (92, 3, 3), (130, 2, 6), (133, 2, 4), (138, 2, 3)],
   [(85, 3, 36), (89, 3, 4), (94, 3, 3), (132, 2, 36), (134, 2, 4), (139, 2, 3)],
   [(88, 3, 24), (90, 3, 6), (100, 3, 3), (135, 2, 6), (144, 2, 3)],
   [(90, 3, 8), (103, 3, 3), (134, 2, 18)],
   [(89, 3, 12), (104, 3, 3), (135, 2, 12), (145, 2, 3)],
   [(85, 4, 27), (95, 3, 4), (108, 3, 3), (137, 2, 27), (140, 2, 4)],
   [(85, 6, 18), (88, 4, 18), (90, 4, 6), (93, 3, 18), (96, 3, 6), (101, 3, 4), (110, 3, 3), (139, 2, 18), (142, 2, 6), (150, 2, 3)],
   [(85, 9, 12), (89, 4, 9), (94, 3, 12), (95, 3, 9), (104, 3, 4), (111, 3, 3), (141, 2, 12), (142, 2, 9), (146, 2, 4), (151, 2, 3)],
   [(105, 3, 4), (112, 3, 3), (143, 2, 108)],
   [(88, 6, 12), (89, 6, 6), (98, 3, 12), (101, 3, 6), (116, 3, 3), (144, 2, 12), (145, 2, 6), (156, 2, 3)],
   [(88, 8, 9), (99, 3, 9), (100, 3, 8), (103, 3, 6), (146, 2, 6), (157, 2, 3)],
   [(102, 3, 72), (106, 3, 6), (147, 2, 6), (158, 2, 3)],
   [(105, 3, 36), (107, 3, 12), (120, 3, 3), (147, 2, 36), (148, 2, 12), (159, 2, 3)],
   [(106, 3, 24), (121, 3, 3), (148, 2, 18)],
   [(94, 4, 9), (108, 3, 9), (111, 3, 4), (149, 2, 9), (152, 2, 4), (166, 2, 3)],
   [(93, 6, 9), (94, 6, 6), (98, 4, 9), (100, 4, 6), (109, 3, 9), (110, 3, 6), (116, 3, 4), (150, 2, 9), (151, 2, 6), (157, 2, 4), (168, 2, 3)],
   [(102, 4, 54), (113, 3, 6), (154, 2, 6), (169, 2, 3)],
   [(107, 4, 9), (112, 3, 36), (114, 3, 9), (120, 3, 4), (153, 2, 36), (155, 2, 9), (160, 2, 4), (170, 2, 3)],
   [(105, 4, 27), (114, 3, 12), (154, 2, 27), (161, 2, 4)],
   [(106, 4, 18), (113, 3, 18), (122, 3, 4), (155, 2, 18)],
   [(98, 6, 6), (115, 3, 6), (156, 2, 6), (176, 2, 3)],
   [(102, 6, 36), (107, 6, 6), (117, 3, 36), (118, 3, 6), (158, 2, 36), (159, 2, 6), (177, 2, 3)],
   [(102, 8, 27), (119, 3, 6), (161, 2, 6), (178, 2, 3)],
   [(102, 9, 24), (121, 3, 6), (162, 2, 6), (179, 2, 3)],
   [(102, 12, 18), (105, 6, 18), (106, 6, 12), (118, 3, 12), (122, 3, 6), (159, 2, 18), (163, 2, 6), (180, 2, 3)],
   [(123, 3, 6), (164, 2, 6), (181, 2, 3)],
   [(106, 8, 9), (119, 3, 9), (121, 3, 8), (160, 2, 18)],
   [(105, 9, 12), (120, 3, 12), (162, 2, 12), (163, 2, 9)],
   [(124, 3, 12), (164, 2, 108)],
   [(123, 3, 72), (165, 2, 18)],
   [(124, 3, 36), (165, 2, 36), (182, 2, 3)],
   [(112, 4, 27), (114, 4, 9), (167, 2, 27), (171, 2, 4)],
   [(114, 6, 6), (117, 4, 27), (169, 2, 27), (178, 2, 4)],
   [(112, 6, 18), (113, 6, 9), (118, 4, 9), (121, 4, 6), (170, 2, 18), (173, 2, 6)],
   [(112, 9, 12), (120, 4, 9), (172, 2, 12), (173, 2, 9)],
   [(124, 4, 9), (174, 2, 108)],
   [(123, 4, 54), (175, 2, 18)],
   [(124, 4, 27), (175, 2, 27), (183, 2, 4)],
   [(117, 6, 18), (118, 6, 6), (177, 2, 18), (180, 2, 6)],
   [(117, 9, 12), (120, 6, 6), (179, 2, 12), (180, 2, 9)],
   [(124, 6, 6), (181, 2, 108)],
   [(123, 6, 36), (124, 6, 18), (182, 2, 18), (185, 2, 6)],
   [(123, 8, 27), (183, 2, 18)],
   [(124, 9, 12), (184, 2, 12), (185, 2, 9)],
   [(123, 9, 24), (184, 2, 18)],
   [(123, 12, 18), (185, 2, 18)],
   [(186, 2, 18)],
   [(186, 2, 108)],
   [(127, 3, 8), (128, 3, 4), (131, 3, 3)],
   [(127, 4, 6), (129, 3, 6), (130, 3, 4), (136, 3, 3)],
   [(132, 3, 24), (135, 3, 4), (141, 3, 3)]]

def botFT2 : List (List (ℕ × ℕ × ℕ)) :=
  [[(134, 3, 12), (135, 3, 8), (146, 3, 3)],
   [(132, 4, 18), (137, 3, 18), (142, 3, 4), (149, 3, 3)],
   [(132, 6, 12), (135, 4, 6), (139, 3, 12), (142, 3, 6), (145, 3, 4), (151, 3, 3)],
   [(132, 8, 9), (134, 4, 9), (140, 3, 9), (141, 3, 8), (146, 3, 4), (152, 3, 3)],
   [(143, 3, 72), (147, 3, 4), (153, 3, 3)],
   [(134, 6, 6), (144, 3, 8), (157, 3, 3)],
   [(148, 3, 8), (160, 3, 3)],
   [(147, 3, 24), (148, 3, 12), (162, 3, 3)],
   [(137, 6, 9), (139, 4, 9), (141, 4, 6), (149, 3, 6), (151, 3, 4), (166, 3, 3)],
   [(143, 4, 54), (154, 3, 4), (167, 3, 3)],
   [(139, 6, 6), (144, 4, 6), (150, 3, 6), (156, 3, 4), (168, 3, 3)],
   [(143, 6, 36), (148, 4, 6), (155, 3, 6), (159, 3, 4), (170, 3, 3)],
   [(143, 8, 27), (161, 3, 4), (171, 3, 3)],
   [(143, 9, 24), (148, 4, 9), (153, 3, 24), (162, 3, 4), (172, 3, 3)],
   [(143, 12, 18), (147, 4, 18), (154, 3, 18), (155, 3, 12), (163, 3, 4), (173, 3, 3)],
   [(164, 3, 4), (174, 3, 3)],
   [(148, 6, 6), (158, 3, 24), (179, 3, 3)],
   [(147, 6, 12), (159, 3, 12), (163, 3, 6)],
   [(147, 8, 9), (160, 3, 12), (161, 3, 9), (162, 3, 8)],
   [(164, 3, 72), (165, 3, 12)],
   [(165, 3, 24), (184, 3, 3)],
   [(153, 4, 18), (155, 4, 9), (167, 3, 18), (173, 3, 4)],
   [(155, 6, 6), (158, 4, 18), (169, 3, 18), (180, 3, 4)],
   [(153, 6, 12), (154, 6, 9), (159, 4, 9), (162, 4, 6), (170, 3, 12), (173, 3, 6)],
   [(153, 8, 9), (160, 4, 9), (171, 3, 9), (172, 3, 8)],
   [(165, 4, 9), (174, 3, 72)],
   [(164, 4, 54), (175, 3, 12)],
   [(165, 4, 18), (175, 3, 18), (185, 3, 4)],
   [(158, 6, 12), (159, 6, 6), (177, 3, 12), (180, 3, 6)],
   [(158, 8, 9), (160, 6, 6), (178, 3, 9), (179, 3, 8)],
   [(165, 6, 6), (181, 3, 72)],
   [(164, 6, 36), (165, 6, 12), (182, 3, 12), (185, 3, 6)],
   [(165, 8, 9), (183, 3, 9), (184, 3, 8)],
   [(164, 8, 27), (183, 3, 12)],
   [(164, 9, 24), (184, 3, 12)],
   [(164, 12, 18), (185, 3, 12)],
   [(186, 3, 12)],
   [(186, 3, 72)],
   [(167, 6, 9), (170, 4, 9), (172, 4, 6)],
   [(174, 4, 54), (175, 4, 9)],
   [(169, 6, 9), (170, 6, 6), (177, 4, 9), (179, 4, 6)],
   [(175, 6, 6), (181, 4, 54)],
   [(174, 6, 36), (175, 6, 9), (182, 4, 9), (184, 4, 6)],
   [(174, 8, 27), (183, 4, 9)],
   [(174, 9, 24), (184, 4, 9)],
   [(174, 12, 18), (185, 4, 9)],
   [(186, 4, 9)],
   [(186, 4, 54)],
   [(177, 6, 6)],
   [(181, 6, 36), (182, 6, 6)],
   [(181, 8, 27), (183, 6, 6)],
   [(181, 9, 24), (184, 6, 6)],
   [(181, 12, 18), (185, 6, 6)],
   [(186, 6, 6)],
   [(186, 6, 36)],
   [(186, 8, 27)],
   [(186, 9, 24)],
   [(186, 12, 18)],
   []]

def botFT : List (List (ℕ × ℕ × ℕ)) :=
  botFT0 ++ botFT1 ++ botFT2

def botFK0 : List ℕ :=
  [0x7fffffffffffffffffffffffffffffffffffffffffffffe,
   0x7feffffeffcfb5a1ffffffdffbd51ffffffde8ffffd3fdc,
   0x4a4ca920400920018a73248a02401c9648c900e6a483310,
   0x7c0fce10b2000001fc7dc81480001fe7b10000fb4803c10,
   0x480c8800000000018871000000001c86000000e20003000,
   0x7fff7fffeffeff7dfffeffff7fbedf7feff7defdf76bfc0,
   0x7f2e6b9ce78ca521fef4ee5672941e76eb6548e96543500,
   0x7fef7ffeefceb001fffeffdf7b801f7feff580fdf703f00,
   0x420c2900400820018230240202001c12484100602401000,
   0x4a482120400000018a62248a00001814488000c4a002000,
   0x7c0e4a10a2000001fc74c81400001e66a10000e94003000,
   0x740f4c0000000001f43c000000001f63000000780001000,
   0x400c0800000000018030000000001c02000000600000000,
   0x48080000000000018860000000001804000000c00000000,
   0x7fefffffffffffffff7fffdfffffffa7fdfdffb2ced8000,
   0x7faf43fde9fe8d59f758f74c772c5f20ec7454b0c640000,
   0x7feffffeffcfb5a1ff7fffdffbd51fa7fdfde8b2cec0000,
   0x7ffe73dfedbccf41f7f6f77776ae1e78ee6650ed7540000,
   0x7e2c431ca18885019650e44432041c20a84440a04400000,
   0x4a4ca920400920018a73248a02401c8648c900a28400000,
   0x772e638cc58c8001f6b4e65272801e70ca6400692400000,
   0x7f8f43f8e9ce0001f758f70c63001f20ec7000b0c400000,
   0x42040100000800018210240002000c00084000200000000,
   0x7c0fce10b2000001fc7dc81480001fa7b10000b24000000,
   0x7fee73deec000001f7f6f74700001e78ee0000ec6000000,
   0x42082100400000018220240200001810480000400000000,
   0x7c0c4210a00000019450c00400001c20a00000a00000000,
   0x48080120400000010040200800001000400000800000000,
   0x6408020080000001c420c01000001840800000400000000,
   0x480c8800000000018871000000001c86000000a00000000,
   0x4a482000000000010242000000001010000000800000000,
   0x740e400000000001f434000000001e60000000600000000,
   0x7007000000000001f018000000000f00000000200000000,
   0x40040000000000018010000000000c00000000000000000,
   0x40080000000000018020000000001800000000000000000,
   0x48080000000000010040000000001000000000000000000,
   0x5ac5837631db0f9aa8004d8058188580305864000000000,
   0x7fef7fffeffeff7dff7effdf7fbedf27edf5dc000000000,
   0x52850344219a0908a000450050080500205040000000000,
   0x7f0e6b9ce78ca521fc74ee1672941e06e16140000000000,
   0x77ae43cde9bc8941f700f74074281e20ec6440000000000,
   0x5ac5837631cb0580a8004d8058100580305840000000000,
   0x42040304208801008000440010000400204000000000000,
   0x7fef7ffeefceb001ff7effdf7b801f27edd500000000000,
   0x420c2900400820018030240202001402404000000000000,
   0x77bc738d85b8c001d780e66034001c788a4400000000000,
   0x762c430c818880019600e44030001c20884000000000000,
   0x4a448120000900008800048000000480004000000000000,
   0x52850340210a0000a000450040000500204000000000000,
   0x770e0388c18c0001f400e60060001e00c04000000000000,
   0x42040100000800008000040000000400000000000000000,
   0x4a482120400000018a62248a00000804080000000000000,
   0x7c0e4a10a2000001fc74c81400001e06a00000000000000,
   0x6728238c84000001c680e64000001850880000000000000,
   0x778e43c868000001f700770000001e20680000000000000,
   0x42000100000000018200240000000800000000000000000,
   0x5805821030000000a800480000000580200000000000000,
   0x40040200200000008000400000000400000000000000000,
   0x40080100400000010000200000001000000000000000000,
   0x64080200800000018400c00000001800000000000000000,
   0x740f4c0000000001b43c000000001522000000000000000,
   0x400c0800000000018030000000001400000000000000000,
   0x48080000000000018860000000000800000000000000000,
   0x77ac7000000000019780000000001430000000000000000]

def botFK1 : List ℕ :=
  [0x42082000000000010200000000001000000000000000000,
   0x740c4000000000019400000000001400000000000000000,
   0x6400000000000001c400000000000800000000000000000,
   0x48048000000000008800000000000400000000000000000,
   0x5005000000000000a000000000000400000000000000000,
   0x7006000000000001f000000000000c00000000000000000,
   0x40040000000000008000000000000000000000000000000,
   0x40000000000000018000000000000000000000000000000,
   0x40080000000000010000000000000000000000000000000,
   0x7c0fcff8fbefbdff1059b00ca3654000000000000000000,
   0x7c0f43f8e9ee8d591058b00c23240000000000000000000,
   0x5ac0037601d00e10a8004d8058180000000000000000000,
   0x7c0fcff8fbcfb5a11059b00ca3440000000000000000000,
   0x7fee73dfedbccf41f776e757768c0000000000000000000,
   0x7c0c4318a18885011050a00422000000000000000000000,
   0x5280034401900800a000450050000000000000000000000,
   0x5800021001000400a800480040000000000000000000000,
   0x740003c801a008011000b00020000000000000000000000,
   0x480c8920400920010051200802000000000000000000000,
   0x770e638cc58c8001e434661252000000000000000000000,
   0x7c0f43f8e9ce00011058b00c22000000000000000000000,
   0x40040100000800010010200000000000000000000000000,
   0x77a0038d01b00001d700e64030000000000000000000000,
   0x5ac0037600c00000a8004d8010000000000000000000000,
   0x42000304008000008000440000000000000000000000000,
   0x74000308018000011000a00000000000000000000000000,
   0x5000020001000000a000400000000000000000000000000,
   0x7c0fce10b20000011059800400000000000000000000000,
   0x7fee735eec000001b776854600000000000000000000000,
   0x42082100400000008020040000000000000000000000000,
   0x7c0c4210a00000011050800000000000000000000000000,
   0x48080120400000010040200000000000000000000000000,
   0x6008020080000000c020400000000000000000000000000,
   0x6730030d000000018680844000000000000000000000000,
   0x6620030c000000018600840000000000000000000000000,
   0x4a400120000000008800040000000000000000000000000,
   0x5280014000000000a000040000000000000000000000000,
   0x6700038800000001c400640000000000000000000000000,
   0x42000100000000008000000000000000000000000000000,
   0x5800021000000000a800400000000000000000000000000,
   0x700001c0000000011000200000000000000000000000000,
   0x40000100000000010000000000000000000000000000000,
   0x40000200000000008000000000000000000000000000000,
   0x44000200000000010000000000000000000000000000000,
   0x480c8800000000010050000000000000000000000000000,
   0x4a482000000000010240000000000000000000000000000,
   0x740e400000000001a430000000000000000000000000000,
   0x70070000000000011010000000000000000000000000000,
   0x40040000000000010000000000000000000000000000000,
   0x40080000000000008000000000000000000000000000000,
   0x48080000000000010000000000000000000000000000000,
   0x67200000000000018600000000000000000000000000000,
   0x73800000000000011200000000000000000000000000000,
   0x42000000000000010000000000000000000000000000000,
   0x64000000000000018000000000000000000000000000000,
   0x48000000000000008000000000000000000000000000000,
   0x70000000000000010000000000000000000000000000000,
   0x50000000000000008000000000000000000000000000000,
   0x60000000000000008000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x5805837031cb0d980000000000000000000000000000000,
   0x740f4fc8ebaeb9680000000000000000000000000000000,
   0x50050340218a09000000000000000000000000000000000]

def botFK2 : List ℕ :=
  [0x5800037001c00c000000000000000000000000000000000,
   0x600e0b80e28c21000000000000000000000000000000000,
   0x740e43c8e9ac89000000000000000000000000000000000,
   0x5805837031cb05000000000000000000000000000000000,
   0x40040300208800000000000000000000000000000000000,
   0x5ac00216011004000000000000000000000000000000000,
   0x58000210010000000000000000000000000000000000000,
   0x50000340018000000000000000000000000000000000000,
   0x740f4f48eb0aa0000000000000000000000000000000000,
   0x400c0900400800000000000000000000000000000000000,
   0x77ac730d851880000000000000000000000000000000000,
   0x740c4308810800000000000000000000000000000000000,
   0x48048120000800000000000000000000000000000000000,
   0x50050340210800000000000000000000000000000000000,
   0x600e0380c08800000000000000000000000000000000000,
   0x40040100000000000000000000000000000000000000000,
   0x52800204010000000000000000000000000000000000000,
   0x64000388008000000000000000000000000000000000000,
   0x58000370008000000000000000000000000000000000000,
   0x40000300000000000000000000000000000000000000000,
   0x50000200000000000000000000000000000000000000000,
   0x600e0a00a00000000000000000000000000000000000000,
   0x63082204800000000000000000000000000000000000000,
   0x740e4348600000000000000000000000000000000000000,
   0x58058210200000000000000000000000000000000000000,
   0x40040200000000000000000000000000000000000000000,
   0x40080100000000000000000000000000000000000000000,
   0x60080200000000000000000000000000000000000000000,
   0x6720030c000000000000000000000000000000000000000,
   0x5ac00214000000000000000000000000000000000000000,
   0x42000200000000000000000000000000000000000000000,
   0x64000300000000000000000000000000000000000000000,
   0x58000200000000000000000000000000000000000000000,
   0x48000100000000000000000000000000000000000000000,
   0x50000100000000000000000000000000000000000000000,
   0x60000100000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x540d4800000000000000000000000000000000000000000,
   0x400c0000000000000000000000000000000000000000000,
   0x56ac6000000000000000000000000000000000000000000,
   0x42080000000000000000000000000000000000000000000,
   0x540c0000000000000000000000000000000000000000000,
   0x48040000000000000000000000000000000000000000000,
   0x50040000000000000000000000000000000000000000000,
   0x60040000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x46200000000000000000000000000000000000000000000,
   0x46000000000000000000000000000000000000000000000,
   0x4a000000000000000000000000000000000000000000000,
   0x52000000000000000000000000000000000000000000000,
   0x62000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0x40000000000000000000000000000000000000000000000,
   0]

def botFK : List ℕ :=
  botFK0 ++ botFK1 ++ botFK2

def botFM0 : List ℤ :=
  [-2,
   -2,
   1,
   4,
   -1,
   -5,
   5,
   11,
   -1,
   -2,
   -7,
   -3,
   1,
   1,
   -2,
   5,
   12,
   19,
   -5,
   -3,
   -15,
   -8,
   1,
   -10,
   -12,
   2,
   6,
   1,
   3,
   3,
   1,
   5,
   2,
   -1,
   -1,
   -1,
   1,
   11,
   -1,
   -8,
   -15,
   -3,
   1,
   -21,
   2,
   -15,
   11,
   1,
   2,
   7,
   -1,
   4,
   11,
   12,
   9,
   -2,
   2,
   -1,
   -1,
   -5,
   5,
   -2,
   -2,
   3]

def botFM1 : List ℤ :=
  [-1,
   -4,
   -2,
   -1,
   -1,
   -3,
   1,
   1,
   1,
   4,
   -7,
   -2,
   -10,
   -12,
   6,
   2,
   1,
   3,
   2,
   9,
   11,
   -1,
   12,
   4,
   -2,
   -5,
   -1,
   6,
   12,
   -2,
   -8,
   -2,
   -2,
   3,
   -7,
   -2,
   -2,
   -7,
   2,
   -2,
   -2,
   1,
   1,
   2,
   -2,
   -2,
   -4,
   -2,
   1,
   1,
   2,
   -2,
   -2,
   1,
   3,
   1,
   2,
   1,
   1,
   -1,
   -1,
   -1,
   -3,
   1]

def botFM2 : List ℤ :=
  [1,
   2,
   5,
   3,
   -1,
   1,
   -1,
   -1,
   5,
   -1,
   3,
   -4,
   -1,
   -2,
   -3,
   1,
   -1,
   -2,
   -2,
   1,
   1,
   -2,
   -2,
   -4,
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
   1,
   -1,
   -1,
   -2,
   1,
   -2,
   1,
   3,
   1,
   1,
   1,
   -1,
   -1,
   0,
   1,
   1,
   1,
   1,
   -1,
   -1,
   -1,
   -1,
   -1,
   1]

def botFM : List ℤ :=
  botFM0 ++ botFM1 ++ botFM2

theorem botFHead : 186 < botFE.length ∧ botFM.length = botFE.length ∧
    List.IsChain (fun a b => lexLT a b = true) botFE := by
  decide +kernel

theorem botFLen : botFE.length = 187 := by
  decide +kernel

theorem botFRows0 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (0 + j) := by
  decide +kernel

theorem botFRows1 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (8 + j) := by
  decide +kernel

theorem botFRows2 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (16 + j) := by
  decide +kernel

theorem botFRows3 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (24 + j) := by
  decide +kernel

theorem botFRows4 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (32 + j) := by
  decide +kernel

theorem botFRows5 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (40 + j) := by
  decide +kernel

theorem botFRows6 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (48 + j) := by
  decide +kernel

theorem botFRows7 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (56 + j) := by
  decide +kernel

theorem botFRows8 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (64 + j) := by
  decide +kernel

theorem botFRows9 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (72 + j) := by
  decide +kernel

theorem botFRows10 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (80 + j) := by
  decide +kernel

theorem botFRows11 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (88 + j) := by
  decide +kernel

theorem botFRows12 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (96 + j) := by
  decide +kernel

theorem botFRows13 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (104 + j) := by
  decide +kernel

theorem botFRows14 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (112 + j) := by
  decide +kernel

theorem botFRows15 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (120 + j) := by
  decide +kernel

theorem botFRows16 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (128 + j) := by
  decide +kernel

theorem botFRows17 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (136 + j) := by
  decide +kernel

theorem botFRows18 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (144 + j) := by
  decide +kernel

theorem botFRows19 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (152 + j) := by
  decide +kernel

theorem botFRows20 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (160 + j) := by
  decide +kernel

theorem botFRows21 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (168 + j) := by
  decide +kernel

theorem botFRows22 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (176 + j) := by
  decide +kernel

theorem botFRows23 : ∀ j < 3, FastRowAt (2 ^ 5 * 3 ^ 5) 186 botFE botFT botFK botFM (184 + j) := by
  decide +kernel

theorem botFFast : CertFast (2 ^ 5 * 3 ^ 5) botFE botFT botFK botFM 186 := by
  refine ⟨botFHead.1, botFHead.2.1, botFHead.2.2, fun i hi => ?_⟩
  rw [botFLen] at hi
  rcases Nat.lt_or_ge i 8 with h | h
  · exact rows_of_block botFRows0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block botFRows1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h
  · exact rows_of_block botFRows2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block botFRows3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 40 with h | h
  · exact rows_of_block botFRows4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block botFRows5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 56 with h | h
  · exact rows_of_block botFRows6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block botFRows7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 72 with h | h
  · exact rows_of_block botFRows8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 80 with h | h
  · exact rows_of_block botFRows9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 88 with h | h
  · exact rows_of_block botFRows10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 96 with h | h
  · exact rows_of_block botFRows11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 104 with h | h
  · exact rows_of_block botFRows12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 112 with h | h
  · exact rows_of_block botFRows13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 120 with h | h
  · exact rows_of_block botFRows14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 128 with h | h
  · exact rows_of_block botFRows15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 136 with h | h
  · exact rows_of_block botFRows16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 144 with h | h
  · exact rows_of_block botFRows17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 152 with h | h
  · exact rows_of_block botFRows18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 160 with h | h
  · exact rows_of_block botFRows19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 168 with h | h
  · exact rows_of_block botFRows20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 176 with h | h
  · exact rows_of_block botFRows21 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 184 with h | h
  · exact rows_of_block botFRows22 i (by omega) (by omega)
  exact rows_of_block botFRows23 i (by omega) (by omega)

theorem botFCert_valid :
    CertValid (2 ^ 5 * 3 ^ 5) botFE (fastC botFT) (fastU botFE.length botFK) botFM 186 :=
  certFast_valid botFFast


/-! Certificate `altF`:  (40 elements). -/

def altFE0 : List (List ℕ) :=
  [[3, 3, 5, 5, 6, 6, 7, 10, 10, 14],
   [3, 3, 5, 5, 6, 6, 10, 14, 70],
   [3, 3, 5, 5, 6, 10, 10, 14, 42],
   [3, 3, 5, 6, 6, 7, 10, 10, 70],
   [3, 3, 5, 6, 7, 10, 10, 14, 30],
   [3, 3, 5, 6, 10, 10, 42, 70],
   [3, 3, 5, 6, 10, 14, 30, 70],
   [3, 3, 5, 10, 10, 14, 30, 42],
   [3, 3, 6, 7, 10, 10, 30, 70],
   [3, 3, 7, 10, 10, 14, 30, 30],
   [3, 3, 10, 10, 30, 42, 70],
   [3, 3, 10, 14, 30, 30, 70],
   [3, 5, 5, 6, 6, 7, 10, 10, 42],
   [3, 5, 5, 6, 6, 7, 10, 14, 30],
   [3, 5, 5, 6, 6, 10, 42, 70],
   [3, 5, 5, 6, 6, 14, 30, 70],
   [3, 5, 5, 6, 10, 14, 30, 42],
   [3, 5, 6, 6, 7, 10, 30, 70],
   [3, 5, 6, 7, 10, 10, 30, 42],
   [3, 5, 6, 7, 10, 14, 30, 30],
   [3, 5, 6, 10, 30, 42, 70],
   [3, 5, 6, 14, 30, 30, 70],
   [3, 5, 10, 14, 30, 30, 42],
   [3, 6, 7, 10, 30, 30, 70],
   [3, 7, 10, 10, 30, 30, 42],
   [3, 7, 10, 14, 30, 30, 30],
   [3, 10, 30, 30, 42, 70],
   [3, 14, 30, 30, 30, 70],
   [5, 5, 6, 6, 7, 10, 30, 42],
   [5, 5, 6, 6, 7, 14, 30, 30],
   [5, 5, 6, 6, 30, 42, 70],
   [5, 5, 6, 14, 30, 30, 42],
   [5, 6, 6, 7, 30, 30, 70],
   [5, 6, 7, 10, 30, 30, 42],
   [5, 6, 7, 14, 30, 30, 30],
   [5, 6, 30, 30, 42, 70],
   [5, 14, 30, 30, 30, 42],
   [6, 7, 30, 30, 30, 70],
   [7, 10, 30, 30, 30, 42],
   [30, 30, 30, 42, 70]]

def altFE : List (List ℕ) :=
  altFE0

def altFT0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 7, 10), (2, 6, 7), (3, 5, 14), (4, 5, 6), (12, 3, 14), (13, 3, 10)],
   [(6, 5, 6), (14, 3, 14), (15, 3, 10)],
   [(5, 5, 14), (7, 5, 6), (16, 3, 10)],
   [(5, 6, 7), (8, 5, 6), (17, 3, 10)],
   [(6, 7, 10), (7, 6, 7), (8, 5, 14), (9, 5, 6), (18, 3, 14), (19, 3, 10)],
   [(10, 5, 6), (20, 3, 10)],
   [(11, 5, 6), (20, 3, 14), (21, 3, 10)],
   [(10, 5, 14), (22, 3, 10)],
   [(10, 6, 7), (23, 3, 10)],
   [(11, 7, 10), (24, 3, 14), (25, 3, 10)],
   [(26, 3, 10)],
   [(26, 3, 14), (27, 3, 10)],
   [(14, 7, 10), (18, 5, 6), (28, 3, 10)],
   [(15, 7, 10), (16, 6, 7), (17, 5, 14), (19, 5, 6), (28, 3, 14), (29, 3, 10)],
   [(20, 5, 6), (30, 3, 10)],
   [(21, 5, 6), (30, 3, 14)],
   [(20, 5, 14), (22, 5, 6), (31, 3, 10)],
   [(20, 6, 7), (23, 5, 6), (32, 3, 10)],
   [(20, 7, 10), (24, 5, 6), (33, 3, 10)],
   [(21, 7, 10), (22, 6, 7), (23, 5, 14), (25, 5, 6), (33, 3, 14), (34, 3, 10)],
   [(26, 5, 6), (35, 3, 10)],
   [(27, 5, 6), (35, 3, 14)],
   [(26, 5, 14), (36, 3, 10)],
   [(26, 6, 7), (37, 3, 10)],
   [(26, 7, 10), (38, 3, 10)],
   [(27, 7, 10), (38, 3, 14)],
   [(39, 3, 10)],
   [(39, 3, 14)],
   [(30, 7, 10), (33, 5, 6)],
   [(31, 6, 7), (32, 5, 14), (34, 5, 6)],
   [(35, 5, 6)],
   [(35, 5, 14), (36, 5, 6)],
   [(35, 6, 7), (37, 5, 6)],
   [(35, 7, 10), (38, 5, 6)],
   [(36, 6, 7), (37, 5, 14)],
   [(39, 5, 6)],
   [(39, 5, 14)],
   [(39, 6, 7)],
   [(39, 7, 10)],
   []]

def altFT : List (List (ℕ × ℕ × ℕ)) :=
  altFT0

def altFK0 : List ℕ :=
  [0xfffffffffe,
   0x884c30c840,
   0x98845104a0,
   0xa904920520,
   0xfe0ffc0fc0,
   0x8804100400,
   0x880c300800,
   0x9004400400,
   0xa004800400,
   0xc00f000800,
   0x8004000000,
   0x800c000000,
   0xca55144000,
   0xfffefb8000,
   0x8844100000,
   0x8848200000,
   0x9884500000,
   0xa904900000,
   0xca05100000,
   0xfe0ee00000,
   0x8804000000,
   0x8808000000,
   0x9004000000,
   0xa004000000,
   0xc004000000,
   0xc008000000,
   0x8000000000,
   0x8000000000,
   0xca40000000,
   0xbd80000000,
   0x8800000000,
   0x9800000000,
   0xa800000000,
   0xc800000000,
   0xb000000000,
   0x8000000000,
   0x8000000000,
   0x8000000000,
   0x8000000000,
   0]

def altFK : List ℕ :=
  altFK0

def altFM0 : List ℤ :=
  [1,
   0,
   0,
   0,
   0,
   0,
   -1,
   0,
   0,
   -1,
   0,
   1,
   0,
   0,
   0,
   0,
   -1,
   -1,
   -1,
   -1,
   1,
   1,
   1,
   1,
   1,
   1,
   -1,
   -1,
   0,
   -1,
   0,
   1,
   1,
   1,
   1,
   -1,
   -1,
   -1,
   -1,
   1]

def altFM : List ℤ :=
  altFM0

theorem altFHead : 39 < altFE.length ∧ altFM.length = altFE.length ∧
    List.IsChain (fun a b => lexLT a b = true) altFE := by
  decide +kernel

theorem altFLen : altFE.length = 40 := by
  decide +kernel

theorem altFRows0 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) 39 altFE altFT altFK altFM (0 + j) := by
  decide +kernel

theorem altFRows1 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) 39 altFE altFT altFK altFM (8 + j) := by
  decide +kernel

theorem altFRows2 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) 39 altFE altFT altFK altFM (16 + j) := by
  decide +kernel

theorem altFRows3 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) 39 altFE altFT altFK altFM (24 + j) := by
  decide +kernel

theorem altFRows4 : ∀ j < 8, FastRowAt (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) 39 altFE altFT altFK altFM (32 + j) := by
  decide +kernel

theorem altFFast : CertFast (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altFE altFT altFK altFM 39 := by
  refine ⟨altFHead.1, altFHead.2.1, altFHead.2.2, fun i hi => ?_⟩
  rw [altFLen] at hi
  rcases Nat.lt_or_ge i 8 with h | h
  · exact rows_of_block altFRows0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block altFRows1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h
  · exact rows_of_block altFRows2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block altFRows3 i (by omega) (by omega)
  exact rows_of_block altFRows4 i (by omega) (by omega)

theorem altFCert_valid :
    CertValid (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) altFE (fastC altFT) (fastU altFE.length altFK) altFM 39 :=
  certFast_valid altFFast



/-! ### Light versions of the fourth-batch witnesses (fast certificates)

The statements below repeat `alternation_failure_5442`, `bottom_alternation_failure_7776`
and their consequences, proved with `CertFast` instead of the slower `CertValid` check. -/

/-- Same statement as `alternation_failure_5442`, via a fast certificate. -/
theorem alternation_failure_5442_fast :
    alternationLower ≤ alternationUpper ∧
    alternationLower.val.card - alternationUpper.val.card = 5 ∧
    intervalMoebius alternationLower alternationUpper = 1 := by
  have hx : alternationLower.val = certElem altFE 0 := by decide +kernel
  have hy : alternationUpper.val = certElem altFE 39 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints altFCert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  exact ⟨hle, by decide +kernel, by rw [hmu]; decide +kernel⟩

/-- Same statement as `alternation_failure_5442_card`, via a fast certificate. -/
theorem alternation_failure_5442_card_fast :
    (strictIntervalAbove alternationLower alternationUpper).card = 39 := by
  have hx : alternationLower.val = certElem altFE 0 := by decide +kernel
  have hy : alternationUpper.val = certElem altFE 39 := by decide +kernel
  rw [certValid_card altFCert_valid (by decide +kernel) _ _ hx hy]
  decide +kernel

/-- Same statement as `not_intervalAlternating_5442`, via a fast certificate. -/
theorem not_intervalAlternating_5442_fast :
    ¬ IntervalAlternating (2 ^ 5 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2) := by
  intro H
  obtain ⟨hle, hc, hmu⟩ := alternation_failure_5442_fast
  have h := H _ _ hle
  rw [hc, hmu] at h
  norm_num at h

/-- Same statement as `bottom_alternation_failure_7776`, via a fast certificate. -/
theorem bottom_alternation_failure_7776_fast :
    bottomFailureLower ≤ bottomFailureUpper ∧
    bottomFailureLower.val.card - bottomFailureUpper.val.card = 8 ∧
    intervalMoebius bottomFailureLower bottomFailureUpper = -2 := by
  have hx : bottomFailureLower.val = certElem botFE 0 := by decide +kernel
  have hy : bottomFailureUpper.val = certElem botFE 186 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints botFCert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  exact ⟨hle, by decide +kernel, by rw [hmu]; decide +kernel⟩

/-- Same statement as `not_intervalAlternating_7776`, via a fast certificate. -/
theorem not_intervalAlternating_7776_fast : ¬ IntervalAlternating (2 ^ 5 * 3 ^ 5) := by
  intro H
  obtain ⟨hle, hc, hmu⟩ := bottom_alternation_failure_7776_fast
  have h := H _ _ hle
  rw [hc, hmu] at h
  norm_num at h

/-- Same statement as `not_bottomAlternating_7776`, via a fast certificate. -/
theorem not_bottomAlternating_7776_fast : ¬ BottomAlternating (2 ^ 5 * 3 ^ 5) := by
  intro H
  obtain ⟨_, hc, hmu⟩ := bottom_alternation_failure_7776_fast
  have hp : ∀ p ∈ bottomFailureLower.val, p.Prime := by
    intro p hp
    have hp' : p = 2 ∨ p = 3 := by
      simpa [bottomFailureLower] using hp
    rcases hp' with rfl | rfl <;> norm_num
  have h := H _ bottomFailureUpper hp
  rw [hc, hmu] at h
  norm_num at h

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

/-- Lower endpoint `1^[6] | 2^[2] | 3^[4]` (exponents of `2`) of the upper-column witness. -/
def top22Lower : Factorization (2 ^ 22) :=
  ⟨{2, 2, 2, 2, 2, 2, 4, 4, 8, 8, 8, 8}, mem_factorizations_iff.mpr
    ⟨by decide +kernel, by decide +kernel⟩⟩

/-- The top element `{2 ^ 22}`. -/
def top22Upper : Factorization (2 ^ 22) :=
  ⟨{2 ^ 22}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- An upper interval of rank eleven in `2 ^ 22` with Möbius value `148`: the sign is wrong. -/
theorem upper_alternation_failure_2p22 :
    top22Lower ≤ top22Upper ∧ (∀ z, z ≤ top22Upper) ∧
    top22Lower.val.card - top22Upper.val.card = 11 ∧
    intervalMoebius top22Lower top22Upper = 148 := by
  have hx : top22Lower.val = certElem c22E 0 := by decide +kernel
  have hy : top22Upper.val = certElem c22E 690 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints c22Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  exact ⟨hle, le_of_val_singleton _ rfl, by decide +kernel, by rw [hmu]; decide +kernel⟩

/-- The interval in `upper_alternation_failure_2p22` has 691 elements. -/
theorem upper_alternation_failure_2p22_card :
    (strictIntervalAbove top22Lower top22Upper).card = 690 := by
  have hx : top22Lower.val = certElem c22E 0 := by decide +kernel
  have hy : top22Upper.val = certElem c22E 690 := by decide +kernel
  rw [certValid_card c22Cert_valid (by decide +kernel) _ _ hx hy]
  decide +kernel

/-- Upper-column sign alternation fails for `2 ^ 22`. -/
theorem not_topAlternating_2p22 : ¬ TopAlternating (2 ^ 22) := by
  intro H
  obtain ⟨_, htop, hc, hmu⟩ := upper_alternation_failure_2p22
  have h := H top22Lower _ htop
  rw [hc, hmu] at h
  norm_num at h

/-! ### General consequences: every prime and every multiple -/

/-- For every prime `p`, weak interval sign alternation fails for every positive multiple
of `p ^ 20`. -/
theorem not_intervalAlternating_of_prime_pow_twenty_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : p ^ 20 ∣ n) : ¬ IntervalAlternating n := fun H =>
  not_intervalAlternating_2p20
    (intervalAlternating_prime_pow_of Nat.prime_two hp (intervalAlternating_of_dvd h hn H))

/-- For every prime `p`, upper-column sign alternation fails for `p ^ 22`. -/
theorem not_topAlternating_prime_pow_22 {p : ℕ} (hp : p.Prime) : ¬ TopAlternating (p ^ 22) :=
  fun H => not_topAlternating_2p22 (topAlternating_prime_pow_of Nat.prime_two hp H)

/-- For distinct primes `p`, `q`, weak interval sign alternation fails for every positive
multiple of `p ^ 5 * q ^ 5`. -/
theorem not_intervalAlternating_of_55_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : 0 < n) (h : p ^ 5 * q ^ 5 ∣ n) : ¬ IntervalAlternating n := fun H =>
  not_intervalAlternating_7776_fast
    (intervalAlternating_two_pows_of hp hq hpq (intervalAlternating_of_dvd h hn H))

/-- For distinct primes `p`, `q`, lower-column sign alternation fails for every positive
multiple of `p ^ 5 * q ^ 5`. -/
theorem not_bottomAlternating_of_55_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : 0 < n) (h : p ^ 5 * q ^ 5 ∣ n) : ¬ BottomAlternating n := fun H =>
  not_bottomAlternating_7776_fast
    (bottomAlternating_two_pows_of hp hq hpq (bottomAlternating_of_dvd h hn H))

/-- For distinct primes `p`, `q`, `r`, `s`, weak interval sign alternation fails for every
positive multiple of `p ^ 5 * q ^ 4 * r ^ 4 * s ^ 2`. -/
theorem not_intervalAlternating_of_5442_dvd {p q r s n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (hn : 0 < n) (h : p ^ 5 * q ^ 4 * r ^ 4 * s ^ 2 ∣ n) :
    ¬ IntervalAlternating n := fun H =>
  not_intervalAlternating_5442_fast (intervalAlternating_four_pows_of hp hq hr hs hpq hpr hps hqr
    hqs hrs (intervalAlternating_of_dvd h hn H))
/-! Certificate `v12`: the whole factorization poset of `2 ^ 12` (77 elements). -/

def v12E0 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 8],
   [2, 2, 2, 2, 2, 2, 2, 2, 4, 4],
   [2, 2, 2, 2, 2, 2, 2, 2, 16],
   [2, 2, 2, 2, 2, 2, 2, 4, 8],
   [2, 2, 2, 2, 2, 2, 2, 32],
   [2, 2, 2, 2, 2, 2, 4, 4, 4],
   [2, 2, 2, 2, 2, 2, 4, 16],
   [2, 2, 2, 2, 2, 2, 8, 8],
   [2, 2, 2, 2, 2, 2, 64],
   [2, 2, 2, 2, 2, 4, 4, 8],
   [2, 2, 2, 2, 2, 4, 32],
   [2, 2, 2, 2, 2, 8, 16],
   [2, 2, 2, 2, 2, 128],
   [2, 2, 2, 2, 4, 4, 4, 4],
   [2, 2, 2, 2, 4, 4, 16],
   [2, 2, 2, 2, 4, 8, 8],
   [2, 2, 2, 2, 4, 64],
   [2, 2, 2, 2, 8, 32],
   [2, 2, 2, 2, 16, 16],
   [2, 2, 2, 2, 256],
   [2, 2, 2, 4, 4, 4, 8],
   [2, 2, 2, 4, 4, 32],
   [2, 2, 2, 4, 8, 16],
   [2, 2, 2, 4, 128],
   [2, 2, 2, 8, 8, 8],
   [2, 2, 2, 8, 64],
   [2, 2, 2, 16, 32],
   [2, 2, 2, 512],
   [2, 2, 4, 4, 4, 4, 4],
   [2, 2, 4, 4, 4, 16],
   [2, 2, 4, 4, 8, 8],
   [2, 2, 4, 4, 64],
   [2, 2, 4, 8, 32],
   [2, 2, 4, 16, 16],
   [2, 2, 4, 256],
   [2, 2, 8, 8, 16],
   [2, 2, 8, 128],
   [2, 2, 16, 64],
   [2, 2, 32, 32],
   [2, 2, 1024],
   [2, 4, 4, 4, 4, 8],
   [2, 4, 4, 4, 32],
   [2, 4, 4, 8, 16],
   [2, 4, 4, 128],
   [2, 4, 8, 8, 8],
   [2, 4, 8, 64],
   [2, 4, 16, 32],
   [2, 4, 512],
   [2, 8, 8, 32],
   [2, 8, 16, 16],
   [2, 8, 256],
   [2, 16, 128],
   [2, 32, 64],
   [2, 2048],
   [4, 4, 4, 4, 4, 4],
   [4, 4, 4, 4, 16],
   [4, 4, 4, 8, 8],
   [4, 4, 4, 64],
   [4, 4, 8, 32],
   [4, 4, 16, 16],
   [4, 4, 256],
   [4, 8, 8, 16]]

def v12E1 : List (List ℕ) :=
  [[4, 8, 128],
   [4, 16, 64],
   [4, 32, 32],
   [4, 1024],
   [8, 8, 8, 8],
   [8, 8, 64],
   [8, 16, 32],
   [8, 512],
   [16, 16, 16],
   [16, 256],
   [32, 128],
   [64, 64],
   [4096]]

def v12E : List (List ℕ) :=
  v12E0 ++ v12E1

def v12T0 : List (List (ℕ × ℕ × ℕ)) :=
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
   [(43, 4, 8), (44, 4, 4), (57, 2, 8), (58, 2, 4)],
   [(45, 4, 32), (48, 4, 4), (59, 2, 32), (60, 2, 4)],
   [(45, 8, 16), (47, 4, 16), (48, 4, 8), (51, 4, 4), (60, 2, 16), (61, 2, 8), (63, 2, 4)],
   [(49, 4, 128), (53, 4, 4), (62, 2, 128), (64, 2, 4)],
   [(47, 8, 8), (50, 4, 8), (63, 2, 8), (68, 2, 4)],
   [(49, 8, 64), (52, 4, 64), (54, 4, 8), (64, 2, 64), (65, 2, 8), (69, 2, 4)],
   [(49, 16, 32), (53, 4, 32), (54, 4, 16), (65, 2, 32), (66, 2, 16), (70, 2, 4)],
   [(55, 4, 512), (67, 2, 512), (71, 2, 4)],
   [(52, 8, 32), (54, 8, 8), (69, 2, 32), (70, 2, 8)],
   [(52, 16, 16), (53, 8, 16), (70, 2, 16), (72, 2, 8)],
   [(55, 8, 256), (71, 2, 256), (73, 2, 8)],
   [(55, 16, 128), (73, 2, 128), (74, 2, 16)],
   [(55, 32, 64), (74, 2, 64), (75, 2, 32)],
   [(76, 2, 2048)],
   [(57, 4, 4)],
   [(59, 4, 16), (61, 4, 4)],
   [(59, 8, 8), (60, 4, 8), (63, 4, 4)],
   [(62, 4, 64), (65, 4, 4)],
   [(62, 8, 32), (64, 4, 32), (66, 4, 8), (70, 4, 4)],
   [(62, 16, 16), (65, 4, 16), (72, 4, 4)],
   [(67, 4, 256), (73, 4, 4)],
   [(64, 8, 16), (65, 8, 8), (69, 4, 16), (70, 4, 8)]]

def v12T1 : List (List (ℕ × ℕ × ℕ)) :=
  [[(67, 8, 128), (71, 4, 128), (74, 4, 8)],
   [(67, 16, 64), (73, 4, 64), (75, 4, 16)],
   [(67, 32, 32), (74, 4, 32)],
   [(76, 4, 1024)],
   [(69, 8, 8)],
   [(71, 8, 64), (75, 8, 8)],
   [(71, 16, 32), (73, 8, 32), (74, 8, 16)],
   [(76, 8, 512)],
   [(73, 16, 16)],
   [(76, 16, 256)],
   [(76, 32, 128)],
   [(76, 64, 64)],
   []]

def v12T : List (List (ℕ × ℕ × ℕ)) :=
  v12T0 ++ v12T1

def v12K0 : List ℕ :=
  [0x1ffffffffffffffffffe,
   0x1ffffffffffffffffffc,
   0x1ffffeffffffbfff7f70,
   0x1ffffffffffffffffff0,
   0x1feffaffbbfebbbd7540,
   0x1ffffeffffffbfff7f40,
   0x1eef58f7abd63aac5400,
   0x1ffffffffffffffffd00,
   0x1feffaffbbfebbbd7400,
   0x1ffffcfff3ff3f3e6400,
   0x1eab48f2a2d22a244000,
   0x1ffffeffffffbfff7000,
   0x1eef58f7abd63aac4000,
   0x1feff0ffb3fc3b384000,
   0x168940b2225022200000,
   0x1ffffffffffffbf50000,
   0x1feffaffbbfebbb40000,
   0x1ffffcfff3ff3f2c0000,
   0x1eab48f2a2d22a200000,
   0x1eef50f783d438200000,
   0x1fce60fb039830200000,
   0x12884092021020000000,
   0x1ffffeffffffbb800000,
   0x1eef58f7abd632000000,
   0x1feff0ffb3fc3a000000,
   0x168940b2225020000000,
   0x1ffb80fec2e028000000,
   0x1eab00f282c020000000,
   0x1ece00e3038020000000,
   0x10880082020000000000,
   0x1feffffbbe9a80000000,
   0x1feffafbba9a00000000,
   0x1ffffcfff3f600000000,
   0x1eab48f2a29000000000,
   0x1eef50f7835000000000,
   0x1fce60fb029000000000,
   0x12884092020000000000,
   0x1feb80fc02c000000000,
   0x168900b0020000000000,
   0x1e0a00e0020000000000,
   0x1c0c00c0020000000000,
   0x10080080000000000000,
   0x1feffefbb80000000000,
   0x1ecf58e3200000000000,
   0x1feff0fba00000000000,
   0x168940a2000000000000,
   0x1efb80d6800000000000,
   0x1eab00d2000000000000,
   0x1ece00e2000000000000,
   0x10880080000000000000,
   0x1ee000d0000000000000,
   0x17c000b0000000000000,
   0x12800080000000000000,
   0x16000080000000000000,
   0x1c000080000000000000,
   0x10000000000000000000,
   0x1b0a6a00000000000000,
   0x1b0a6800000000000000,
   0x1eefd800000000000000,
   0x1a0a4000000000000000,
   0x16cd4000000000000000,
   0x1b0a4000000000000000,
   0x12080000000000000000,
   0x1eeb0000000000000000]

def v12K1 : List ℕ :=
  [0x14880000000000000000,
   0x1a080000000000000000,
   0x14080000000000000000,
   0x10000000000000000000,
   0x18a00000000000000000,
   0x18800000000000000000,
   0x16800000000000000000,
   0x10000000000000000000,
   0x12000000000000000000,
   0x10000000000000000000,
   0x10000000000000000000,
   0x10000000000000000000,
   0]

def v12K : List ℕ :=
  v12K0 ++ v12K1

def v12M0 : List ℤ :=
  [0,
   1,
   -1,
   -9,
   1,
   14,
   -1,
   19,
   -9,
   -5,
   1,
   -34,
   6,
   8,
   -1,
   -15,
   18,
   18,
   -5,
   -5,
   -3,
   1,
   28,
   -10,
   -23,
   4,
   -3,
   4,
   4,
   -1,
   4,
   -11,
   -17,
   6,
   12,
   6,
   -3,
   6,
   -3,
   -3,
   -1,
   1,
   -6,
   4,
   13,
   -3,
   4,
   -6,
   -6,
   2,
   -3,
   -3,
   2,
   2,
   2,
   -1,
   0,
   1,
   2,
   -1,
   -3,
   -1,
   1,
   -3]

def v12M1 : List ℤ :=
  [2,
   2,
   1,
   -1,
   0,
   1,
   2,
   -1,
   0,
   -1,
   -1,
   -1,
   1]

def v12M : List ℤ :=
  v12M0 ++ v12M1

theorem v12Head : 76 < v12E.length ∧ v12M.length = v12E.length ∧
    List.IsChain (fun a b => lexLT a b = true) v12E := by
  decide +kernel

theorem v12Len : v12E.length = 77 := by
  decide +kernel

theorem v12Rows0 : ∀ j < 16, FastRowAt (2 ^ 12) 76 v12E v12T v12K v12M (0 + j) := by
  decide +kernel

theorem v12Rows1 : ∀ j < 16, FastRowAt (2 ^ 12) 76 v12E v12T v12K v12M (16 + j) := by
  decide +kernel

theorem v12Rows2 : ∀ j < 16, FastRowAt (2 ^ 12) 76 v12E v12T v12K v12M (32 + j) := by
  decide +kernel

theorem v12Rows3 : ∀ j < 16, FastRowAt (2 ^ 12) 76 v12E v12T v12K v12M (48 + j) := by
  decide +kernel

theorem v12Rows4 : ∀ j < 13, FastRowAt (2 ^ 12) 76 v12E v12T v12K v12M (64 + j) := by
  decide +kernel

theorem v12Fast : CertFast (2 ^ 12) v12E v12T v12K v12M 76 := by
  refine ⟨v12Head.1, v12Head.2.1, v12Head.2.2, fun i hi => ?_⟩
  rw [v12Len] at hi
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block v12Rows0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block v12Rows1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block v12Rows2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block v12Rows3 i (by omega) (by omega)
  exact rows_of_block v12Rows4 i (by omega) (by omega)

theorem v12Cert_valid :
    CertValid (2 ^ 12) v12E (fastC v12T) (fastU v12E.length v12K) v12M 76 :=
  certFast_valid v12Fast

def v12S0 : List (List ℤ) :=
  [[1],
   [-1, 1],
   [0, -1, 1],
   [0, -1, 1],
   [0, 1, -1, -1, 1],
   [0, 1, -1, -1, 1],
   [0, -1, 1, 1, -1, -1, 1],
   [0, 0, -1, 1]]

def v12S1 : List (List ℤ) :=
  [[0, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, -1, 1],
   [0, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 1, -1, -1, 1],
   [0, 1, -1, -2, 1, 2, -1, 1, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 1, -1, -1, -1, 1],
   [0, -1, 1, 2, -1, -3, 1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, -1, 1]]

def v12S2 : List (List ℤ) :=
  [[0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, -1, 1, 2, -1, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -1, 1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, -1, 1, 0, 1, -1, 0, -1, 1],
   [0, 1, -1, -3, 1, 4, -1, 2, -3, -1, 1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, 0, -2, 1, 2, -1, 1, -1, -1, 1]]

def v12S3 : List (List ℤ) :=
  [[0, 0, 0, 1, 0, -2, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1],
   [0, 1, -1, -3, 1, 4, -1, 3, -3, -1, 1, -4, 2, 1, -1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 1, -1, -1, 0, -3, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 3, -2, -1, -4, 1, 2, -1, 2, 1, -1, -1, 1, -1, -1, 1],
   [0, -1, 1, 4, -1, -6, 1, -4, 4, 2, -1, 7, -3, -3, 1, 1, -3, -3, 2, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1]]

def v12S4 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, -1, 0, 1, 0, 2, -1, 0, 0, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 2, -1, -1, -4, 1, 1, -1, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, -1, 0, 1, 2, -1, 0, -2, 1, -1, 2, 0, -1, 1, -1, 0, -1, 1],
   [0, -1, 1, 4, -1, -5, 1, -5, 4, 1, -1, 7, -3, -2, 1, 2, -4, -2, 2, 1, 1, -1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -2, 1, 1, 0, 5, -1, -1, 0, 1, -2, -4, 1, 1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -3, 2, 1, 0, 5, -1, -2, 1, -3, -3, 1, 1, 1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1]]

def v12S5 : List (List ℤ) :=
  [[0, 0, 0, 1, 0, -2, 0, -2, 1, 1, 3, -1, -1, 1, -1, -1, 1, 0, -1, 1, 1, -1, 0, -1, 1],
   [0, 1, -1, -5, 1, 8, -1, 7, -5, -3, 1, -12, 4, 4, -1, -3, 6, 6, -3, -3, -1, 1, 4, -3, -6, 2, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -2, 1, 2, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, -2, 1, 1, 3, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 1, 0, -1, 0, -3, 1, 0, 0, 4, -1, 0, 0, 3, -3, -1, 1, -4, 2, 1, -1, -1, 2, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -2, 1, 1, 0, 5, -1, -1, 1, -2, -4, 1, 1, -3, 1, 2, 1, -1, 0, 1, 3, -1, -1, 0, -1, -1, 1]]

def v12S6 : List (List ℤ) :=
  [[0, 0, 0, 2, 0, -3, 0, -5, 2, 1, 7, -1, -2, 4, -4, -2, 1, 1, -5, 2, 3, -1, -1, 2, 1, -1, -1, 1, -1, -1, 1],
   [0, 1, -1, -5, 1, 7, -1, 8, -5, -2, 1, -13, 4, 3, -1, -5, 7, 5, -3, -2, -1, 1, 8, -4, -5, 2, 0, 1, 1, -1, 1, -3, -3, 2, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, -1, 0, 1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 1, -1, -1, 0, -2, 2, 0, 0, 1, 1, -1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 3, -1, -1, 0, -7, 1, 1, 0, -2, 3, 5, -1, -1, 0, 0, 5, -2, -5, 1, -1, 1, 0, -1, -4, 1, 3, 1, -1, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 5, -2, -1, 0, -8, 1, 2, 0, -4, 5, 4, -1, -1, -1, 6, -2, -6, 1, -1, 1, 1, 1, -3, -2, 1, 1, 2, 2, -1, -1, -1, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, -3, 0, 5, 0, 5, -3, -2, 0, -9, 2, 3, -2, 4, 5, -1, -2, -1, 4, -2, -5, -1, 1, 2, 0, -1, -3, 1, 3, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, -1, 1],
   [0, -1, 1, 7, -1, -11, 1, -12, 7, 4, -1, 21, -5, -6, 1, 7, -11, -11, 4, 4, 2, -1, -12, 6, 13, -3, 2, -3, -3, 1, -1, 4, 6, -3, -6, -3, 2, -3, 2, 2, 1, -1, 1, -1, -3, 1, -1, 2, 2, -1, 1, 1, -1, -1, -1, 1]]

def v12S7 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 2, -1, 0, 0, -3, 1, -1, 2, 1, -1, 2, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 2, -1, -1, 0, -4, 1, 1, -1, 1, 2, -1, 2, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 2, -1, 0, 0, -2, 1, -1, 2, 0, -1, 1, -1, 0, -1, 1],
   [0, 0, 0, -1, 0, 1, 0, 4, -1, 0, 0, -5, 1, 0, 0, -5, 4, 1, -1, 0, 0, 0, 7, -3, -2, 1, 2, -4, -2, 2, 1, 1, -1, -3, 2, 2, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, -2, 1, 1, 0, 0, 3, -1, 1, -1, -1, -1, 1]]

def v12S8 : List (List ℤ) :=
  [[0, 0, 0, -1, 0, 2, 0, 3, -1, -1, 0, -7, 1, 1, 0, -3, 3, 5, -1, -1, 7, -2, -4, 1, -1, 1, 1, -2, -5, 1, 2, 1, -1, -2, 1, 3, -1, 1, -1, 1, -1, -1, 1],
   [0, 0, 0, -2, 0, 3, 0, 5, -2, -1, 0, -8, 1, 2, -4, 5, 4, -1, -1, -1, 7, -2, -5, -1, 1, 1, 1, -4, -4, 2, 1, 2, 1, -1, -2, 1, 3, 1, -1, -1, 0, 1, 1, -1, -1, -1, 1],
   [0, 0, 0, -1, 0, 2, 0, 3, -1, -1, -5, 1, 1, -3, 2, 2, -1, 0, 4, -2, -2, 1, 1, -1, -1, 2, 0, -1, -1, 1, 1, -1, 0, -1, 1],
   [0, -1, 1, 6, -1, -9, 1, -12, 6, 3, -1, 20, -5, -4, 1, 10, -11, -9, 4, 3, 1, -1, -16, 7, 10, -3, 1, -2, -2, 1, -3, 7, 7, -4, -5, -2, 2, -1, 1, 1, 1, -1, 4, -3, -6, 2, -1, 2, 2, -1, 0, -1, -1, 1, 2, 1, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 1, 0, -1, -1, 0, 0, 0, -3, 0, 1, 1, 0, 1, 3, -1, -1, 0, -1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -5, 0, 0, -3, 2, 4, 0, 0, 7, -1, -4, -1, 0, 1, -2, -5, 2, 1, 2, -2, 1, 3, 1, -1, -1, -1, 1, -1, -1, 1],
   [0, 0, 0, 1, 0, -2, 0, -4, 1, 1, 0, 10, -1, -1, 0, 4, -4, -8, 1, 1, 0, 0, -11, 3, 7, -1, 2, -1, 0, 0, -1, 3, 10, -2, -5, -1, 1, -3, 1, 2, -1, -5, 1, -3, 3, 1, -1, 2, 1, -1, -1, 1, 2, -1, 0, -1, -1, 1]]

def v12S9 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 0, 1, 0, 0, 1, -1, 0, 0, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -7, 2, 1, 0, 11, -1, -2, 0, 7, -7, -5, 1, 1, 1, 0, -11, 3, 9, -1, 1, -1, -1, -2, 6, 5, -2, -3, -4, 1, -3, 1, 1, 3, -2, -6, 1, -1, 1, 2, 1, 3, -1, -1, 0, -1, -1, 1, 1, 2, -1, 1, -1, -1, -1, 1],
   [0, 0, 0, 3, 0, -5, 0, -8, 3, 2, 0, 14, -2, -3, 0, 7, -7, -7, 1, 2, 1, -12, 4, 9, -1, 1, -1, -2, -2, 4, 6, -1, -5, -2, -2, 1, 1, 1, 3, -2, -5, 1, -1, 1, 3, 1, 1, -1, -1, -1, 2, 1, -1, -1, -1, 1],
   [0, 0, 0, 2, 0, -3, 0, -3, 2, 1, 0, 6, -1, -2, 1, -3, -4, 1, 1, 1, -3, 1, 4, 1, -1, -1, 0, 1, 4, -1, -2, -1, -1, 1, 0, 0, 0, -2, -2, 2, 1, 1, -1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
   [0, 1, -1, -9, 1, 14, -1, 19, -9, -5, 1, -34, 6, 8, -1, -15, 18, 18, -5, -5, -3, 1, 28, -10, -23, 4, -3, 4, 4, -1, 4, -11, -17, 6, 12, 6, -3, 6, -3, -3, -1, 1, -6, 4, 13, -3, 4, -6, -6, 2, -3, -3, 2, 2, 2, -1, 0, 1, 2, -1, -3, -1, 1, -3, 2, 2, 1, -1, 0, 1, 2, -1, 0, -1, -1, -1, 1]]

def v12S : List (List ℤ) :=
  v12S0 ++ v12S1 ++ v12S2 ++ v12S3 ++ v12S4 ++ v12S5 ++ v12S6 ++ v12S7 ++ v12S8 ++ v12S9

theorem v12ColsOk0 : ∀ j < 1, ColCheck v12E v12K (0 + j)
    (expandCol v12K (0 + j) (v12S.getD (0 + j) [])) := by
  decide +kernel

theorem v12ColsOk1 : ∀ j < 1, ColCheck v12E v12K (1 + j)
    (expandCol v12K (1 + j) (v12S.getD (1 + j) [])) := by
  decide +kernel

theorem v12ColsOk2 : ∀ j < 1, ColCheck v12E v12K (2 + j)
    (expandCol v12K (2 + j) (v12S.getD (2 + j) [])) := by
  decide +kernel

theorem v12ColsOk3 : ∀ j < 1, ColCheck v12E v12K (3 + j)
    (expandCol v12K (3 + j) (v12S.getD (3 + j) [])) := by
  decide +kernel

theorem v12ColsOk4 : ∀ j < 1, ColCheck v12E v12K (4 + j)
    (expandCol v12K (4 + j) (v12S.getD (4 + j) [])) := by
  decide +kernel

theorem v12ColsOk5 : ∀ j < 1, ColCheck v12E v12K (5 + j)
    (expandCol v12K (5 + j) (v12S.getD (5 + j) [])) := by
  decide +kernel

theorem v12ColsOk6 : ∀ j < 1, ColCheck v12E v12K (6 + j)
    (expandCol v12K (6 + j) (v12S.getD (6 + j) [])) := by
  decide +kernel

theorem v12ColsOk7 : ∀ j < 1, ColCheck v12E v12K (7 + j)
    (expandCol v12K (7 + j) (v12S.getD (7 + j) [])) := by
  decide +kernel

theorem v12ColsOk8 : ∀ j < 1, ColCheck v12E v12K (8 + j)
    (expandCol v12K (8 + j) (v12S.getD (8 + j) [])) := by
  decide +kernel

theorem v12ColsOk9 : ∀ j < 1, ColCheck v12E v12K (9 + j)
    (expandCol v12K (9 + j) (v12S.getD (9 + j) [])) := by
  decide +kernel

theorem v12ColsOk10 : ∀ j < 1, ColCheck v12E v12K (10 + j)
    (expandCol v12K (10 + j) (v12S.getD (10 + j) [])) := by
  decide +kernel

theorem v12ColsOk11 : ∀ j < 1, ColCheck v12E v12K (11 + j)
    (expandCol v12K (11 + j) (v12S.getD (11 + j) [])) := by
  decide +kernel

theorem v12ColsOk12 : ∀ j < 1, ColCheck v12E v12K (12 + j)
    (expandCol v12K (12 + j) (v12S.getD (12 + j) [])) := by
  decide +kernel

theorem v12ColsOk13 : ∀ j < 1, ColCheck v12E v12K (13 + j)
    (expandCol v12K (13 + j) (v12S.getD (13 + j) [])) := by
  decide +kernel

theorem v12ColsOk14 : ∀ j < 1, ColCheck v12E v12K (14 + j)
    (expandCol v12K (14 + j) (v12S.getD (14 + j) [])) := by
  decide +kernel

theorem v12ColsOk15 : ∀ j < 1, ColCheck v12E v12K (15 + j)
    (expandCol v12K (15 + j) (v12S.getD (15 + j) [])) := by
  decide +kernel

theorem v12ColsOk16 : ∀ j < 1, ColCheck v12E v12K (16 + j)
    (expandCol v12K (16 + j) (v12S.getD (16 + j) [])) := by
  decide +kernel

theorem v12ColsOk17 : ∀ j < 1, ColCheck v12E v12K (17 + j)
    (expandCol v12K (17 + j) (v12S.getD (17 + j) [])) := by
  decide +kernel

theorem v12ColsOk18 : ∀ j < 1, ColCheck v12E v12K (18 + j)
    (expandCol v12K (18 + j) (v12S.getD (18 + j) [])) := by
  decide +kernel

theorem v12ColsOk19 : ∀ j < 1, ColCheck v12E v12K (19 + j)
    (expandCol v12K (19 + j) (v12S.getD (19 + j) [])) := by
  decide +kernel

theorem v12ColsOk20 : ∀ j < 1, ColCheck v12E v12K (20 + j)
    (expandCol v12K (20 + j) (v12S.getD (20 + j) [])) := by
  decide +kernel

theorem v12ColsOk21 : ∀ j < 1, ColCheck v12E v12K (21 + j)
    (expandCol v12K (21 + j) (v12S.getD (21 + j) [])) := by
  decide +kernel

theorem v12ColsOk22 : ∀ j < 1, ColCheck v12E v12K (22 + j)
    (expandCol v12K (22 + j) (v12S.getD (22 + j) [])) := by
  decide +kernel

theorem v12ColsOk23 : ∀ j < 1, ColCheck v12E v12K (23 + j)
    (expandCol v12K (23 + j) (v12S.getD (23 + j) [])) := by
  decide +kernel

theorem v12ColsOk24 : ∀ j < 1, ColCheck v12E v12K (24 + j)
    (expandCol v12K (24 + j) (v12S.getD (24 + j) [])) := by
  decide +kernel

theorem v12ColsOk25 : ∀ j < 1, ColCheck v12E v12K (25 + j)
    (expandCol v12K (25 + j) (v12S.getD (25 + j) [])) := by
  decide +kernel

theorem v12ColsOk26 : ∀ j < 1, ColCheck v12E v12K (26 + j)
    (expandCol v12K (26 + j) (v12S.getD (26 + j) [])) := by
  decide +kernel

theorem v12ColsOk27 : ∀ j < 1, ColCheck v12E v12K (27 + j)
    (expandCol v12K (27 + j) (v12S.getD (27 + j) [])) := by
  decide +kernel

theorem v12ColsOk28 : ∀ j < 1, ColCheck v12E v12K (28 + j)
    (expandCol v12K (28 + j) (v12S.getD (28 + j) [])) := by
  decide +kernel

theorem v12ColsOk29 : ∀ j < 1, ColCheck v12E v12K (29 + j)
    (expandCol v12K (29 + j) (v12S.getD (29 + j) [])) := by
  decide +kernel

theorem v12ColsOk30 : ∀ j < 1, ColCheck v12E v12K (30 + j)
    (expandCol v12K (30 + j) (v12S.getD (30 + j) [])) := by
  decide +kernel

theorem v12ColsOk31 : ∀ j < 1, ColCheck v12E v12K (31 + j)
    (expandCol v12K (31 + j) (v12S.getD (31 + j) [])) := by
  decide +kernel

theorem v12ColsOk32 : ∀ j < 1, ColCheck v12E v12K (32 + j)
    (expandCol v12K (32 + j) (v12S.getD (32 + j) [])) := by
  decide +kernel

theorem v12ColsOk33 : ∀ j < 1, ColCheck v12E v12K (33 + j)
    (expandCol v12K (33 + j) (v12S.getD (33 + j) [])) := by
  decide +kernel

theorem v12ColsOk34 : ∀ j < 1, ColCheck v12E v12K (34 + j)
    (expandCol v12K (34 + j) (v12S.getD (34 + j) [])) := by
  decide +kernel

theorem v12ColsOk35 : ∀ j < 1, ColCheck v12E v12K (35 + j)
    (expandCol v12K (35 + j) (v12S.getD (35 + j) [])) := by
  decide +kernel

theorem v12ColsOk36 : ∀ j < 1, ColCheck v12E v12K (36 + j)
    (expandCol v12K (36 + j) (v12S.getD (36 + j) [])) := by
  decide +kernel

theorem v12ColsOk37 : ∀ j < 1, ColCheck v12E v12K (37 + j)
    (expandCol v12K (37 + j) (v12S.getD (37 + j) [])) := by
  decide +kernel

theorem v12ColsOk38 : ∀ j < 1, ColCheck v12E v12K (38 + j)
    (expandCol v12K (38 + j) (v12S.getD (38 + j) [])) := by
  decide +kernel

theorem v12ColsOk39 : ∀ j < 1, ColCheck v12E v12K (39 + j)
    (expandCol v12K (39 + j) (v12S.getD (39 + j) [])) := by
  decide +kernel

theorem v12ColsOk40 : ∀ j < 1, ColCheck v12E v12K (40 + j)
    (expandCol v12K (40 + j) (v12S.getD (40 + j) [])) := by
  decide +kernel

theorem v12ColsOk41 : ∀ j < 1, ColCheck v12E v12K (41 + j)
    (expandCol v12K (41 + j) (v12S.getD (41 + j) [])) := by
  decide +kernel

theorem v12ColsOk42 : ∀ j < 1, ColCheck v12E v12K (42 + j)
    (expandCol v12K (42 + j) (v12S.getD (42 + j) [])) := by
  decide +kernel

theorem v12ColsOk43 : ∀ j < 1, ColCheck v12E v12K (43 + j)
    (expandCol v12K (43 + j) (v12S.getD (43 + j) [])) := by
  decide +kernel

theorem v12ColsOk44 : ∀ j < 1, ColCheck v12E v12K (44 + j)
    (expandCol v12K (44 + j) (v12S.getD (44 + j) [])) := by
  decide +kernel

theorem v12ColsOk45 : ∀ j < 1, ColCheck v12E v12K (45 + j)
    (expandCol v12K (45 + j) (v12S.getD (45 + j) [])) := by
  decide +kernel

theorem v12ColsOk46 : ∀ j < 1, ColCheck v12E v12K (46 + j)
    (expandCol v12K (46 + j) (v12S.getD (46 + j) [])) := by
  decide +kernel

theorem v12ColsOk47 : ∀ j < 1, ColCheck v12E v12K (47 + j)
    (expandCol v12K (47 + j) (v12S.getD (47 + j) [])) := by
  decide +kernel

theorem v12ColsOk48 : ∀ j < 1, ColCheck v12E v12K (48 + j)
    (expandCol v12K (48 + j) (v12S.getD (48 + j) [])) := by
  decide +kernel

theorem v12ColsOk49 : ∀ j < 1, ColCheck v12E v12K (49 + j)
    (expandCol v12K (49 + j) (v12S.getD (49 + j) [])) := by
  decide +kernel

theorem v12ColsOk50 : ∀ j < 1, ColCheck v12E v12K (50 + j)
    (expandCol v12K (50 + j) (v12S.getD (50 + j) [])) := by
  decide +kernel

theorem v12ColsOk51 : ∀ j < 1, ColCheck v12E v12K (51 + j)
    (expandCol v12K (51 + j) (v12S.getD (51 + j) [])) := by
  decide +kernel

theorem v12ColsOk52 : ∀ j < 1, ColCheck v12E v12K (52 + j)
    (expandCol v12K (52 + j) (v12S.getD (52 + j) [])) := by
  decide +kernel

theorem v12ColsOk53 : ∀ j < 1, ColCheck v12E v12K (53 + j)
    (expandCol v12K (53 + j) (v12S.getD (53 + j) [])) := by
  decide +kernel

theorem v12ColsOk54 : ∀ j < 1, ColCheck v12E v12K (54 + j)
    (expandCol v12K (54 + j) (v12S.getD (54 + j) [])) := by
  decide +kernel

theorem v12ColsOk55 : ∀ j < 1, ColCheck v12E v12K (55 + j)
    (expandCol v12K (55 + j) (v12S.getD (55 + j) [])) := by
  decide +kernel

theorem v12ColsOk56 : ∀ j < 1, ColCheck v12E v12K (56 + j)
    (expandCol v12K (56 + j) (v12S.getD (56 + j) [])) := by
  decide +kernel

theorem v12ColsOk57 : ∀ j < 1, ColCheck v12E v12K (57 + j)
    (expandCol v12K (57 + j) (v12S.getD (57 + j) [])) := by
  decide +kernel

theorem v12ColsOk58 : ∀ j < 1, ColCheck v12E v12K (58 + j)
    (expandCol v12K (58 + j) (v12S.getD (58 + j) [])) := by
  decide +kernel

theorem v12ColsOk59 : ∀ j < 1, ColCheck v12E v12K (59 + j)
    (expandCol v12K (59 + j) (v12S.getD (59 + j) [])) := by
  decide +kernel

theorem v12ColsOk60 : ∀ j < 1, ColCheck v12E v12K (60 + j)
    (expandCol v12K (60 + j) (v12S.getD (60 + j) [])) := by
  decide +kernel

theorem v12ColsOk61 : ∀ j < 1, ColCheck v12E v12K (61 + j)
    (expandCol v12K (61 + j) (v12S.getD (61 + j) [])) := by
  decide +kernel

theorem v12ColsOk62 : ∀ j < 1, ColCheck v12E v12K (62 + j)
    (expandCol v12K (62 + j) (v12S.getD (62 + j) [])) := by
  decide +kernel

theorem v12ColsOk63 : ∀ j < 1, ColCheck v12E v12K (63 + j)
    (expandCol v12K (63 + j) (v12S.getD (63 + j) [])) := by
  decide +kernel

theorem v12ColsOk64 : ∀ j < 1, ColCheck v12E v12K (64 + j)
    (expandCol v12K (64 + j) (v12S.getD (64 + j) [])) := by
  decide +kernel

theorem v12ColsOk65 : ∀ j < 1, ColCheck v12E v12K (65 + j)
    (expandCol v12K (65 + j) (v12S.getD (65 + j) [])) := by
  decide +kernel

theorem v12ColsOk66 : ∀ j < 1, ColCheck v12E v12K (66 + j)
    (expandCol v12K (66 + j) (v12S.getD (66 + j) [])) := by
  decide +kernel

theorem v12ColsOk67 : ∀ j < 1, ColCheck v12E v12K (67 + j)
    (expandCol v12K (67 + j) (v12S.getD (67 + j) [])) := by
  decide +kernel

theorem v12ColsOk68 : ∀ j < 1, ColCheck v12E v12K (68 + j)
    (expandCol v12K (68 + j) (v12S.getD (68 + j) [])) := by
  decide +kernel

theorem v12ColsOk69 : ∀ j < 1, ColCheck v12E v12K (69 + j)
    (expandCol v12K (69 + j) (v12S.getD (69 + j) [])) := by
  decide +kernel

theorem v12ColsOk70 : ∀ j < 1, ColCheck v12E v12K (70 + j)
    (expandCol v12K (70 + j) (v12S.getD (70 + j) [])) := by
  decide +kernel

theorem v12ColsOk71 : ∀ j < 1, ColCheck v12E v12K (71 + j)
    (expandCol v12K (71 + j) (v12S.getD (71 + j) [])) := by
  decide +kernel

theorem v12ColsOk72 : ∀ j < 1, ColCheck v12E v12K (72 + j)
    (expandCol v12K (72 + j) (v12S.getD (72 + j) [])) := by
  decide +kernel

theorem v12ColsOk73 : ∀ j < 1, ColCheck v12E v12K (73 + j)
    (expandCol v12K (73 + j) (v12S.getD (73 + j) [])) := by
  decide +kernel

theorem v12ColsOk74 : ∀ j < 1, ColCheck v12E v12K (74 + j)
    (expandCol v12K (74 + j) (v12S.getD (74 + j) [])) := by
  decide +kernel

theorem v12ColsOk75 : ∀ j < 1, ColCheck v12E v12K (75 + j)
    (expandCol v12K (75 + j) (v12S.getD (75 + j) [])) := by
  decide +kernel

theorem v12ColsOk76 : ∀ j < 1, ColCheck v12E v12K (76 + j)
    (expandCol v12K (76 + j) (v12S.getD (76 + j) [])) := by
  decide +kernel

theorem v12ColsOk : ∀ t < v12E.length,
    ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])) := by
  intro i hi
  rw [v12Len] at hi
  rcases Nat.lt_or_ge i 1 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 3 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 4 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 5 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 6 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 7 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 8 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 9 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 10 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 11 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 14 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 15 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 17 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 18 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 19 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 20 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 21 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 22 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk21 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 23 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk22 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk23 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 25 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk24 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 26 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk25 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 27 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk26 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 28 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk27 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 29 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk28 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 30 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk29 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 31 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk30 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk31 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 33 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk32 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 34 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk33 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 35 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk34 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 36 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk35 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 37 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk36 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 38 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk37 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 39 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk38 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 40 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk39 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 41 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk40 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 42 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk41 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 43 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk42 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 44 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk43 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 45 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk44 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 46 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk45 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 47 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk46 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk47 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 49 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk48 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 50 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk49 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 51 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk50 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 52 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk51 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 53 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk52 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 54 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk53 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 55 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk54 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 56 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk55 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 57 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk56 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 58 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk57 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 59 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk58 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 60 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk59 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 61 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk60 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 62 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk61 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 63 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk62 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 64 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk63 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 65 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk64 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 66 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk65 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 67 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk66 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 68 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk67 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 69 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk68 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 70 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk69 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 71 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk70 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 72 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk71 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 73 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk72 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 74 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk73 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 75 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk74 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 76 with h | h
  · exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk75 i (by omega) (by omega)
  exact rows_of_block (P := (fun t => ColCheck v12E v12K t (expandCol v12K t (v12S.getD t [])))) v12ColsOk76 i (by omega) (by omega)

/-- Weak sign alternation holds on every interval of the factorization poset of `2 ^ 12`. -/
theorem intervalAlternating_2p12 : IntervalAlternating (2 ^ 12) := by
  have hv := certFast_valid v12Fast
  have hE0 : ∀ p ∈ certElem v12E 0, p = 2 := by decide +kernel
  have hT : certElem v12E 76 = {2 ^ 12} := by decide +kernel
  refine intervalAlternating_of_columns v12Fast (b := 0) (by decide +kernel) ?_ ?_
    (fun t => expandCol v12K t (v12S.getD t [])) v12ColsOk
  · exact refines_of_all_prime (by norm_num) _ (certElem_mem hv (by decide +kernel))
      (fun p hp => by rw [hE0 p hp]; exact Nat.prime_two)
  · intro z
    rw [hT]
    have := refines_singleton z.val
    rwa [factorization_prod z.property] at this


/-! ### One colour: positive range, and simple primes -/

/-- For every prime `p` and `k ≤ 12`, weak sign alternation holds on every interval of the
factorization poset of `p ^ k`. -/
theorem intervalAlternating_prime_pow_le_12 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 12) :
    IntervalAlternating (p ^ k) :=
  intervalAlternating_prime_pow_of hp Nat.prime_two
    (intervalAlternating_of_dvd (pow_dvd_pow 2 hk) (by positivity) intervalAlternating_2p12)

/-- Adjoining distinct simple primes keeps the positive range: for `k ≤ 12` and a squarefree
`m` not divisible by `p`, weak sign alternation holds for `p ^ k * m`. -/
theorem intervalAlternating_prime_pow_mul_squarefree_le_12 {p k : ℕ} (hp : p.Prime) (hk : k ≤ 12) :
    ∀ m : ℕ, Squarefree m → ¬ p ∣ m → IntervalAlternating (p ^ k * m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hpm
    by_cases h1 : m = 1
    · subst h1; rw [mul_one]; exact intervalAlternating_prime_pow_le_12 hp hk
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

/-- One colour summary: weak interval sign alternation holds for `p ^ k` with `k ≤ 12` and
fails for `k ≥ 20`. -/
theorem intervalAlternating_prime_pow_summary_le_12 {p k : ℕ} (hp : p.Prime) :
    (k ≤ 12 → IntervalAlternating (p ^ k)) ∧ (20 ≤ k → ¬ IntervalAlternating (p ^ k)) :=
  ⟨intervalAlternating_prime_pow_le_12 hp, fun hk =>
    not_intervalAlternating_of_prime_pow_twenty_dvd hp (pow_pos hp.pos k) (pow_dvd_pow p hk)⟩
/-! ### Rank-two intervals: every number of middles from one to six occurs -/

/-- In a rank-two interval the number of middles is the Möbius value plus one. -/
lemma middles_card_of_moebius {n : ℕ} (x y : Factorization n) (hxy : x ≤ y)
    (hr : y.val.card + 2 = x.val.card) {m : ℕ} (hmu : intervalMoebius x y = (m : ℤ) - 1) :
    (intervalMiddles x y).card = m := by
  rw [intervalMoebius_rank_two x y hxy hr] at hmu
  have : ((intervalMiddles x y).card : ℤ) = m := by linarith
  exact_mod_cast this

/-! Certificate `rk1`: rank two, 1 middle(s) (3 elements). -/

def rk1E0 : List (List ℕ) :=
  [[2, 2, 2],
   [2, 4],
   [8]]

def rk1E : List (List ℕ) :=
  rk1E0

def rk1T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 2)],
   [(2, 2, 4)],
   []]

def rk1T : List (List (ℕ × ℕ × ℕ)) :=
  rk1T0

def rk1K0 : List ℕ :=
  [0x6,
   0x4,
   0]

def rk1K : List ℕ :=
  rk1K0

def rk1M0 : List ℤ :=
  [0,
   -1,
   1]

def rk1M : List ℤ :=
  rk1M0

theorem rk1Head : 2 < rk1E.length ∧ rk1M.length = rk1E.length ∧
    List.IsChain (fun a b => lexLT a b = true) rk1E := by
  decide +kernel

theorem rk1Len : rk1E.length = 3 := by
  decide +kernel

theorem rk1Rows0 : ∀ j < 3, FastRowAt (2 ^ 3) 2 rk1E rk1T rk1K rk1M (0 + j) := by
  decide +kernel

theorem rk1Fast : CertFast (2 ^ 3) rk1E rk1T rk1K rk1M 2 := by
  refine ⟨rk1Head.1, rk1Head.2.1, rk1Head.2.2, fun i hi => ?_⟩
  rw [rk1Len] at hi
  exact rows_of_block rk1Rows0 i (by omega) (by omega)

theorem rk1Cert_valid :
    CertValid (2 ^ 3) rk1E (fastC rk1T) (fastU rk1E.length rk1K) rk1M 2 :=
  certFast_valid rk1Fast

/-- Exponents `1, 1, 1` of `2`. -/
def rk1Lower : Factorization (2 ^ 3) :=
  ⟨{2, 2, 2}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Exponents `3` of `2`. -/
def rk1Upper : Factorization (2 ^ 3) :=
  ⟨{8}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-two interval with exactly 1 middle element. -/
theorem rank_two_width_1 :
    rk1Lower ≤ rk1Upper ∧ rk1Upper.val.card + 2 = rk1Lower.val.card ∧
    (intervalMiddles rk1Lower rk1Upper).card = 1 := by
  have hx : rk1Lower.val = certElem rk1E 0 := by decide +kernel
  have hy : rk1Upper.val = certElem rk1E 2 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints rk1Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  have hr : rk1Upper.val.card + 2 = rk1Lower.val.card := by decide +kernel
  refine ⟨hle, hr, middles_card_of_moebius _ _ hle hr ?_⟩
  rw [hmu]; decide +kernel

/-! Certificate `rk2`: rank two, 2 middle(s) (4 elements). -/

def rk2E0 : List (List ℕ) :=
  [[2, 2, 8],
   [2, 16],
   [4, 8],
   [32]]

def rk2E : List (List ℕ) :=
  rk2E0

def rk2T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 8), (2, 2, 2)],
   [(3, 2, 16)],
   [(3, 4, 8)],
   []]

def rk2T : List (List (ℕ × ℕ × ℕ)) :=
  rk2T0

def rk2K0 : List ℕ :=
  [0xe,
   0x8,
   0x8,
   0]

def rk2K : List ℕ :=
  rk2K0

def rk2M0 : List ℤ :=
  [1,
   -1,
   -1,
   1]

def rk2M : List ℤ :=
  rk2M0

theorem rk2Head : 3 < rk2E.length ∧ rk2M.length = rk2E.length ∧
    List.IsChain (fun a b => lexLT a b = true) rk2E := by
  decide +kernel

theorem rk2Len : rk2E.length = 4 := by
  decide +kernel

theorem rk2Rows0 : ∀ j < 4, FastRowAt (2 ^ 5) 3 rk2E rk2T rk2K rk2M (0 + j) := by
  decide +kernel

theorem rk2Fast : CertFast (2 ^ 5) rk2E rk2T rk2K rk2M 3 := by
  refine ⟨rk2Head.1, rk2Head.2.1, rk2Head.2.2, fun i hi => ?_⟩
  rw [rk2Len] at hi
  exact rows_of_block rk2Rows0 i (by omega) (by omega)

theorem rk2Cert_valid :
    CertValid (2 ^ 5) rk2E (fastC rk2T) (fastU rk2E.length rk2K) rk2M 3 :=
  certFast_valid rk2Fast

/-- Exponents `1, 1, 3` of `2`. -/
def rk2Lower : Factorization (2 ^ 5) :=
  ⟨{2, 2, 8}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Exponents `5` of `2`. -/
def rk2Upper : Factorization (2 ^ 5) :=
  ⟨{32}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-two interval with exactly 2 middle elements. -/
theorem rank_two_width_2 :
    rk2Lower ≤ rk2Upper ∧ rk2Upper.val.card + 2 = rk2Lower.val.card ∧
    (intervalMiddles rk2Lower rk2Upper).card = 2 := by
  have hx : rk2Lower.val = certElem rk2E 0 := by decide +kernel
  have hy : rk2Upper.val = certElem rk2E 3 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints rk2Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  have hr : rk2Upper.val.card + 2 = rk2Lower.val.card := by decide +kernel
  refine ⟨hle, hr, middles_card_of_moebius _ _ hle hr ?_⟩
  rw [hmu]; decide +kernel

/-! Certificate `rk3`: rank two, 3 middle(s) (5 elements). -/

def rk3E0 : List (List ℕ) :=
  [[2, 4, 16],
   [2, 64],
   [4, 32],
   [8, 16],
   [128]]

def rk3E : List (List ℕ) :=
  rk3E0

def rk3T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 4, 16), (2, 2, 16), (3, 2, 4)],
   [(4, 2, 64)],
   [(4, 4, 32)],
   [(4, 8, 16)],
   []]

def rk3T : List (List (ℕ × ℕ × ℕ)) :=
  rk3T0

def rk3K0 : List ℕ :=
  [0x1e,
   0x10,
   0x10,
   0x10,
   0]

def rk3K : List ℕ :=
  rk3K0

def rk3M0 : List ℤ :=
  [2,
   -1,
   -1,
   -1,
   1]

def rk3M : List ℤ :=
  rk3M0

theorem rk3Head : 4 < rk3E.length ∧ rk3M.length = rk3E.length ∧
    List.IsChain (fun a b => lexLT a b = true) rk3E := by
  decide +kernel

theorem rk3Len : rk3E.length = 5 := by
  decide +kernel

theorem rk3Rows0 : ∀ j < 5, FastRowAt (2 ^ 7) 4 rk3E rk3T rk3K rk3M (0 + j) := by
  decide +kernel

theorem rk3Fast : CertFast (2 ^ 7) rk3E rk3T rk3K rk3M 4 := by
  refine ⟨rk3Head.1, rk3Head.2.1, rk3Head.2.2, fun i hi => ?_⟩
  rw [rk3Len] at hi
  exact rows_of_block rk3Rows0 i (by omega) (by omega)

theorem rk3Cert_valid :
    CertValid (2 ^ 7) rk3E (fastC rk3T) (fastU rk3E.length rk3K) rk3M 4 :=
  certFast_valid rk3Fast

/-- Exponents `1, 2, 4` of `2`. -/
def rk3Lower : Factorization (2 ^ 7) :=
  ⟨{2, 4, 16}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Exponents `7` of `2`. -/
def rk3Upper : Factorization (2 ^ 7) :=
  ⟨{128}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-two interval with exactly 3 middle elements. -/
theorem rank_two_width_3 :
    rk3Lower ≤ rk3Upper ∧ rk3Upper.val.card + 2 = rk3Lower.val.card ∧
    (intervalMiddles rk3Lower rk3Upper).card = 3 := by
  have hx : rk3Lower.val = certElem rk3E 0 := by decide +kernel
  have hy : rk3Upper.val = certElem rk3E 4 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints rk3Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  have hr : rk3Upper.val.card + 2 = rk3Lower.val.card := by decide +kernel
  refine ⟨hle, hr, middles_card_of_moebius _ _ hle hr ?_⟩
  rw [hmu]; decide +kernel

/-! Certificate `rk4`: rank two, 4 middle(s) (6 elements). -/

def rk4E0 : List (List ℕ) :=
  [[2, 4, 8, 16],
   [2, 4, 128],
   [2, 8, 64],
   [4, 8, 32],
   [8, 8, 16],
   [8, 128]]

def rk4E : List (List ℕ) :=
  rk4E0

def rk4T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 8, 16), (2, 4, 16), (3, 2, 16), (4, 2, 4)],
   [(5, 2, 4)],
   [(5, 2, 64)],
   [(5, 4, 32)],
   [(5, 8, 16)],
   []]

def rk4T : List (List (ℕ × ℕ × ℕ)) :=
  rk4T0

def rk4K0 : List ℕ :=
  [0x3e,
   0x20,
   0x20,
   0x20,
   0x20,
   0]

def rk4K : List ℕ :=
  rk4K0

def rk4M0 : List ℤ :=
  [3,
   -1,
   -1,
   -1,
   -1,
   1]

def rk4M : List ℤ :=
  rk4M0

theorem rk4Head : 5 < rk4E.length ∧ rk4M.length = rk4E.length ∧
    List.IsChain (fun a b => lexLT a b = true) rk4E := by
  decide +kernel

theorem rk4Len : rk4E.length = 6 := by
  decide +kernel

theorem rk4Rows0 : ∀ j < 6, FastRowAt (2 ^ 10) 5 rk4E rk4T rk4K rk4M (0 + j) := by
  decide +kernel

theorem rk4Fast : CertFast (2 ^ 10) rk4E rk4T rk4K rk4M 5 := by
  refine ⟨rk4Head.1, rk4Head.2.1, rk4Head.2.2, fun i hi => ?_⟩
  rw [rk4Len] at hi
  exact rows_of_block rk4Rows0 i (by omega) (by omega)

theorem rk4Cert_valid :
    CertValid (2 ^ 10) rk4E (fastC rk4T) (fastU rk4E.length rk4K) rk4M 5 :=
  certFast_valid rk4Fast

/-- Exponents `1, 2, 4, 3` of `2`. -/
def rk4Lower : Factorization (2 ^ 10) :=
  ⟨{2, 4, 16, 8}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Exponents `7, 3` of `2`. -/
def rk4Upper : Factorization (2 ^ 10) :=
  ⟨{128, 8}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-two interval with exactly 4 middle elements. -/
theorem rank_two_width_4 :
    rk4Lower ≤ rk4Upper ∧ rk4Upper.val.card + 2 = rk4Lower.val.card ∧
    (intervalMiddles rk4Lower rk4Upper).card = 4 := by
  have hx : rk4Lower.val = certElem rk4E 0 := by decide +kernel
  have hy : rk4Upper.val = certElem rk4E 5 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints rk4Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  have hr : rk4Upper.val.card + 2 = rk4Lower.val.card := by decide +kernel
  refine ⟨hle, hr, middles_card_of_moebius _ _ hle hr ?_⟩
  rw [hmu]; decide +kernel

/-! Certificate `rk5`: rank two, 5 middle(s) (7 elements). -/

def rk5E0 : List (List ℕ) :=
  [[2, 4, 8, 16, 32],
   [2, 4, 32, 128],
   [2, 8, 16, 128],
   [2, 8, 32, 64],
   [4, 8, 32, 32],
   [8, 8, 16, 32],
   [8, 32, 128]]

def rk5E : List (List ℕ) :=
  rk5E0

def rk5T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 8, 16), (2, 4, 32), (3, 4, 16), (4, 2, 16), (5, 2, 4)],
   [(6, 2, 4)],
   [(6, 2, 16)],
   [(6, 2, 64)],
   [(6, 4, 32)],
   [(6, 8, 16)],
   []]

def rk5T : List (List (ℕ × ℕ × ℕ)) :=
  rk5T0

def rk5K0 : List ℕ :=
  [0x7e,
   0x40,
   0x40,
   0x40,
   0x40,
   0x40,
   0]

def rk5K : List ℕ :=
  rk5K0

def rk5M0 : List ℤ :=
  [4,
   -1,
   -1,
   -1,
   -1,
   -1,
   1]

def rk5M : List ℤ :=
  rk5M0

theorem rk5Head : 6 < rk5E.length ∧ rk5M.length = rk5E.length ∧
    List.IsChain (fun a b => lexLT a b = true) rk5E := by
  decide +kernel

theorem rk5Len : rk5E.length = 7 := by
  decide +kernel

theorem rk5Rows0 : ∀ j < 7, FastRowAt (2 ^ 15) 6 rk5E rk5T rk5K rk5M (0 + j) := by
  decide +kernel

theorem rk5Fast : CertFast (2 ^ 15) rk5E rk5T rk5K rk5M 6 := by
  refine ⟨rk5Head.1, rk5Head.2.1, rk5Head.2.2, fun i hi => ?_⟩
  rw [rk5Len] at hi
  exact rows_of_block rk5Rows0 i (by omega) (by omega)

theorem rk5Cert_valid :
    CertValid (2 ^ 15) rk5E (fastC rk5T) (fastU rk5E.length rk5K) rk5M 6 :=
  certFast_valid rk5Fast

/-- Exponents `1, 2, 4, 3, 5` of `2`. -/
def rk5Lower : Factorization (2 ^ 15) :=
  ⟨{2, 4, 16, 8, 32}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Exponents `7, 3, 5` of `2`. -/
def rk5Upper : Factorization (2 ^ 15) :=
  ⟨{128, 8, 32}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- A rank-two interval with exactly 5 middle elements. -/
theorem rank_two_width_5 :
    rk5Lower ≤ rk5Upper ∧ rk5Upper.val.card + 2 = rk5Lower.val.card ∧
    (intervalMiddles rk5Lower rk5Upper).card = 5 := by
  have hx : rk5Lower.val = certElem rk5E 0 := by decide +kernel
  have hy : rk5Upper.val = certElem rk5E 6 := by decide +kernel
  obtain ⟨hle, hmu⟩ :=
    certValid_endpoints rk5Cert_valid (by decide +kernel) _ _ hx hy (by decide +kernel)
  have hr : rk5Upper.val.card + 2 = rk5Lower.val.card := by decide +kernel
  refine ⟨hle, hr, middles_card_of_moebius _ _ hle hr ?_⟩
  rw [hmu]; decide +kernel

/-- Each of the six possible numbers of middles of a rank-two interval occurs. -/
theorem rank_two_middles_realized (m : ℕ) (h1 : 1 ≤ m) (h6 : m ≤ 6) :
    ∃ n, ∃ x y : Factorization n,
      x ≤ y ∧ y.val.card + 2 = x.val.card ∧ (intervalMiddles x y).card = m := by
  interval_cases m
  · exact ⟨_, _, _, rank_two_width_1⟩
  · exact ⟨_, _, _, rank_two_width_2⟩
  · exact ⟨_, _, _, rank_two_width_3⟩
  · exact ⟨_, _, _, rank_two_width_4⟩
  · exact ⟨_, _, _, rank_two_width_5⟩
  · exact ⟨_, _, _, six_middle_example⟩

/-! ### The rank polynomial of `p^3 q`: no splitting over the integers -/

/-! Certificate `cp0`: lower interval of `24` below The prime factorization `2 | 2 | 2 | 3` of `24`. (1 elements). -/

def cp0E0 : List (List ℕ) :=
  [[2, 2, 2, 3]]

def cp0E : List (List ℕ) :=
  cp0E0

def cp0T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[]]

def cp0T : List (List (ℕ × ℕ × ℕ)) :=
  cp0T0

def cp0K0 : List ℕ :=
  [0]

def cp0K : List ℕ :=
  cp0K0

def cp0M0 : List ℤ :=
  [1]

def cp0M : List ℤ :=
  cp0M0

theorem cp0Head : 0 < cp0E.length ∧ cp0M.length = cp0E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp0E := by
  decide +kernel

theorem cp0Len : cp0E.length = 1 := by
  decide +kernel

theorem cp0Rows0 : ∀ j < 1, FastRowAt (24) 0 cp0E cp0T cp0K cp0M (0 + j) := by
  decide +kernel

theorem cp0Fast : CertFast (24) cp0E cp0T cp0K cp0M 0 := by
  refine ⟨cp0Head.1, cp0Head.2.1, cp0Head.2.2, fun i hi => ?_⟩
  rw [cp0Len] at hi
  exact rows_of_block cp0Rows0 i (by omega) (by omega)

theorem cp0Cert_valid :
    CertValid (24) cp0E (fastC cp0T) (fastU cp0E.length cp0K) cp0M 0 :=
  certFast_valid cp0Fast

/-! Certificate `cp1`: lower interval of `24` below `2 | 2 | 6`. (2 elements). -/

def cp1E0 : List (List ℕ) :=
  [[2, 2, 2, 3],
   [2, 2, 6]]

def cp1E : List (List ℕ) :=
  cp1E0

def cp1T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 3)],
   []]

def cp1T : List (List (ℕ × ℕ × ℕ)) :=
  cp1T0

def cp1K0 : List ℕ :=
  [0x2,
   0]

def cp1K : List ℕ :=
  cp1K0

def cp1M0 : List ℤ :=
  [-1,
   1]

def cp1M : List ℤ :=
  cp1M0

theorem cp1Head : 1 < cp1E.length ∧ cp1M.length = cp1E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp1E := by
  decide +kernel

theorem cp1Len : cp1E.length = 2 := by
  decide +kernel

theorem cp1Rows0 : ∀ j < 2, FastRowAt (24) 1 cp1E cp1T cp1K cp1M (0 + j) := by
  decide +kernel

theorem cp1Fast : CertFast (24) cp1E cp1T cp1K cp1M 1 := by
  refine ⟨cp1Head.1, cp1Head.2.1, cp1Head.2.2, fun i hi => ?_⟩
  rw [cp1Len] at hi
  exact rows_of_block cp1Rows0 i (by omega) (by omega)

theorem cp1Cert_valid :
    CertValid (24) cp1E (fastC cp1T) (fastU cp1E.length cp1K) cp1M 1 :=
  certFast_valid cp1Fast

/-! Certificate `cp2`: lower interval of `24` below `2 | 3 | 4`. (2 elements). -/

def cp2E0 : List (List ℕ) :=
  [[2, 2, 2, 3],
   [2, 3, 4]]

def cp2E : List (List ℕ) :=
  cp2E0

def cp2T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 2)],
   []]

def cp2T : List (List (ℕ × ℕ × ℕ)) :=
  cp2T0

def cp2K0 : List ℕ :=
  [0x2,
   0]

def cp2K : List ℕ :=
  cp2K0

def cp2M0 : List ℤ :=
  [-1,
   1]

def cp2M : List ℤ :=
  cp2M0

theorem cp2Head : 1 < cp2E.length ∧ cp2M.length = cp2E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp2E := by
  decide +kernel

theorem cp2Len : cp2E.length = 2 := by
  decide +kernel

theorem cp2Rows0 : ∀ j < 2, FastRowAt (24) 1 cp2E cp2T cp2K cp2M (0 + j) := by
  decide +kernel

theorem cp2Fast : CertFast (24) cp2E cp2T cp2K cp2M 1 := by
  refine ⟨cp2Head.1, cp2Head.2.1, cp2Head.2.2, fun i hi => ?_⟩
  rw [cp2Len] at hi
  exact rows_of_block cp2Rows0 i (by omega) (by omega)

theorem cp2Cert_valid :
    CertValid (24) cp2E (fastC cp2T) (fastU cp2E.length cp2K) cp2M 1 :=
  certFast_valid cp2Fast

/-! Certificate `cp3`: lower interval of `24` below `2 | 12`. (4 elements). -/

def cp3E0 : List (List ℕ) :=
  [[2, 2, 2, 3],
   [2, 2, 6],
   [2, 3, 4],
   [2, 12]]

def cp3E : List (List ℕ) :=
  cp3E0

def cp3T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 3), (2, 2, 2)],
   [(3, 2, 6)],
   [(3, 3, 4)],
   []]

def cp3T : List (List (ℕ × ℕ × ℕ)) :=
  cp3T0

def cp3K0 : List ℕ :=
  [0xe,
   0x8,
   0x8,
   0]

def cp3K : List ℕ :=
  cp3K0

def cp3M0 : List ℤ :=
  [1,
   -1,
   -1,
   1]

def cp3M : List ℤ :=
  cp3M0

theorem cp3Head : 3 < cp3E.length ∧ cp3M.length = cp3E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp3E := by
  decide +kernel

theorem cp3Len : cp3E.length = 4 := by
  decide +kernel

theorem cp3Rows0 : ∀ j < 4, FastRowAt (24) 3 cp3E cp3T cp3K cp3M (0 + j) := by
  decide +kernel

theorem cp3Fast : CertFast (24) cp3E cp3T cp3K cp3M 3 := by
  refine ⟨cp3Head.1, cp3Head.2.1, cp3Head.2.2, fun i hi => ?_⟩
  rw [cp3Len] at hi
  exact rows_of_block cp3Rows0 i (by omega) (by omega)

theorem cp3Cert_valid :
    CertValid (24) cp3E (fastC cp3T) (fastU cp3E.length cp3K) cp3M 3 :=
  certFast_valid cp3Fast

/-! Certificate `cp4`: lower interval of `24` below `3 | 8`. (3 elements). -/

def cp4E0 : List (List ℕ) :=
  [[2, 2, 2, 3],
   [2, 3, 4],
   [3, 8]]

def cp4E : List (List ℕ) :=
  cp4E0

def cp4T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 2)],
   [(2, 2, 4)],
   []]

def cp4T : List (List (ℕ × ℕ × ℕ)) :=
  cp4T0

def cp4K0 : List ℕ :=
  [0x6,
   0x4,
   0]

def cp4K : List ℕ :=
  cp4K0

def cp4M0 : List ℤ :=
  [0,
   -1,
   1]

def cp4M : List ℤ :=
  cp4M0

theorem cp4Head : 2 < cp4E.length ∧ cp4M.length = cp4E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp4E := by
  decide +kernel

theorem cp4Len : cp4E.length = 3 := by
  decide +kernel

theorem cp4Rows0 : ∀ j < 3, FastRowAt (24) 2 cp4E cp4T cp4K cp4M (0 + j) := by
  decide +kernel

theorem cp4Fast : CertFast (24) cp4E cp4T cp4K cp4M 2 := by
  refine ⟨cp4Head.1, cp4Head.2.1, cp4Head.2.2, fun i hi => ?_⟩
  rw [cp4Len] at hi
  exact rows_of_block cp4Rows0 i (by omega) (by omega)

theorem cp4Cert_valid :
    CertValid (24) cp4E (fastC cp4T) (fastU cp4E.length cp4K) cp4M 2 :=
  certFast_valid cp4Fast

/-! Certificate `cp5`: lower interval of `24` below `4 | 6`. (4 elements). -/

def cp5E0 : List (List ℕ) :=
  [[2, 2, 2, 3],
   [2, 2, 6],
   [2, 3, 4],
   [4, 6]]

def cp5E : List (List ℕ) :=
  cp5E0

def cp5T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 3), (2, 2, 2)],
   [(3, 2, 2)],
   [(3, 2, 3)],
   []]

def cp5T : List (List (ℕ × ℕ × ℕ)) :=
  cp5T0

def cp5K0 : List ℕ :=
  [0xe,
   0x8,
   0x8,
   0]

def cp5K : List ℕ :=
  cp5K0

def cp5M0 : List ℤ :=
  [1,
   -1,
   -1,
   1]

def cp5M : List ℤ :=
  cp5M0

theorem cp5Head : 3 < cp5E.length ∧ cp5M.length = cp5E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp5E := by
  decide +kernel

theorem cp5Len : cp5E.length = 4 := by
  decide +kernel

theorem cp5Rows0 : ∀ j < 4, FastRowAt (24) 3 cp5E cp5T cp5K cp5M (0 + j) := by
  decide +kernel

theorem cp5Fast : CertFast (24) cp5E cp5T cp5K cp5M 3 := by
  refine ⟨cp5Head.1, cp5Head.2.1, cp5Head.2.2, fun i hi => ?_⟩
  rw [cp5Len] at hi
  exact rows_of_block cp5Rows0 i (by omega) (by omega)

theorem cp5Cert_valid :
    CertValid (24) cp5E (fastC cp5T) (fastU cp5E.length cp5K) cp5M 3 :=
  certFast_valid cp5Fast

/-! Certificate `cp6`: lower interval of `24` below The top element `24`. (7 elements). -/

def cp6E0 : List (List ℕ) :=
  [[2, 2, 2, 3],
   [2, 2, 6],
   [2, 3, 4],
   [2, 12],
   [3, 8],
   [4, 6],
   [24]]

def cp6E : List (List ℕ) :=
  cp6E0

def cp6T0 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 2, 3), (2, 2, 2)],
   [(3, 2, 6), (5, 2, 2)],
   [(3, 3, 4), (4, 2, 4), (5, 2, 3)],
   [(6, 2, 12)],
   [(6, 3, 8)],
   [(6, 4, 6)],
   []]

def cp6T : List (List (ℕ × ℕ × ℕ)) :=
  cp6T0

def cp6K0 : List ℕ :=
  [0x7e,
   0x68,
   0x78,
   0x40,
   0x40,
   0x40,
   0]

def cp6K : List ℕ :=
  cp6K0

def cp6M0 : List ℤ :=
  [-1,
   1,
   2,
   -1,
   -1,
   -1,
   1]

def cp6M : List ℤ :=
  cp6M0

theorem cp6Head : 6 < cp6E.length ∧ cp6M.length = cp6E.length ∧
    List.IsChain (fun a b => lexLT a b = true) cp6E := by
  decide +kernel

theorem cp6Len : cp6E.length = 7 := by
  decide +kernel

theorem cp6Rows0 : ∀ j < 7, FastRowAt (24) 6 cp6E cp6T cp6K cp6M (0 + j) := by
  decide +kernel

theorem cp6Fast : CertFast (24) cp6E cp6T cp6K cp6M 6 := by
  refine ⟨cp6Head.1, cp6Head.2.1, cp6Head.2.2, fun i hi => ?_⟩
  rw [cp6Len] at hi
  exact rows_of_block cp6Rows0 i (by omega) (by omega)

theorem cp6Cert_valid :
    CertValid (24) cp6E (fastC cp6T) (fastU cp6E.length cp6K) cp6M 6 :=
  certFast_valid cp6Fast

/-- The prime factorization `2 | 2 | 2 | 3` of `24`. -/
def bot24 : Factorization (24) :=
  ⟨{2, 2, 2, 3}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- `2 | 2 | 6`. -/
def f24a : Factorization (24) :=
  ⟨{2, 2, 6}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- `2 | 3 | 4`. -/
def f24b : Factorization (24) :=
  ⟨{2, 3, 4}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- `2 | 12`. -/
def f24c : Factorization (24) :=
  ⟨{2, 12}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- `3 | 8`. -/
def f24d : Factorization (24) :=
  ⟨{3, 8}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- `4 | 6`. -/
def f24e : Factorization (24) :=
  ⟨{4, 6}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩

/-- The top element `24`. -/
def top24 : Factorization (24) :=
  ⟨{24}, mem_factorizations_iff.mpr ⟨by decide +kernel, by decide +kernel⟩⟩


/-- Decidable equality of factorizations, through their underlying multisets. -/
instance factorizationDecidableEq (n : ℕ) : DecidableEq (Factorization n) :=
  fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

/-- The rank polynomial `∑_z μ(0̂, z) t^(f(z) - 1)` of the factorization poset of `n`,
where `f(z)` is the number of factors of `z` (the characteristic polynomial of the paper). -/
noncomputable def rankPoly (n : ℕ) (hn : 0 < n) : Polynomial ℤ :=
  ∑ z ∈ factorizationElements n,
    Polynomial.C (intervalMoebius (factorizationBottom hn) z) * Polynomial.X ^ (z.val.card - 1)

lemma bot24_eq : factorizationBottom (show 0 < 24 by norm_num) = bot24 := by
  refine (factorization_eq_bottom_of_primes _ bot24 ?_).symm
  intro p hp
  have : p = 2 ∨ p = 3 := by simpa [bot24] using hp
  rcases this with rfl | rfl <;> norm_num

/-- The seven factorizations of `24`. -/
lemma factorizationElements_24 :
    factorizationElements 24 = {bot24, f24a, f24b, f24c, f24d, f24e, top24} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    have h1 : Refines (certElem cp6E 0) z.val := by
      have := factorizationBottom_le (show 0 < 24 by norm_num) z
      rw [bot24_eq] at this
      have hb : bot24.val = certElem cp6E 0 := by decide +kernel
      rw [← hb]; exact this
    have h2 : Refines z.val (certElem cp6E 6) := by
      have hb : top24.val = certElem cp6E 6 := by decide +kernel
      rw [← hb]; exact le_of_val_singleton top24 rfl z
    obtain ⟨k, hk, hz⟩ := certValid_index cp6Cert_valid (b := 0) (by decide +kernel) z h1 h2
    rw [cp6Len] at hk
    interval_cases k
    · exact Or.inl (Subtype.ext (hz.trans (by decide +kernel)))
    · exact Or.inr (Or.inl (Subtype.ext (hz.trans (by decide +kernel))))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hz.trans (by decide +kernel)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hz.trans (by decide +kernel))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Subtype.ext (hz.trans (by decide +kernel)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Subtype.ext (hz.trans (by decide +kernel))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Subtype.ext (hz.trans (by decide +kernel))))))))
  · intro _
    exact Finset.mem_attach _ _

/-- The rank polynomial of `24 = 2^3 * 3` is `t^3 - 2 t^2 + 2 t - 1`. -/
theorem rankPoly_24 :
    rankPoly 24 (by norm_num) =
      Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1 := by
  have m1 : intervalMoebius bot24 f24a = -1 :=
    (certValid_endpoints cp1Cert_valid (b := 0) (by decide +kernel) _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2.trans (by decide +kernel)
  have m2 : intervalMoebius bot24 f24b = -1 :=
    (certValid_endpoints cp2Cert_valid (b := 0) (by decide +kernel) _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2.trans (by decide +kernel)
  have m3 : intervalMoebius bot24 f24c = 1 :=
    (certValid_endpoints cp3Cert_valid (b := 0) (by decide +kernel) _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2.trans (by decide +kernel)
  have m4 : intervalMoebius bot24 f24d = 0 :=
    (certValid_endpoints cp4Cert_valid (b := 0) (by decide +kernel) _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2.trans (by decide +kernel)
  have m5 : intervalMoebius bot24 f24e = 1 :=
    (certValid_endpoints cp5Cert_valid (b := 0) (by decide +kernel) _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2.trans (by decide +kernel)
  have m6 : intervalMoebius bot24 top24 = -1 :=
    (certValid_endpoints cp6Cert_valid (b := 0) (by decide +kernel) _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).2.trans (by decide +kernel)
  have c0 : bot24.val.card - 1 = 3 := by decide +kernel
  have c1 : f24a.val.card - 1 = 2 := by decide +kernel
  have c2 : f24b.val.card - 1 = 2 := by decide +kernel
  have c3 : f24c.val.card - 1 = 1 := by decide +kernel
  have c4 : f24d.val.card - 1 = 1 := by decide +kernel
  have c5 : f24e.val.card - 1 = 1 := by decide +kernel
  have c6 : top24.val.card - 1 = 0 := by decide +kernel
  rw [rankPoly, factorizationElements_24, bot24_eq,
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton, intervalMoebius_self, m1, m2, m3, m4, m5, m6,
    c0, c1, c2, c3, c4, c5, c6]
  simp only [map_one, map_neg, map_zero, one_mul, neg_mul, zero_mul, pow_one, pow_zero]
  ring

/-- The cubic `t^3 - 2 t^2 + 2 t - 1 = (t - 1)(t^2 - t + 1)` is not a product of monic linear
factors over `ℤ`. -/
theorem cubic_31_not_split :
    ¬ ∃ s : Multiset ℤ,
      (Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1 : Polynomial ℤ) =
        (s.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  rintro ⟨s, hs⟩
  have hroot : ∀ a ∈ s, a = 1 := by
    intro a ha
    have h0 := congrArg (Polynomial.eval a) hs
    rw [Polynomial.eval_multiset_prod] at h0
    have hz : (Multiset.map (Polynomial.eval a)
        (s.map (fun a => Polynomial.X - Polynomial.C a))).prod = 0 := by
      apply Multiset.prod_eq_zero
      rw [Multiset.map_map]
      exact Multiset.mem_map.mpr ⟨a, ha, by simp⟩
    rw [hz] at h0
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at h0
    have hf : (a - 1) * (a ^ 2 - a + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hf with h | h
    · linarith
    · nlinarith [sq_nonneg (2 * a - 1)]
  have h2 := congrArg (Polynomial.eval 2) hs
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h2
  have hmap : s.map (Polynomial.eval 2 ∘ fun a => Polynomial.X - Polynomial.C a) =
      s.map (fun _ => (1 : ℤ)) := by
    apply Multiset.map_congr rfl
    intro a ha
    simp [hroot a ha]
  rw [hmap, Multiset.map_const', Multiset.prod_replicate, one_pow] at h2
  norm_num at h2

/-- The rank polynomial of `24` is not a product of monic linear factors over `ℤ`. -/
theorem rankPoly_24_not_split :
    ¬ ∃ s : Multiset ℤ,
      rankPoly 24 (by norm_num) = (s.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  rw [rankPoly_24]; exact cubic_31_not_split

/-- An order isomorphism maps the least factorization to the least factorization. -/
lemma orderIso_factorizationBottom {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : Factorization n ≃o Factorization m) :
    e (factorizationBottom hn) = factorizationBottom hm := by
  apply le_antisymm _ (factorizationBottom_le hm _)
  have := e.monotone (factorizationBottom_le hn (e.symm (factorizationBottom hm)))
  rwa [e.apply_symm_apply] at this

/-- The rank polynomial is invariant under order isomorphisms preserving factor counts. -/
theorem rankPoly_orderIso {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : Factorization n ≃o Factorization m) (hcard : ∀ z, (e z).val.card = z.val.card) :
    rankPoly m hm = rankPoly n hn := by
  unfold rankPoly
  symm
  refine Finset.sum_nbij' e e.symm ?_ ?_ ?_ ?_ ?_
  · intro z _; exact Finset.mem_attach _ _
  · intro z _; exact Finset.mem_attach _ _
  · intro z _; exact e.symm_apply_apply z
  · intro z _; exact e.apply_symm_apply z
  · intro z _
    rw [← orderIso_factorizationBottom hn hm e, ← intervalMoebius_orderIso e, hcard]

/-- For distinct primes `p`, `q`, the rank polynomial of `p^3 q` is `t^3 - 2 t^2 + 2 t - 1`,
which is not a product of monic linear factors over `ℤ`. -/
theorem rankPoly_prime_cube_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    rankPoly (p ^ 3 * q) (by have := hp.pos; have := hq.pos; positivity) =
      Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1 ∧
    ¬ ∃ s : Multiset ℤ, rankPoly (p ^ 3 * q) (by have := hp.pos; have := hq.pos; positivity) =
      (s.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  have hm : relabel (fun r => if r = 2 then p else q) 24 = p ^ 3 * q := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by norm_num, relabel_to_two_pows, pow_one]
  have h1 : RelabelPair (fun r => if r = 2 then p else q) (fun r => if r = p then 2 else 3) 24 := by
    have := (relabelPair_two_pows hp hq hpq 3 1).1
    rwa [show (2 : ℕ) ^ 3 * 3 ^ 1 = 24 by norm_num] at this
  have h2 : RelabelPair (fun r => if r = p then 2 else 3) (fun r => if r = 2 then p else q)
      (p ^ 3 * q) := by
    have := (relabelPair_two_pows hp hq hpq 3 1).2
    rwa [pow_one] at this
  have hval : rankPoly (p ^ 3 * q) (by have := hp.pos; have := hq.pos; positivity) =
      Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1 := by
    rw [rankPoly_orderIso (by norm_num) _ (relabelOrderIso _ _ (by norm_num) hm h1 h2)
      (fun z => by rw [relabelOrderIso_val, Multiset.card_map])]
    exact rankPoly_24
  exact ⟨hval, by rw [hval]; exact cubic_31_not_split⟩

#print axioms certFast_valid
#print axioms intervalMoebius_orderIso
#print axioms intervalAlternating_of_relabel
#print axioms bottomAlternating_of_relabel
#print axioms topAlternating_of_relabel
#print axioms intervalAlternating_prime_pow_of
#print axioms topAlternating_prime_pow_of
#print axioms intervalAlternating_two_pows_of
#print axioms bottomAlternating_two_pows_of
#print axioms intervalAlternating_four_pows_of
#print axioms certValid_card
#print axioms colValid_moebius
#print axioms intervalAlternating_of_columns
#print axioms a20Fast
#print axioms a20Cert_valid
#print axioms c22Fast
#print axioms c22Cert_valid
#print axioms botFFast
#print axioms botFCert_valid
#print axioms altFFast
#print axioms altFCert_valid
#print axioms alternation_failure_5442_fast
#print axioms alternation_failure_5442_card_fast
#print axioms not_intervalAlternating_5442_fast
#print axioms bottom_alternation_failure_7776_fast
#print axioms not_intervalAlternating_7776_fast
#print axioms not_bottomAlternating_7776_fast
#print axioms alternation_failure_2p20
#print axioms alternation_failure_2p20_card
#print axioms not_intervalAlternating_2p20
#print axioms upper_alternation_failure_2p22
#print axioms upper_alternation_failure_2p22_card
#print axioms not_topAlternating_2p22
#print axioms not_intervalAlternating_of_prime_pow_twenty_dvd
#print axioms not_topAlternating_prime_pow_22
#print axioms not_intervalAlternating_of_55_dvd
#print axioms not_bottomAlternating_of_55_dvd
#print axioms not_intervalAlternating_of_5442_dvd
#print axioms v12Fast
#print axioms v12Cert_valid
#print axioms v12ColsOk
#print axioms intervalAlternating_2p12
#print axioms intervalAlternating_prime_pow_le_12
#print axioms intervalAlternating_prime_pow_mul_squarefree_le_12
#print axioms intervalAlternating_prime_pow_summary_le_12
#print axioms rk1Fast
#print axioms rk1Cert_valid
#print axioms rank_two_width_1
#print axioms rk2Fast
#print axioms rk2Cert_valid
#print axioms rank_two_width_2
#print axioms rk3Fast
#print axioms rk3Cert_valid
#print axioms rank_two_width_3
#print axioms rk4Fast
#print axioms rk4Cert_valid
#print axioms rank_two_width_4
#print axioms rk5Fast
#print axioms rk5Cert_valid
#print axioms rank_two_width_5
#print axioms rank_two_middles_realized
#print axioms cp0Fast
#print axioms cp0Cert_valid
#print axioms cp1Fast
#print axioms cp1Cert_valid
#print axioms cp2Fast
#print axioms cp2Cert_valid
#print axioms cp3Fast
#print axioms cp3Cert_valid
#print axioms cp4Fast
#print axioms cp4Cert_valid
#print axioms cp5Fast
#print axioms cp5Cert_valid
#print axioms cp6Fast
#print axioms cp6Cert_valid
#print axioms rankPoly_24
#print axioms cubic_31_not_split
#print axioms rankPoly_24_not_split
#print axioms rankPoly_orderIso
#print axioms rankPoly_prime_cube_mul

end OMA.S_oeis_a369713
