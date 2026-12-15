import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Preorder.Chain

-- Declarations below, up to the section "Philip Hall's theorem", are copied verbatim from FactorizationOrder5.lean.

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

open Classical in
noncomputable def pairMerges (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  ((x.powersetCard 2).map (fun s => ({s.prod} : Multiset ℕ) + (x - s))).toFinset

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

lemma refines_add {x y u v : Multiset ℕ} (hxy : Refines x y) (huv : Refines u v) :
    Refines (x + u) (y + v) := by
  obtain ⟨b, rfl, rfl⟩ := hxy
  obtain ⟨c, rfl, rfl⟩ := huv
  exact ⟨b + c, by simp, by simp⟩

attribute [local irreducible] factorizations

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

open Classical

open Classical in
noncomputable def upper (n : ℕ) (x : Multiset ℕ) : Finset (Multiset ℕ) :=
  (factorizations n).filter (Refines x)

open Classical

open Classical

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- Weak sign alternation on every interval, with the factor-count rank. -/
def IntervalAlternating (n : ℕ) : Prop :=
  ∀ x y : Factorization n, x ≤ y →
    0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * intervalMoebius x y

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

attribute [local irreducible] factorizations

lemma certValid_lt {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {i k : ℕ} (hi : i < E.length) (hk : k < E.length)
    (x z : Factorization n) (hx : x.val = certElem E i) (hz : z.val = certElem E k)
    (h : k ∈ U.getD i []) : x < z := by
  obtain ⟨h1, h2⟩ := (certValid_lt_iff hv hi hk).mpr h
  exact lt_of_le_of_ne (show Refines x.val z.val by rw [hx, hz]; exact h1)
    (fun he => h2 (by rw [← hx, ← hz, he]))

lemma certValid_endpoints {n : ℕ} {E C U : List (List ℕ)} {M : List ℤ} {t : ℕ}
    (hv : CertValid n E C U M t) {b : ℕ} (hb : b < E.length) (x y : Factorization n)
    (hx : x.val = certElem E b) (hy : y.val = certElem E t) (hbt : t ∈ U.getD b []) :
    x ≤ y ∧ intervalMoebius x y = M.getD b 0 :=
  ⟨(certValid_lt hv hb hv.1 x y hx hy hbt).le, certValid_moebius hv y hy b hb x hx⟩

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

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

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

section RelabelTransfer

variable {σ τ : ℕ → ℕ} {n m : ℕ}

end RelabelTransfer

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

end OMA.S_oeis_a369713

-- The section "Philip Hall's theorem" and the section "Connecting Hall's theorem" below are copied verbatim from FactorizationHall.lean.

/-!
# Philip Hall's theorem on the Möbius function

For `x < y` in a locally finite partial order,
`μ(x, y) = ∑_{i ≥ 1} (-1)^i c_i(x, y)`, where `c_i(x, y)` is the number of chains
`x = z_0 < z_1 < ⋯ < z_i = y`. Such a chain is the same as a subset of the open interval
`Ioo x y` with `i - 1` elements that is a chain, so `c_i` is counted that way here, which is
also the number of `(i - 2)`-dimensional faces of the order complex of `Ioo x y`.

As a corollary, `μ(x, y)` is the reduced Euler characteristic of the order complex of
`Ioo x y`, defined as the alternating sum of the numbers of chains (no homology is used).

The Möbius function is Mathlib's `IncidenceAlgebra.mu`. This is a formalization of a
classical theorem.
-/

open Finset IncidenceAlgebra

namespace HallTheorem

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α]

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
    s ∈ chainsIoo x y ↔ s ⊆ Ioo x y ∧ IsChain (· ≤ ·) (s : Set α) := by
  simp [chainsIoo, IsChainFinset]

/-- The signed sum of chains of `Ioo x y`: `∑_s (-1)^(#s + 1)`. -/
def hallSum (𝕜 : Type*) [Ring 𝕜] (x y : α) : 𝕜 :=
  ∑ s ∈ chainsIoo x y, (-1 : 𝕜) ^ (s.card + 1)

/-- Every nonempty chain of `Ioo x z` has a greatest element `m`, and removing it leaves a
chain of `Ioo x m`. -/
private theorem exists_top_of_chain {x z : α} {s : Finset α} (hs : s ∈ chainsIoo x z)
    (hne : s.Nonempty) : ∃ m ∈ Ioo x z, ∃ t ∈ chainsIoo x m, s = insert m t := by
  rw [mem_chainsIoo] at hs
  obtain ⟨m, hm⟩ := s.exists_maximal hne
  have hms : m ∈ s := hm.prop
  have hlt : ∀ w ∈ s, w ≠ m → w < m := by
    intro w hw hwm
    rcases hs.2 (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hms) hwm with h | h
    · exact lt_of_le_of_ne h hwm
    · exact absurd (le_antisymm (hm.le_of_ge hw h) h) hwm
  refine ⟨m, hs.1 hms, s.erase m, ?_, (Finset.insert_erase hms).symm⟩
  rw [mem_chainsIoo]
  refine ⟨fun w hw => ?_, hs.2.mono (by simp)⟩
  obtain ⟨hwm, hws⟩ := Finset.mem_erase.mp hw
  exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp (hs.1 hws)).1, hlt w hws hwm⟩

private theorem insert_mem_chainsIoo {x z m : α} (hm : m ∈ Ioo x z) {t : Finset α}
    (ht : t ∈ chainsIoo x m) : insert m t ∈ chainsIoo x z := by
  rw [mem_chainsIoo] at ht ⊢
  have hmz := Finset.mem_Ioo.mp hm
  refine ⟨Finset.insert_subset hm fun w hw => ?_, ?_⟩
  · have := Finset.mem_Ioo.mp (ht.1 hw)
    exact Finset.mem_Ioo.mpr ⟨this.1, this.2.trans hmz.2⟩
  · rw [Finset.coe_insert]
    exact ht.2.insert fun w hw _ => Or.inr (Finset.mem_Ioo.mp (ht.1 hw)).2.le

private theorem not_mem_of_mem_chainsIoo {x m : α} {t : Finset α} (ht : t ∈ chainsIoo x m) :
    m ∉ t := fun h => (lt_irrefl m) (Finset.mem_Ioo.mp ((mem_chainsIoo.mp ht).1 h)).2

/-- The recursion satisfied by `hallSum`: decompose a nonempty chain by its greatest element. -/
theorem hallSum_eq (𝕜 : Type*) [Ring 𝕜] (x z : α) :
    hallSum 𝕜 x z = -(1 + ∑ m ∈ Ioo x z, hallSum 𝕜 x m) := by
  classical
  have hempty : (∅ : Finset α) ∈ chainsIoo x z := mem_chainsIoo.mpr ⟨by simp, by simp⟩
  have hsplit : chainsIoo x z = insert ∅ ((Ioo x z).biUnion fun m =>
      (chainsIoo x m).image (insert m)) := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · obtain ⟨m, hm, t, ht, rfl⟩ := exists_top_of_chain hs hne
        exact Or.inr ⟨m, hm, t, ht, rfl⟩
    · rintro (rfl | ⟨m, hm, t, ht, rfl⟩)
      · exact hempty
      · exact insert_mem_chainsIoo hm ht
  have hnot : (∅ : Finset α) ∉ (Ioo x z).biUnion fun m => (chainsIoo x m).image (insert m) := by
    simp only [Finset.mem_biUnion, Finset.mem_image, not_exists, not_and]
    intro m _ t _ h
    exact Finset.insert_ne_empty m t h
  have hdisj : Set.PairwiseDisjoint (↑(Ioo x z) : Set α)
      (fun m => (chainsIoo x m).image (insert m)) := by
    intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', he⟩ := Finset.mem_image.mp hs'
    -- `m` is the greatest element of `insert m t`, and `m'` that of `insert m' t'`
    have h1 : m' ∈ insert m t := by rw [← he]; exact Finset.mem_insert_self _ _
    have h2 : m ∈ insert m' t' := by rw [he]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp h1 with h | h
    · exact hmm' h.symm
    rcases Finset.mem_insert.mp h2 with h' | h'
    · exact hmm' h'
    have a1 := (Finset.mem_Ioo.mp ((mem_chainsIoo.mp ht).1 h)).2
    have a2 := (Finset.mem_Ioo.mp ((mem_chainsIoo.mp ht').1 h')).2
    exact lt_asymm a1 a2
  rw [hallSum, hsplit, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]
  simp only [Finset.card_empty, zero_add, pow_one]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_image (fun t ht t' ht' h => ?_), hallSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.card_insert_of_notMem (not_mem_of_mem_chainsIoo ht), pow_succ, mul_neg_one]
  · have hm := not_mem_of_mem_chainsIoo ht
    have hm' := not_mem_of_mem_chainsIoo ht'
    rw [← Finset.erase_insert hm, h, Finset.erase_insert hm']

/-- Hall's theorem, as a signed sum over chains: for `x < y`,
`μ(x, y) = ∑_{s ⊆ Ioo x y chain} (-1)^(#s + 1)`. -/
theorem mu_eq_hallSum (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = hallSum 𝕜 x y := by
  induction hn : (Ico x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [mu_eq_neg_sum_Ico_of_ne hxy.ne, ← Finset.Ioo_insert_left hxy,
      Finset.sum_insert Finset.left_notMem_Ioo, mu_self, hallSum_eq]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ioo.mp hm
    refine ih _ ?_ hm'.1 rfl
    rw [← hn]
    refine Finset.card_lt_card ⟨Finset.Ico_subset_Ico_right hm'.2.le, fun h => ?_⟩
    have := h (Finset.mem_Ico.mpr ⟨hm'.1.le, hm'.2⟩)
    exact lt_irrefl m (Finset.mem_Ico.mp this).2

/-- Grouping the signed sum by the number of elements. -/
theorem hallSum_eq_sum_chainCount (𝕜 : Type*) [Ring 𝕜] (x y : α) :
    hallSum 𝕜 x y =
      ∑ k ∈ range ((Ioo x y).card + 1), (-1 : 𝕜) ^ (k + 1) * (chainCount x y k : 𝕜) := by
  have hmaps : ∀ s ∈ chainsIoo x y, s.card ∈ range ((Ioo x y).card + 1) := by
    intro s hs
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card (mem_chainsIoo.mp hs).1
  rw [hallSum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2], Finset.sum_const,
    nsmul_eq_mul]
  exact (Nat.cast_commute _ _).eq

/-- **Philip Hall's theorem.** For `x < y` in a locally finite partial order,
`μ(x, y) = ∑_{i ≥ 1} (-1)^i c_i(x, y)`, where `c_i(x, y) = numChains x y i` is the number of
chains `x = z_0 < ⋯ < z_i = y`, counted as the subsets of `Ioo x y` with `i - 1` elements that
are chains. (Chains longer than `#(Ioo x y) + 1` do not exist.) -/
theorem hall_theorem (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = ∑ i ∈ Icc 1 ((Ioo x y).card + 1), (-1 : 𝕜) ^ i * (numChains x y i : 𝕜) := by
  rw [mu_eq_hallSum 𝕜 hxy, hallSum_eq_sum_chainCount, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  rw [add_comm 1 k]
  simp [numChains, hxy.le, hxy.ne]

/-- Hall's theorem including the case `x = y`: for `x ≤ y`,
`μ(x, y) = ∑_{i ≥ 0} (-1)^i c_i(x, y)` (with `c_0(x, y) = 1` iff `x = y`). -/
theorem hall_theorem_of_le (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x ≤ y) :
    mu 𝕜 x y = ∑ i ∈ range ((Ioo x y).card + 2), (-1 : 𝕜) ^ i * (numChains x y i : 𝕜) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp [numChains, Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', hall_theorem 𝕜 hlt, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [numChains, if_neg hlt.ne, Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr (by simp) fun k _ => ?_
    rw [add_comm 1 k]

/-- The reduced Euler characteristic of the order complex of `Ioo x y`, defined as the
alternating count of chains: `-1 + ∑_{j ≥ 0} (-1)^j · #(chains of Ioo x y with j + 1
elements)` (faces of dimension `j`). -/
def reducedEulerChar (𝕜 : Type*) [Ring 𝕜] (x y : α) : 𝕜 :=
  -1 + ∑ j ∈ range (Ioo x y).card, (-1 : 𝕜) ^ j * (chainCount x y (j + 1) : 𝕜)

theorem chainCount_zero (x y : α) : chainCount x y 0 = 1 := by
  rw [chainCount, Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨mem_chainsIoo.mpr ⟨by simp, by simp⟩, rfl⟩

/-- **Corollary.** For `x < y`, the Möbius function `μ(x, y)` equals the reduced Euler
characteristic of the order complex of the open interval `Ioo x y`. -/
theorem mu_eq_reducedEulerChar (𝕜 : Type*) [Ring 𝕜] {x y : α} (hxy : x < y) :
    mu 𝕜 x y = reducedEulerChar 𝕜 x y := by
  rw [mu_eq_hallSum 𝕜 hxy, hallSum_eq_sum_chainCount, Finset.sum_range_succ', chainCount_zero,
    reducedEulerChar, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]

/-! ### Small examples -/

/-- Chains from `∅` to `univ` in the Boolean lattice of subsets of a three-element set:
`c_0 = 0`, `c_1 = 1`, `c_2 = 6`, `c_3 = 6`, `c_4 = 0`. -/
theorem boolean3_numChains :
    (List.range 5).map (numChains (∅ : Finset (Fin 3)) Finset.univ) = [0, 1, 6, 6, 0] ∧
      (Ioo (∅ : Finset (Fin 3)) Finset.univ).card = 6 := by
  decide

/-- Hall's theorem on the Boolean lattice of rank three: `μ(∅, univ) = -1 + 6 - 6 = -1`. -/
theorem boolean3_mu : mu ℤ (∅ : Finset (Fin 3)) Finset.univ = -1 := by
  have h : (∅ : Finset (Fin 3)) < Finset.univ := by decide
  rw [hall_theorem ℤ h]
  decide

/-- A four-element chain `0 < 1 < 2 < 3`: `c_1 = 1`, `c_2 = 2`, `c_3 = 1`, so
`μ(0, 3) = -1 + 2 - 1 = 0`. -/
theorem fin4_mu : mu ℤ (0 : Fin 4) 3 = 0 := by
  rw [hall_theorem ℤ (by decide : (0 : Fin 4) < 3)]
  decide

end HallTheorem

/-! ## Connecting Hall's theorem to the factorization poset

`Factorization n` is finite; we give it the locally finite order coming from `Fintype`, and show
that the interval Möbius function `intervalMoebius` (defined by the upper recurrence
`μ(x, y) = -∑_{x < z ≤ y} μ(z, y)`) is Mathlib's `IncidenceAlgebra.mu ℤ`. -/

namespace OMA.S_oeis_a369713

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

open Classical in
/-- `intervalMoebius` is Mathlib's Möbius function of the incidence algebra. Both satisfy the
upper recurrence (`IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne`). -/
theorem intervalMoebius_eq_mu {n : ℕ} (x y : Factorization n) :
    intervalMoebius x y = IncidenceAlgebra.mu ℤ x y := by
  induction hk : x.val.card using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [intervalMoebius_self, IncidenceAlgebra.mu_self]
    · rw [intervalMoebius_recurrence, if_neg hxy, IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hxy]
      congr 1
      have hS : strictIntervalAbove x y = Finset.Ioc x y := by
        ext z
        rw [mem_strictIntervalAbove, Finset.mem_Ioc]
      rw [Finset.sum_coe_sort (strictIntervalAbove x y) (fun z => intervalMoebius z y), hS]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_Ioc.mp hz
      refine ih _ ?_ z rfl
      rw [← hk]
      exact refines_card_lt z.property (fun he => hz'.1.ne (Subtype.ext he)) hz'.1.le

/-- Hall's theorem for the factorization poset: for `x < y`, `intervalMoebius x y` is the
reduced Euler characteristic of the order complex of the open interval `(x, y)` (the
alternating count of chains). -/
theorem intervalMoebius_eq_reducedEulerChar {n : ℕ} {x y : Factorization n} (hxy : x < y) :
    intervalMoebius x y = HallTheorem.reducedEulerChar ℤ x y := by
  rw [intervalMoebius_eq_mu, HallTheorem.mu_eq_reducedEulerChar ℤ hxy]

/-- Hall's theorem for the factorization poset, in terms of the numbers `c_i(x, y)` of chains
`x = z_0 < ⋯ < z_i = y`. -/
theorem intervalMoebius_eq_hall {n : ℕ} {x y : Factorization n} (hxy : x < y) :
    intervalMoebius x y = ∑ i ∈ Finset.Icc 1 ((Finset.Ioo x y).card + 1),
      (-1 : ℤ) ^ i * (HallTheorem.numChains x y i : ℤ) := by
  rw [intervalMoebius_eq_mu, HallTheorem.hall_theorem ℤ hxy]

/-! ### Sign alternation in terms of the reduced Euler characteristic -/

/-- `IntervalAlternating n` (weak sign alternation of `intervalMoebius` with the factor-count
rank) says exactly that the reduced Euler characteristic of the order complex of every open
interval `(x, y)` has the weak sign `(-1)^(rank)`. -/
theorem intervalAlternating_iff_reducedEulerChar (n : ℕ) :
    IntervalAlternating n ↔ ∀ x y : Factorization n, x < y →
      0 ≤ (-1 : ℤ) ^ (x.val.card - y.val.card) * HallTheorem.reducedEulerChar ℤ x y := by
  constructor
  · intro H x y hxy
    rw [← intervalMoebius_eq_reducedEulerChar hxy]
    exact H x y hxy.le
  · intro H x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · rw [intervalMoebius_self]
      simp
    · rw [intervalMoebius_eq_reducedEulerChar hlt]
      exact H x y hlt

/-- The rank-eight interval of `alternation_failure_2p20` (`N = 2^20`, from `1^[5] | 3^[5]` to
`8 | 12` in exponents of `2`): the order complex of its open interval has reduced Euler
characteristic `-2`, whose sign contradicts `(-1)^8`. -/
theorem reducedEulerChar_2p20 :
    alt20Lower < alt20Upper ∧
      alt20Lower.val.card - alt20Upper.val.card = 8 ∧
      HallTheorem.reducedEulerChar ℤ alt20Lower alt20Upper = -2 ∧
      (-1 : ℤ) ^ (alt20Lower.val.card - alt20Upper.val.card) *
        HallTheorem.reducedEulerChar ℤ alt20Lower alt20Upper < 0 := by
  obtain ⟨hle, hc, hmu⟩ := alternation_failure_2p20
  have hlt : alt20Lower < alt20Upper :=
    lt_of_le_of_ne hle fun h => by rw [h, Nat.sub_self] at hc; exact absurd hc (by norm_num)
  have he := (intervalMoebius_eq_reducedEulerChar hlt).symm.trans hmu
  refine ⟨hlt, hc, he, ?_⟩
  rw [hc, he]
  norm_num

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.intervalMoebius_eq_mu
#print axioms OMA.S_oeis_a369713.intervalMoebius_eq_reducedEulerChar
#print axioms OMA.S_oeis_a369713.intervalAlternating_iff_reducedEulerChar
#print axioms OMA.S_oeis_a369713.alternation_failure_2p20
#print axioms OMA.S_oeis_a369713.reducedEulerChar_2p20
