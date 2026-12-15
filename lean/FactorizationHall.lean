import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Preorder.Chain

-- Declarations below, up to the section "The interval (30)", are copied verbatim from FactorizationOrder5.lean.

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

theorem factorization_le_iff {n : ℕ} (x y : Factorization n) : x ≤ y ↔ Refines x.val y.val := Iff.rfl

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

private def goodFactorization (x : Multiset ℕ) (h : ∀ t ∈ x, 2 ≤ t) :
    Factorization x.prod := ⟨x, mem_factorizations_iff.mpr ⟨rfl, h⟩⟩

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

end OMA.S_oeis_a369713

-- The section "The interval (30)" below is copied verbatim from CMObstructions.lean.

/-! ## The interval (30): a combinatorial obstruction for the shape `(9,2)`

Colours `a, b` are the primes `2, 3`; the shape `(9,2)` is `N = 2^9 3^2`. -/

namespace OMA.S_oeis_a369713

/-- All coarsenings of a list of factors, as lists: the first factor either stays a factor by
itself or is multiplied into one factor of a coarsening of the rest. -/
def coarseL : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => (coarseL l).flatMap fun y => (a :: y) :: y.map fun b => (a * b) :: y.erase b

theorem refines_of_mem_coarseL : ∀ (l y : List ℕ), y ∈ coarseL l →
    Refines (l : Multiset ℕ) (y : Multiset ℕ)
  | [], y, h => by
    simp only [coarseL, List.mem_singleton] at h
    subst h
    exact ⟨0, by simp, by simp⟩
  | a :: l, y, h => by
    simp only [coarseL, List.mem_flatMap, List.mem_cons, List.mem_map] at h
    obtain ⟨y', hy', h⟩ := h
    obtain ⟨B, hBs, hBp⟩ := refines_of_mem_coarseL l y' hy'
    rcases h with rfl | ⟨b, hb, rfl⟩
    · refine ⟨{a} ::ₘ B, ?_, ?_⟩
      · rw [Multiset.sum_cons, hBs, Multiset.singleton_add, Multiset.cons_coe]
      · rw [Multiset.map_cons, hBp, Multiset.prod_singleton, Multiset.cons_coe]
    · have hb' : b ∈ B.map Multiset.prod := by rw [hBp]; exact Multiset.mem_coe.mpr hb
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hb'
      obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hβ
      refine ⟨(a ::ₘ β) ::ₘ B', ?_, ?_⟩
      · rw [Multiset.sum_cons, Multiset.cons_add, ← Multiset.sum_cons, hBs, Multiset.cons_coe]
      · rw [← Multiset.cons_coe, ← Multiset.coe_erase, ← hBp]
        simp only [Multiset.map_cons, Multiset.erase_cons_head, Multiset.prod_cons]

private lemma two_le_prod_of_ne_zero {s : Multiset ℕ} (hs : s ≠ 0) (h2 : ∀ x ∈ s, 2 ≤ x) :
    2 ≤ s.prod := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hx2 := h2 x (Multiset.mem_cons_self x t)
  have ht : 0 < t.prod := Multiset.prod_pos (fun y hy => by
    have := h2 y (Multiset.mem_cons_of_mem hy); omega)
  rw [Multiset.prod_cons]
  nlinarith

/-- Completeness of `coarseL`: every coarsening without a factor `1` is listed. -/
theorem exists_coarseL_of_refines : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → ∀ z : Multiset ℕ,
    Refines (l : Multiset ℕ) z → 1 ∉ z → ∃ y ∈ coarseL l, (y : Multiset ℕ) = z
  | [], _, z, ⟨B, hBs, hBp⟩, h1 => by
    refine ⟨[], by simp [coarseL], ?_⟩
    rcases Multiset.empty_or_exists_mem B with rfl | ⟨β, hβ⟩
    · rw [← hBp]
      rfl
    · exfalso
      have hle : β ≤ B.sum := Multiset.le_sum_of_mem hβ
      rw [hBs] at hle
      have hβ0 : β = 0 := Multiset.le_zero.mp hle
      apply h1
      rw [← hBp]
      exact Multiset.mem_map.mpr ⟨β, hβ, by rw [hβ0]; rfl⟩
  | a :: l, h2, z, ⟨B, hBs, hBp⟩, h1 => by
    have ha : a ∈ B.sum := by rw [hBs]; simp
    obtain ⟨β, hβB, haβ⟩ := Multiset.mem_join.mp ha
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hβB
    obtain ⟨β', rfl⟩ := Multiset.exists_cons_of_mem haβ
    have hs : β' + R.sum = (l : Multiset ℕ) := by
      rw [Multiset.sum_cons, Multiset.cons_add, ← Multiset.cons_coe] at hBs
      exact (Multiset.cons_inj_right a).mp hBs
    have h2l : ∀ x ∈ l, 2 ≤ x := fun x hx => h2 x (by simp [hx])
    by_cases hβ' : β' = 0
    · subst hβ'
      have hz : z = a ::ₘ R.map Multiset.prod := by rw [← hBp]; simp
      obtain ⟨y', hy', hy'z⟩ := exists_coarseL_of_refines l h2l (R.map Multiset.prod)
        ⟨R, by simpa using hs, rfl⟩ (fun h => h1 (by rw [hz]; exact Multiset.mem_cons_of_mem h))
      refine ⟨a :: y', ?_, ?_⟩
      · simp only [coarseL, List.mem_flatMap, List.mem_cons]
        exact ⟨y', hy', Or.inl rfl⟩
      · rw [hz, ← Multiset.cons_coe, hy'z]
    · have hβl : β' ≤ (l : Multiset ℕ) := hs ▸ Multiset.le_add_right β' R.sum
      have hb2 : 2 ≤ β'.prod := two_le_prod_of_ne_zero hβ' (fun x hx =>
        h2l x (Multiset.mem_coe.mp (Multiset.mem_of_le hβl hx)))
      have hz : z = (a * β'.prod) ::ₘ R.map Multiset.prod := by rw [← hBp]; simp
      obtain ⟨y', hy', hy'z⟩ := exists_coarseL_of_refines l h2l (β'.prod ::ₘ R.map Multiset.prod)
        ⟨β' ::ₘ R, by rw [Multiset.sum_cons, hs], by rw [Multiset.map_cons]⟩ (by
          intro h
          rcases Multiset.mem_cons.mp h with h | h
          · omega
          · exact h1 (by rw [hz]; exact Multiset.mem_cons_of_mem h))
      have hb : β'.prod ∈ y' := by
        rw [← Multiset.mem_coe, hy'z]
        exact Multiset.mem_cons_self _ _
      refine ⟨(a * β'.prod) :: y'.erase β'.prod, ?_, ?_⟩
      · simp only [coarseL, List.mem_flatMap, List.mem_cons, List.mem_map]
        exact ⟨y', hy', Or.inr ⟨β'.prod, hb, rfl⟩⟩
      · rw [hz, ← Multiset.cons_coe, ← Multiset.coe_erase, hy'z, Multiset.erase_cons_head]

/-- Refinement between lists of factors (at least two each, no factor `1` on the right) is
decided by `coarseL`. -/
theorem refines_coe_iff (l m : List ℕ) (h2 : ∀ x ∈ l, 2 ≤ x) (h1 : 1 ∉ m) :
    Refines (l : Multiset ℕ) (m : Multiset ℕ) ↔ ∃ y ∈ coarseL l, (y : Multiset ℕ) = m := by
  constructor
  · intro h
    exact exists_coarseL_of_refines l h2 m h (by simpa using h1)
  · rintro ⟨y, hy, he⟩
    exact he ▸ refines_of_mem_coarseL l y hy

/-- The shape `(9,2)` with colours `a = 2`, `b = 3`. -/
def N92 : ℕ := 2 ^ 9 * 3 ^ 2

/-- The lower endpoint `u = a | a^2 | a^2 | a^3 | b | ab` of (30), as a list. -/
def u92L : List ℕ := [2, 4, 4, 8, 3, 6]

/-- The upper endpoint `v = a^4 | a^2 b | a^3 b` of (30), as a list. -/
def v92L : List ℕ := [16, 12, 24]

def u92 : Multiset ℕ := u92L
def v92 : Multiset ℕ := v92L

/-- The first hexagon of the paper, in its cyclic order. -/
def hexagon1 : List (List ℕ) :=
  [[16, 4, 4, 3, 6], [16, 12, 4, 6], [2, 4, 8, 12, 6], [2, 8, 12, 24], [2, 4, 8, 3, 24],
    [16, 24, 4, 3]]

/-- The second hexagon of the paper, in its cyclic order. -/
def hexagon2 : List (List ℕ) :=
  [[2, 8, 16, 3, 6], [16, 8, 3, 12], [4, 4, 8, 3, 12], [4, 4, 12, 24], [2, 4, 4, 6, 24],
    [16, 2, 6, 24]]

def H1 : Finset (Multiset ℕ) := (hexagon1.map fun l : List ℕ => (l : Multiset ℕ)).toFinset
def H2 : Finset (Multiset ℕ) := (hexagon2.map fun l : List ℕ => (l : Multiset ℕ)).toFinset

/-- The open interval `(u, v)` of (30) in the factorization poset of `N = 2^9 3^2`. -/
noncomputable def openInterval92 : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N92).filter fun z => Refines u92 z ∧ Refines z v92 ∧ z ≠ u92 ∧ z ≠ v92

theorem u92_mem : u92 ∈ factorizations N92 ∧ v92 ∈ factorizations N92 ∧ Refines u92 v92 ∧
    Multiset.card u92 = 6 ∧ Multiset.card v92 = 3 := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · rw [mem_factorizations_iff]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [mem_factorizations_iff]
    exact ⟨by decide +kernel, by decide +kernel⟩
  exact (refines_coe_iff u92L v92L (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)

private lemma hex_facts : ∀ a ∈ hexagon1 ++ hexagon2, a.prod = N92 ∧ (∀ t ∈ a, 2 ≤ t) ∧
    (∃ y ∈ coarseL u92L, (y : Multiset ℕ) = a) ∧ (∃ y ∈ coarseL a, (y : Multiset ℕ) = v92) ∧
    (a : Multiset ℕ) ≠ u92 ∧ (a : Multiset ℕ) ≠ v92 := by
  decide +kernel

private lemma interval_complete : ∀ y ∈ coarseL u92L, ∀ w ∈ coarseL y,
    (w : Multiset ℕ) = v92 → (y : Multiset ℕ) ≠ u92 → (y : Multiset ℕ) ≠ v92 →
      (y : Multiset ℕ) ∈ H1 ∪ H2 := by
  decide +kernel

set_option linter.constructorNameAsVariable false in
/-- The open interval (30) consists exactly of the twelve elements of the two hexagons. -/
theorem openInterval92_eq : openInterval92 = H1 ∪ H2 := by
  ext z
  simp only [openInterval92, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hu, hv, hne1, hne2⟩
    rw [mem_factorizations_iff] at hz
    have hz' := hz
    have h1z : 1 ∉ z := fun h => by have := hz'.2 1 h; omega
    obtain ⟨y, hy, rfl⟩ := exists_coarseL_of_refines u92L (by decide +kernel) z hu h1z
    obtain ⟨w, hw, hwv⟩ := exists_coarseL_of_refines y
      (fun x hx => hz'.2 x (Multiset.mem_coe.mpr hx)) v92 hv (by decide +kernel)
    exact interval_complete y hy w hw hwv hne1 hne2
  · intro hz
    have hz' : ∃ a ∈ hexagon1 ++ hexagon2, (a : Multiset ℕ) = z := by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact ⟨a, List.mem_append_left _ ha, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact ⟨a, List.mem_append_right _ ha, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hz'
    obtain ⟨hp, h2, ⟨y, hy, hyu⟩, ⟨w, hw, hwv⟩, hne1, hne2⟩ := hex_facts a ha
    refine ⟨?_, ?_, ?_, hne1, hne2⟩
    · rw [mem_factorizations_iff]
      exact ⟨by rw [Multiset.prod_coe]; exact hp, fun t ht => h2 t (Multiset.mem_coe.mp ht)⟩
    · exact hyu ▸ refines_of_mem_coarseL u92L y hy
    · exact hwv ▸ refines_of_mem_coarseL a w hw

theorem card_openInterval92 : openInterval92.card = 12 := by
  rw [openInterval92_eq]
  decide +kernel


/-! ### The comparability graph of the open interval -/

/-- The comparability graph of a finite set of factorizations: two distinct elements are
adjacent when one refines the other. For an open interval of rank three its vertices and edges
are exactly the vertices and edges of the order complex `Δ(u, v)` (a graph). -/
def comparabilityGraph (S : Finset (Multiset ℕ)) : SimpleGraph S where
  Adj x y := x ≠ y ∧ (Refines x.1 y.1 ∨ Refines y.1 x.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Refinement among the twelve elements, read off from the lists of the two hexagons. -/
def relL (x y : Multiset ℕ) : Prop :=
  ∃ a ∈ hexagon1 ++ hexagon2, (a : Multiset ℕ) = x ∧ ∃ w ∈ coarseL a, (w : Multiset ℕ) = y

instance (x y : Multiset ℕ) : Decidable (relL x y) := by
  unfold relL
  infer_instance

private lemma mem_H_iff {x : Multiset ℕ} :
    x ∈ H1 ∪ H2 ↔ ∃ a ∈ hexagon1 ++ hexagon2, (a : Multiset ℕ) = x := by
  simp only [H1, H2, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_append]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

theorem refines_iff_relL {x y : Multiset ℕ} (hx : x ∈ H1 ∪ H2) (hy : y ∈ H1 ∪ H2) :
    Refines x y ↔ relL x y := by
  obtain ⟨a, ha, rfl⟩ := mem_H_iff.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_H_iff.mp hy
  obtain ⟨-, ha2, -⟩ := hex_facts a ha
  obtain ⟨-, hb2, -⟩ := hex_facts b hb
  constructor
  · intro h
    obtain ⟨w, hw, hwb⟩ := (refines_coe_iff a b ha2 (fun h1 => by have := hb2 1 h1; omega)).mp h
    exact ⟨a, ha, rfl, w, hw, hwb⟩
  · rintro ⟨a', -, ha', w, hw, hwb⟩
    rw [← ha', ← hwb]
    exact refines_of_mem_coarseL a' w hw

/-- Consecutive elements of a list are related. -/
def AdjChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: L => R a b ∧ AdjChain R (b :: L)

instance decAdjChain {α : Type*} (R : α → α → Prop) [DecidableRel R] :
    ∀ L : List α, Decidable (AdjChain R L)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: L =>
    have := decAdjChain R (b :: L)
    inferInstanceAs (Decidable (R a b ∧ AdjChain R (b :: L)))

theorem AdjChain.imp {α : Type*} {R R' : α → α → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {L : List α}, AdjChain R L → AdjChain R' L
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: L, hc => ⟨h _ _ hc.1, AdjChain.imp h (L := b :: L) hc.2⟩

private lemma cross_facts : ∀ x ∈ H1, ∀ y ∈ H2, ¬ relL x y ∧ ¬ relL y x ∧ x ≠ y := by
  decide +kernel

private lemma chain_facts :
    ((hexagon1.map fun l : List ℕ => (l : Multiset ℕ))
        |> AdjChain (fun a b => a ≠ b ∧ (relL a b ∨ relL b a))) ∧
      ((hexagon2.map fun l : List ℕ => (l : Multiset ℕ))
        |> AdjChain (fun a b => a ≠ b ∧ (relL a b ∨ relL b a))) := by
  decide +kernel

private lemma degree_facts : ∀ x ∈ H1 ∪ H2,
    ((H1 ∪ H2).filter fun y => y ≠ x ∧ (relL x y ∨ relL y x)).card = 2 := by
  decide +kernel

open Classical in
/-- Every element of the open interval (30) is comparable with exactly two others. -/
theorem openInterval92_degree : ∀ x ∈ openInterval92,
    (openInterval92.filter fun y => y ≠ x ∧ (Refines x y ∨ Refines y x)).card = 2 := by
  rw [openInterval92_eq]
  intro x hx
  rw [Finset.filter_congr (q := fun y => y ≠ x ∧ (relL x y ∨ relL y x)) (fun y hy => by
    rw [refines_iff_relL hx hy, refines_iff_relL hy hx])]
  convert degree_facts x hx

private lemma chain_reach {S : Finset (Multiset ℕ)} :
    ∀ (L : List (Multiset ℕ)) (hL : ∀ x ∈ L, x ∈ S),
      AdjChain (fun a b => a ≠ b ∧ (Refines a b ∨ Refines b a)) L →
      ∀ x (hx : x ∈ L) y (hy : y ∈ L),
        (comparabilityGraph S).Reachable ⟨x, hL x hx⟩ ⟨y, hL y hy⟩
  | [], _, _, x, hx, _, _ => absurd hx List.not_mem_nil
  | [a], _, _, x, hx, y, hy => by
    rw [List.mem_singleton] at hx hy
    subst hx hy
    exact SimpleGraph.Reachable.refl _
  | a :: b :: L, hL, hc, x, hx, y, hy => by
    have hL' : ∀ z ∈ b :: L, z ∈ S := fun z hz => hL z (List.mem_cons_of_mem a hz)
    have ih := chain_reach (b :: L) hL' hc.2
    have hfrom : ∀ z (hz : z ∈ a :: b :: L),
        (comparabilityGraph S).Reachable ⟨b, hL' b (List.mem_cons_self)⟩ ⟨z, hL z hz⟩ := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · refine SimpleGraph.Adj.reachable ⟨?_, ?_⟩
        · intro h
          exact hc.1.1 (congrArg Subtype.val h).symm
        · exact hc.1.2.symm
      · exact ih b List.mem_cons_self z hz'
    exact (hfrom x hx).symm.trans (hfrom y hy)

/-- The open interval (30) has exactly two connected components: its order complex is
disconnected (the paper: `Δ(u, v) = S^1 ⊔ S^1`). -/
theorem openInterval92_components :
    Nat.card (comparabilityGraph openInterval92).ConnectedComponent = 2 := by
  classical
  rw [openInterval92_eq]
  set G := comparabilityGraph (H1 ∪ H2)
  have hS : ∀ x : (H1 ∪ H2 : Finset (Multiset ℕ)), x.1 ∈ H1 ∪ H2 := fun x => x.2
  have hH : ∀ z, z ∈ H1 ∪ H2 → z ∈ H1 ∪ H2 := fun z hz => hz
  let f : (H1 ∪ H2 : Finset (Multiset ℕ)) → Bool := fun x => decide (x.1 ∈ H1)
  have hadj : ∀ x y, G.Adj x y → f x = f y := by
    intro x y ⟨hne, hr⟩
    rw [refines_iff_relL (hS x) (hS y), refines_iff_relL (hS y) (hS x)] at hr
    simp only [f]
    by_cases hx : x.1 ∈ H1 <;> by_cases hy : y.1 ∈ H1 <;> simp only [hx, hy, decide_true,
      decide_false]
    · have hy2 : y.1 ∈ H2 := (Finset.mem_union.mp (hS y)).resolve_left hy
      have := cross_facts x.1 hx y.1 hy2
      rcases hr with hr | hr
      · exact absurd hr this.1
      · exact absurd hr this.2.1
    · have hx2 : x.1 ∈ H2 := (Finset.mem_union.mp (hS x)).resolve_left hx
      have := cross_facts y.1 hy x.1 hx2
      rcases hr with hr | hr
      · exact absurd hr this.2.1
      · exact absurd hr this.1
  have hwalk : ∀ x y (p : G.Walk x y), f x = f y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  let Φ : G.ConnectedComponent → Bool :=
    SimpleGraph.ConnectedComponent.lift f (fun v w p _ => hwalk v w p)
  -- reachability inside each hexagon
  have hreach : ∀ (hex : List (List ℕ)),
      AdjChain (fun a b => a ≠ b ∧ (relL a b ∨ relL b a))
        (hex.map fun l : List ℕ => (l : Multiset ℕ)) →
      (∀ a ∈ hex, (a : Multiset ℕ) ∈ H1 ∪ H2) →
      ∀ x y : (H1 ∪ H2 : Finset (Multiset ℕ)), x.1 ∈ hex.map (fun l : List ℕ => (l : Multiset ℕ)) →
        y.1 ∈ hex.map (fun l : List ℕ => (l : Multiset ℕ)) → G.Reachable x y := by
    intro hex hc hmem x y hx hy
    have hL : ∀ z ∈ hex.map (fun l : List ℕ => (l : Multiset ℕ)), z ∈ H1 ∪ H2 := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact hH _ (hmem a ha)
    have hc' := AdjChain.imp (R' := fun a b => a ≠ b ∧ (Refines a b ∨ Refines b a))
      (fun a b h => by
      refine ⟨h.1, ?_⟩
      rcases h.2 with ⟨a', -, ha', w, hw, hwb⟩ | ⟨a', -, ha', w, hw, hwb⟩
      · left; rw [← ha', ← hwb]; exact refines_of_mem_coarseL a' w hw
      · right; rw [← ha', ← hwb]; exact refines_of_mem_coarseL a' w hw) hc
    exact chain_reach (S := H1 ∪ H2) _ hL hc' x.1 hx y.1 hy
  have hmem1 : ∀ a ∈ hexagon1, (a : Multiset ℕ) ∈ H1 ∪ H2 := fun a ha =>
    mem_H_iff.mpr ⟨a, List.mem_append_left _ ha, rfl⟩
  have hmem2 : ∀ a ∈ hexagon2, (a : Multiset ℕ) ∈ H1 ∪ H2 := fun a ha =>
    mem_H_iff.mpr ⟨a, List.mem_append_right _ ha, rfl⟩
  have hinj : Function.Injective Φ := by
    intro c d
    induction c using SimpleGraph.ConnectedComponent.ind with | h v => ?_
    induction d using SimpleGraph.ConnectedComponent.ind with | h w => ?_
    intro hvw
    simp only [Φ, SimpleGraph.ConnectedComponent.lift_mk, f] at hvw
    apply SimpleGraph.ConnectedComponent.sound
    by_cases hv : v.1 ∈ H1
    · have hw : w.1 ∈ H1 := by simpa [hv] using hvw
      exact hreach hexagon1 chain_facts.1 hmem1 v w (List.mem_toFinset.mp hv)
        (List.mem_toFinset.mp hw)
    · have hw : w.1 ∉ H1 := by simpa [hv] using hvw
      have hv2 : v.1 ∈ H2 := (Finset.mem_union.mp (hS v)).resolve_left hv
      have hw2 : w.1 ∈ H2 := (Finset.mem_union.mp (hS w)).resolve_left hw
      exact hreach hexagon2 chain_facts.2 hmem2 v w (List.mem_toFinset.mp hv2)
        (List.mem_toFinset.mp hw2)
  have hsurj : Function.Surjective Φ := by
    have h1 : ([16, 4, 4, 3, 6] : Multiset ℕ) ∈ H1 := by decide +kernel
    have h2 : ([2, 8, 16, 3, 6] : Multiset ℕ) ∈ H2 := by decide +kernel
    have h2n : ([2, 8, 16, 3, 6] : Multiset ℕ) ∉ H1 := by decide +kernel
    intro b
    cases b
    · refine ⟨G.connectedComponentMk ⟨_, hH _ (Finset.mem_union_right _ h2)⟩, ?_⟩
      simp only [Φ, SimpleGraph.ConnectedComponent.lift_mk, f]
      exact decide_eq_false h2n
    · refine ⟨G.connectedComponentMk ⟨_, hH _ (Finset.mem_union_left _ h1)⟩, ?_⟩
      simp only [Φ, SimpleGraph.ConnectedComponent.lift_mk, f]
      exact decide_eq_true h1
  rw [Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩)]
  simp

end OMA.S_oeis_a369713

-- The section "Philip Hall's theorem" below is copied verbatim from HallTheorem.lean.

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

/-! ### The interval (30) for the shape `(9,2)` -/

attribute [local irreducible] factorizations N92

/-- The endpoints of (30) as elements of the factorization poset of `N92`. -/
def U92 : Factorization N92 := Subtype.mk (p := fun x => x ∈ factorizations N92) u92 u92_mem.1
def V92 : Factorization N92 :=
  Subtype.mk (p := fun x => x ∈ factorizations N92) v92 u92_mem.2.1

/-- The underlying multiset, as an embedding. -/
def valEmb (n : ℕ) : Factorization n ↪ Multiset ℕ := ⟨fun x => x.val, fun _ _ h => Subtype.ext h⟩

theorem Ioo_U92_V92_map :
    (Finset.Ioo U92 V92).map (valEmb N92) = openInterval92 := by
  ext z
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hw
    simp only [openInterval92, Finset.mem_filter, valEmb]
    exact ⟨w.property, h1.le, h2.le, fun h => h1.ne (Subtype.ext h.symm),
      fun h => h2.ne (Subtype.ext h)⟩
  · intro hz
    simp only [openInterval92, Finset.mem_filter] at hz
    obtain ⟨hzf, hu, hv, hne1, hne2⟩ := hz
    refine ⟨⟨z, hzf⟩, Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne hu fun h => hne1 ?_,
      lt_of_le_of_ne hv fun h => hne2 ?_⟩, rfl⟩
    · exact (congrArg Subtype.val h).symm
    · exact congrArg Subtype.val h

theorem card_Ioo_U92_V92 : (Finset.Ioo U92 V92).card = 12 := by
  rw [← Finset.card_map (valEmb N92), Ioo_U92_V92_map, card_openInterval92]

/-- Pairwise comparability under refinement. -/
def RefChain (s : Finset (Multiset ℕ)) : Prop := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Refines a b ∨ Refines b a

noncomputable instance : DecidablePred RefChain := fun _ => Classical.propDecidable _

/-- The chains of the open interval `(U92, V92)` with `k` elements correspond to the
`k`-element subsets of `openInterval92` that are chains under refinement. -/
theorem chainCount_U92_V92 (k : ℕ) :
    HallTheorem.chainCount U92 V92 k =
      ((openInterval92.powersetCard k).filter RefChain).card := by
  rw [HallTheorem.chainCount]
  refine Finset.card_bij (fun s _ => s.map (valEmb N92)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub, hch⟩ := HallTheorem.mem_chainsIoo.mp hs1
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hs2]⟩, ?_⟩
    · rw [← Ioo_U92_V92_map]
      exact Finset.map_subset_map.mpr hsub
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      have hne : a' ≠ b' := fun h => hab (by rw [h])
      exact hch (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb') hne
  · intro s _ t _ h
    exact Finset.map_injective _ h
  · intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht1
    rw [← Ioo_U92_V92_map, Finset.subset_map_iff] at hsub
    obtain ⟨s, hs, rfl⟩ := hsub
    refine ⟨s, Finset.mem_filter.mpr ⟨HallTheorem.mem_chainsIoo.mpr ⟨hs, ?_⟩, ?_⟩, rfl⟩
    · intro a ha b hb hab
      exact ht2 a.val (Finset.mem_map_of_mem _ (Finset.mem_coe.mp ha)) b.val
        (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hb)) (fun h => hab (Subtype.ext h))
    · rw [← hcard, Finset.card_map]

private lemma card_facts : ∀ z ∈ H1 ∪ H2, Multiset.card z = 4 ∨ Multiset.card z = 5 := by
  decide +kernel

private lemma relChain_facts :
    ((H1 ∪ H2).powersetCard 1).filter
        (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → relL a b ∨ relL b a) = (H1 ∪ H2).powersetCard 1 ∧
      (((H1 ∪ H2).powersetCard 2).filter
        (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → relL a b ∨ relL b a)).card = 12 := by
  decide +kernel

private lemma refChain_iff {s : Finset (Multiset ℕ)} (hs : s ⊆ H1 ∪ H2) :
    RefChain s ↔ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → relL a b ∨ relL b a := by
  unfold RefChain
  constructor
  · intro h a ha b hb hab
    rw [← refines_iff_relL (hs ha) (hs hb), ← refines_iff_relL (hs hb) (hs ha)]
    exact h a ha b hb hab
  · intro h a ha b hb hab
    rw [refines_iff_relL (hs ha) (hs hb), refines_iff_relL (hs hb) (hs ha)]
    exact h a ha b hb hab

private lemma filter_refChain (k : ℕ) :
    (openInterval92.powersetCard k).filter RefChain =
      ((H1 ∪ H2).powersetCard k).filter
        (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → relL a b ∨ relL b a) := by
  rw [openInterval92_eq]
  exact Finset.filter_congr fun s hs => refChain_iff (Finset.mem_powersetCard.mp hs).1

/-- In the open interval (30): 12 vertices, 12 edges, and no chain with three or more
elements (the order complex is a graph). -/
theorem chainCount_92 :
    HallTheorem.chainCount U92 V92 1 = 12 ∧ HallTheorem.chainCount U92 V92 2 = 12 ∧
      ∀ k, 3 ≤ k → HallTheorem.chainCount U92 V92 k = 0 := by
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rw [chainCount_U92_V92, filter_refChain, relChain_facts.1, Finset.card_powersetCard,
      ← openInterval92_eq, card_openInterval92]
    rfl
  · rw [chainCount_U92_V92, filter_refChain, relChain_facts.2]
  · rw [chainCount_U92_V92, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hch
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hfac : ∀ a ∈ s, a ∈ factorizations N92 := fun a ha => by
      have h := hsub ha
      classical
      unfold openInterval92 at h
      exact (Finset.mem_filter.mp h).1
    rw [openInterval92_eq] at hsub
    -- distinct comparable elements have distinct numbers of factors, all equal to 4 or 5
    have hinj : Set.InjOn Multiset.card (s : Set (Multiset ℕ)) := by
      intro a ha b hb hab
      by_contra hne
      have hfa := hfac a (Finset.mem_coe.mp ha)
      have hfb := hfac b (Finset.mem_coe.mp hb)
      rcases hch a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne with h | h
      · exact absurd hab (refines_card_lt hfb hne h).ne'
      · exact absurd hab (refines_card_lt hfa (Ne.symm hne) h).ne
    have hmaps : ∀ a ∈ s, Multiset.card a ∈ ({4, 5} : Finset ℕ) := by
      intro a ha
      rcases card_facts a (hsub ha) with h | h <;> simp [h]
    have := Finset.card_le_card_of_injOn Multiset.card hmaps hinj
    simp at this
    omega

/-- The interval (30): its reduced Euler characteristic is `-1 + 12 - 12 = -1`, which is
therefore the value of the Möbius function (paper 1, Proposition 5.7, row `(9,2)`). -/
theorem intervalMoebius_92 :
    HallTheorem.reducedEulerChar ℤ U92 V92 = -1 ∧ intervalMoebius U92 V92 = -1 := by
  obtain ⟨h1, h2, h3⟩ := chainCount_92
  have he : HallTheorem.reducedEulerChar ℤ U92 V92 = -1 := by
    rw [HallTheorem.reducedEulerChar, card_Ioo_U92_V92]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h2,
      h3 3 (by norm_num), h3 4 (by norm_num), h3 5 (by norm_num), h3 6 (by norm_num),
      h3 7 (by norm_num), h3 8 (by norm_num), h3 9 (by norm_num), h3 10 (by norm_num),
      h3 11 (by norm_num), h3 12 (by norm_num)]
    norm_num
  have hlt : U92 < V92 := by
    have h := card_Ioo_U92_V92
    by_contra hn
    rw [Finset.Ioo_eq_empty hn] at h
    simp at h
  exact ⟨he, by rw [intervalMoebius_eq_reducedEulerChar hlt, he]⟩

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

/-- The rank-five interval of `alternation_failure_5442` (`N = 2^5 3^4 5^4 7^2`): the order
complex of its open interval has reduced Euler characteristic `1`, whose sign contradicts
`(-1)^5`. -/
theorem reducedEulerChar_5442 :
    alternationLower < alternationUpper ∧
      alternationLower.val.card - alternationUpper.val.card = 5 ∧
      HallTheorem.reducedEulerChar ℤ alternationLower alternationUpper = 1 ∧
      (-1 : ℤ) ^ (alternationLower.val.card - alternationUpper.val.card) *
        HallTheorem.reducedEulerChar ℤ alternationLower alternationUpper < 0 := by
  obtain ⟨hle, hc, hmu⟩ := alternation_failure_5442
  have hlt : alternationLower < alternationUpper :=
    lt_of_le_of_ne hle fun h => by rw [h, Nat.sub_self] at hc; exact absurd hc (by norm_num)
  have he := (intervalMoebius_eq_reducedEulerChar hlt).symm.trans hmu
  refine ⟨hlt, hc, he, ?_⟩
  rw [hc, he]
  norm_num

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.intervalMoebius_eq_mu
#print axioms OMA.S_oeis_a369713.intervalMoebius_eq_reducedEulerChar
#print axioms OMA.S_oeis_a369713.intervalMoebius_eq_hall
#print axioms OMA.S_oeis_a369713.Ioo_U92_V92_map
#print axioms OMA.S_oeis_a369713.card_Ioo_U92_V92
#print axioms OMA.S_oeis_a369713.chainCount_U92_V92
#print axioms OMA.S_oeis_a369713.chainCount_92
#print axioms OMA.S_oeis_a369713.intervalMoebius_92
#print axioms OMA.S_oeis_a369713.intervalAlternating_iff_reducedEulerChar
#print axioms OMA.S_oeis_a369713.reducedEulerChar_5442
#print axioms OMA.S_oeis_a369713.alternation_failure_5442
#print axioms HallTheorem.hall_theorem
