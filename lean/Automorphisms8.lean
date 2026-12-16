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
import Mathlib.Algebra.Order.Group.End

-- Declarations below, up to the section "Automorphisms paper", are copied verbatim from FactorizationHall.lean.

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

open Classical

open Classical

open Classical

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

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Automorphisms paper, Section 3: two structural lemmas

Dictionary with the paper (`papers/automorphisms/paper.md`). The paper works with
`V_λ`, the multiset partitions of a multiset of colours with multiplicities `λ`; here
`Factorization n` is the poset of factorizations of `n` (the colours are the prime factors
of `n`, `λ` is the prime signature of `n`, a block is a factor `> 1`, and the mass of a block
is its number of prime factors). A *singleton block* `e_i` of the paper is a factor that is a
prime `p`; the *singleton coatom* `c_i = {e_i, λ - e_i}` is the factorization `{p, n / p}`;
the rank `N - b(π)` corresponds to `Ω(n) - card`, so "same rank" is "same number of factors". -/

/-- A block whose product is a prime `p` and whose members are all `≥ 2` is `{p}`. -/
theorem eq_singleton_of_prod_prime {B : Multiset ℕ} {p : ℕ} (hp : p.Prime)
    (h2 : ∀ a ∈ B, 2 ≤ a) (hB : B.prod = p) : B = {p} := by
  rcases empty_or_cons B with rfl | ⟨a, s, rfl⟩
  · simp only [Multiset.prod_zero] at hB
    exact absurd hB.symm hp.one_lt.ne'
  · rw [Multiset.prod_cons] at hB
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have hs1 : s.prod = 1 := by
      rcases Nat.prime_mul_iff.mp (hB ▸ hp) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · omega
    have hs0 : s = 0 := by
      rcases empty_or_cons s with rfl | ⟨c, t, rfl⟩
      · rfl
      · exfalso
        have hc : 2 ≤ c := h2 c (by simp)
        rw [Multiset.prod_cons] at hs1
        have := Nat.eq_one_of_mul_eq_one_right hs1
        omega
    subst hs0
    simp only [Multiset.prod_zero, mul_one] at hB
    simp [hB]

/-- If `x` (all members `≥ 2`) refines `y` and the prime `p` is a member of `y`, then
`{p}` is one of the groups: there is a block of the grouping equal to `{p}`, and `p ∈ x`. -/
theorem prime_mem_of_refines {x y : Multiset ℕ} {p : ℕ} (hp : p.Prime)
    (hx : ∀ a ∈ x, 2 ≤ a) (h : Refines x y) (hpy : p ∈ y) : p ∈ x := by
  obtain ⟨b, rfl, rfl⟩ := h
  obtain ⟨B, hB, hBp⟩ := Multiset.mem_map.mp hpy
  have hB2 : ∀ a ∈ B, 2 ≤ a := fun a ha => hx a (Multiset.mem_join.mpr ⟨B, hB, ha⟩)
  have hBe := eq_singleton_of_prod_prime hp hB2 hBp
  subst hBe
  exact Multiset.mem_join.mpr ⟨{p}, hB, Multiset.mem_singleton_self p⟩

/-- Cancelling a common prime factor: `p :: s` refines `p :: t` iff `s` refines `t`
(proof of Lemma 3.1(b) of the paper: the group of the added block `e_i` is a single block). -/
theorem refines_cons_prime_iff {p : ℕ} (hp : p.Prime) {s t : Multiset ℕ}
    (hs : ∀ a ∈ s, 2 ≤ a) : Refines (p ::ₘ s) (p ::ₘ t) ↔ Refines s t := by
  constructor
  · rintro ⟨b, hb, hm⟩
    have hmem : p ∈ b.map Multiset.prod := by rw [hm]; exact Multiset.mem_cons_self p t
    obtain ⟨B, hB, hBp⟩ := Multiset.mem_map.mp hmem
    have hB2 : ∀ a ∈ B, 2 ≤ a := by
      intro a ha
      have hab : a ∈ b.sum := Multiset.mem_join.mpr ⟨B, hB, ha⟩
      rw [hb] at hab
      rcases Multiset.mem_cons.mp hab with rfl | h
      · exact hp.two_le
      · exact hs a h
    have hBe := eq_singleton_of_prod_prime hp hB2 hBp
    subst hBe
    obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hB
    refine ⟨b', ?_, ?_⟩
    · rw [Multiset.sum_cons, Multiset.singleton_add] at hb
      exact (Multiset.cons_inj_right p).mp hb
    · rw [Multiset.map_cons, Multiset.prod_singleton] at hm
      exact (Multiset.cons_inj_right p).mp hm
  · rintro ⟨b, rfl, rfl⟩
    refine ⟨{p} ::ₘ b, ?_, ?_⟩
    · simp [Multiset.singleton_add]
    · simp

theorem prime_mul_div {n p : ℕ} (hpn : p ∣ n) : p * (n / p) = n := Nat.mul_div_cancel' hpn

/-- The singleton coatom `c_p = {p, n / p}` (the paper's `c_i = {e_i, λ - e_i}`). -/
def singletonCoatom {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Factorization n :=
  ⟨{p, n / p}, mem_factorizations_iff.mpr ⟨by simp [prime_mul_div hpn], by
    intro a ha
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hp.two_le
    · omega⟩⟩

/-- **Lemma 3.1(a)** of the paper. A factorization lies below the singleton coatom
`{p, n / p}` if and only if it has the prime `p` as a factor (the paper: "has a block equal
to `e_i`"). Hypotheses: `p` is a prime dividing `n` and `n / p > 1` (the paper's
`N ≥ 2`, `λ_i ≥ 1`). -/
theorem le_singletonCoatom_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (x : Factorization n) : x ≤ singletonCoatom hp hpn h1 ↔ p ∈ x.val := by
  have hx2 := factorization_factors x.property
  constructor
  · intro h
    exact prime_mem_of_refines hp hx2 h (by simp [singletonCoatom])
  · intro h
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h
    have hprod : s.prod = n / p := by
      have hx := factorization_prod x.property
      rw [hs, Multiset.prod_cons] at hx
      have hp0 : 0 < p := hp.pos
      rw [← hx, Nat.mul_div_cancel_left _ hp0]
    show Refines x.val {p, n / p}
    rw [hs, Multiset.insert_eq_cons]
    have hs2 : ∀ a ∈ s, 2 ≤ a := fun a ha => hx2 a (by rw [hs]; exact Multiset.mem_cons_of_mem ha)
    refine (refines_cons_prime_iff hp hs2).mpr ?_
    simpa [hprod] using refines_singleton s

/-- The map `ι_p : σ ↦ σ ⊎ {p}` from factorizations of `n / p` to factorizations of `n`
(the paper's `ι_i`). -/
def addPrime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    Factorization n :=
  ⟨p ::ₘ σ.val, mem_factorizations_iff.mpr ⟨by
    rw [Multiset.prod_cons, factorization_prod σ.property, prime_mul_div hpn], by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hp.two_le
    · exact factorization_factors σ.property a ha⟩⟩

theorem addPrime_val {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    (addPrime hp hpn σ).val = p ::ₘ σ.val := rfl

/-- `ι_p` preserves rank: it adds exactly one factor. -/
theorem addPrime_card {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ : Factorization (n / p)) :
    (addPrime hp hpn σ).val.card = σ.val.card + 1 := by
  simp [addPrime_val]

/-- **Lemma 3.1(b), first half.** `ι_p` is an order embedding:
`σ ⊎ {p} ≤ τ ⊎ {p} ↔ σ ≤ τ`. -/
theorem addPrime_le_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (σ τ : Factorization (n / p)) :
    addPrime hp hpn σ ≤ addPrime hp hpn τ ↔ σ ≤ τ :=
  refines_cons_prime_iff hp (factorization_factors σ.property)

/-- **Lemma 3.1(a)+(b), the image.** The image of `ι_p` is exactly the set of
factorizations having `p` as a factor, i.e. the lower interval `[0̂, c_p]`. -/
theorem range_addPrime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Set.range (addPrime hp hpn) = Set.Iic (singletonCoatom hp hpn h1) := by
  ext x
  rw [Set.mem_Iic, le_singletonCoatom_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact Multiset.mem_cons_self p σ.val
  · intro h
    have hx2 := factorization_factors x.property
    refine ⟨⟨x.val.erase p, mem_factorizations_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · have hx : p * (x.val.erase p).prod = n := by
        rw [← Multiset.prod_cons, Multiset.cons_erase h]; exact factorization_prod x.property
      exact (Nat.mul_div_cancel_left _ hp.pos).symm.trans (congrArg (· / p) hx)
    · intro a ha
      exact hx2 a (Multiset.mem_of_mem_erase ha)
    · exact Subtype.ext (Multiset.cons_erase h)

/-- **Lemma 3.1(b) of the paper.** For a prime `p` dividing `n` with `n / p > 1`,
`σ ↦ σ ⊎ {p}` is an order isomorphism from the factorizations of `n / p` onto the lower
interval below the singleton coatom `{p, n / p}`; its inverse deletes one factor `p`.
(The paper: `ι_i : V_{λ - e_i} → [0̂, c_i]` is an isomorphism; rank preservation is
`addPrime_card`.) -/
def lowerIntervalIso {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) :
    Factorization (n / p) ≃o Set.Iic (singletonCoatom hp hpn h1) where
  toFun σ := ⟨addPrime hp hpn σ,
    (le_singletonCoatom_iff hp hpn h1 _).mpr (Multiset.mem_cons_self p σ.val)⟩
  invFun x := ⟨x.val.val.erase p, mem_factorizations_iff.mpr ⟨by
      have h := (le_singletonCoatom_iff hp hpn h1 x.val).mp x.property
      have hx : p * (x.val.val.erase p).prod = n := by
        rw [← Multiset.prod_cons, Multiset.cons_erase h]; exact factorization_prod x.val.property
      exact (Nat.mul_div_cancel_left _ hp.pos).symm.trans (congrArg (· / p) hx), by
      intro a ha
      exact factorization_factors x.val.property a (Multiset.mem_of_mem_erase ha)⟩⟩
  left_inv σ := Subtype.ext (Multiset.erase_cons_head p σ.val)
  right_inv x := Subtype.ext (Subtype.ext
    (Multiset.cons_erase ((le_singletonCoatom_iff hp hpn h1 x.val).mp x.property)))
  map_rel_iff' := by
    intro σ τ
    exact addPrime_le_iff hp hpn σ τ

theorem lowerIntervalIso_apply {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (σ : Factorization (n / p)) :
    ((lowerIntervalIso hp hpn h1 σ : Set.Iic (singletonCoatom hp hpn h1)) : Factorization n).val =
      p ::ₘ σ.val := rfl

/-! ### Lemma 3.2 -/

/-- The key step of Lemma 3.2 (in the factorization language, with the smallest *factor*
in place of the paper's smallest block *mass*; the argument splits off one prime instead of
splitting a block into all its singletons). If `π, π'` have no prime factor, the same number
of factors, every factorization with a prime factor below `π` is below `π'`, and
`π ≠ π'`, then every factor of `π` is larger than some factor of `π'`. -/
theorem lemma32_key {n : ℕ} {π π' : Factorization n}
    (hF' : ∀ a ∈ π'.val, ¬ a.Prime)
    (hF : ∀ a ∈ π.val, ¬ a.Prime)
    (hcard : π.val.card = π'.val.card)
    (hL : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → σ ≤ π → σ ≤ π')
    (hne : π ≠ π') : ∀ B ∈ π.val, ∃ c ∈ π'.val, c < B := by
  intro B hB
  have hx2 := factorization_factors π.property
  have hB2 : 2 ≤ B := hx2 B hB
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hB
  have hS2 : ∀ a ∈ S, 2 ≤ a := fun a ha => hx2 a (by rw [hS]; exact Multiset.mem_cons_of_mem ha)
  obtain ⟨p, hp, q, hBpq⟩ : ∃ p, p.Prime ∧ ∃ q, p * q = B :=
    ⟨B.minFac, Nat.minFac_prime (by omega), B / B.minFac, Nat.mul_div_cancel' (Nat.minFac_dvd B)⟩
  have hq2 : 2 ≤ q := by
    have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hBpq; omega
    have hq1 : q ≠ 1 := by intro h; rw [h, mul_one] at hBpq; exact hF B hB (hBpq ▸ hp)
    omega
  have hqB : q < B := by
    rw [← hBpq]
    have := hp.two_le
    nlinarith
  -- ρ = π with the factor B replaced by p, q
  have hρmem : (p ::ₘ q ::ₘ S) ∈ factorizations n := by
    apply mem_factorizations_iff.mpr
    constructor
    · have hx := factorization_prod π.property
      rw [hS, Multiset.prod_cons] at hx
      rw [Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc, hBpq, hx]
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hp.two_le
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hq2
      · exact hS2 a ha
  let ρ : Factorization n := ⟨p ::ₘ q ::ₘ S, hρmem⟩
  have hρπ : ρ ≤ π := by
    show Refines (p ::ₘ q ::ₘ S) π.val
    rw [hS]
    have h1 : Refines ({p, q} : Multiset ℕ) {B} := by
      simpa [hBpq] using refines_singleton ({p, q} : Multiset ℕ)
    have h2 := refines_add h1 (refines_refl S)
    simpa using h2
  have hρπ' : ρ ≤ π' := hL ρ ⟨p, Multiset.mem_cons_self _ _, hp⟩ hρπ
  have hpπ' : p ∉ π'.val := fun h => hF' p h hp
  have hne' : ρ.val ≠ π'.val := by
    intro h
    apply hpπ'
    rw [← h]
    exact Multiset.mem_cons_self _ _
  obtain ⟨z, hz, hzπ'⟩ := strict_refines_pair π'.property hne' hρπ'
  obtain ⟨a, b, s, hab0, rfl⟩ := mem_pairMerges_iff.mp hz
  have hab : p ::ₘ q ::ₘ S = a ::ₘ b ::ₘ s := hab0
  have hzc : ((a * b) ::ₘ s).card = π'.val.card := by
    have h1 : (p ::ₘ q ::ₘ S).card = (a ::ₘ b ::ₘ s).card := by rw [hab]
    simp only [Multiset.card_cons] at h1
    rw [← hcard, hS]
    simp only [Multiset.card_cons]
    omega
  have hzeq : (a * b) ::ₘ s = π'.val := (refines_card π'.property hzπ').2 hzc.symm
  -- p is one of the two merged factors
  have hp_ab : ∃ r, a ::ₘ b ::ₘ s = p ::ₘ r ::ₘ s ∧ a * b = p * r := by
    have hpmem : p ∈ a ::ₘ b ::ₘ s := by
      rw [← hab]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hpmem with h | h
    · exact ⟨b, by rw [h], by rw [h]⟩
    rcases Multiset.mem_cons.mp h with h | h
    · exact ⟨a, by rw [h, Multiset.cons_swap], by rw [h, mul_comm]⟩
    · exfalso
      apply hpπ'
      rw [← hzeq]
      exact Multiset.mem_cons_of_mem h
  obtain ⟨r, hr, hrm⟩ := hp_ab
  have hqS : q ::ₘ S = r ::ₘ s := (Multiset.cons_inj_right p).mp (hab.trans hr)
  by_cases hrq : r = q
  · exfalso
    subst hrq
    have hSs : S = s := (Multiset.cons_inj_right _).mp hqS
    apply hne
    apply Subtype.ext
    rw [← hzeq, hS, hrm, hBpq, hSs]
  · refine ⟨q, ?_, hqB⟩
    have hqmem : q ∈ r ::ₘ s := by rw [← hqS]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hqmem with h | h
    · exact absurd h.symm hrq
    · rw [← hzeq]; exact Multiset.mem_cons_of_mem h

/-- **Lemma 3.2 (T) of the paper.** Two factorizations of `n` with no prime factor (the
paper's `F`: no singleton block) and the same number of factors (the same rank), which have
the same factorizations-with-a-prime-factor below them (the paper's `L(π) = L(π')`, `W` =
factorizations having a prime factor), are equal. -/
theorem lemma32 {n : ℕ} {π π' : Factorization n}
    (hF : ∀ a ∈ π.val, ¬ a.Prime) (hF' : ∀ a ∈ π'.val, ¬ a.Prime)
    (hcard : π.val.card = π'.val.card)
    (hL : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → (σ ≤ π ↔ σ ≤ π')) :
    π = π' := by
  by_contra hne
  have h1 := lemma32_key hF' hF hcard (fun σ hσ => (hL σ hσ).1) hne
  have h2 := lemma32_key hF hF' hcard.symm (fun σ hσ => (hL σ hσ).2) (Ne.symm hne)
  have hall : ∀ m : ℕ, m ∉ π.val ∧ m ∉ π'.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      constructor
      · intro hm
        obtain ⟨c, hc, hlt⟩ := h1 m hm
        exact (ih c hlt).2 hc
      · intro hm
        obtain ⟨c, hc, hlt⟩ := h2 m hm
        exact (ih c hlt).1 hc
  have h0 : π.val = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun m => (hall m).1)
  have h0' : π'.val = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun m => (hall m).2)
  exact hne (Subtype.ext (h0.trans h0'.symm))

/-- **Corollary 3.3 of the paper (rank-preserving form).** An automorphism of the
factorization poset that preserves the number of factors (the rank) and fixes every
factorization having a prime factor (the paper's `W`) is the identity. (The paper notes that
an automorphism preserves rank; here that is taken as the hypothesis `hrank`.) -/
theorem cor33 {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hrank : ∀ π, (ψ π).val.card = π.val.card)
    (hW : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → ψ σ = σ) : ∀ π, ψ π = π := by
  intro π
  by_cases hπ : ∃ q ∈ π.val, q.Prime
  · exact hW π hπ
  by_cases hψπ : ∃ q ∈ (ψ π).val, q.Prime
  · exact ψ.injective (hW (ψ π) hψπ)
  simp only [not_exists, not_and] at hπ hψπ
  refine lemma32 hψπ hπ (hrank π) ?_
  intro σ hσ
  have h := ψ.le_iff_le (x := σ) (y := π)
  rw [hW σ hσ] at h
  exact h

/-! ### An exceptional automorphism: `n = 16`

The paper's exceptional shape `λ = (4)`: in `V_(4)` (integer partitions of 4, i.e. the
factorizations of `2^4 = 16`) the two coatoms `{2, 8}` and `{4, 4}` (the paper's `{1,3}` and
`{2,2}`) can be exchanged by an automorphism. -/

attribute [local irreducible] factorizations

open Classical in
/-- Exchanging two incomparable elements that have the same other elements below them and
the same other elements above them is an order automorphism. -/
noncomputable def swapOrderIso {α : Type*} [PartialOrder α] (a b : α)
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hlow : ∀ z, z ≠ a → z ≠ b → (z ≤ a ↔ z ≤ b))
    (hup : ∀ z, z ≠ a → z ≠ b → (a ≤ z ↔ b ≤ z)) : α ≃o α where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro x y
    show Equiv.swap a b x ≤ Equiv.swap a b y ↔ x ≤ y
    rcases eq_or_ne x a with hxa | hxa
    · rw [hxa, Equiv.swap_apply_left]
      rcases eq_or_ne y a with hya | hya
      · rw [hya, Equiv.swap_apply_left]; exact iff_of_true le_rfl le_rfl
      rcases eq_or_ne y b with hyb | hyb
      · rw [hyb, Equiv.swap_apply_right]; exact iff_of_false hba hab
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact (hup y hya hyb).symm
    rcases eq_or_ne x b with hxb | hxb
    · rw [hxb, Equiv.swap_apply_right]
      rcases eq_or_ne y a with hya | hya
      · rw [hya, Equiv.swap_apply_left]; exact iff_of_false hab hba
      rcases eq_or_ne y b with hyb | hyb
      · rw [hyb, Equiv.swap_apply_right]; exact iff_of_true le_rfl le_rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hup y hya hyb
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rcases eq_or_ne y a with hya | hya
      · rw [hya, Equiv.swap_apply_left]; exact (hlow x hxa hxb).symm
      rcases eq_or_ne y b with hyb | hyb
      · rw [hyb, Equiv.swap_apply_right]; exact hlow x hxa hxb
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

theorem swapOrderIso_apply_left {α : Type*} [PartialOrder α] (a b : α)
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hlow : ∀ z, z ≠ a → z ≠ b → (z ≤ a ↔ z ≤ b))
    (hup : ∀ z, z ≠ a → z ≠ b → (a ≤ z ↔ b ≤ z)) :
    swapOrderIso a b hab hba hlow hup a = b := by
  classical
  show Equiv.swap a b a = b
  exact Equiv.swap_apply_left a b

/-- The finite certificate for `n = 16`, checked by `decide` on the explicit list of all
coarsenings of `[2, 2, 2, 2]`. -/
theorem facts16 : ∀ y ∈ coarseL [2, 2, 2, 2],
    (y : Multiset ℕ) ≠ (([2, 8] : List ℕ) : Multiset ℕ) →
    (y : Multiset ℕ) ≠ (([4, 4] : List ℕ) : Multiset ℕ) →
      (((∃ w ∈ coarseL y, (w : Multiset ℕ) = (([2, 8] : List ℕ) : Multiset ℕ)) ↔
        (∃ w ∈ coarseL y, (w : Multiset ℕ) = (([4, 4] : List ℕ) : Multiset ℕ))) ∧
       ((∃ w ∈ coarseL [2, 8], (w : Multiset ℕ) = (y : Multiset ℕ)) ↔
        (∃ w ∈ coarseL [4, 4], (w : Multiset ℕ) = (y : Multiset ℕ)))) := by
  decide

theorem incomparable16 :
    (¬ ∃ w ∈ coarseL [2, 8], (w : Multiset ℕ) = (([4, 4] : List ℕ) : Multiset ℕ)) ∧
    (¬ ∃ w ∈ coarseL [4, 4], (w : Multiset ℕ) = (([2, 8] : List ℕ) : Multiset ℕ)) := by
  decide

theorem mem_of_list {n : ℕ} (l : List ℕ) (hp : l.prod = n) (h2 : ∀ x ∈ l, 2 ≤ x) :
    ((l : Multiset ℕ)) ∈ factorizations n :=
  mem_factorizations_iff.mpr ⟨by rw [Multiset.prod_coe]; exact hp,
    fun t ht => h2 t (Multiset.mem_coe.mp ht)⟩

/-- The factorization given by an explicit list of factors. -/
def facOfList {n : ℕ} (m : List ℕ) (hm : m.prod = n) (hm2 : ∀ x ∈ m, 2 ≤ x) : Factorization n :=
  Subtype.mk (p := fun x => x ∈ factorizations n) (m : Multiset ℕ) (mem_of_list m hm hm2)

/-- The coatom `{2, 8}` of the factorizations of 16. -/
def u16 : Factorization 16 := facOfList [2, 8] (by norm_num) (by decide)

/-- The coatom `{4, 4}` of the factorizations of 16. -/
def v16 : Factorization 16 := facOfList [4, 4] (by norm_num) (by decide)

/-- Every factorization of 16 is (as a multiset) a coarsening of `[2, 2, 2, 2]`. -/
theorem exists_list_16 (z : Factorization 16) :
    ∃ y ∈ coarseL [2, 2, 2, 2], (y : Multiset ℕ) = z.val := by
  have hb : Refines ((Nat.primeFactorsList 16 : List ℕ) : Multiset ℕ) z.val :=
    factorizationBottom_le (by norm_num : 0 < 16) z
  have hpf : Nat.primeFactorsList 16 = [2, 2, 2, 2] := by
    simp
  rw [hpf] at hb
  exact exists_coarseL_of_refines _ (by decide) z.val hb
    (fun h => by have := factorization_factors z.property 1 h; omega)

private theorem le_list_iff (z : Factorization 16) (y : List ℕ) (hy : (y : Multiset ℕ) = z.val)
    (m : List ℕ) (hm : m.prod = 16) (hm2 : ∀ x ∈ m, 2 ≤ x) :
    (z ≤ facOfList m hm hm2 ↔
      ∃ w ∈ coarseL y, (w : Multiset ℕ) = (m : Multiset ℕ)) ∧
    (facOfList m hm hm2 ≤ z ↔
      ∃ w ∈ coarseL m, (w : Multiset ℕ) = (y : Multiset ℕ)) := by
  have hz2 := factorization_factors z.property
  have hy2 : ∀ x ∈ y, 2 ≤ x := fun x hx => hz2 x (by rw [← hy]; exact Multiset.mem_coe.mpr hx)
  have hy1 : 1 ∉ y := fun h => by have := hy2 1 h; omega
  have hm1 : 1 ∉ m := fun h => by have := hm2 1 h; omega
  constructor
  · show Refines z.val (m : Multiset ℕ) ↔ _
    rw [← hy]
    exact refines_coe_iff y m hy2 hm1
  · show Refines (m : Multiset ℕ) z.val ↔ _
    rw [← hy]
    exact refines_coe_iff m y hm2 hy1

/-- **Example (the exceptional shape `λ = (4)`).** The poset of factorizations of `16 = 2^4`
(isomorphic to the integer partitions of 4, the paper's `V_(4)`) has an automorphism that
exchanges the coatoms `{2, 8}` and `{4, 4}`; in particular it is not the identity, although it
fixes every other element. -/
theorem aut16 : ∃ ψ : Factorization 16 ≃o Factorization 16,
    ψ u16 = v16 ∧ ψ v16 = u16 ∧ ∀ z, z ≠ u16 → z ≠ v16 → ψ z = z := by
  classical
  have huv : ¬ u16 ≤ v16 := by
    intro h
    have := ((le_list_iff v16 [4, 4] rfl [2, 8] rfl (by decide)).2).mp h
    exact incomparable16.1 this
  have hvu : ¬ v16 ≤ u16 := by
    intro h
    have := ((le_list_iff u16 [2, 8] rfl [4, 4] rfl (by decide)).2).mp h
    exact incomparable16.2 this
  have hfacts : ∀ z : Factorization 16, z ≠ u16 → z ≠ v16 →
      (z ≤ u16 ↔ z ≤ v16) ∧ (u16 ≤ z ↔ v16 ≤ z) := by
    intro z hzu hzv
    obtain ⟨y, hy, hyz⟩ := exists_list_16 z
    have hyu : (y : Multiset ℕ) ≠ (([2, 8] : List ℕ) : Multiset ℕ) := by
      intro h; apply hzu; apply Subtype.ext; rw [← hyz, h]; rfl
    have hyv : (y : Multiset ℕ) ≠ (([4, 4] : List ℕ) : Multiset ℕ) := by
      intro h; apply hzv; apply Subtype.ext; rw [← hyz, h]; rfl
    obtain ⟨f1, f2⟩ := facts16 y hy hyu hyv
    have A := le_list_iff z y hyz [2, 8] rfl (by decide)
    have B := le_list_iff z y hyz [4, 4] rfl (by decide)
    exact ⟨A.1.trans (f1.trans B.1.symm), A.2.trans (f2.trans B.2.symm)⟩
  refine ⟨swapOrderIso u16 v16 huv hvu (fun z h1 h2 => (hfacts z h1 h2).1)
    (fun z h1 h2 => (hfacts z h1 h2).2), ?_, ?_, ?_⟩
  · exact swapOrderIso_apply_left _ _ _ _ _ _
  · show Equiv.swap u16 v16 v16 = u16
    exact Equiv.swap_apply_right u16 v16
  · intro z h1 h2
    show Equiv.swap u16 v16 z = z
    exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem u16_ne_v16 : u16 ≠ v16 := by
  intro h
  have h' : (([2, 8] : List ℕ) : Multiset ℕ) = (([4, 4] : List ℕ) : Multiset ℕ) :=
    congrArg Subtype.val h
  exact absurd h' (by decide)

/-- The factorization poset of 16 has a non-identity automorphism. -/
theorem aut16_ne_refl : ∃ ψ : Factorization 16 ≃o Factorization 16, ψ ≠ OrderIso.refl _ := by
  obtain ⟨ψ, h1, -, -⟩ := aut16
  refine ⟨ψ, fun h => u16_ne_v16 ?_⟩
  rw [h] at h1
  exact h1

/-! ### Rank: order automorphisms preserve the number of factors

The paper's Proposition 2.1 (grading) is used in Corollary 3.3 only through "an automorphism
preserves rank". Here: the coheight of a factorization (the length of the longest chain above
it) is its number of factors minus one, so every order automorphism preserves the number of
factors. -/

/-- The coheight of a factorization is its number of factors minus one. -/
theorem coheight_eq_card_sub_one {n : ℕ} : ∀ k, ∀ x : Factorization n, x.val.card = k →
    Order.coheight x = ((k - 1 : ℕ) : ℕ∞) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk
  apply le_antisymm
  · rw [Order.coheight_le_coe_iff]
    intro y hy
    have hlt : y.val.card < x.val.card :=
      refines_card_lt y.property (fun h => hy.ne (Subtype.ext h)) hy.le
    rw [ih _ (hk ▸ hlt) y rfl]
    have hy1 : 1 ≤ y.val.card := by
      by_contra h0
      have h0' : y.val = 0 := Multiset.card_eq_zero.mp (by omega)
      have hn : n = 1 := by
        have := factorization_prod y.property
        rw [h0', Multiset.prod_zero] at this
        exact this.symm
      subst hn
      apply hy.ne
      apply Subtype.ext
      rw [factorization_one x.property, h0']
    exact_mod_cast (by omega : y.val.card - 1 < k - 1)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k - 1 = 0 := by omega
      rw [this]
      exact bot_le
    · obtain ⟨a, b, s, hx⟩ : ∃ a b s, x.val = a ::ₘ b ::ₘ s := by
        rcases empty_or_cons x.val with h | ⟨a, t, ht⟩
        · rw [h] at hk; simp at hk; omega
        rcases empty_or_cons t with h | ⟨b, s, hs⟩
        · rw [ht, h] at hk; simp at hk; omega
        exact ⟨a, b, s, by rw [ht, hs]⟩
      have hz : ((a * b) ::ₘ s) ∈ pairMerges x.val :=
        mem_pairMerges_iff.mpr ⟨a, b, s, hx, rfl⟩
      obtain ⟨hzmem, hzc, hxz⟩ := pair_merge_properties x.property hz
      let z : Factorization n := ⟨(a * b) ::ₘ s, hzmem⟩
      have hxz' : x < z := by
        refine lt_of_le_of_ne hxz ?_
        intro h
        have hc : x.val.card = ((a * b) ::ₘ s).card :=
          congrArg (fun w : Factorization n => w.val.card) h
        omega
      have hzk : z.val.card = k - 1 := by
        show ((a * b) ::ₘ s).card = k - 1
        omega
      have h1 := Order.coheight_add_one_le hxz'
      rw [ih (k - 1) (by omega) z hzk] at h1
      have : k - 1 = (k - 1 - 1) + 1 := by omega
      rw [this]
      exact_mod_cast h1

/-- Every order isomorphism between factorization posets of the same `n` preserves the number
of factors (the paper: an automorphism of `V_λ` preserves rank, Proposition 2.1). -/
theorem orderIso_card {n : ℕ} (ψ : Factorization n ≃o Factorization n) (x : Factorization n) :
    (ψ x).val.card = x.val.card := by
  have h := Order.coheight_orderIso ψ x
  rw [coheight_eq_card_sub_one _ (ψ x) rfl, coheight_eq_card_sub_one _ x rfl] at h
  have h' : (ψ x).val.card - 1 = x.val.card - 1 := by exact_mod_cast h
  by_cases hn : n = 1
  · subst hn
    rw [factorization_one (ψ x).property, factorization_one x.property]
  · have hpos : ∀ w : Factorization n, 1 ≤ w.val.card := by
      intro w
      by_contra h0
      have h0' : w.val = 0 := Multiset.card_eq_zero.mp (by omega)
      have := factorization_prod w.property
      rw [h0', Multiset.prod_zero] at this
      exact hn this.symm
    have := hpos x
    have := hpos (ψ x)
    omega

/-- **Corollary 3.3 of the paper.** An automorphism of the factorization poset of `n` that
fixes every factorization having a prime factor (the paper's `W`) is the identity. -/
theorem cor33_aut {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hW : ∀ σ : Factorization n, (∃ q ∈ σ.val, q.Prime) → ψ σ = σ) : ψ = OrderIso.refl _ := by
  ext π
  exact cor33 ψ (orderIso_card ψ) hW π

/-- **Lemma 3.1(c) of the paper.** For distinct primes `p, q` dividing `n`, an element
`σ ⊎ {p}` of `[0̂, c_p]` lies below `c_q = {q, n / q}` iff `σ` lies below the singleton coatom
`c'_q = {q, (n / p) / q}` of the factorizations of `n / p`. (The paper's hypothesis `N ≥ 3`
appears as `1 < n / p / q`.) -/
theorem lemma31c {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) (h1q : 1 < n / q)
    (hqn' : q ∣ n / p) (h1' : 1 < n / p / q) (σ : Factorization (n / p)) :
    addPrime hp hpn σ ≤ singletonCoatom hq hqn h1q ↔ σ ≤ singletonCoatom hq hqn' h1' := by
  rw [le_singletonCoatom_iff, le_singletonCoatom_iff, addPrime_val, Multiset.mem_cons]
  constructor
  · rintro (h | h)
    · exact absurd h.symm hpq
    · exact h
  · exact Or.inr

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.eq_singleton_of_prod_prime
#print axioms OMA.S_oeis_a369713.prime_mem_of_refines
#print axioms OMA.S_oeis_a369713.refines_cons_prime_iff
#print axioms OMA.S_oeis_a369713.prime_mul_div
#print axioms OMA.S_oeis_a369713.singletonCoatom
#print axioms OMA.S_oeis_a369713.le_singletonCoatom_iff
#print axioms OMA.S_oeis_a369713.addPrime
#print axioms OMA.S_oeis_a369713.addPrime_val
#print axioms OMA.S_oeis_a369713.addPrime_card
#print axioms OMA.S_oeis_a369713.addPrime_le_iff
#print axioms OMA.S_oeis_a369713.range_addPrime
#print axioms OMA.S_oeis_a369713.lowerIntervalIso
#print axioms OMA.S_oeis_a369713.lowerIntervalIso_apply
#print axioms OMA.S_oeis_a369713.lemma32_key
#print axioms OMA.S_oeis_a369713.lemma32
#print axioms OMA.S_oeis_a369713.cor33
#print axioms OMA.S_oeis_a369713.swapOrderIso_apply_left
#print axioms OMA.S_oeis_a369713.facts16
#print axioms OMA.S_oeis_a369713.incomparable16
#print axioms OMA.S_oeis_a369713.mem_of_list
#print axioms OMA.S_oeis_a369713.facOfList
#print axioms OMA.S_oeis_a369713.u16
#print axioms OMA.S_oeis_a369713.v16
#print axioms OMA.S_oeis_a369713.exists_list_16
#print axioms OMA.S_oeis_a369713.aut16
#print axioms OMA.S_oeis_a369713.u16_ne_v16
#print axioms OMA.S_oeis_a369713.aut16_ne_refl
#print axioms OMA.S_oeis_a369713.coheight_eq_card_sub_one
#print axioms OMA.S_oeis_a369713.orderIso_card
#print axioms OMA.S_oeis_a369713.cor33_aut
#print axioms OMA.S_oeis_a369713.lemma31c

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ## Automorphisms paper, Sections 4 and 7: the induction step

Continuation of the dictionary above: `ψ` is an automorphism of the factorization poset of `n`
(the paper's `V_λ`). Fixing a singleton coatom `c_p = {p, n / p}`, it restricts to the lower
interval `[0̂, c_p]`, which `lowerIntervalIso` identifies with the factorizations of `n / p`
(the paper's `V_{λ - e_i}`); `inducedAut` is the paper's `τ = ι_i⁻¹ ψ ι_i`. -/

/-- The restriction of an automorphism fixing `c` to the lower interval `Set.Iic c`. -/
def restrictIic {α : Type*} [PartialOrder α] (ψ : α ≃o α) (c : α) (hc : ψ c = c) :
    Set.Iic c ≃o Set.Iic c where
  toFun x := ⟨ψ x.val, by
    have h := ψ.monotone (Set.mem_Iic.mp x.property)
    rw [hc] at h
    exact h⟩
  invFun x := ⟨ψ.symm x.val, by
    have h := ψ.symm.monotone (Set.mem_Iic.mp x.property)
    have hc' : ψ.symm c = c := ψ.symm_apply_eq.mpr hc.symm
    rw [hc'] at h
    exact h⟩
  left_inv x := Subtype.ext (ψ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (ψ.apply_symm_apply x.val)
  map_rel_iff' := by
    intro x y
    show ψ x.val ≤ ψ y.val ↔ x.val ≤ y.val
    exact ψ.le_iff_le

/-- The paper's `τ = ι_p⁻¹ ψ ι_p`: the automorphism of the factorizations of `n / p` induced
by an automorphism `ψ` of the factorizations of `n` that fixes the singleton coatom `c_p`. -/
def inducedAut {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1) :
    Factorization (n / p) ≃o Factorization (n / p) :=
  (lowerIntervalIso hp hpn h1).trans
    ((restrictIic ψ _ hc).trans (lowerIntervalIso hp hpn h1).symm)

/-- `ι_p ∘ τ = ψ ∘ ι_p`. -/
theorem addPrime_inducedAut {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1) (σ : Factorization (n / p)) :
    addPrime hp hpn (inducedAut hp hpn h1 ψ hc σ) = ψ (addPrime hp hpn σ) :=
  congrArg Subtype.val ((lowerIntervalIso hp hpn h1).apply_symm_apply
    ((restrictIic ψ _ hc) (lowerIntervalIso hp hpn h1 σ)))

/-- If the induced automorphism `τ` is the identity, `ψ` is the identity on `[0̂, c_p]`. -/
theorem fix_below_of_inducedAut_eq_refl {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p)
    (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1)
    (hτ : inducedAut hp hpn h1 ψ hc = OrderIso.refl _) :
    ∀ x, x ≤ singletonCoatom hp hpn h1 → ψ x = x := by
  intro x hx
  have hσ : addPrime hp hpn ((lowerIntervalIso hp hpn h1).symm ⟨x, hx⟩) = x :=
    congrArg Subtype.val ((lowerIntervalIso hp hpn h1).apply_symm_apply ⟨x, hx⟩)
  have h := addPrime_inducedAut hp hpn h1 ψ hc ((lowerIntervalIso hp hpn h1).symm ⟨x, hx⟩)
  rw [hτ, OrderIso.refl_apply, hσ] at h
  exact h.symm

/-- Arithmetic: if `p ∣ n`, `q ∣ n / p` and `n / p / q > 1`, then `q ∣ n` and `n / q > 1`. -/
theorem dvd_and_one_lt_of_div {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n)
    (hqn' : q ∣ n / p) (h1' : 1 < n / p / q) : q ∣ n ∧ 1 < n / q := by
  have e : n = q * (p * (n / p / q)) := by
    have e1 := Nat.mul_div_cancel' hpn
    have e2 := Nat.mul_div_cancel' hqn'
    calc n = p * (n / p) := e1.symm
      _ = p * (q * (n / p / q)) := by rw [e2]
      _ = q * (p * (n / p / q)) := by ring
  refine ⟨⟨p * (n / p / q), e⟩, ?_⟩
  rw [e, Nat.mul_div_cancel_left _ hq.pos]
  have := hp.two_le
  nlinarith

/-- **Step 2 of the proof of Theorem 4.2 (the part using Lemma 3.1(c)).** If `ψ` fixes the
singleton coatoms `c_p` and `c_q` (`q ≠ p`), the induced automorphism `τ` of the factorizations
of `n / p` fixes the singleton coatom `c'_q = {q, n / p / q}`. -/
theorem inducedAut_fix {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (h1 : 1 < n / p) (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1)
    (hqn' : q ∣ n / p) (h1' : 1 < n / p / q)
    (hcq : ∀ (hqn : q ∣ n) (h1q : 1 < n / q),
      ψ (singletonCoatom hq hqn h1q) = singletonCoatom hq hqn h1q) :
    inducedAut hp hpn h1 ψ hc (singletonCoatom hq hqn' h1') = singletonCoatom hq hqn' h1' := by
  obtain ⟨hqn, h1q⟩ := dvd_and_one_lt_of_div hp hq hpn hqn' h1'
  have key : ∀ σ, inducedAut hp hpn h1 ψ hc σ ≤ singletonCoatom hq hqn' h1' ↔
      σ ≤ singletonCoatom hq hqn' h1' := by
    intro σ
    rw [← lemma31c hp hq hpq hpn hqn h1q hqn' h1', ← lemma31c hp hq hpq hpn hqn h1q hqn' h1',
      addPrime_inducedAut]
    conv_lhs => rw [← hcq hqn h1q]
    exact ψ.le_iff_le
  apply le_antisymm
  · exact (key _).mpr le_rfl
  · have h2 := (key ((inducedAut hp hpn h1 ψ hc).symm (singletonCoatom hq hqn' h1'))).mp
      (le_of_eq (OrderIso.apply_symm_apply _ _))
    have h3 := (inducedAut hp hpn h1 ψ hc).monotone h2
    rw [OrderIso.apply_symm_apply] at h3
    exact h3

/-- **Theorem 4.2 of the paper, the part after the colour permutation has been corrected
(Steps 2–3).** Let `ψ` be an automorphism of the factorization poset of `n` that fixes every
singleton coatom `c_q = {q, n / q}`. Suppose that for every prime `p ∣ n` with `n / p > 1`, the
only automorphism of the factorizations of `n / p` fixing every singleton coatom `c'_q` of a
prime `q ≠ p` is the identity (in the paper this follows from the induction hypothesis H1 for
`λ - e_i` together with faithfulness: such an automorphism is induced by a colour permutation
fixing every colour `≠ i`, hence by the identity). Then `ψ` is the identity.
Proof as in the paper: each `τ_p` is the identity, so `ψ` fixes every `[0̂, c_p]`, i.e. every
factorization with a prime factor (Lemma 3.1(a)), and Corollary 3.3 (`cor33_aut`) applies. -/
theorem aut_eq_refl_of_fix_singletonCoatoms {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hfix : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      ψ (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1)
    (hH : ∀ p (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p),
      ∀ φ : Factorization (n / p) ≃o Factorization (n / p),
        (∀ q (hq : q.Prime), q ≠ p → ∀ (hqn' : q ∣ n / p) (h1' : 1 < n / p / q),
          φ (singletonCoatom hq hqn' h1') = singletonCoatom hq hqn' h1') →
        φ = OrderIso.refl _) :
    ψ = OrderIso.refl _ := by
  apply cor33_aut ψ
  rintro σ ⟨q, hqσ, hq⟩
  have hqn : q ∣ n := by
    have h := Multiset.dvd_prod hqσ
    rwa [factorization_prod σ.property] at h
  by_cases h1 : 1 < n / q
  · have hτ := hH q hq hqn h1 (inducedAut hq hqn h1 ψ (hfix q hq hqn h1))
      (fun r hr hrq hrn' h1' => inducedAut_fix hq hr (Ne.symm hrq) hqn h1 ψ (hfix q hq hqn h1)
        hrn' h1' (fun hrn h1r => hfix r hr hrn h1r))
    exact fix_below_of_inducedAut_eq_refl hq hqn h1 ψ _ hτ σ
      ((le_singletonCoatom_iff hq hqn h1 σ).mpr hqσ)
  · -- `n = q`: the poset has a single element `{q}`
    have hpos : 0 < σ.val.prod := Multiset.prod_pos (fun a ha => by
      have := factorization_factors σ.property a ha; omega)
    rw [factorization_prod σ.property] at hpos
    obtain ⟨c, hc⟩ := id hqn
    have hdiv : n / q = c := by rw [hc, Nat.mul_div_cancel_left c hq.pos]
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      omega
    have hc1 : c = 1 := by omega
    rw [hc1, mul_one] at hc
    have huniq : ∀ y : Factorization n, y.val = {q} := fun y =>
      eq_singleton_of_prod_prime hq (factorization_factors y.property)
        (by rw [factorization_prod y.property, hc])
    exact Subtype.ext (by rw [huniq (ψ σ), huniq σ])

/-- **The one-colour induction step (Theorem 4.2 for one colour; the skeleton of the proof of
Corollary 1.3).** Written with `p ^ (k + 1)` (the paper's `V_(k+1)`, mass `N = k + 1`) and its
lower interval `p ^ k` (the paper's `V_(k)`), to avoid truncated subtraction in the exponent;
internally `p ^ (k + 1) / p = p ^ k`. If an automorphism `ψ` of the factorizations of
`p ^ (k + 1)` fixes the singleton coatom `{p, p ^ k}` and the factorizations of `p ^ k` have
only the identity automorphism, then `ψ` is the identity. (The paper's hypothesis `N ≥ 3` is
not needed in this form.) -/
theorem one_colour_step {p k : ℕ} (hp : p.Prime)
    (ψ : Factorization (p ^ (k + 1)) ≃o Factorization (p ^ (k + 1)))
    (hc : ∀ (hpn : p ∣ p ^ (k + 1)) (h1 : 1 < p ^ (k + 1) / p),
      ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1)
    (hrig : ∀ φ : Factorization (p ^ k) ≃o Factorization (p ^ k), φ = OrderIso.refl _) :
    ψ = OrderIso.refl _ := by
  apply aut_eq_refl_of_fix_singletonCoatoms ψ
  · intro q hq hqn h1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)
    subst hqp
    exact hc hqn h1
  · intro q hq hqn h1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)
    subst hqp
    have e : q ^ (k + 1) / q = q ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hq.pos]
    rw [e]
    intro φ _
    exact hrig φ

/-! ### The starting point `2^6 = 64`: the factorization poset of 64 is rigid

The paper's base case `V_(6)` (integer partitions of 6, eleven elements). Names of the eleven
factorizations (partition of the exponent 6 in brackets):
`T = {64}` (6), `F = {2,32}` (1+5), `G = {4,16}` (2+4), `H = {8,8}` (3+3),
`C = {2,2,16}` (1+1+4), `D = {2,4,8}` (1+2+3), `E = {4,4,4}` (2+2+2),
`A = {2,2,2,8}` (1+1+1+3), `B = {2,2,4,4}` (1+1+2+2), `S = {2,2,2,2,4}`, `Z = {2,2,2,2,2,2}`.
Proof: an automorphism preserves the number of factors (`orderIso_card`); `E` is the only
three-factor element below a single two-factor element, so it is fixed; then `G` (above `E`),
`B` (below `E`), `A`, `D` (below every two-factor element), `C`, `F` (above `C`, not `G`), `H`
are fixed in turn. All order facts are finite checks by `decide`. -/

/-- Comparison of explicit factorizations is decided by `coarseL`. -/
theorem facOfList_le_iff {n : ℕ} (l m : List ℕ) (hl : l.prod = n) (hl2 : ∀ x ∈ l, 2 ≤ x)
    (hm : m.prod = n) (hm2 : ∀ x ∈ m, 2 ≤ x) :
    facOfList l hl hl2 ≤ facOfList m hm hm2 ↔ ∃ w ∈ coarseL l, (w : Multiset ℕ) = (m : Multiset ℕ) :=
  refines_coe_iff l m hl2 (fun h => by have := hm2 1 h; omega)

theorem facOfList_ne {n : ℕ} (l m : List ℕ) (hl : l.prod = n) (hl2 : ∀ x ∈ l, 2 ≤ x)
    (hm : m.prod = n) (hm2 : ∀ x ∈ m, 2 ≤ x) (h : (l : Multiset ℕ) ≠ (m : Multiset ℕ)) :
    facOfList l hl hl2 ≠ facOfList m hm hm2 := fun e => h (congrArg Subtype.val e)

def T64 : Factorization 64 := facOfList [64] (by norm_num) (by decide)
def F64 : Factorization 64 := facOfList [2, 32] (by norm_num) (by decide)
def G64 : Factorization 64 := facOfList [4, 16] (by norm_num) (by decide)
def H64 : Factorization 64 := facOfList [8, 8] (by norm_num) (by decide)
def C64 : Factorization 64 := facOfList [2, 2, 16] (by norm_num) (by decide)
def D64 : Factorization 64 := facOfList [2, 4, 8] (by norm_num) (by decide)
def E64 : Factorization 64 := facOfList [4, 4, 4] (by norm_num) (by decide)
def A64 : Factorization 64 := facOfList [2, 2, 2, 8] (by norm_num) (by decide)
def B64 : Factorization 64 := facOfList [2, 2, 4, 4] (by norm_num) (by decide)
def S64 : Factorization 64 := facOfList [2, 2, 2, 2, 4] (by norm_num) (by decide)
def Z64 : Factorization 64 := facOfList [2, 2, 2, 2, 2, 2] (by norm_num) (by decide)

/-- Every factorization of 64 is a coarsening of `[2, 2, 2, 2, 2, 2]`. -/
theorem exists_list_64 (z : Factorization 64) :
    ∃ y ∈ coarseL [2, 2, 2, 2, 2, 2], (y : Multiset ℕ) = z.val := by
  have hb : Refines ((Nat.primeFactorsList 64 : List ℕ) : Multiset ℕ) z.val :=
    factorizationBottom_le (by norm_num : 0 < 64) z
  have hpf : Nat.primeFactorsList 64 = [2, 2, 2, 2, 2, 2] := by simp
  rw [hpf] at hb
  exact exists_coarseL_of_refines _ (by decide) z.val hb
    (fun h => by have := factorization_factors z.property 1 h; omega)

set_option maxRecDepth 100000 in
/-- The finite enumeration: the coarsenings of `[2, 2, 2, 2, 2, 2]`, sorted by length. -/
theorem enum64 : ∀ y ∈ coarseL [2, 2, 2, 2, 2, 2],
    (y.length = 1 → (y : Multiset ℕ) = (([64] : List ℕ) : Multiset ℕ)) ∧
    (y.length = 2 → (y : Multiset ℕ) = (([2, 32] : List ℕ) : Multiset ℕ) ∨
      (y : Multiset ℕ) = (([4, 16] : List ℕ) : Multiset ℕ) ∨
      (y : Multiset ℕ) = (([8, 8] : List ℕ) : Multiset ℕ)) ∧
    (y.length = 3 → (y : Multiset ℕ) = (([2, 2, 16] : List ℕ) : Multiset ℕ) ∨
      (y : Multiset ℕ) = (([2, 4, 8] : List ℕ) : Multiset ℕ) ∨
      (y : Multiset ℕ) = (([4, 4, 4] : List ℕ) : Multiset ℕ)) ∧
    (y.length = 4 → (y : Multiset ℕ) = (([2, 2, 2, 8] : List ℕ) : Multiset ℕ) ∨
      (y : Multiset ℕ) = (([2, 2, 4, 4] : List ℕ) : Multiset ℕ)) ∧
    (y.length = 5 → (y : Multiset ℕ) = (([2, 2, 2, 2, 4] : List ℕ) : Multiset ℕ)) ∧
    (y.length = 6 → (y : Multiset ℕ) = (([2, 2, 2, 2, 2, 2] : List ℕ) : Multiset ℕ)) ∧
    1 ≤ y.length ∧ y.length ≤ 6 := by
  decide

/-- The eleven factorizations of 64, by number of factors. -/
theorem classify64 (z : Factorization 64) :
    (z.val.card = 1 → z = T64) ∧ (z.val.card = 2 → z = F64 ∨ z = G64 ∨ z = H64) ∧
    (z.val.card = 3 → z = C64 ∨ z = D64 ∨ z = E64) ∧ (z.val.card = 4 → z = A64 ∨ z = B64) ∧
    (z.val.card = 5 → z = S64) ∧ (z.val.card = 6 → z = Z64) ∧
    1 ≤ z.val.card ∧ z.val.card ≤ 6 := by
  obtain ⟨y, hy, hyz⟩ := exists_list_64 z
  have hlen : z.val.card = y.length := by rw [← hyz]; rfl
  have ext : ∀ (m : List ℕ) (hm : m.prod = 64) (hm2 : ∀ x ∈ m, 2 ≤ x),
      (y : Multiset ℕ) = (m : Multiset ℕ) → z = facOfList m hm hm2 :=
    fun m hm hm2 h => Subtype.ext (hyz.symm.trans h)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := enum64 y hy
  rw [hlen]
  refine ⟨fun h => ext _ _ _ (e1 h), fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ext _ _ _ (e5 h), fun h => ext _ _ _ (e6 h), e7, e8⟩
  · rcases e2 h with h | h | h
    · exact Or.inl (ext _ _ _ h)
    · exact Or.inr (Or.inl (ext _ _ _ h))
    · exact Or.inr (Or.inr (ext _ _ _ h))
  · rcases e3 h with h | h | h
    · exact Or.inl (ext _ _ _ h)
    · exact Or.inr (Or.inl (ext _ _ _ h))
    · exact Or.inr (Or.inr (ext _ _ _ h))
  · rcases e4 h with h | h
    · exact Or.inl (ext _ _ _ h)
    · exact Or.inr (ext _ _ _ h)

theorem order_facts64 :
    C64 ≤ F64 ∧ C64 ≤ G64 ∧ D64 ≤ F64 ∧ D64 ≤ G64 ∧ D64 ≤ H64 ∧ E64 ≤ G64 ∧ B64 ≤ E64 ∧
    ¬ E64 ≤ F64 ∧ ¬ E64 ≤ H64 ∧ ¬ A64 ≤ E64 ∧ ¬ C64 ≤ H64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact (facOfList_le_iff _ _ _ _ _ _).mpr (by decide)
    | exact fun h => absurd ((facOfList_le_iff _ _ _ _ _ _).mp h) (by decide)

theorem ne_facts64 :
    A64 ≠ B64 ∧ C64 ≠ D64 ∧ C64 ≠ E64 ∧ D64 ≠ E64 ∧ F64 ≠ G64 ∧ F64 ≠ H64 ∧ G64 ≠ H64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact facOfList_ne _ _ _ _ _ _ (by decide)

/-- **The starting point `V_(6)`: the factorization poset of `64 = 2^6` has only the identity
automorphism.** -/
theorem aut64_eq_refl (ψ : Factorization 64 ≃o Factorization 64) : ψ = OrderIso.refl _ := by
  obtain ⟨hCF, hCG, hDF, hDG, hDH, hEG, hBE, hEF, hEH, hAE, hCH⟩ := order_facts64
  obtain ⟨hAB, hCD, hCE, hDE, hFG, hFH, hGH⟩ := ne_facts64
  have hc : ∀ x, (ψ x).val.card = x.val.card := orderIso_card ψ
  have hcs : ∀ x, (ψ.symm x).val.card = x.val.card := orderIso_card ψ.symm
  have two : ∀ z : Factorization 64, z.val.card = 2 → z = F64 ∨ z = G64 ∨ z = H64 :=
    fun z => (classify64 z).2.1
  have three : ∀ z : Factorization 64, z.val.card = 3 → z = C64 ∨ z = D64 ∨ z = E64 :=
    fun z => (classify64 z).2.2.1
  have four : ∀ z : Factorization 64, z.val.card = 4 → z = A64 ∨ z = B64 :=
    fun z => (classify64 z).2.2.2.1
  -- two-factor elements above `E`: only `G`
  have aboveE : ∀ z : Factorization 64, z.val.card = 2 → E64 ≤ z → z = G64 := by
    intro z hz h
    rcases two z hz with rfl | rfl | rfl
    · exact absurd h hEF
    · rfl
    · exact absurd h hEH
  have up : ∀ x y, x ≤ ψ y → ψ.symm x ≤ y := by
    intro x y h
    have := ψ.symm.monotone h
    rwa [OrderIso.symm_apply_apply] at this
  have hE : ψ E64 = E64 := by
    rcases three (ψ E64) (by rw [hc]; rfl) with h | h | h
    · exfalso
      have g1 := aboveE (ψ.symm F64) (by rw [hcs]; rfl) (by rw [← ψ.le_iff_le, ψ.apply_symm_apply, h]; exact hCF)
      have g2 := aboveE (ψ.symm G64) (by rw [hcs]; rfl) (by rw [← ψ.le_iff_le, ψ.apply_symm_apply, h]; exact hCG)
      exact hFG (ψ.symm.injective (g1.trans g2.symm))
    · exfalso
      have g1 := aboveE (ψ.symm F64) (by rw [hcs]; rfl) (by rw [← ψ.le_iff_le, ψ.apply_symm_apply, h]; exact hDF)
      have g2 := aboveE (ψ.symm G64) (by rw [hcs]; rfl) (by rw [← ψ.le_iff_le, ψ.apply_symm_apply, h]; exact hDG)
      exact hFG (ψ.symm.injective (g1.trans g2.symm))
    · exact h
  have hG : ψ G64 = G64 :=
    aboveE (ψ G64) (by rw [hc]; rfl) (by rw [← hE, ψ.le_iff_le]; exact hEG)
  have hB : ψ B64 = B64 := by
    have hle : ψ B64 ≤ E64 := by rw [← hE, ψ.le_iff_le]; exact hBE
    rcases four (ψ B64) (by rw [hc]; rfl) with h | h
    · rw [h] at hle; exact absurd hle hAE
    · exact h
  have hA : ψ A64 = A64 := by
    rcases four (ψ A64) (by rw [hc]; rfl) with h | h
    · exact h
    · exact absurd (ψ.injective (h.trans hB.symm)) hAB
  have hD : ψ D64 = D64 := by
    have hall : ∀ z : Factorization 64, z.val.card = 2 → ψ D64 ≤ z := by
      intro z hz
      have hz' : D64 ≤ ψ.symm z := by
        rcases two (ψ.symm z) (by rw [hcs]; exact hz) with h | h | h <;> rw [h]
        · exact hDF
        · exact hDG
        · exact hDH
      have := ψ.monotone hz'
      rwa [ψ.apply_symm_apply] at this
    rcases three (ψ D64) (by rw [hc]; rfl) with h | h | h
    · exact absurd (h ▸ hall H64 rfl) hCH
    · exact h
    · exact absurd (h ▸ hall F64 rfl) hEF
  have hC : ψ C64 = C64 := by
    rcases three (ψ C64) (by rw [hc]; rfl) with h | h | h
    · exact h
    · exact absurd (ψ.injective (h.trans hD.symm)) hCD
    · exact absurd (ψ.injective (h.trans hE.symm)) hCE
  have hF : ψ F64 = F64 := by
    have hle : C64 ≤ ψ F64 := by rw [← hC, ψ.le_iff_le]; exact hCF
    rcases two (ψ F64) (by rw [hc]; rfl) with h | h | h
    · exact h
    · exact absurd (ψ.injective (h.trans hG.symm)) hFG
    · rw [h] at hle; exact absurd hle hCH
  have hH : ψ H64 = H64 := by
    rcases two (ψ H64) (by rw [hc]; rfl) with h | h | h
    · exact absurd (ψ.injective (h.trans hF.symm)) hFH.symm
    · exact absurd (ψ.injective (h.trans hG.symm)) hGH.symm
    · exact h
  ext z
  show ψ z = z
  obtain ⟨k1, k2, k3, k4, k5, k6, klo, khi⟩ := classify64 z
  have hzc := hc z
  rcases (by omega : z.val.card = 1 ∨ z.val.card = 2 ∨ z.val.card = 3 ∨ z.val.card = 4 ∨
      z.val.card = 5 ∨ z.val.card = 6) with h | h | h | h | h | h
  · have e := k1 h; subst e
    exact (classify64 (ψ T64)).1 (by rw [hzc, h])
  · rcases k2 h with e | e | e <;> subst e
    · exact hF
    · exact hG
    · exact hH
  · rcases k3 h with e | e | e <;> subst e
    · exact hC
    · exact hD
    · exact hE
  · rcases k4 h with e | e <;> subst e
    · exact hA
    · exact hB
  · have e := k5 h; subst e
    exact (classify64 (ψ S64)).2.2.2.2.1 (by rw [hzc, h])
  · have e := k6 h; subst e
    exact (classify64 (ψ Z64)).2.2.2.2.2.1 (by rw [hzc, h])

/-- **Example: the induction step from the base case.** An automorphism of the factorization
poset of `128 = 2^7` that fixes the singleton coatom `{2, 64}` is the identity
(`one_colour_step` with the rigid base case `aut64_eq_refl`). -/
theorem aut128_eq_refl_of_fix (ψ : Factorization (2 ^ (6 + 1)) ≃o Factorization (2 ^ (6 + 1)))
    (hc : ∀ (hpn : 2 ∣ 2 ^ (6 + 1)) (h1 : 1 < 2 ^ (6 + 1) / 2),
      ψ (singletonCoatom Nat.prime_two hpn h1) = singletonCoatom Nat.prime_two hpn h1) :
    ψ = OrderIso.refl _ :=
  one_colour_step Nat.prime_two ψ hc aut64_eq_refl

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.restrictIic
#print axioms OMA.S_oeis_a369713.inducedAut
#print axioms OMA.S_oeis_a369713.addPrime_inducedAut
#print axioms OMA.S_oeis_a369713.fix_below_of_inducedAut_eq_refl
#print axioms OMA.S_oeis_a369713.dvd_and_one_lt_of_div
#print axioms OMA.S_oeis_a369713.inducedAut_fix
#print axioms OMA.S_oeis_a369713.aut_eq_refl_of_fix_singletonCoatoms
#print axioms OMA.S_oeis_a369713.one_colour_step
#print axioms OMA.S_oeis_a369713.facOfList_le_iff
#print axioms OMA.S_oeis_a369713.facOfList_ne
#print axioms OMA.S_oeis_a369713.T64
#print axioms OMA.S_oeis_a369713.F64
#print axioms OMA.S_oeis_a369713.G64
#print axioms OMA.S_oeis_a369713.H64
#print axioms OMA.S_oeis_a369713.C64
#print axioms OMA.S_oeis_a369713.D64
#print axioms OMA.S_oeis_a369713.E64
#print axioms OMA.S_oeis_a369713.A64
#print axioms OMA.S_oeis_a369713.B64
#print axioms OMA.S_oeis_a369713.S64
#print axioms OMA.S_oeis_a369713.Z64
#print axioms OMA.S_oeis_a369713.exists_list_64
#print axioms OMA.S_oeis_a369713.enum64
#print axioms OMA.S_oeis_a369713.classify64
#print axioms OMA.S_oeis_a369713.order_facts64
#print axioms OMA.S_oeis_a369713.ne_facts64
#print axioms OMA.S_oeis_a369713.aut64_eq_refl
#print axioms OMA.S_oeis_a369713.aut128_eq_refl_of_fix

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ## One colour: every automorphism of the factorizations of `p ^ n` (`n ≥ 6`) is trivial

The paper's Corollary 1.3 for one colour (`V_(n)`, the integer partitions of `n` under merging).

### The one-colour poset does not depend on the prime

`powOrderIso`: the factorizations of `p ^ n` and of `q ^ n` are order-isomorphic (replace every
factor `p ^ e` by `q ^ e`). -/

/-- Every factor of a factorization of `p ^ n` is a power `p ^ e` with `e ≥ 1`. -/
theorem factor_eq_pow {p n : ℕ} (hp : p.Prime) {x : Multiset ℕ} (hx : x ∈ factorizations (p ^ n))
    {t : ℕ} (ht : t ∈ x) : ∃ e, 1 ≤ e ∧ t = p ^ e := by
  have hdvd : t ∣ p ^ n := by
    have h := Multiset.dvd_prod ht
    rwa [factorization_prod hx] at h
  obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  refine ⟨e, ?_, rfl⟩
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · have := factorization_factors hx _ ht
    rw [h0, pow_zero] at this
    omega
  · exact h0

/-- `t ↦ q ^ (exponent of p in t)`. -/
def expMap (p q t : ℕ) : ℕ := q ^ t.factorization p

theorem expMap_mul (p q : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expMap p q (a * b) = expMap p q a * expMap p q b := by
  simp only [expMap, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

theorem expMap_prod (p q : ℕ) {B : Multiset ℕ} (hB : ∀ t ∈ B, t ≠ 0) :
    (B.map (expMap p q)).prod = expMap p q B.prod := by
  induction B using Multiset.induction_on with
  | empty => simp [expMap]
  | cons a B ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      ih (fun t ht => hB t (Multiset.mem_cons_of_mem ht)),
      expMap_mul p q (hB a (Multiset.mem_cons_self a B))
        (Multiset.prod_ne_zero (fun h => hB 0 (Multiset.mem_cons_of_mem h) rfl))]

theorem expMap_pow {p : ℕ} (q : ℕ) (hp : p.Prime) (e : ℕ) : expMap p q (p ^ e) = q ^ e := by
  simp [expMap, hp.factorization_pow]

theorem sum_map_map (f : ℕ → ℕ) (b : Multiset (Multiset ℕ)) :
    (b.map (Multiset.map f)).sum = b.sum.map f := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons B b ih => simp [ih]

theorem refines_map_expMap (p q : ℕ) {x y : Multiset ℕ} (hx : ∀ t ∈ x, t ≠ 0)
    (h : Refines x y) : Refines (x.map (expMap p q)) (y.map (expMap p q)) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨b.map (Multiset.map (expMap p q)), sum_map_map _ b, ?_⟩
  rw [Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro B hB
  exact expMap_prod p q (fun t ht => hx t (Multiset.mem_join.mpr ⟨B, hB, ht⟩))

theorem expMap_mem {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) {x : Multiset ℕ}
    (hx : x ∈ factorizations (p ^ n)) : x.map (expMap p q) ∈ factorizations (q ^ n) := by
  apply mem_factorizations_iff.mpr
  constructor
  · rw [expMap_prod p q (fun t ht h0 => by have := factorization_factors hx t ht; omega),
      factorization_prod hx, expMap_pow q hp]
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨e, he, rfl⟩ := factor_eq_pow hp hx hu
    rw [expMap_pow q hp]
    calc 2 ≤ q := hq.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he

theorem expMap_expMap {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) {x : Multiset ℕ}
    (hx : x ∈ factorizations (p ^ n)) : (x.map (expMap p q)).map (expMap q p) = x := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id x]
  apply Multiset.map_congr rfl
  intro t ht
  obtain ⟨e, -, rfl⟩ := factor_eq_pow hp hx ht
  show expMap q p (expMap p q (p ^ e)) = p ^ e
  rw [expMap_pow q hp, expMap_pow p hq]

/-- **The one-colour factorization poset does not depend on the prime** (the paper's `V_(n)`):
for primes `p, q`, the factorizations of `p ^ n` and of `q ^ n` are order-isomorphic via
`p ^ e ↦ q ^ e` on every factor. -/
def powOrderIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    Factorization (p ^ n) ≃o Factorization (q ^ n) where
  toFun x := ⟨x.val.map (expMap p q), expMap_mem hp hq x.property⟩
  invFun y := ⟨y.val.map (expMap q p), expMap_mem hq hp y.property⟩
  left_inv x := Subtype.ext (expMap_expMap hp hq x.property)
  right_inv y := Subtype.ext (expMap_expMap hq hp y.property)
  map_rel_iff' := by
    intro x y
    have hx0 : ∀ t ∈ x.val, t ≠ 0 := fun t ht h0 => by
      have := factorization_factors x.property t ht; omega
    have hy0 : ∀ t ∈ x.val.map (expMap p q), t ≠ 0 := fun t ht h0 => by
      have := factorization_factors (expMap_mem (n := n) hp hq x.property) t ht; omega
    constructor
    · intro h
      have h' : Refines (x.val.map (expMap p q)) (y.val.map (expMap p q)) := h
      have h2 := refines_map_expMap q p hy0 h'
      rwa [expMap_expMap hp hq x.property, expMap_expMap hp hq y.property] at h2
    · intro h
      exact refines_map_expMap p q hx0 h

/-- Rigidity transfers along order isomorphisms. -/
theorem rigid_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    (h : ∀ φ : β ≃o β, φ = OrderIso.refl β) (ψ : α ≃o α) : ψ = OrderIso.refl α := by
  have h1 := h (e.symm.trans (ψ.trans e))
  ext x
  have h2 := congrArg (fun φ : β ≃o β => φ (e x)) h1
  simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply, OrderIso.refl_apply] at h2
  exact e.injective h2

/-- **The base case `V_(6)` for every prime**: the factorizations of `p ^ 6` have only the
identity automorphism (`aut64_eq_refl` transported by `powOrderIso`). -/
theorem aut_pow_six_eq_refl {p : ℕ} (hp : p.Prime) (ψ : Factorization (p ^ 6) ≃o Factorization (p ^ 6)) :
    ψ = OrderIso.refl _ :=
  rigid_of_orderIso (powOrderIso hp Nat.prime_two 6) aut64_eq_refl ψ

/-! ### Covers, hooks and the coatom `{p, p ^ (n - 1)}`

A different proof from the paper's Theorem 5.2 (which compares the numbers `X` of elements in
four parts of an interval with `p_3(n - 1)`). Here, in the language of partitions of the
exponent `n`:
* the *hooks* `h_k = {k, 1^(n-k)}` are fixed one by one, starting from the bottom `h_1`:
  the upper covers of `h_k` are `h_(k+1)` and `g_k = {k, 2, 1^(n-k-2)}`, and `h_(k+1)` has at
  most two upper covers while `g_k` (`k ≥ 2`) has three, so an automorphism fixing `h_k` fixes
  `h_(k+1)` (`hook_step`, up to `h_(n-2)`);
* hence it permutes the two upper covers `c_1 = h_(n-1) = {n-1, 1}` and `c_2 = {n-2, 2}` of
  `h_(n-2)`; for `n ≥ 8` every element with `⌊n/2⌋` parts lies below `c_2`, while the element
  `{2, …, 2}` (or `{3, 2, …, 2}`) with `⌊n/2⌋` parts does not lie below `c_1`; so `c_1` is fixed
  (`fix_coatom_one`). -/

/-- `y` covers `x`: `x ≤ y` with exactly one factor fewer. -/
def Cov {m : ℕ} (x y : Factorization m) : Prop := x ≤ y ∧ y.val.card + 1 = x.val.card

theorem cov_map {m : ℕ} (ψ : Factorization m ≃o Factorization m) {x y : Factorization m}
    (h : Cov x y) : Cov (ψ x) (ψ y) :=
  ⟨ψ.monotone h.1, by rw [orderIso_card, orderIso_card]; exact h.2⟩

theorem merge_of_cov {m : ℕ} {x y : Factorization m} (h : Cov x y) :
    ElementaryMerge x.val y.val := by
  obtain ⟨hle, hc⟩ := h
  have hne : x.val ≠ y.val := fun e => by rw [e] at hc; omega
  obtain ⟨z, hz, hzy⟩ := strict_refines_pair y.property hne hle
  obtain ⟨-, hzc, -⟩ := pair_merge_properties x.property hz
  have hzy' : z = y.val := (refines_card y.property hzy).2 (by omega)
  rw [← hzy']
  exact mem_pairMerges_iff.mp hz

theorem cov_of_merge {m : ℕ} {x y : Factorization m} (h : ElementaryMerge x.val y.val) :
    Cov x y := by
  obtain ⟨-, hc, hr⟩ := pair_merge_properties x.property (mem_pairMerges_iff.mpr h)
  exact ⟨hr, hc⟩

theorem replicate_eq_cons {r d b : ℕ} {X : Multiset ℕ} (h : Multiset.replicate r d = b ::ₘ X) :
    b = d ∧ 1 ≤ r ∧ X = Multiset.replicate (r - 1) d := by
  have hb : b ∈ Multiset.replicate r d := by rw [h]; exact Multiset.mem_cons_self b X
  have hbd := Multiset.eq_of_mem_replicate hb
  subst hbd
  cases r with
  | zero => simp at h
  | succ r =>
    rw [Multiset.replicate_succ] at h
    exact ⟨rfl, by omega, by simpa using ((Multiset.cons_inj_right b).mp h).symm⟩

/-- The elementary merges of `c :: d^r`. -/
theorem merge_cons_replicate {c d r a b : ℕ} {s : Multiset ℕ}
    (h : c ::ₘ Multiset.replicate r d = a ::ₘ b ::ₘ s) :
    (a * b) ::ₘ s = (c * d) ::ₘ Multiset.replicate (r - 1) d ∨
      ((a * b) ::ₘ s = (d * d) ::ₘ c ::ₘ Multiset.replicate (r - 2) d ∧ 2 ≤ r) := by
  rcases Multiset.cons_eq_cons.mp h with ⟨hca, hR⟩ | ⟨-, cs, hR, hs⟩
  · obtain ⟨hb, -, hs⟩ := replicate_eq_cons hR
    left
    rw [← hca, hb, hs]
  · obtain ⟨ha, hr1, hcs⟩ := replicate_eq_cons hR
    rw [hcs] at hs
    rcases Multiset.cons_eq_cons.mp hs with ⟨hbc, hs'⟩ | ⟨-, cs', hs', hR'⟩
    · left
      rw [ha, hbc, hs', mul_comm]
    · obtain ⟨hb, hr2, hcs'⟩ := replicate_eq_cons hR'
      right
      have e : r - 1 - 1 = r - 2 := by omega
      refine ⟨?_, by omega⟩
      rw [ha, hb, hs', hcs', e]

/-- The hook `{p^k, p, …, p}` (exponent partition `{k, 1^(n-k)}`). -/
def hookM (p n k : ℕ) : Multiset ℕ := p ^ k ::ₘ Multiset.replicate (n - k) p

/-- `{p^k, p^2, p, …, p}` (exponent partition `{k, 2, 1^(n-k-2)}`). -/
def gM (p n k : ℕ) : Multiset ℕ := p ^ k ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - k - 2) p

theorem two_le_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : 2 ≤ p ^ e :=
  le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he)

theorem hookM_mem {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkn : k ≤ n) :
    hookM p n k ∈ factorizations (p ^ n) := by
  apply mem_factorizations_iff.mpr
  constructor
  · rw [hookM, Multiset.prod_cons, Multiset.prod_replicate, ← pow_add, Nat.add_sub_cancel' hkn]
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | h
    · exact two_le_pow hp hk
    · rw [Multiset.eq_of_mem_replicate h]; exact hp.two_le

theorem gM_mem {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    gM p n k ∈ factorizations (p ^ n) := by
  apply mem_factorizations_iff.mpr
  constructor
  · rw [gM, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_replicate, ← pow_add,
      ← pow_add]
    congr 1
    omega
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | h
    · exact two_le_pow hp hk
    rcases Multiset.mem_cons.mp h with rfl | h
    · exact two_le_pow hp (by omega)
    · rw [Multiset.eq_of_mem_replicate h]; exact hp.two_le

/-- The hook `h_k` as a factorization of `p ^ n`. -/
def hookF {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : Factorization (p ^ n) :=
  ⟨hookM p n k, hookM_mem hp hk hkn⟩

/-- `g_k` as a factorization of `p ^ n`. -/
def gF {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) : Factorization (p ^ n) :=
  ⟨gM p n k, gM_mem hp hk hkn⟩

/-- The upper covers of a hook `h_k` are `h_(k+1)` and `g_k`. -/
theorem hook_cover {p n k : ℕ} {x y : Factorization (p ^ n)} (hx : x.val = hookM p n k)
    (h : Cov x y) : y.val = hookM p n (k + 1) ∨ y.val = gM p n k := by
  obtain ⟨a, b, s, hxs, hys⟩ := merge_of_cov h
  rw [hx, hookM] at hxs
  rcases merge_cons_replicate hxs with h1 | ⟨h2, -⟩
  · left
    rw [hys, h1, hookM, pow_succ, Nat.sub_sub]
  · right
    rw [hys, h2, gM, sq]
    exact Multiset.cons_swap _ _ _

theorem hook_cov_succ {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Cov (hookF hp n k hk (by omega)) (hookF hp n (k + 1) (by omega) hkn) := by
  apply cov_of_merge
  refine ⟨p ^ k, p, Multiset.replicate (n - k - 1) p, ?_, ?_⟩
  · show p ^ k ::ₘ Multiset.replicate (n - k) p = _
    rw [show n - k = (n - k - 1) + 1 by omega, Multiset.replicate_succ]
    rfl
  · show p ^ (k + 1) ::ₘ Multiset.replicate (n - (k + 1)) p = _
    rw [pow_succ, Nat.sub_sub]

theorem pow_inj {p a b : ℕ} (hp : p.Prime) (h : p ^ a = p ^ b) : a = b :=
  Nat.pow_right_injective hp.two_le h

theorem pow_mem_cons {p e a : ℕ} (hp : p.Prime) {s : Multiset ℕ} (h : p ^ e ∈ p ^ a ::ₘ s) :
    e = a ∨ p ^ e ∈ s := by
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inl (pow_inj hp h)
  · exact Or.inr h

theorem pow_mem_replicate {p e r : ℕ} (hp : p.Prime) (h : p ^ e ∈ Multiset.replicate r p) :
    e = 1 := pow_inj hp ((Multiset.eq_of_mem_replicate h).trans (pow_one p).symm)

/-- One step of the hook chain: an automorphism fixing `h_k` fixes `h_(k+1)` (`k + 3 ≤ n`,
`n ≥ 6`). -/
theorem hook_step {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkn : k + 3 ≤ n) (hn : 6 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n))
    (hfix : ψ (hookF hp n k hk (by omega)) = hookF hp n k hk (by omega)) :
    ψ (hookF hp n (k + 1) (by omega) (by omega)) = hookF hp n (k + 1) (by omega) (by omega) := by
  have hc' := cov_map ψ (hook_cov_succ hp hk (n := n) (by omega))
  rw [hfix] at hc'
  rcases hook_cover rfl hc' with h | h
  · exact Subtype.ext h
  by_cases hk1 : k = 1
  · subst hk1
    apply Subtype.ext
    rw [h]
    show p ^ 1 ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - 1 - 2) p =
      p ^ (1 + 1) ::ₘ Multiset.replicate (n - (1 + 1)) p
    rw [pow_one, show n - (1 + 1) = (n - 1 - 2) + 1 by omega, Multiset.replicate_succ]
    exact Multiset.cons_swap _ _ _
  exfalso
  set H := hookF hp n (k + 1) (by omega) (by omega) with hH
  have hψH : ψ H = gF hp n k hk (by omega) := Subtype.ext h
  have hsH : ψ.symm (gF hp n k hk (by omega)) = H := by rw [← hψH, OrderIso.symm_apply_apply]
  -- the three upper covers of `g_k`
  have hg : gM p n k = p ^ k ::ₘ p ^ 2 ::ₘ p ::ₘ Multiset.replicate (n - k - 3) p := by
    rw [gM, show n - k - 2 = (n - k - 3) + 1 by omega, Multiset.replicate_succ]
  let u1 : Factorization (p ^ n) := hookF hp n (k + 2) (by omega) (by omega)
  let u2 : Factorization (p ^ n) := gF hp n (k + 1) (by omega) (by omega)
  have c1 : Cov (gF hp n k hk (by omega)) u1 := by
    apply cov_of_merge
    refine ⟨p ^ k, p ^ 2, Multiset.replicate (n - k - 2) p, rfl, ?_⟩
    show p ^ (k + 2) ::ₘ Multiset.replicate (n - (k + 2)) p = _
    rw [pow_add, Nat.sub_sub]
  have c2 : Cov (gF hp n k hk (by omega)) u2 := by
    apply cov_of_merge
    refine ⟨p ^ k, p, p ^ 2 ::ₘ Multiset.replicate (n - k - 3) p, ?_, ?_⟩
    · show gM p n k = _
      rw [hg, Multiset.cons_swap (p ^ 2) p]
    · show p ^ (k + 1) ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - (k + 1) - 2) p = _
      rw [pow_succ, show n - (k + 1) - 2 = n - k - 3 by omega]
  -- the third cover, and its distinctness
  obtain ⟨u3, c3, h31, h32⟩ : ∃ u3 : Factorization (p ^ n), Cov (gF hp n k hk (by omega)) u3 ∧
      u3 ≠ u1 ∧ u3 ≠ u2 := by
    by_cases hk4 : k + 4 ≤ n
    · have hmem : (p ^ 2 ::ₘ p ^ k ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - k - 4) p) ∈
          factorizations (p ^ n) := by
        apply mem_factorizations_iff.mpr
        constructor
        · rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_replicate,
            ← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
        · intro t ht
          rcases Multiset.mem_cons.mp ht with rfl | ht
          · exact two_le_pow hp (by omega)
          rcases Multiset.mem_cons.mp ht with rfl | ht
          · exact two_le_pow hp hk
          rcases Multiset.mem_cons.mp ht with rfl | ht
          · exact two_le_pow hp (by omega)
          · rw [Multiset.eq_of_mem_replicate ht]; exact hp.two_le
      refine ⟨⟨_, hmem⟩, ?_, ?_, ?_⟩
      · apply cov_of_merge
        refine ⟨p, p, p ^ k ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - k - 4) p, ?_, ?_⟩
        · show gM p n k = _
          rw [hg, show n - k - 3 = (n - k - 4) + 1 by omega, Multiset.replicate_succ]
          simp only [← Multiset.singleton_add]
          abel
        · exact congrArg (fun t => t ::ₘ (p ^ k ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - k - 4) p))
            (sq p)
      · intro he
        have hm : p ^ (k + 2) ∈ (p ^ 2 ::ₘ p ^ k ::ₘ p ^ 2 ::ₘ
            Multiset.replicate (n - k - 4) p) := by
          have hv := congrArg Subtype.val he
          have hu : p ^ (k + 2) ∈ u1.val := by
            show p ^ (k + 2) ∈ p ^ (k + 2) ::ₘ Multiset.replicate (n - (k + 2)) p
            exact Multiset.mem_cons_self _ _
          rw [← hv] at hu; exact hu
        rcases pow_mem_cons hp hm with h | hm; · omega
        rcases pow_mem_cons hp hm with h | hm; · omega
        rcases pow_mem_cons hp hm with h | hm; · omega
        have := pow_mem_replicate hp hm; omega
      · intro he
        have hm : p ^ (k + 1) ∈ (p ^ 2 ::ₘ p ^ k ::ₘ p ^ 2 ::ₘ
            Multiset.replicate (n - k - 4) p) := by
          have hv := congrArg Subtype.val he
          have hu : p ^ (k + 1) ∈ u2.val := by
            show p ^ (k + 1) ∈ p ^ (k + 1) ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - (k + 1) - 2) p
            exact Multiset.mem_cons_self _ _
          rw [← hv] at hu; exact hu
        rcases pow_mem_cons hp hm with h | hm; · omega
        rcases pow_mem_cons hp hm with h | hm; · omega
        rcases pow_mem_cons hp hm with h | hm; · omega
        have := pow_mem_replicate hp hm; omega
    · have hk3 : 3 ≤ k := by omega
      have hmem : (p ^ 3 ::ₘ p ^ k ::ₘ Multiset.replicate (n - k - 3) p) ∈
          factorizations (p ^ n) := by
        apply mem_factorizations_iff.mpr
        constructor
        · rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_replicate,
            ← pow_add, ← pow_add]
          congr 1
          omega
        · intro t ht
          rcases Multiset.mem_cons.mp ht with rfl | ht
          · exact two_le_pow hp (by omega)
          rcases Multiset.mem_cons.mp ht with rfl | ht
          · exact two_le_pow hp hk
          · rw [Multiset.eq_of_mem_replicate ht]; exact hp.two_le
      refine ⟨⟨_, hmem⟩, ?_, ?_, ?_⟩
      · apply cov_of_merge
        refine ⟨p ^ 2, p, p ^ k ::ₘ Multiset.replicate (n - k - 3) p, ?_, ?_⟩
        · show gM p n k = _
          rw [hg]
          simp only [← Multiset.singleton_add]
          abel
        · show _ = (p ^ 2 * p) ::ₘ _
          rw [← pow_succ]
      · intro he
        have hm : p ^ (k + 2) ∈ (p ^ 3 ::ₘ p ^ k ::ₘ Multiset.replicate (n - k - 3) p) := by
          have hv := congrArg Subtype.val he
          have hu : p ^ (k + 2) ∈ u1.val := by
            show p ^ (k + 2) ∈ p ^ (k + 2) ::ₘ Multiset.replicate (n - (k + 2)) p
            exact Multiset.mem_cons_self _ _
          rw [← hv] at hu; exact hu
        rcases pow_mem_cons hp hm with h | hm; · omega
        rcases pow_mem_cons hp hm with h | hm; · omega
        have := pow_mem_replicate hp hm; omega
      · intro he
        have hm : p ^ (k + 1) ∈ (p ^ 3 ::ₘ p ^ k ::ₘ Multiset.replicate (n - k - 3) p) := by
          have hv := congrArg Subtype.val he
          have hu : p ^ (k + 1) ∈ u2.val := by
            show p ^ (k + 1) ∈ p ^ (k + 1) ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - (k + 1) - 2) p
            exact Multiset.mem_cons_self _ _
          rw [← hv] at hu; exact hu
        rcases pow_mem_cons hp hm with h | hm; · omega
        rcases pow_mem_cons hp hm with h | hm; · omega
        have := pow_mem_replicate hp hm; omega
  have h12 : u1 ≠ u2 := by
    intro he
    have hm : p ^ (k + 2) ∈ gM p n (k + 1) := by
      have hv := congrArg Subtype.val he
      have hu : p ^ (k + 2) ∈ u1.val := by
            show p ^ (k + 2) ∈ p ^ (k + 2) ::ₘ Multiset.replicate (n - (k + 2)) p
            exact Multiset.mem_cons_self _ _
      rw [hv] at hu; exact hu
    rcases pow_mem_cons hp hm with h | hm; · omega
    rcases pow_mem_cons hp hm with h | hm; · omega
    have := pow_mem_replicate hp hm; omega
  -- pull the three covers back to covers of `H = h_(k+1)`
  have back : ∀ u, Cov (gF hp n k hk (by omega)) u →
      (ψ.symm u).val = hookM p n (k + 2) ∨ (ψ.symm u).val = gM p n (k + 1) := by
    intro u hu
    have := cov_map ψ.symm hu
    rw [hsH] at this
    exact hook_cover rfl this
  have e1 := back u1 c1
  have e2 := back u2 c2
  have e3 := back u3 c3
  have i12 : (ψ.symm u1).val ≠ (ψ.symm u2).val := fun e => h12 (ψ.symm.injective (Subtype.ext e))
  have i13 : (ψ.symm u3).val ≠ (ψ.symm u1).val := fun e => h31 (ψ.symm.injective (Subtype.ext e))
  have i23 : (ψ.symm u3).val ≠ (ψ.symm u2).val := fun e => h32 (ψ.symm.injective (Subtype.ext e))
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
  all_goals first
    | exact i12 (e1.trans e2.symm)
    | exact i13 (e3.trans e1.symm)
    | exact i23 (e3.trans e2.symm)

/-- The bottom `h_1 = {p, …, p}` lies below every factorization of `p ^ n`. -/
theorem hook_one_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (x : Factorization (p ^ n)) :
    hookF hp n 1 le_rfl hn ≤ x := by
  have hb : Refines ((Nat.primeFactorsList (p ^ n) : List ℕ) : Multiset ℕ) x.val :=
    factorizationBottom_le (pow_pos hp.pos n) x
  rw [hp.primeFactorsList_pow, Multiset.coe_replicate] at hb
  show Refines (hookM p n 1) x.val
  rw [hookM, pow_one, ← Multiset.replicate_succ, show n - 1 + 1 = n by omega]
  exact hb

/-- **The hook chain.** For `n ≥ 6`, every automorphism of the factorizations of `p ^ n` fixes
every hook `h_k = {p^k, p, …, p}` with `1 ≤ k ≤ n - 2`. -/
theorem hook_fixed {p n : ℕ} (hp : p.Prime) (hn : 6 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) :
    ∀ k (hk : 1 ≤ k) (hkn : k + 2 ≤ n),
      ψ (hookF hp n k hk (by omega)) = hookF hp n k hk (by omega) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    apply le_antisymm
    · have h := ψ.monotone (hook_one_le hp (by omega) (ψ.symm (hookF hp n 1 le_rfl (by omega))))
      rwa [OrderIso.apply_symm_apply] at h
    · exact hook_one_le hp (by omega) _
  | succ k hk ih =>
    intro hkn
    exact hook_step hp hk (by omega) hn ψ (ih (by omega))

/-- The element `{p^2, …, p^2}` (or `{p^3, p^2, …, p^2}`) with `⌊n/2⌋` factors and no factor
`p`. -/
def zM (p n : ℕ) : Multiset ℕ :=
  p ^ (n - 2 * (n / 2 - 1)) ::ₘ Multiset.replicate (n / 2 - 1) (p ^ 2)

theorem zM_mem {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) : zM p n ∈ factorizations (p ^ n) := by
  apply mem_factorizations_iff.mpr
  constructor
  · rw [zM, Multiset.prod_cons, Multiset.prod_replicate, ← pow_mul, ← pow_add]
    congr 1
    omega
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | h
    · exact two_le_pow hp (by omega)
    · rw [Multiset.eq_of_mem_replicate h]; exact two_le_pow hp (by omega)

/-- For `n ≥ 8`, every factorization of `p ^ n` with `⌊n/2⌋` factors lies below
`c_2 = {p^(n-2), p^2}`. -/
theorem le_c2_of_card {p n : ℕ} (hp : p.Prime) (hn : 8 ≤ n) (x : Factorization (p ^ n))
    (hc : x.val.card = n / 2) : Refines x.val (gM p n (n - 2)) := by
  have hg : gM p n (n - 2) = {p ^ 2} + {p ^ (n - 2)} := by
    rw [gM, show n - (n - 2) - 2 = 0 by omega, Multiset.replicate_zero, Multiset.singleton_add]
    exact Multiset.cons_swap _ _ _
  have hprod := factorization_prod x.property
  have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
  by_cases hsq : p ^ 2 ∈ x.val
  · obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hsq
    have hsp : s.prod = p ^ (n - 2) := by
      rw [hs, Multiset.prod_cons] at hprod
      have h' : p ^ 2 * s.prod = p ^ 2 * p ^ (n - 2) := by
        rw [hprod, ← pow_add]; congr 1; omega
      exact Nat.eq_of_mul_eq_mul_left hpos h'
    rw [hg, hs, ← Multiset.singleton_add]
    apply refines_add (refines_refl _)
    simpa [hsp] using refines_singleton s
  by_cases hpp : 2 ≤ x.val.count p
  · have hp1 : p ∈ x.val := Multiset.count_pos.mp (by omega)
    obtain ⟨s1, hs1⟩ := Multiset.exists_cons_of_mem hp1
    have hp2 : p ∈ s1 := by
      have := Multiset.count_cons_self p s1
      rw [← hs1] at this
      exact Multiset.count_pos.mp (by omega)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hp2
    rw [hs] at hs1
    have hsp : s.prod = p ^ (n - 2) := by
      rw [hs1, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc, ← sq] at hprod
      have h' : p ^ 2 * s.prod = p ^ 2 * p ^ (n - 2) := by
        rw [hprod, ← pow_add]; congr 1; omega
      exact Nat.eq_of_mul_eq_mul_left hpos h'
    rw [hg, hs1]
    have e : p ::ₘ p ::ₘ s = ({p, p} : Multiset ℕ) + s := by simp
    rw [e]
    apply refines_add
    · simpa [sq] using refines_singleton ({p, p} : Multiset ℕ)
    · simpa [hsp] using refines_singleton s
  exfalso
  set R := x.val.filter (fun t => ¬ t = p) with hRdef
  have hsplit : Multiset.filter (fun t => t = p) x.val + R = x.val := Multiset.filter_add_not _ _
  have hfp : Multiset.filter (fun t => t = p) x.val = Multiset.replicate (x.val.count p) p :=
    Multiset.filter_eq' x.val p
  have hR3 : ∀ t ∈ R, p ^ 3 ≤ t := by
    intro t ht
    obtain ⟨htx, htp⟩ := Multiset.mem_filter.mp ht
    obtain ⟨e, he, rfl⟩ := factor_eq_pow hp x.property htx
    have he1 : e ≠ 1 := fun h => htp (by rw [h, pow_one])
    have he2 : e ≠ 2 := fun h => hsq (h ▸ htx)
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hRprod : (p ^ 3) ^ R.card ≤ R.prod := Multiset.pow_card_le_prod hR3
  have hcardR : x.val.count p + R.card = n / 2 := by
    have := congrArg Multiset.card hsplit
    rw [Multiset.card_add, hfp, Multiset.card_replicate] at this
    omega
  have hprod2 : p ^ (x.val.count p) * R.prod = p ^ n := by
    have h' : (Multiset.filter (fun t => t = p) x.val + R).prod = x.val.prod := by rw [hsplit]
    rw [Multiset.prod_add, hfp, Multiset.prod_replicate] at h'
    exact h'.trans hprod
  have hle : p ^ (x.val.count p + 3 * R.card) ≤ p ^ n :=
    calc p ^ (x.val.count p + 3 * R.card) = p ^ (x.val.count p) * (p ^ 3) ^ R.card := by
          rw [pow_add, pow_mul]
      _ ≤ p ^ (x.val.count p) * R.prod := Nat.mul_le_mul_left _ hRprod
      _ = p ^ n := hprod2
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  omega

/-- **The paper's Theorem 5.2 for one colour, `n ≥ 8` (different proof).** Every automorphism
of the factorizations of `p ^ n` fixes the singleton coatom `c_1 = {p^(n-1), p}`. -/
theorem fix_coatom_one {p n : ℕ} (hp : p.Prime) (hn : 8 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) :
    ψ (hookF hp n (n - 1) (by omega) (by omega)) = hookF hp n (n - 1) (by omega) (by omega) := by
  have hfix := hook_fixed hp (by omega) ψ (n - 2) (by omega) (by omega)
  have hcov := hook_cov_succ hp (n := n) (k := n - 2) (by omega) (by omega)
  have e : n - 2 + 1 = n - 1 := by omega
  have hEq : hookF hp n (n - 2 + 1) (by omega) (by omega) = hookF hp n (n - 1) (by omega) (by omega) := by
    apply Subtype.ext
    show hookM p n (n - 2 + 1) = hookM p n (n - 1)
    rw [e]
  have hc' := cov_map ψ hcov
  rw [hfix, hEq] at hc'
  rcases hook_cover rfl hc' with h | h
  · apply Subtype.ext
    rw [h, e]
    rfl
  exfalso
  -- `ψ c_1 = c_2`
  have hzmem := zM_mem hp (n := n) (by omega)
  let z : Factorization (p ^ n) := ⟨zM p n, hzmem⟩
  have hzc : (ψ z).val.card = n / 2 := by
    rw [orderIso_card]
    show (zM p n).card = n / 2
    rw [zM, Multiset.card_cons, Multiset.card_replicate]
    omega
  have h1 : ψ z ≤ ψ (hookF hp n (n - 1) (by omega) (by omega)) := by
    show Refines (ψ z).val (ψ (hookF hp n (n - 1) (by omega) (by omega))).val
    rw [h]
    exact le_c2_of_card hp hn (ψ z) hzc
  have h2 : z ≤ hookF hp n (n - 1) (by omega) (by omega) := ψ.le_iff_le.mp h1
  have hpz : p ∈ zM p n := by
    refine prime_mem_of_refines hp (factorization_factors hzmem) h2 ?_
    show p ∈ hookM p n (n - 1)
    rw [hookM, show n - (n - 1) = 0 + 1 by omega, Multiset.replicate_succ]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hpz' : p ^ 1 ∈ p ^ (n - 2 * (n / 2 - 1)) ::ₘ Multiset.replicate (n / 2 - 1) (p ^ 2) := by
    rw [pow_one]; exact hpz
  rcases pow_mem_cons hp hpz' with h | h
  · omega
  · have := Multiset.eq_of_mem_replicate h
    have := pow_inj hp this
    omega

/-! ### The induction, and the case `n = 7` -/

/-- The singleton coatom `{p, p^(k+1) / p}` is the hook `h_k = {p^k, p}`. -/
theorem singletonCoatom_eq_hook {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpn : p ∣ p ^ (k + 1))
    (h1 : 1 < p ^ (k + 1) / p) :
    singletonCoatom hp hpn h1 = hookF hp (k + 1) k hk (by omega) := by
  apply Subtype.ext
  show ({p, p ^ (k + 1) / p} : Multiset ℕ) = p ^ k ::ₘ Multiset.replicate (k + 1 - k) p
  rw [pow_succ, Nat.mul_div_cancel _ hp.pos, show k + 1 - k = 1 by omega, Multiset.insert_eq_cons,
    Multiset.replicate_one]
  exact Multiset.cons_swap _ _ _

/-- **The induction step for one colour, `n ≥ 8`.** If the factorizations of `p ^ k` (`k ≥ 7`)
have only the identity automorphism, so do those of `p ^ (k + 1)` (`fix_coatom_one` and
`one_colour_step`). -/
theorem rigid_succ {p k : ℕ} (hp : p.Prime) (hk : 7 ≤ k)
    (hrig : ∀ φ : Factorization (p ^ k) ≃o Factorization (p ^ k), φ = OrderIso.refl _)
    (ψ : Factorization (p ^ (k + 1)) ≃o Factorization (p ^ (k + 1))) : ψ = OrderIso.refl _ := by
  refine one_colour_step hp ψ (fun hpn h1 => ?_) hrig
  rw [singletonCoatom_eq_hook hp (by omega) hpn h1]
  exact fix_coatom_one hp (n := k + 1) (by omega) ψ

/-- **Conditional one-colour theorem.** If the factorizations of `p ^ 7` have only the identity
automorphism, so do those of `p ^ n` for every `n ≥ 7`. -/
theorem rigid_of_seven {p : ℕ} (hp : p.Prime)
    (h7 : ∀ φ : Factorization (p ^ 7) ≃o Factorization (p ^ 7), φ = OrderIso.refl _) :
    ∀ n, 7 ≤ n → ∀ ψ : Factorization (p ^ n) ≃o Factorization (p ^ n), ψ = OrderIso.refl _ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h7
  | succ k hk ih => exact rigid_succ hp hk ih

/-- An automorphism fixing `h_k` and `h_(k+1)` fixes `g_k` (`k ≥ 2`). -/
theorem g_fixed {p n k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n))
    (h1 : ψ (hookF hp n k (by omega) (by omega)) = hookF hp n k (by omega) (by omega))
    (h2 : ψ (hookF hp n (k + 1) (by omega) (by omega)) = hookF hp n (k + 1) (by omega) (by omega)) :
    ψ (gF hp n k (by omega) hkn) = gF hp n k (by omega) hkn := by
  have hcov : Cov (hookF hp n k (by omega) (by omega)) (gF hp n k (by omega) hkn) := by
    apply cov_of_merge
    refine ⟨p, p, p ^ k ::ₘ Multiset.replicate (n - k - 2) p, ?_, ?_⟩
    · show p ^ k ::ₘ Multiset.replicate (n - k) p = _
      rw [show n - k = (n - k - 2) + 1 + 1 by omega, Multiset.replicate_succ,
        Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]
      abel
    · show p ^ k ::ₘ p ^ 2 ::ₘ Multiset.replicate (n - k - 2) p = _
      rw [sq]
      exact Multiset.cons_swap _ _ _
  have hc' := cov_map ψ hcov
  rw [h1] at hc'
  rcases hook_cover rfl hc' with h | h
  · exfalso
    have he : ψ (gF hp n k (by omega) hkn) = ψ (hookF hp n (k + 1) (by omega) (by omega)) := by
      rw [h2]; exact Subtype.ext h
    have hv : gM p n k = hookM p n (k + 1) := congrArg Subtype.val (ψ.injective he)
    have hm : p ^ (k + 1) ∈ gM p n k := by
      rw [hv]; exact Multiset.mem_cons_self _ _
    rcases pow_mem_cons hp hm with h | hm; · omega
    rcases pow_mem_cons hp hm with h | hm; · omega
    have := pow_mem_replicate hp hm; omega
  · exact Subtype.ext h

theorem facts7A : ∀ y ∈ coarseL [4, 4, 2, 2, 2], y.length = 4 →
    (y : Multiset ℕ) = (([4, 4, 4, 2] : List ℕ) : Multiset ℕ) ∨
    (y : Multiset ℕ) = (([8, 4, 2, 2] : List ℕ) : Multiset ℕ) ∨
    (y : Multiset ℕ) = (([16, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  decide

theorem facts7B : ∀ y ∈ coarseL [4, 4, 4, 2], y.length = 3 →
    (y : Multiset ℕ) = (([16, 4, 2] : List ℕ) : Multiset ℕ) ∨
    (y : Multiset ℕ) = (([8, 4, 4] : List ℕ) : Multiset ℕ) := by
  decide

/-- The case `n = 7` of `fix_coatom_one` (where the counting argument for `n ≥ 8` does not
apply), for `p = 2`: an automorphism of the factorizations of `2^7` fixes `{2^6, 2}`. Besides
the hook chain it uses `{4,4,4,2}` (covers `g_2`), `{8,4,4}` (covers it), which lies below
`c_2 = {32, 4}` but not below `c_1 = {64, 2}`; the finite checks are by `decide`. -/
theorem fix_coatom_one_seven (ψ : Factorization (2 ^ (6 + 1)) ≃o Factorization (2 ^ (6 + 1))) :
    ψ (hookF Nat.prime_two (6 + 1) 6 (by norm_num) (by norm_num)) =
      hookF Nat.prime_two (6 + 1) 6 (by norm_num) (by norm_num) := by
  have hp := Nat.prime_two
  have hh := hook_fixed hp (n := 6 + 1) (by norm_num) ψ
  have h2 := hh 2 (by norm_num) (by norm_num)
  have h3 := hh 3 (by norm_num) (by norm_num)
  have h4 := hh 4 (by norm_num) (by norm_num)
  have h5 := hh 5 (by norm_num) (by norm_num)
  have g2 := g_fixed hp (n := 6 + 1) (k := 2) (by norm_num) (by norm_num) ψ h2 h3
  have g3 := g_fixed hp (n := 6 + 1) (k := 3) (by norm_num) (by norm_num) ψ h3 h4
  have g4 := g_fixed hp (n := 6 + 1) (k := 4) (by norm_num) (by norm_num) ψ h4 h5
  have vg2 : gM 2 (6 + 1) 2 = (([4, 4, 2, 2, 2] : List ℕ) : Multiset ℕ) := by decide
  have vg3 : gM 2 (6 + 1) 3 = (([8, 4, 2, 2] : List ℕ) : Multiset ℕ) := by decide
  have vg4 : gM 2 (6 + 1) 4 = (([16, 4, 2] : List ℕ) : Multiset ℕ) := by decide
  have vh4 : hookM 2 (6 + 1) 4 = (([16, 2, 2, 2] : List ℕ) : Multiset ℕ) := by decide
  have vc1 : hookM 2 (6 + 1) 6 = (([64, 2] : List ℕ) : Multiset ℕ) := by decide
  have vc2 : gM 2 (6 + 1) 5 = (([32, 4] : List ℕ) : Multiset ℕ) := by decide
  let W : Factorization (2 ^ (6 + 1)) := facOfList [4, 4, 4, 2] (by norm_num) (by decide)
  let X : Factorization (2 ^ (6 + 1)) := facOfList [8, 4, 4] (by norm_num) (by decide)
  have no1 : ∀ z : Factorization (2 ^ (6 + 1)), 1 ∉ z.val := fun z h => by
    have := factorization_factors z.property 1 h; omega
  -- step A: `ψ W = W`
  have cW : Cov (gF hp (6 + 1) 2 (by norm_num) (by norm_num)) W := by
    refine ⟨?_, ?_⟩
    · show Refines (gM 2 (6 + 1) 2) (([4, 4, 4, 2] : List ℕ) : Multiset ℕ)
      rw [vg2]
      exact (refines_coe_iff _ _ (by decide) (by decide)).mpr (by decide)
    · show (([4, 4, 4, 2] : List ℕ) : Multiset ℕ).card + 1 = (gM 2 (6 + 1) 2).card
      rw [vg2]; rfl
  have hA := cov_map ψ cW
  rw [g2] at hA
  have hWfix : ψ W = W := by
    have href : Refines (([4, 4, 2, 2, 2] : List ℕ) : Multiset ℕ) (ψ W).val := by
      have := hA.1
      change Refines (gM 2 (6 + 1) 2) (ψ W).val at this
      rwa [vg2] at this
    obtain ⟨y, hy, hyv⟩ := exists_coarseL_of_refines _ (by decide) _ href (no1 _)
    have hlen : y.length = 4 := by
      have := congrArg Multiset.card hyv
      rw [orderIso_card] at this
      simp only [Multiset.coe_card] at this
      rw [this]; rfl
    rcases facts7A y hy hlen with e | e | e
    · exact Subtype.ext (hyv.symm.trans e)
    · exfalso
      have he : ψ W = ψ (gF hp (6 + 1) 3 (by norm_num) (by norm_num)) := by
        rw [g3]; apply Subtype.ext; rw [← hyv, e]; exact vg3.symm
      have := congrArg Subtype.val (ψ.injective he)
      change (([4, 4, 4, 2] : List ℕ) : Multiset ℕ) = gM 2 (6 + 1) 3 at this
      rw [vg3] at this
      exact absurd this (by decide)
    · exfalso
      have he : ψ W = ψ (hookF hp (6 + 1) 4 (by norm_num) (by norm_num)) := by
        rw [h4]; apply Subtype.ext; rw [← hyv, e]; exact vh4.symm
      have := congrArg Subtype.val (ψ.injective he)
      change (([4, 4, 4, 2] : List ℕ) : Multiset ℕ) = hookM 2 (6 + 1) 4 at this
      rw [vh4] at this
      exact absurd this (by decide)
  -- step B: `ψ X = X`
  have cX : Cov W X := by
    refine ⟨?_, rfl⟩
    show Refines (([4, 4, 4, 2] : List ℕ) : Multiset ℕ) (([8, 4, 4] : List ℕ) : Multiset ℕ)
    exact (refines_coe_iff _ _ (by decide) (by decide)).mpr (by decide)
  have hB := cov_map ψ cX
  rw [hWfix] at hB
  have hXfix : ψ X = X := by
    have href : Refines (([4, 4, 4, 2] : List ℕ) : Multiset ℕ) (ψ X).val := hB.1
    obtain ⟨y, hy, hyv⟩ := exists_coarseL_of_refines _ (by decide) _ href (no1 _)
    have hlen : y.length = 3 := by
      have := congrArg Multiset.card hyv
      rw [orderIso_card] at this
      simp only [Multiset.coe_card] at this
      rw [this]; rfl
    rcases facts7B y hy hlen with e | e
    · exfalso
      have he : ψ X = ψ (gF hp (6 + 1) 4 (by norm_num) (by norm_num)) := by
        rw [g4]; apply Subtype.ext; rw [← hyv, e]; exact vg4.symm
      have := congrArg Subtype.val (ψ.injective he)
      change (([8, 4, 4] : List ℕ) : Multiset ℕ) = gM 2 (6 + 1) 4 at this
      rw [vg4] at this
      exact absurd this (by decide)
    · exact Subtype.ext (hyv.symm.trans e)
  -- step C: `ψ c_1 = c_1`
  have hc' := cov_map ψ (hook_cov_succ hp (n := 6 + 1) (k := 5) (by norm_num) (by norm_num))
  rw [h5] at hc'
  rcases hook_cover rfl hc' with h | h
  · exact Subtype.ext h
  exfalso
  have hXc : X ≤ ψ (hookF hp (6 + 1) (5 + 1) (by norm_num) (by norm_num)) := by
    show Refines (([8, 4, 4] : List ℕ) : Multiset ℕ) _
    rw [h, vc2]
    exact (refines_coe_iff _ _ (by decide) (by decide)).mpr (by decide)
  rw [← hXfix] at hXc
  have hXc' := ψ.le_iff_le.mp hXc
  change Refines (([8, 4, 4] : List ℕ) : Multiset ℕ) (hookM 2 (6 + 1) (5 + 1)) at hXc'
  rw [show (5 + 1 : ℕ) = 6 by rfl, vc1] at hXc'
  exact absurd ((refines_coe_iff _ _ (by decide) (by decide)).mp hXc') (by decide)

/-- The factorizations of `2^7` have only the identity automorphism. -/
theorem aut_two_pow_seven (ψ : Factorization (2 ^ (6 + 1)) ≃o Factorization (2 ^ (6 + 1))) :
    ψ = OrderIso.refl _ :=
  aut128_eq_refl_of_fix ψ (fun hpn h1 => by
    rw [singletonCoatom_eq_hook Nat.prime_two (k := 6) (by norm_num) hpn h1]
    exact fix_coatom_one_seven ψ)

/-- The factorizations of `p^7` have only the identity automorphism, for every prime `p`. -/
theorem aut_pow_seven_eq_refl {p : ℕ} (hp : p.Prime)
    (ψ : Factorization (p ^ 7) ≃o Factorization (p ^ 7)) : ψ = OrderIso.refl _ :=
  rigid_of_orderIso (powOrderIso hp Nat.prime_two 7) aut_two_pow_seven ψ

/-- **The paper's Corollary 1.3 for one colour.** For every prime `p` and every `n ≥ 6`, the
only automorphism of the factorization poset of `p ^ n` (the integer partitions of `n` under
merging, the paper's `V_(n)`) is the identity. Proof: base cases `n = 6` (`aut64_eq_refl`) and
`n = 7` (`aut_two_pow_seven`), transported to `p` by `powOrderIso`; induction by
`one_colour_step`, the coatom `{p, p^(n-1)}` being fixed by `fix_coatom_one` (a different proof
from the paper's Theorem 5.2). -/
theorem one_colour_rigid {p n : ℕ} (hp : p.Prime) (hn : 6 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) : ψ = OrderIso.refl _ := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · exact aut_pow_six_eq_refl hp ψ
  · exact rigid_of_seven hp (aut_pow_seven_eq_refl hp) n (by omega) ψ

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.factor_eq_pow
#print axioms OMA.S_oeis_a369713.expMap
#print axioms OMA.S_oeis_a369713.expMap_mul
#print axioms OMA.S_oeis_a369713.expMap_prod
#print axioms OMA.S_oeis_a369713.expMap_pow
#print axioms OMA.S_oeis_a369713.sum_map_map
#print axioms OMA.S_oeis_a369713.refines_map_expMap
#print axioms OMA.S_oeis_a369713.expMap_mem
#print axioms OMA.S_oeis_a369713.expMap_expMap
#print axioms OMA.S_oeis_a369713.powOrderIso
#print axioms OMA.S_oeis_a369713.rigid_of_orderIso
#print axioms OMA.S_oeis_a369713.aut_pow_six_eq_refl
#print axioms OMA.S_oeis_a369713.Cov
#print axioms OMA.S_oeis_a369713.cov_map
#print axioms OMA.S_oeis_a369713.merge_of_cov
#print axioms OMA.S_oeis_a369713.cov_of_merge
#print axioms OMA.S_oeis_a369713.replicate_eq_cons
#print axioms OMA.S_oeis_a369713.merge_cons_replicate
#print axioms OMA.S_oeis_a369713.hookM
#print axioms OMA.S_oeis_a369713.gM
#print axioms OMA.S_oeis_a369713.two_le_pow
#print axioms OMA.S_oeis_a369713.hookM_mem
#print axioms OMA.S_oeis_a369713.gM_mem
#print axioms OMA.S_oeis_a369713.hookF
#print axioms OMA.S_oeis_a369713.gF
#print axioms OMA.S_oeis_a369713.hook_cover
#print axioms OMA.S_oeis_a369713.hook_cov_succ
#print axioms OMA.S_oeis_a369713.pow_inj
#print axioms OMA.S_oeis_a369713.pow_mem_cons
#print axioms OMA.S_oeis_a369713.pow_mem_replicate
#print axioms OMA.S_oeis_a369713.hook_step
#print axioms OMA.S_oeis_a369713.hook_one_le
#print axioms OMA.S_oeis_a369713.hook_fixed
#print axioms OMA.S_oeis_a369713.zM
#print axioms OMA.S_oeis_a369713.zM_mem
#print axioms OMA.S_oeis_a369713.le_c2_of_card
#print axioms OMA.S_oeis_a369713.fix_coatom_one
#print axioms OMA.S_oeis_a369713.singletonCoatom_eq_hook
#print axioms OMA.S_oeis_a369713.rigid_succ
#print axioms OMA.S_oeis_a369713.rigid_of_seven
#print axioms OMA.S_oeis_a369713.g_fixed
#print axioms OMA.S_oeis_a369713.facts7A
#print axioms OMA.S_oeis_a369713.facts7B
#print axioms OMA.S_oeis_a369713.fix_coatom_one_seven
#print axioms OMA.S_oeis_a369713.aut_two_pow_seven
#print axioms OMA.S_oeis_a369713.aut_pow_seven_eq_refl
#print axioms OMA.S_oeis_a369713.one_colour_rigid

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! ## Several colours: automorphisms fixing every singleton coatom

The core of the paper's Theorem 4.2 (Steps 2–3): an automorphism of the factorization poset of
`n` that fixes every singleton coatom `c_q = {q, n / q}` is the identity (`CoreRigid n`).

The paper deduces it from the full theorem for `n / q` (the induction hypothesis H1) together
with faithfulness. Here it is proved by a *different, local* argument that never uses the
full theorem for smaller `n`:
* the induced automorphism `τ_q` of the factorizations of `n / q` (`inducedAut`) fixes every
  singleton coatom `c'_r` of `n / q` with `r ≠ q` (`inducedAut_fix`, Lemma 3.1(c));
* if `q ^ 2 ∣ n`, it also fixes `c'_q`, because `ψ` fixes `x_q = {q, q, n / q^2}`
  (`fix_xq`): `ψ x_q` lies below `c_q`, so it is `{q, a, b}` with `a b = n / q`; if neither
  `a` nor `b` is `q` and `a ≠ b`, the element `{q, a, b}` has three distinct upper covers
  `{qa, b}`, `{a, qb}`, `{q, ab}`, while `x_q` has at most two, `{q^2, n / q^2}` and
  `{q, n / q}` — impossible for an automorphism. The remaining case `n / q = a^2` with
  `a ≠ q` is `fix_xq_bad`, used inside the induction of `coreRigid_all`;
* so `τ_q` fixes every singleton coatom of `n / q`, and `CoreRigid (n / q)` makes it the
  identity; when every `τ_q` is the identity, `ψ` fixes every factorization with a prime
  factor, and Corollary 3.3 (`cor33_aut`) applies (`aut_eq_refl_of_inducedAut_eq_refl`). -/

/-- **The core property** (the paper's Theorem 4.2 after the colour correction): every
automorphism fixing all singleton coatoms `{q, n / q}` is the identity. -/
def CoreRigid (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n,
    (∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      ψ (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1) → ψ = OrderIso.refl _

/-- If every induced automorphism `τ_q` is the identity, so is `ψ` (Lemma 3.1(a) and
Corollary 3.3). -/
theorem aut_eq_refl_of_inducedAut_eq_refl {n : ℕ} (ψ : Factorization n ≃o Factorization n)
    (hfix : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      ψ (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1)
    (hτ : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      inducedAut hq hqn h1 ψ (hfix q hq hqn h1) = OrderIso.refl _) :
    ψ = OrderIso.refl _ := by
  apply cor33_aut ψ
  rintro σ ⟨q, hqσ, hq⟩
  have hqn : q ∣ n := by
    have h := Multiset.dvd_prod hqσ
    rwa [factorization_prod σ.property] at h
  by_cases h1 : 1 < n / q
  · exact fix_below_of_inducedAut_eq_refl hq hqn h1 ψ _ (hτ q hq hqn h1) σ
      ((le_singletonCoatom_iff hq hqn h1 σ).mpr hqσ)
  · have hpos : 0 < σ.val.prod := Multiset.prod_pos (fun a ha => by
      have := factorization_factors σ.property a ha; omega)
    rw [factorization_prod σ.property] at hpos
    obtain ⟨c, hc⟩ := id hqn
    have hdiv : n / q = c := by rw [hc, Nat.mul_div_cancel_left c hq.pos]
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      omega
    have hc1 : c = 1 := by omega
    rw [hc1, mul_one] at hc
    have huniq : ∀ y : Factorization n, y.val = {q} := fun y =>
      eq_singleton_of_prod_prime hq (factorization_factors y.property)
        (by rw [factorization_prod y.property, hc])
    exact Subtype.ext (by rw [huniq (ψ σ), huniq σ])

theorem addPrime_injective {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) {σ τ : Factorization (n / p)}
    (h : addPrime hp hpn σ = addPrime hp hpn τ) : σ = τ :=
  Subtype.ext ((Multiset.cons_inj_right p).mp (congrArg Subtype.val h))

/-- Merging the first two factors of a factorization. -/
def mergeF {n : ℕ} (x : Factorization n) (a b : ℕ) (s : Multiset ℕ)
    (h : x.val = a ::ₘ b ::ₘ s) : Factorization n :=
  ⟨(a * b) ::ₘ s, by
    have hp := factorization_prod x.property
    have h2 := factorization_factors x.property
    rw [h] at hp h2
    apply mem_factorizations_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons, Multiset.prod_cons] at hp
      rw [Multiset.prod_cons, ← hp, mul_assoc]
    · intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · have ha := h2 a (Multiset.mem_cons_self _ _)
        have hb := h2 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        nlinarith
      · exact h2 t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))⟩

theorem cov_mergeF {n : ℕ} (x : Factorization n) (a b : ℕ) (s : Multiset ℕ)
    (h : x.val = a ::ₘ b ::ₘ s) : Cov x (mergeF x a b s h) :=
  cov_of_merge ⟨a, b, s, h, rfl⟩

theorem xqM_mem {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n) (h2 : 2 ≤ n / (q * q)) :
    (n / (q * q)) ::ₘ Multiset.replicate 2 q ∈ factorizations n := by
  apply mem_factorizations_iff.mpr
  constructor
  · rw [Multiset.prod_cons, Multiset.prod_replicate, pow_two, mul_comm, Nat.mul_div_cancel' hqn]
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | h
    · exact h2
    · rw [Multiset.eq_of_mem_replicate h]; exact hq.two_le

/-- `x_q = {q, q, n / q^2}`. -/
def xqF {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n) (h2 : 2 ≤ n / (q * q)) : Factorization n :=
  ⟨(n / (q * q)) ::ₘ Multiset.replicate 2 q, xqM_mem hq hqn h2⟩

/-- The upper covers of `x_q`: `{q^2, n / q^2}` and `{q, n / q}` (as multisets). -/
theorem cover_xq {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n) (h2 : 2 ≤ n / (q * q))
    {y : Factorization n} (h : Cov (xqF hq hqn h2) y) :
    y.val = (n / (q * q) * q) ::ₘ Multiset.replicate 1 q ∨
      y.val = (q * q) ::ₘ (n / (q * q)) ::ₘ Multiset.replicate 0 q := by
  obtain ⟨a, b, s, hx, hy⟩ := merge_of_cov h
  rw [hy]
  rcases merge_cons_replicate (c := n / (q * q)) (d := q) (r := 2) hx with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **`ψ x_q` is `x_q` or `{q, a, a}` with `a^2 = n / q`** whenever `ψ` fixes `c_q` (a local
argument by counting upper covers; not in the paper). -/
theorem fix_xq_or {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n) (h2 : 2 ≤ n / (q * q))
    (ψ : Factorization n ≃o Factorization n) (hq1 : q ∣ n) (h1 : 1 < n / q)
    (hc : ψ (singletonCoatom hq hq1 h1) = singletonCoatom hq hq1 h1) :
    ψ (xqF hq hqn h2) = xqF hq hqn h2 ∨
      ∃ a, a * a = n / q ∧ (ψ (xqF hq hqn h2)).val = q ::ₘ a ::ₘ a ::ₘ 0 := by
  set X := xqF hq hqn h2 with hX
  have hXc : X ≤ singletonCoatom hq hq1 h1 := (le_singletonCoatom_iff hq hq1 h1 X).mpr (by
    show q ∈ (n / (q * q)) ::ₘ Multiset.replicate 2 q
    exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by norm_num, rfl⟩))
  have hY : ψ X ≤ singletonCoatom hq hq1 h1 := by rw [← hc]; exact ψ.monotone hXc
  have hqY := (le_singletonCoatom_iff hq hq1 h1 (ψ X)).mp hY
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hqY
  have hcard : (ψ X).val.card = 3 := by rw [orderIso_card]; rfl
  have hs2 : s.card = 2 := by rw [hs, Multiset.card_cons] at hcard; omega
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hs2
  have hv : (ψ X).val = q ::ₘ a ::ₘ b ::ₘ 0 := by rw [hs, hab]; rfl
  have hY2 := factorization_factors (ψ X).property
  have hYp := factorization_prod (ψ X).property
  rw [hv] at hY2 hYp
  have ha2 : 2 ≤ a := hY2 a (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hb2 : 2 ≤ b := hY2 b
    (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hprod : q * (a * b) = n := by
    simpa only [Multiset.prod_cons, Multiset.prod_zero, mul_one] using hYp
  have hq2 := hq.two_le
  have hnq : n / q = a * b := by rw [← hprod, Nat.mul_div_cancel_left _ hq.pos]
  by_cases haq : a = q
  · left
    subst haq
    have hb : n / (a * a) = b := by
      rw [← hprod, ← mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    apply Subtype.ext
    rw [hv]
    show _ = (n / (a * a)) ::ₘ Multiset.replicate 2 a
    rw [hb, show (2 : ℕ) = 0 + 1 + 1 from rfl, Multiset.replicate_succ, Multiset.replicate_succ,
      Multiset.replicate_zero, Multiset.cons_swap b a, Multiset.cons_swap b a]
  by_cases hbq : b = q
  · left
    subst hbq
    have ha : n / (b * b) = a := by
      rw [← hprod, mul_comm a b, ← mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    apply Subtype.ext
    rw [hv]
    show _ = (n / (b * b)) ::ₘ Multiset.replicate 2 b
    rw [ha, show (2 : ℕ) = 0 + 1 + 1 from rfl, Multiset.replicate_succ, Multiset.replicate_succ,
      Multiset.replicate_zero]
    exact Multiset.cons_swap _ _ _
  by_cases habe : a = b
  · subst habe
    exact Or.inr ⟨a, hnq.symm, hv⟩
  have habne : a ≠ b := habe
  exfalso
  -- the three upper covers of `ψ X = {q, a, b}`
  have e1 : (ψ X).val = q ::ₘ a ::ₘ (b ::ₘ 0) := hv
  have e2 : (ψ X).val = q ::ₘ b ::ₘ (a ::ₘ 0) := by rw [hv, Multiset.cons_swap a b]
  have e3 : (ψ X).val = a ::ₘ b ::ₘ (q ::ₘ 0) := by
    rw [hv, Multiset.cons_swap q a, Multiset.cons_swap q b]
  set u1 := mergeF (ψ X) q a _ e1
  set u2 := mergeF (ψ X) q b _ e2
  set u3 := mergeF (ψ X) a b _ e3
  have c1 := cov_mergeF (ψ X) q a _ e1
  have c2 := cov_mergeF (ψ X) q b _ e2
  have c3 := cov_mergeF (ψ X) a b _ e3
  have v1 : u1.val = (q * a) ::ₘ b ::ₘ 0 := rfl
  have v2 : u2.val = (q * b) ::ₘ a ::ₘ 0 := rfl
  have v3 : u3.val = (a * b) ::ₘ q ::ₘ 0 := rfl
  have i12 : u1 ≠ u2 := by
    intro e
    have hm : q * a ∈ u2.val := by rw [← e, v1]; exact Multiset.mem_cons_self _ _
    rw [v2] at hm
    rcases Multiset.mem_cons.mp hm with h | h
    · exact habne (Nat.eq_of_mul_eq_mul_left hq.pos h)
    · rw [Multiset.mem_cons] at h
      rcases h with h | h
      · nlinarith
      · simp at h
  have i13 : u1 ≠ u3 := by
    intro e
    have hm : q * a ∈ u3.val := by rw [← e, v1]; exact Multiset.mem_cons_self _ _
    rw [v3] at hm
    rcases Multiset.mem_cons.mp hm with h | h
    · rw [mul_comm q a] at h
      exact hbq (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
    · rw [Multiset.mem_cons] at h
      rcases h with h | h
      · nlinarith
      · simp at h
  have i23 : u2 ≠ u3 := by
    intro e
    have hm : q * b ∈ u3.val := by rw [← e, v2]; exact Multiset.mem_cons_self _ _
    rw [v3] at hm
    rcases Multiset.mem_cons.mp hm with h | h
    · rw [mul_comm a b, mul_comm q b] at h
      exact haq (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
    · rw [Multiset.mem_cons] at h
      rcases h with h | h
      · nlinarith
      · simp at h
  have back : ∀ u, Cov (ψ X) u →
      (ψ.symm u).val = (n / (q * q) * q) ::ₘ Multiset.replicate 1 q ∨
        (ψ.symm u).val = (q * q) ::ₘ (n / (q * q)) ::ₘ Multiset.replicate 0 q := by
    intro u hu
    have := cov_map ψ.symm hu
    rw [OrderIso.symm_apply_apply] at this
    exact cover_xq hq hqn h2 this
  have j12 : (ψ.symm u1).val ≠ (ψ.symm u2).val := fun e => i12 (ψ.symm.injective (Subtype.ext e))
  have j13 : (ψ.symm u1).val ≠ (ψ.symm u3).val := fun e => i13 (ψ.symm.injective (Subtype.ext e))
  have j23 : (ψ.symm u2).val ≠ (ψ.symm u3).val := fun e => i23 (ψ.symm.injective (Subtype.ext e))
  rcases back u1 c1 with f1 | f1 <;> rcases back u2 c2 with f2 | f2 <;>
    rcases back u3 c3 with f3 | f3
  all_goals first
    | exact j12 (f1.trans f2.symm)
    | exact j13 (f1.trans f3.symm)
    | exact j23 (f2.trans f3.symm)

/-- **`ψ` fixes `x_q = {q, q, n / q^2}`** whenever it fixes `c_q` and `n / q` is not the square
of a number `≠ q`. -/
theorem fix_xq {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n) (h2 : 2 ≤ n / (q * q))
    (hsq : ∀ a, a * a = n / q → a = q)
    (ψ : Factorization n ≃o Factorization n) (hq1 : q ∣ n) (h1 : 1 < n / q)
    (hc : ψ (singletonCoatom hq hq1 h1) = singletonCoatom hq hq1 h1) :
    ψ (xqF hq hqn h2) = xqF hq hqn h2 := by
  rcases fix_xq_or hq hqn h2 ψ hq1 h1 hc with h | ⟨a, ha, hv⟩
  · exact h
  · have haq := hsq a ha
    subst haq
    have hM : n / (a * a) = a := by
      rw [← Nat.div_div_eq_div_mul, ← ha, Nat.mul_div_cancel_left _ (by have := hq.two_le; omega)]
    apply Subtype.ext
    rw [hv]
    show _ = (n / (a * a)) ::ₘ Multiset.replicate 2 a
    rw [hM]
    rfl

/-- **`τ_q` fixes every singleton coatom of `n / q`**, provided `ψ` fixes every singleton
coatom of `n` and (when `q ^ 2 ∣ n`) the element `x_q = {q, q, n / q^2}`. -/
theorem inducedAut_fix_all_of_xq {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (ψ : Factorization n ≃o Factorization n)
    (hfix : ∀ r (hr : r.Prime) (hrn : r ∣ n) (h1r : 1 < n / r),
      ψ (singletonCoatom hr hrn h1r) = singletonCoatom hr hrn h1r)
    (hXq : ∀ (hqq : q * q ∣ n) (h2 : 2 ≤ n / (q * q)), ψ (xqF hq hqq h2) = xqF hq hqq h2) :
    ∀ r (hr : r.Prime) (hrn : r ∣ n / q) (h1r : 1 < n / q / r),
      inducedAut hq hqn h1 ψ (hfix q hq hqn h1) (singletonCoatom hr hrn h1r) =
        singletonCoatom hr hrn h1r := by
  intro r hr hrn h1r
  by_cases hrq : r = q
  · subst hrq
    have hdd : n / r / r = n / (r * r) := Nat.div_div_eq_div_mul n r r
    have hqq : r * r ∣ n := by
      obtain ⟨k, hk⟩ := hrn
      refine ⟨k, ?_⟩
      rw [← Nat.mul_div_cancel' hqn, hk, mul_assoc]
    have h2 : 2 ≤ n / (r * r) := by omega
    have hX := hXq hqq h2
    have hA : addPrime hr hqn (singletonCoatom hr hrn h1r) = xqF hr hqq h2 := by
      apply Subtype.ext
      show r ::ₘ ({r, n / r / r} : Multiset ℕ) = (n / (r * r)) ::ₘ Multiset.replicate 2 r
      rw [hdd, show (2 : ℕ) = 0 + 1 + 1 from rfl, Multiset.replicate_succ,
        Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
        Multiset.cons_swap (n / (r * r)) r, Multiset.cons_swap (n / (r * r)) r]
      rfl
    apply addPrime_injective hr hqn
    rw [addPrime_inducedAut, hA, hX]
  · exact inducedAut_fix hq hr (Ne.symm hrq) hqn h1 ψ (hfix q hq hqn h1) hrn h1r
      (fun hrn' h1r' => hfix r hr hrn' h1r')

/-- **`τ_q` fixes every singleton coatom of `n / q`**, provided `ψ` fixes every singleton
coatom of `n` and `n / q` is not the square of a number `≠ q` (via `fix_xq`). -/
theorem inducedAut_fix_all {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (ψ : Factorization n ≃o Factorization n)
    (hfix : ∀ r (hr : r.Prime) (hrn : r ∣ n) (h1r : 1 < n / r),
      ψ (singletonCoatom hr hrn h1r) = singletonCoatom hr hrn h1r)
    (hsq : q * q ∣ n → ∀ a, a * a = n / q → a = q) :
    ∀ r (hr : r.Prime) (hrn : r ∣ n / q) (h1r : 1 < n / q / r),
      inducedAut hq hqn h1 ψ (hfix q hq hqn h1) (singletonCoatom hr hrn h1r) =
        singletonCoatom hr hrn h1r :=
  inducedAut_fix_all_of_xq hq hqn h1 ψ hfix (fun hqq h2 =>
    fix_xq hq hqq h2 (hsq hqq) ψ hqn h1 (hfix q hq hqn h1))

/-- **Transfer between two primes.** If `ψ` fixes every factorization having the prime `q` as
a factor, then the induced `τ_p` (`p ≠ q`) fixes every factorization of `n / p` having `q` as a
factor. -/
theorem inducedAut_fix_of_mem {n p q : ℕ} (hp : p.Prime) (_hq : q.Prime) (hpn : p ∣ n)
    (h1 : 1 < n / p) (ψ : Factorization n ≃o Factorization n)
    (hc : ψ (singletonCoatom hp hpn h1) = singletonCoatom hp hpn h1)
    (hfixq : ∀ x : Factorization n, q ∈ x.val → ψ x = x)
    (σ : Factorization (n / p)) (hσ : q ∈ σ.val) :
    inducedAut hp hpn h1 ψ hc σ = σ := by
  apply addPrime_injective hp hpn
  rw [addPrime_inducedAut]
  exact hfixq _ (Multiset.mem_cons_of_mem hσ)

/-! ### The core for one colour -/

theorem refl_of_allEq {n : ℕ} (h : ∀ x y : Factorization n, x = y)
    (ψ : Factorization n ≃o Factorization n) : ψ = OrderIso.refl _ := by
  ext x
  show ψ x = x
  exact h _ _

theorem allEq_pow_le_one {q k : ℕ} (hq : q.Prime) (hk : k ≤ 1) (x y : Factorization (q ^ k)) :
    x = y := by
  have hx := mem_factorizations_iff.mp x.property
  have hy := mem_factorizations_iff.mp y.property
  interval_cases k
  · have hx' : x.val ∈ factorizations 1 :=
      mem_factorizations_iff.mpr ⟨by rw [hx.1, pow_zero], hx.2⟩
    have hy' : y.val ∈ factorizations 1 :=
      mem_factorizations_iff.mpr ⟨by rw [hy.1, pow_zero], hy.2⟩
    exact Subtype.ext ((factorization_one hx').trans (factorization_one hy').symm)
  · have ex := eq_singleton_of_prod_prime hq hx.2 (by rw [hx.1, pow_one])
    have ey := eq_singleton_of_prod_prime hq hy.2 (by rw [hy.1, pow_one])
    exact Subtype.ext (ex.trans ey.symm)

/-- The bottom `{p, …, p}` is fixed by every automorphism. -/
theorem fix_hook_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (ψ : Factorization (p ^ n) ≃o Factorization (p ^ n)) :
    ψ (hookF hp n 1 le_rfl hn) = hookF hp n 1 le_rfl hn := by
  apply le_antisymm
  · have h := ψ.monotone (hook_one_le hp hn (ψ.symm (hookF hp n 1 le_rfl hn)))
    rwa [OrderIso.apply_symm_apply] at h
  · exact hook_one_le hp hn _

theorem rigid_pow_two {q : ℕ} (hq : q.Prime)
    (ψ : Factorization (q ^ (1 + 1)) ≃o Factorization (q ^ (1 + 1))) : ψ = OrderIso.refl _ :=
  one_colour_step hq ψ (fun hpn h1 => by
      rw [singletonCoatom_eq_hook hq le_rfl hpn h1]
      exact fix_hook_one hq (by norm_num) ψ)
    (refl_of_allEq (allEq_pow_le_one hq le_rfl))

theorem rigid_pow_three {q : ℕ} (hq : q.Prime)
    (ψ : Factorization (q ^ (2 + 1)) ≃o Factorization (q ^ (2 + 1))) : ψ = OrderIso.refl _ :=
  one_colour_step hq ψ (fun hpn h1 => by
      rw [singletonCoatom_eq_hook hq (by norm_num) hpn h1]
      have hb := fix_hook_one hq (n := 2 + 1) (by norm_num) ψ
      have hc' := cov_map ψ (hook_cov_succ hq (n := 2 + 1) (k := 1) le_rfl (by norm_num))
      rw [hb] at hc'
      rcases hook_cover rfl hc' with h | h
      · exact Subtype.ext h
      · apply Subtype.ext
        rw [h]
        show q ^ 1 ::ₘ q ^ 2 ::ₘ Multiset.replicate (2 + 1 - 1 - 2) q =
          q ^ 2 ::ₘ Multiset.replicate (2 + 1 - 2) q
        rw [show 2 + 1 - 1 - 2 = 0 from rfl, show 2 + 1 - 2 = 0 + 1 from rfl,
          Multiset.replicate_succ, pow_one]
        exact Multiset.cons_swap _ _ _)
    (rigid_pow_two hq)

/-- **The core for one colour**: for `k ≠ 5`, an automorphism of the factorizations of `q ^ k`
fixing `{q, q^(k-1)}` is the identity (for `k = 5` it fails: `{q, q^2, q^2} ↔ {q, q, q^3}`). -/
theorem coreRigid_prime_pow {q k : ℕ} (hq : q.Prime) (hk : k ≠ 5) : CoreRigid (q ^ k) := by
  intro ψ hfix
  rcases (by omega : k ≤ 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 6 ≤ k) with h | rfl | rfl | rfl | h
  · exact refl_of_allEq (allEq_pow_le_one hq h) ψ
  · exact one_colour_step (k := 1) hq ψ (fun hpn h1 => hfix q hq hpn h1)
      (refl_of_allEq (allEq_pow_le_one hq le_rfl))
  · exact one_colour_step (k := 2) hq ψ (fun hpn h1 => hfix q hq hpn h1) (rigid_pow_two hq)
  · exact one_colour_step (k := 3) hq ψ (fun hpn h1 => hfix q hq hpn h1) (rigid_pow_three hq)
  · exact one_colour_rigid hq h ψ

/-! ### The automorphisms that come from the primes (`W1`)

`primeMap f` extends a map `f` of the primes multiplicatively (`∏ q^e ↦ ∏ f(q)^e`);
`primeMapIso` is the induced order isomorphism of factorization posets (apply `primeMap f` to
every factor), for any `f`, `g` that are mutually inverse on the divisors. For a permutation `π`
of the primes of `n` preserving exponents (the paper's colour permutations), `f = π`,
`g = π⁻¹` give an automorphism of the factorizations of `n`. The paper's Theorem 1.1 is
`AutFromPrimes n`; `autFromPrimes_of_coreRigid` reduces it to the core `CoreRigid n` plus the
statement that every automorphism agrees on the singleton coatoms with one coming from the
primes (the paper's (C) and the colour correction of Theorem 4.2). -/

/-- The multiplicative extension of a map on primes: `∏ q^e ↦ ∏ f(q)^e`. -/
def primeMap (f : ℕ → ℕ) (t : ℕ) : ℕ := t.factorization.prod (fun q e => f q ^ e)

theorem primeMap_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeMap f (a * b) = primeMap f a * primeMap f b := by
  unfold primeMap
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem primeMap_zero (f : ℕ → ℕ) : primeMap f 0 = 1 := by simp [primeMap]

theorem primeMap_one (f : ℕ → ℕ) : primeMap f 1 = 1 := by simp [primeMap]

theorem primeMap_prime_pow (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primeMap f (p ^ e) = f p ^ e := by
  simp [primeMap, hp.factorization_pow]

theorem primeMap_id {t : ℕ} (ht : t ≠ 0) : primeMap id t = t :=
  Nat.prod_factorization_pow_eq_self ht

theorem primeMap_prod (f : ℕ → ℕ) {B : Multiset ℕ} (hB : ∀ t ∈ B, t ≠ 0) :
    (B.map (primeMap f)).prod = primeMap f B.prod := by
  induction B using Multiset.induction_on with
  | empty => simp [primeMap_one]
  | cons a B ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      ih (fun t ht => hB t (Multiset.mem_cons_of_mem ht)),
      primeMap_mul f (hB a (Multiset.mem_cons_self a B))
        (Multiset.prod_ne_zero (fun h => hB 0 (Multiset.mem_cons_of_mem h) rfl))]

theorem refines_map_primeMap (f : ℕ → ℕ) {x y : Multiset ℕ} (hx : ∀ t ∈ x, t ≠ 0)
    (h : Refines x y) : Refines (x.map (primeMap f)) (y.map (primeMap f)) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨b.map (Multiset.map (primeMap f)), sum_map_map _ b, ?_⟩
  rw [Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro B hB
  exact primeMap_prod f (fun t ht => hx t (Multiset.mem_join.mpr ⟨B, hB, ht⟩))

theorem primeMap_mem {n m : ℕ} (f g : ℕ → ℕ) (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hn : primeMap f n = m) {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    x.map (primeMap f) ∈ factorizations m := by
  have h0 : ∀ t ∈ x, t ≠ 0 := fun t ht h0 => by have := factorization_factors hx t ht; omega
  apply mem_factorizations_iff.mpr
  constructor
  · rw [primeMap_prod f h0, factorization_prod hx, hn]
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ht
    have hu2 := factorization_factors hx u hu
    have hud : u ∣ n := by
      have h := Multiset.dvd_prod hu
      rwa [factorization_prod hx] at h
    have hback := hfg u hud
    by_contra hlt
    rcases (by omega : primeMap f u = 0 ∨ primeMap f u = 1) with h | h
    · rw [h, primeMap_zero] at hback; omega
    · rw [h, primeMap_one] at hback; omega

theorem primeMap_map_map {n : ℕ} (f g : ℕ → ℕ) (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    (x.map (primeMap f)).map (primeMap g) = x := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id x]
  apply Multiset.map_congr rfl
  intro t ht
  have h := Multiset.dvd_prod ht
  rw [factorization_prod hx] at h
  exact hfg t h

/-- **The order isomorphism induced by a map of the primes** (`W1`). If `f` and `g` are
mutually inverse on divisors (through `primeMap`) and `primeMap f n = m`, replacing every
factor `t` by `primeMap f t` is an order isomorphism from the factorizations of `n` to those of
`m`. -/
def primeMapIso {n m : ℕ} (f g : ℕ → ℕ) (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ m → primeMap f (primeMap g t) = t) (hn : primeMap f n = m) :
    Factorization n ≃o Factorization m where
  toFun x := ⟨x.val.map (primeMap f), primeMap_mem f g hfg hn x.property⟩
  invFun y := ⟨y.val.map (primeMap g), primeMap_mem g f hgf
    (by rw [← hn]; exact hfg n dvd_rfl) y.property⟩
  left_inv x := Subtype.ext (primeMap_map_map f g hfg x.property)
  right_inv y := Subtype.ext (primeMap_map_map g f hgf y.property)
  map_rel_iff' := by
    intro x y
    have hx0 : ∀ t ∈ x.val, t ≠ 0 := fun t ht h0 => by
      have := factorization_factors x.property t ht; omega
    have hy0 : ∀ t ∈ x.val.map (primeMap f), t ≠ 0 := fun t ht h0 => by
      have := factorization_factors (primeMap_mem f g hfg hn x.property) t ht; omega
    constructor
    · intro h
      have h' : Refines (x.val.map (primeMap f)) (y.val.map (primeMap f)) := h
      have h2 := refines_map_primeMap g hy0 h'
      rwa [primeMap_map_map f g hfg x.property, primeMap_map_map f g hfg y.property] at h2
    · intro h
      exact refines_map_primeMap f hx0 h

theorem primeMapIso_val {n m : ℕ} (f g : ℕ → ℕ) (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ m → primeMap f (primeMap g t) = t) (hn : primeMap f n = m)
    (x : Factorization n) : (primeMapIso f g hfg hgf hn x).val = x.val.map (primeMap f) := rfl

/-- **The statement of the paper's Theorem 1.1** (`W1`): every automorphism of the
factorization poset of `n` is induced by a map of the primes. -/
def AutFromPrimes (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∃ (f g : ℕ → ℕ)
    (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn : primeMap f n = n),
    ψ = primeMapIso f g hfg hgf hn

/-- **Reduction of Theorem 1.1 to the core.** If `CoreRigid n` holds and every automorphism
agrees on the singleton coatoms with an automorphism coming from the primes (the paper's (C)
together with the colour correction of Theorem 4.2), then every automorphism comes from the
primes. -/
theorem autFromPrimes_of_coreRigid {n : ℕ} (hcore : CoreRigid n)
    (hcorr : ∀ ψ : Factorization n ≃o Factorization n, ∃ (f g : ℕ → ℕ)
      (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
      (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn : primeMap f n = n),
      ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        ψ (singletonCoatom hq hqn h1) = primeMapIso f g hfg hgf hn (singletonCoatom hq hqn h1)) :
    AutFromPrimes n := by
  intro ψ
  obtain ⟨f, g, hfg, hgf, hn, hc⟩ := hcorr ψ
  refine ⟨f, g, hfg, hgf, hn, ?_⟩
  have h := hcore (ψ.trans (primeMapIso f g hfg hgf hn).symm) (fun q hq hqn h1 => by
    rw [OrderIso.trans_apply, hc q hq hqn h1, OrderIso.symm_apply_apply])
  ext x
  have hx := congrArg (fun φ : Factorization n ≃o Factorization n => φ x) h
  simp only [OrderIso.trans_apply, OrderIso.refl_apply] at hx
  show ψ x = primeMapIso f g hfg hgf hn x
  exact (OrderIso.symm_apply_eq _).mp hx

/-! ### The remaining case: `n / q` a square

When `q ^ 2 ∣ n` and `n / q = a ^ 2` with `a ≠ q` (so `n = q^(2k+1) m^2`, `k ≥ 1`, `m > 1`),
`fix_xq_or` leaves `ψ x_q ∈ {x_q, {q, a, a}}`. Take a prime `s ≠ q` dividing `n`; then `n / s` is
not a square (the exponent of `q` is odd), so `τ_s` is the identity by induction and `ψ` fixes
every factorization containing `s`. If `ψ x_q = {q, a, a}`, the cover `{q^2, n / q^2}` of `x_q`
goes to the cover `{qa, a}` (the other cover `c_q` is fixed). Splitting off `s` gives a
factorization `z ∋ s` below `{qa, a}` but not below `{q^2, n / q^2}` (no factors of `z` multiply
to `q^2`); `z` is fixed, a contradiction (`fix_xq_bad`). -/

/-- Splitting a factor `u w` into `u, w`. -/
def splitF {n : ℕ} (y : Factorization n) (u w : ℕ) (s : Multiset ℕ) (h : y.val = (u * w) ::ₘ s)
    (hu : 2 ≤ u) (hw : 2 ≤ w) : Factorization n :=
  ⟨u ::ₘ w ::ₘ s, by
    have hp := factorization_prod y.property
    have h2 := factorization_factors y.property
    rw [h] at hp h2
    apply mem_factorizations_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons] at hp
      rw [Multiset.prod_cons, Multiset.prod_cons, ← hp, mul_assoc]
    · intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · exact hu
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · exact hw
      · exact h2 t (Multiset.mem_cons_of_mem ht)⟩

theorem splitF_le {n : ℕ} (y : Factorization n) (u w : ℕ) (s : Multiset ℕ)
    (h : y.val = (u * w) ::ₘ s) (hu : 2 ≤ u) (hw : 2 ≤ w) : splitF y u w s h hu hw ≤ y :=
  (cov_of_merge ⟨u, w, s, rfl, h⟩).1

/-- If no factor of `z` is `q^2` and `q` occurs at most once, no sub-multiset of `z` multiplies
to `q^2`, so `z` does not refine `{q^2, …}`. -/
theorem not_refines_sq {q : ℕ} (hq : q.Prime) {z rest : Multiset ℕ} (hz2 : ∀ t ∈ z, 2 ≤ t)
    (hqq : q * q ∉ z) (hcount : z.count q ≤ 1) : ¬ Refines z ((q * q) ::ₘ rest) := by
  rintro ⟨b, hsum, hmap⟩
  have hmem : q * q ∈ b.map Multiset.prod := by rw [hmap]; exact Multiset.mem_cons_self _ _
  obtain ⟨B, hB, hBp⟩ := Multiset.mem_map.mp hmem
  have hBz : B ≤ z := by
    obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hB
    rw [← hsum, Multiset.sum_cons]
    exact Multiset.le_add_right _ _
  have hall : ∀ t ∈ B, t = q := by
    intro t ht
    have htz := Multiset.mem_of_le hBz ht
    have ht2 := hz2 t htz
    have hdvd : t ∣ q ^ 2 := by rw [sq, ← hBp]; exact Multiset.dvd_prod ht
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    interval_cases i
    · simp at ht2
    · exact pow_one q
    · rw [sq] at htz; exact absurd htz hqq
  have hrep : B = Multiset.replicate B.card q := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hc : B.card ≤ 1 := by
    have h := Multiset.count_le_of_le q hBz
    rw [hrep, Multiset.count_replicate_self] at h
    omega
  rw [hrep, Multiset.prod_replicate] at hBp
  have hq2 := hq.two_le
  rcases (by omega : B.card = 0 ∨ B.card = 1) with h | h <;> rw [h] at hBp <;> simp at hBp <;>
    nlinarith

theorem count_three_le {x1 x2 x3 v : ℕ} (h1 : x1 ≠ v) (h3 : x3 ≠ v) :
    (x1 ::ₘ x2 ::ₘ x3 ::ₘ 0).count v ≤ 1 := by
  simp only [Multiset.count_cons, Multiset.count_zero]
  split_ifs <;> omega

theorem not_mem_three {x1 x2 x3 v : ℕ} (h1 : x1 ≠ v) (h2 : x2 ≠ v) (h3 : x3 ≠ v) :
    v ∉ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by
  intro h
  simp only [Multiset.mem_cons] at h
  rcases h with h | h | h | h
  · exact h1 h.symm
  · exact h2 h.symm
  · exact h3 h.symm
  · simp at h

/-- The exponent of `q` in `q a^2` is odd, so `q a^2 / s` (`s ≠ q` prime) is not a square. -/
theorem not_square_div {n q s a b : ℕ} (hq : q.Prime) (hs : s.Prime) (hqs : q ≠ s)
    (hn : n = q * (a * a)) (hn0 : n ≠ 0) (hsn : s ∣ n) (hb : b * b = n / s) : False := by
  have hn' : n = s * (b * b) := by rw [hb, Nat.mul_div_cancel' hsn]
  have ha0 : a ≠ 0 := by rintro rfl; simp at hn; exact hn0 hn
  have hb0 : b ≠ 0 := by rintro rfl; simp at hn'; exact hn0 hn'
  have hsq0 : s.factorization q = 0 := by
    rw [hs.factorization, Finsupp.single_apply, if_neg (Ne.symm hqs)]
  have e1 : (q * (a * a)).factorization q = (s * (b * b)).factorization q := by rw [← hn, ← hn']
  rw [Nat.factorization_mul hq.ne_zero (mul_ne_zero ha0 ha0),
    Nat.factorization_mul hs.ne_zero (mul_ne_zero hb0 hb0), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul ha0 ha0, Nat.factorization_mul hb0 hb0, Finsupp.add_apply,
    Finsupp.add_apply, hq.factorization_self, hsq0] at e1
  omega

/-- **`ψ` fixes `x_q` in the square case**, if it fixes `c_q` and every factorization
containing a prime `s ≠ q` dividing `n`. -/
theorem fix_xq_bad {n q s a : ℕ} (hq : q.Prime) (hs : s.Prime) (hqs : q ≠ s) (hsn : s ∣ n)
    (hqq : q * q ∣ n) (h2 : 2 ≤ n / (q * q)) (ha : a * a = n / q) (haq : a ≠ q)
    (ψ : Factorization n ≃o Factorization n) (hq1 : q ∣ n) (h1 : 1 < n / q)
    (hc : ψ (singletonCoatom hq hq1 h1) = singletonCoatom hq hq1 h1)
    (hfs : ∀ x : Factorization n, s ∈ x.val → ψ x = x) :
    ψ (xqF hq hqq h2) = xqF hq hqq h2 := by
  rcases fix_xq_or hq hqq h2 ψ hq1 h1 hc with h | ⟨b, hb, hv⟩
  · exact h
  exfalso
  have hba : b = a := Nat.mul_self_inj.mp (hb.trans ha.symm)
  subst hba
  have hq2 := hq.two_le
  have hn : n = q * (b * b) := by rw [hb, Nat.mul_div_cancel' hq1]
  have hqb : q ∣ b := by
    have h' : q ∣ b * b := by
      obtain ⟨k, hk⟩ := hqq
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← hn, hk, mul_assoc]
    exact ((Nat.Prime.dvd_mul hq).mp h').elim id id
  have hsb : s ∣ b := by
    have h' : s ∣ b * b := by
      have h'' : s ∣ q * (b * b) := hn ▸ hsn
      exact ((Nat.Prime.dvd_mul hs).mp h'').resolve_left
        (fun h => hqs ((Nat.prime_dvd_prime_iff_eq hs hq).mp h).symm)
    exact ((Nat.Prime.dvd_mul hs).mp h').elim id id
  have hb0 : b ≠ 0 := by rintro rfl; simp at hn; omega
  have hb2 : 2 ≤ b := by
    rcases (by omega : b = 1 ∨ 2 ≤ b) with h | h
    · subst h; exact absurd (Nat.le_of_dvd one_pos hqb) (by omega)
    · exact h
  have hs2 := hs.two_le
  set X := xqF hq hqq h2 with hXdef
  have eX : X.val = q ::ₘ q ::ₘ ((n / (q * q)) ::ₘ 0) := by
    show (n / (q * q)) ::ₘ Multiset.replicate 2 q = _
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Multiset.replicate_succ, Multiset.replicate_succ,
      Multiset.replicate_zero, Multiset.cons_swap (n / (q * q)) q,
      Multiset.cons_swap (n / (q * q)) q]
  set Y := mergeF X q q _ eX with hYdef
  have vY : Y.val = (q * q) ::ₘ (n / (q * q)) ::ₘ 0 := rfl
  have hY := cov_map ψ (cov_mergeF X q q _ eX)
  obtain ⟨u, w, t, hx', hy'⟩ := merge_of_cov hY
  have hv2 : q ::ₘ Multiset.replicate 2 b = u ::ₘ w ::ₘ t := by rw [← hx', hv]; rfl
  rcases merge_cons_replicate hv2 with hW | ⟨hW, -⟩
  · -- `ψ Y = {q b, b}`
    have hW' : (ψ Y).val = (q * b) ::ₘ b ::ₘ 0 := by rw [hy', hW]; rfl
    -- the factorization `z ∋ s` below `ψ Y` but not below `Y`
    have hneq : ∀ z : Factorization n, s ∈ z.val → z ≤ ψ Y → Refines z.val Y.val := by
      intro z hz hle
      have hle' : ψ z ≤ ψ Y := by rw [hfs z hz]; exact hle
      exact ψ.le_iff_le.mp hle'
    by_cases hbs : b / s = q * q
    · -- split `q b = s · q^3`
      have hbv : b = s * (q * q) := by rw [← hbs, Nat.mul_div_cancel' hsb]
      have e : (ψ Y).val = (s * (q * (q * q))) ::ₘ (b ::ₘ 0) := by
        rw [hW', hbv]; congr 1; ring
      have hz2 : 2 ≤ q * (q * q) := by nlinarith
      set z := splitF (ψ Y) s (q * (q * q)) _ e hs2 hz2
      have hle := splitF_le (ψ Y) s (q * (q * q)) _ e hs2 hz2
      have hzv : z.val = s ::ₘ (q * (q * q)) ::ₘ b ::ₘ 0 := rfl
      have hr := hneq z (by rw [hzv]; exact Multiset.mem_cons_self _ _) hle
      rw [vY] at hr
      rw [hzv] at hr
      refine not_refines_sq hq (fun t ht => factorization_factors z.property t ht) ?_ ?_ hr
      · apply not_mem_three
        · intro h; have := hs.eq_one_or_self_of_dvd q ⟨q, h⟩; omega
        · intro h; nlinarith
        · intro h; rw [hbv] at h; nlinarith
      · apply count_three_le
        · exact Ne.symm hqs
        · intro h; rw [hbv] at h; nlinarith
    · -- split `b = s · (b / s)`
      have hbs2 : 2 ≤ b / s := by
        rcases Nat.lt_trichotomy (b / s) 1 with h | h | h
        · exfalso
          have h0 := Nat.lt_one_iff.mp h
          have := Nat.mul_div_cancel' hsb
          rw [h0, mul_zero] at this
          omega
        · have hbsv := Nat.mul_div_cancel' hsb
          rw [h, mul_one] at hbsv
          have := (Nat.prime_dvd_prime_iff_eq hq hs).mp (hbsv ▸ hqb)
          exact absurd this hqs
        · exact h
      have e : (ψ Y).val = (s * (b / s)) ::ₘ ((q * b) ::ₘ 0) := by
        rw [hW', Nat.mul_div_cancel' hsb]; exact Multiset.cons_swap _ _ _
      set z := splitF (ψ Y) s (b / s) _ e hs2 hbs2
      have hle := splitF_le (ψ Y) s (b / s) _ e hs2 hbs2
      have hzv : z.val = s ::ₘ (b / s) ::ₘ (q * b) ::ₘ 0 := rfl
      have hr := hneq z (by rw [hzv]; exact Multiset.mem_cons_self _ _) hle
      rw [vY] at hr
      rw [hzv] at hr
      refine not_refines_sq hq (fun t ht => factorization_factors z.property t ht) ?_ ?_ hr
      · apply not_mem_three
        · intro h; have := hs.eq_one_or_self_of_dvd q ⟨q, h⟩; omega
        · exact hbs
        · intro h; exact haq (Nat.eq_of_mul_eq_mul_left hq.pos h)
      · apply count_three_le
        · exact Ne.symm hqs
        · intro h; nlinarith
  · -- `ψ Y = c_q`, impossible
    have hW' : (ψ Y).val = (singletonCoatom hq hq1 h1).val := by
      rw [hy', hW]
      show (b * b) ::ₘ q ::ₘ Multiset.replicate 0 b = ({q, n / q} : Multiset ℕ)
      rw [← hb, Multiset.replicate_zero]
      exact Multiset.cons_swap _ _ _
    have hYc : Y = singletonCoatom hq hq1 h1 :=
      ψ.injective ((Subtype.ext hW').trans hc.symm)
    have hm : q * q ∈ (singletonCoatom hq hq1 h1).val := by
      rw [← hYc, vY]; exact Multiset.mem_cons_self _ _
    simp only [singletonCoatom, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hm
    rcases hm with h | h
    · nlinarith
    · rw [← hb] at h
      exact haq (Nat.mul_self_inj.mp h.symm)

/-- **The core, unconditionally, for every `n` (`W2`).** For every `n > 0` that is not the
fifth power of a prime, every automorphism of the factorization poset of `n` fixing all
singleton coatoms `{q, n / q}` is the identity. (For `n = q^5` it fails.)
Proof (local, different from the paper, which uses the full theorem for `n / q` and
faithfulness): strong induction on `n`. The induced `τ_p` fixes every singleton coatom of
`n / p` (`inducedAut_fix_all_of_xq`): the extra one `{p, n / p^2}` comes from `x_p` being fixed,
by `fix_xq` (counting upper covers) or, when `n / p` is a square, by `fix_xq_bad` (after
`τ_s = id` for another prime `s`, by induction). One colour is `coreRigid_prime_pow`; when
`n / p = r^5` (where the core fails), first `τ_r = id` (as `n / r = p r^4`), so `ψ` fixes every
factorization containing `r`, hence `τ_p` fixes every factorization of `r^5` with a prime
factor (`inducedAut_fix_of_mem`) and is the identity by Corollary 3.3. -/
theorem coreRigid_all :
    ∀ n, 0 < n → (∀ q, q.Prime → n ≠ q ^ 5) → CoreRigid n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn0 h5
  by_cases htwo : ∃ q s, q.Prime ∧ s.Prime ∧ q ≠ s ∧ q ∣ n ∧ s ∣ n
  · obtain ⟨q0, s0, hq0, hs0, hqs0, hq0n, hs0n⟩ := htwo
    have other : ∀ p, p.Prime → p ∣ n → ∃ s, s.Prime ∧ s ≠ p ∧ s ∣ n := by
      intro p hp hpn
      by_cases h : q0 = p
      · exact ⟨s0, hs0, fun e => hqs0 (h.trans e.symm), hs0n⟩
      · exact ⟨q0, hq0, h, hq0n⟩
    have IH : ∀ p, p.Prime → p ∣ n → 1 < n / p → (∀ r, r.Prime → n / p ≠ r ^ 5) →
        CoreRigid (n / p) := fun p hp hpn h1 h5' =>
      ih (n / p) (Nat.div_lt_self hn0 hp.one_lt) (by omega) h5'
    intro ψ hfix
    have τfix := fun p (hp : p.Prime) (hpn : p ∣ n) (h1 : 1 < n / p) =>
      inducedAut_fix_all_of_xq hp hpn h1 ψ hfix (fun hpp h2 => by
        by_cases hsq : ∃ a, a ≠ p ∧ a * a = n / p
        · obtain ⟨a, hap, ha⟩ := hsq
          obtain ⟨s, hs, hsp, hsn⟩ := other p hp hpn
          have hnpa : n = p * (a * a) := by rw [ha, Nat.mul_div_cancel' hpn]
          have hsa : s ∣ a := by
            have h' : s ∣ a * a := by
              have h'' : s ∣ p * (a * a) := hnpa ▸ hsn
              exact ((Nat.Prime.dvd_mul hs).mp h'').resolve_left
                (fun h => hsp ((Nat.prime_dvd_prime_iff_eq hs hp).mp h))
            exact ((Nat.Prime.dvd_mul hs).mp h').elim id id
          obtain ⟨t, ht⟩ := hsa
          have hns : n / s = s * (p * (t * t)) := by
            rw [hnpa, ht, show p * (s * t * (s * t)) = s * (s * (p * (t * t))) by ring,
              Nat.mul_div_cancel_left _ hs.pos]
          have ht0 : t ≠ 0 := by rintro rfl; rw [ht] at hnpa; simp at hnpa; omega
          have h1s : 1 < n / s := by
            rw [hns]
            have h3 : 1 ≤ p * (t * t) :=
              Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (mul_ne_zero ht0 ht0))
            have := hs.two_le
            nlinarith
          have h5s : ∀ r, r.Prime → n / s ≠ r ^ 5 := by
            intro r hr e
            rw [hns] at e
            have hsr : s ∣ r ^ 5 := e ▸ dvd_mul_right s _
            have hpr : p ∣ r ^ 5 := e ▸ Dvd.dvd.mul_left (dvd_mul_right p _) s
            have e1 := (Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow hsr)
            have e2 := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr)
            exact hsp (e1.trans e2.symm)
          have hτs := IH s hs hsn h1s h5s _ (inducedAut_fix_all hs hsn h1s ψ hfix
            (fun _ b hb => (not_square_div hp hs (Ne.symm hsp) hnpa (by omega) hsn hb).elim))
          have hfs : ∀ x : Factorization n, s ∈ x.val → ψ x = x := fun x hx =>
            fix_below_of_inducedAut_eq_refl hs hsn h1s ψ _ hτs x
              ((le_singletonCoatom_iff hs hsn h1s x).mpr hx)
          exact fix_xq_bad hp hs (Ne.symm hsp) hsn hpp h2 ha hap ψ hpn h1 (hfix p hp hpn h1) hfs
        · push Not at hsq
          exact fix_xq hp hpp h2 (fun a ha => by
            by_contra hne
            exact hsq a hne ha) ψ hpn h1 (hfix p hp hpn h1))
    apply aut_eq_refl_of_inducedAut_eq_refl ψ hfix
    intro p hp hpn h1
    by_cases hp5 : ∃ r, r.Prime ∧ n / p = r ^ 5
    · obtain ⟨r, hr, hr5⟩ := hp5
      have hn : n = p * r ^ 5 := by rw [← hr5, Nat.mul_div_cancel' hpn]
      have hrp : r ≠ p := by
        intro e
        subst e
        obtain ⟨s, hs, hsp, hsn⟩ := other r hr hpn
        have h6 : s ∣ r ^ 6 := by rw [hn] at hsn; rw [pow_succ']; exact hsn
        exact hsp ((Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow h6))
      have hrn : r ∣ n := by
        rw [hn]; exact Dvd.dvd.mul_left (dvd_pow_self r (by norm_num)) p
      have hnr : n / r = p * r ^ 4 := by
        rw [hn, show p * r ^ 5 = r * (p * r ^ 4) by ring, Nat.mul_div_cancel_left _ hr.pos]
      have h1r : 1 < n / r := by
        rw [hnr]
        have := hp.two_le
        have := Nat.one_le_pow 4 r hr.pos
        nlinarith
      have h5r : ∀ t, t.Prime → n / r ≠ t ^ 5 := by
        intro t ht e
        rw [hnr] at e
        have htp : p ∣ t ^ 5 := e ▸ dvd_mul_right p _
        have hpt : p = t := (Nat.prime_dvd_prime_iff_eq hp ht).mp (hp.dvd_of_dvd_pow htp)
        subst hpt
        have h4 : r ^ 4 = p ^ 4 := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [e]; ring
        exact hrp (Nat.pow_left_injective (by norm_num) h4)
      have hτr := IH r hr hrn h1r h5r _ (τfix r hr hrn h1r)
      have hfixr : ∀ x : Factorization n, r ∈ x.val → ψ x = x := fun x hx =>
        fix_below_of_inducedAut_eq_refl hr hrn h1r ψ _ hτr x
          ((le_singletonCoatom_iff hr hrn h1r x).mpr hx)
      apply cor33_aut
      rintro σ ⟨s, hsσ, hs⟩
      have hs_dvd : s ∣ r ^ 5 := by
        rw [← hr5]
        have := Multiset.dvd_prod hsσ
        rwa [factorization_prod σ.property] at this
      have hsr : s = r := (Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow hs_dvd)
      subst hsr
      exact inducedAut_fix_of_mem hp hs hpn h1 ψ _ hfixr σ hsσ
    · push Not at hp5
      exact IH p hp hpn h1 (fun r hr => hp5 r hr) _ (τfix p hp hpn h1)
  · push Not at htwo
    by_cases hn1 : n = 1
    · subst hn1
      exact coreRigid_prime_pow (q := 2) (k := 0) Nat.prime_two (by norm_num)
    · have hp := Nat.minFac_prime hn1
      have huniq : ∀ {d}, Nat.Prime d → d ∣ n → d = n.minFac := by
        intro d hd hdn
        by_contra hne
        exact htwo d n.minFac hd hp hne hdn (Nat.minFac_dvd n)
      have hk := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
      rw [hk]
      apply coreRigid_prime_pow hp
      intro e
      rw [e] at hk
      exact h5 _ hp hk


/-! ### Singleton coatoms are recognised locally (`W3`, the paper's (C)) for cube-free `n`

Call two coatoms *adjacent* if they have a common lower cover, and a coatom *universal* if it
is adjacent to every other coatom; automorphisms preserve both notions (`universal_map`).
* Every singleton coatom `{q, n / q}` is universal (`singletonCoatom_universal`): for a coatom
  `{u, v}` with `q ∣ u`, `u = q x`, the factorization `{q, x, v}` lies below both.
* Two adjacent coatoms `c ≠ c'` share the structure of a 3-part factorization, so some factor
  of `c'` divides some factor of `c` (`adj_part`).
* For cube-free `n`, a coatom `{a, b}` with neither factor prime is not universal: if `a`, `b`
  are coprime, with primes `p ∣ a`, `r ∣ b`, the coatom `{p r, n / (p r)}` is not adjacent
  to it;
  if they share a prime `p`, use `{p^2, n / p^2}` (`not_universal_cubefree`).
Hence every automorphism maps singleton coatoms to singleton coatoms
(`map_singletonCoatom_cubefree`). This replaces the paper's counting invariant `D` by a local
one. (Universality characterises the singleton coatoms exactly when all exponents are `≤ 2`;
for a prime of exponent `≥ 3`, `{p^2, n / p^2}` is also universal.) -/

/-- Two coatoms are adjacent if they have a common lower cover. -/
def Adj {n : ℕ} (c c' : Factorization n) : Prop := ∃ x, Cov x c ∧ Cov x c'

/-- A coatom adjacent to every other coatom. -/
def UniversalCoatom {n : ℕ} (c : Factorization n) : Prop :=
  c.val.card = 2 ∧ ∀ c' : Factorization n, c'.val.card = 2 → c' = c ∨ Adj c c'

theorem universal_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c : Factorization n}
    (h : UniversalCoatom c) : UniversalCoatom (ψ c) := by
  refine ⟨by rw [orderIso_card]; exact h.1, fun c' hc' => ?_⟩
  rcases h.2 (ψ.symm c') (by rw [orderIso_card]; exact hc') with e | ⟨x, h1, h2⟩
  · left
    rw [← e, OrderIso.apply_symm_apply]
  · right
    refine ⟨ψ x, cov_map ψ h1, ?_⟩
    have := cov_map ψ h2
    rwa [OrderIso.apply_symm_apply] at this

theorem mem_two {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) :
    a ::ₘ b ::ₘ 0 ∈ factorizations n := by
  apply mem_factorizations_iff.mpr
  refine ⟨by simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one]; exact h, ?_⟩
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact ha
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact hb
  · simp at ht

theorem mem_three {n a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : a * b * c = n) :
    a ::ₘ b ::ₘ c ::ₘ 0 ∈ factorizations n := by
  apply mem_factorizations_iff.mpr
  refine ⟨by simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one]; rw [← h, mul_assoc], ?_⟩
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact ha
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact hb
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact hc
  · simp at ht

theorem mem_pair {x a b : ℕ} (h : x ∈ a ::ₘ b ::ₘ 0) : x = a ∨ x = b := by
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inl h
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inr h
  · simp at h

theorem two_vals {n : ℕ} (c : Factorization n) {a b : ℕ} (hc : c.val = a ::ₘ b ::ₘ 0) :
    2 ≤ a ∧ 2 ≤ b ∧ a * b = n := by
  have hp := factorization_prod c.property
  have h2 := factorization_factors c.property
  rw [hc] at hp h2
  exact ⟨h2 a (Multiset.mem_cons_self _ _),
    h2 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)), by simpa using hp⟩

theorem adj_singleton_aux {n q u v : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (c' : Factorization n) (hc' : c'.val = u ::ₘ v ::ₘ 0) (hqu : q ∣ u) :
    c' = singletonCoatom hq hqn h1 ∨ Adj (singletonCoatom hq hqn h1) c' := by
  obtain ⟨hu2, hv2, huv⟩ := two_vals c' hc'
  obtain ⟨x, rfl⟩ := hqu
  have hnq : n / q = x * v := by rw [← huv, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  by_cases hx : x = 1
  · subst hx
    left
    apply Subtype.ext
    rw [hc']
    show _ = ({q, n / q} : Multiset ℕ)
    rw [hnq, mul_one, one_mul]
    rfl
  · right
    have hx2 : 2 ≤ x := by
      rcases Nat.lt_or_ge x 2 with h | h
      · interval_cases x
        · simp at hu2
        · exact absurd rfl hx
      · exact h
    let z : Factorization n := ⟨q ::ₘ x ::ₘ v ::ₘ 0, mem_three hq.two_le hx2 hv2 huv⟩
    refine ⟨z, ?_, ?_⟩
    · apply cov_of_merge
      refine ⟨x, v, q ::ₘ 0, ?_, ?_⟩
      · show q ::ₘ x ::ₘ v ::ₘ 0 = x ::ₘ v ::ₘ q ::ₘ 0
        rw [Multiset.cons_swap q x, Multiset.cons_swap q v]
      · show ({q, n / q} : Multiset ℕ) = (x * v) ::ₘ q ::ₘ 0
        rw [hnq, Multiset.insert_eq_cons]
        exact Multiset.cons_swap _ _ _
    · exact cov_of_merge ⟨q, x, v ::ₘ 0, rfl, hc'⟩

/-- **Every singleton coatom is universal.** -/
theorem singletonCoatom_universal {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) :
    UniversalCoatom (singletonCoatom hq hqn h1) := by
  refine ⟨by show ({q, n / q} : Multiset ℕ).card = 2; simp, fun c' hc' => ?_⟩
  obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp hc'
  have hc'' : c'.val = u ::ₘ v ::ₘ 0 := by rw [huv]; rfl
  obtain ⟨-, -, hp⟩ := two_vals c' hc''
  have hd : q ∣ u * v := by rw [hp]; exact hqn
  rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
  · exact adj_singleton_aux hq hqn h1 c' hc'' h
  · exact adj_singleton_aux hq hqn h1 c' (by rw [hc'']; exact Multiset.cons_swap _ _ _) h

theorem perm_three (a b c : ℕ) : a ::ₘ b ::ₘ ({c} : Multiset ℕ) = c ::ₘ a ::ₘ b ::ₘ 0 := by
  rw [show ({c} : Multiset ℕ) = c ::ₘ 0 from rfl, Multiset.cons_swap b c, Multiset.cons_swap a c]

/-- Two distinct adjacent coatoms: some factor of `c'` divides some factor of `c`. -/
theorem adj_part {n : ℕ} {c c' : Factorization n} (h : Adj c c') (hc : c.val.card = 2)
    (hne : c' ≠ c) : ∃ y ∈ c'.val, ∃ P ∈ c.val, y ∣ P := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨s1, s2, S, hx, hcv⟩ := merge_of_cov h1
  obtain ⟨s1', s2', S', hx', hcv'⟩ := merge_of_cov h2
  have hS : S.card = 1 := by rw [hcv, Multiset.card_cons] at hc; omega
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hS
  have hS' : S'.card = 1 := by
    have := congrArg Multiset.card (hx.symm.trans hx')
    simp only [Multiset.card_cons, Multiset.card_singleton] at this
    omega
  obtain ⟨t', rfl⟩ := Multiset.card_eq_one.mp hS'
  have hyc : t' ∈ c'.val := by
    rw [hcv']; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self t')
  have hPc : s1 * s2 ∈ c.val := by rw [hcv]; exact Multiset.mem_cons_self _ _
  have ht' : t' ∈ s1 ::ₘ s2 ::ₘ ({t} : Multiset ℕ) := by
    rw [← hx, hx']
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self t'))
  rcases Multiset.mem_cons.mp ht' with e | ht'
  · exact ⟨t', hyc, s1 * s2, hPc, e ▸ dvd_mul_right _ _⟩
  rcases Multiset.mem_cons.mp ht' with e | ht'
  · exact ⟨t', hyc, s1 * s2, hPc, e ▸ dvd_mul_left _ _⟩
  · rw [Multiset.mem_singleton] at ht'
    subst ht'
    exfalso
    apply hne
    apply Subtype.ext
    have e : s1' ::ₘ s2' ::ₘ 0 = s1 ::ₘ s2 ::ₘ 0 := by
      have h3 := hx'.symm.trans hx
      rw [perm_three, perm_three] at h3
      exact (Multiset.cons_inj_right t').mp h3
    have hpr := congrArg Multiset.prod e
    simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hpr
    rw [hcv', hcv, hpr]

/-- **For cube-free `n`, a coatom with no prime factor is not universal.** If `a` and `b` share
a prime `p`, the coatom `{p^2, n / p^2}` is not adjacent to `{a, b}`; otherwise, with primes
`p ∣ a`, `r ∣ b`, the coatom `{p r, n / (p r)}` is not. -/
theorem not_universal_cubefree {n : ℕ} (hn : ∀ p, p.Prime → ¬ p * p * p ∣ n) (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (ha : ¬ a.Prime) (hb : ¬ b.Prime) : ¬ UniversalCoatom c := by
  rintro ⟨hc2, hU⟩
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  by_cases hshare : ∃ p, p.Prime ∧ p ∣ a ∧ p ∣ b
  · obtain ⟨p, hp, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hshare
    have hp2 := hp.two_le
    have ha'2 : 2 ≤ a' := by
      rcases (by omega : a' = 0 ∨ a' = 1 ∨ 2 ≤ a') with h | h | h
      · rw [h, mul_zero] at ha'; omega
      · rw [h, mul_one] at ha'; exact absurd (ha' ▸ hp) ha
      · exact h
    have hb'2 : 2 ≤ b' := by
      rcases (by omega : b' = 0 ∨ b' = 1 ∨ 2 ≤ b') with h | h | h
      · rw [h, mul_zero] at hb'; omega
      · rw [h, mul_one] at hb'; exact absurd (hb' ▸ hp) hb
      · exact h
    have hpa : p * p ∣ a → False := fun h =>
      hn p hp (by rw [← hab]; exact mul_dvd_mul h ⟨b', hb'⟩)
    have hpb : p * p ∣ b → False := fun h =>
      hn p hp (by rw [← hab, mul_comm a b]; exact mul_dvd_mul h ⟨a', ha'⟩)
    have hprod : p * p * (a' * b') = n := by rw [← hab, ha', hb']; ring
    let c' : Factorization n := ⟨(p * p) ::ₘ (a' * b') ::ₘ 0,
      mem_two (by nlinarith) (by nlinarith) hprod⟩
    have hc'v : c'.val = (p * p) ::ₘ (a' * b') ::ₘ 0 := rfl
    have hne : c' ≠ c := by
      intro e
      have hm : p * p ∈ c.val := by rw [← e, hc'v]; exact Multiset.mem_cons_self _ _
      rw [hc] at hm
      rcases mem_pair hm with h | h
      · exact hpa ⟨1, by rw [h, mul_one]⟩
      · exact hpb ⟨1, by rw [h, mul_one]⟩
    rcases hU c' (by rw [hc'v]; rfl) with e | hadj
    · exact hne e
    obtain ⟨y, hy, P, hP, hyP⟩ := adj_part hadj hc2 hne
    rw [hc] at hP
    rw [hc'v] at hy
    rcases mem_pair hy with rfl | rfl <;> rcases mem_pair hP with rfl | rfl
    · exact hpa hyP
    · exact hpb hyP
    · rw [ha', mul_comm p a'] at hyP
      have h' := Nat.dvd_of_mul_dvd_mul_left (by omega) hyP
      rcases hp.eq_one_or_self_of_dvd b' h' with h | h
      · omega
      · exact hpb ⟨1, by rw [hb', h, mul_one]⟩
    · rw [hb'] at hyP
      have h' := Nat.dvd_of_mul_dvd_mul_right (by omega) hyP
      rcases hp.eq_one_or_self_of_dvd a' h' with h | h
      · omega
      · exact hpa ⟨1, by rw [ha', h, mul_one]⟩
  push Not at hshare
  have hp1 : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hr : b.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨a', ha'⟩ := Nat.minFac_dvd a
  obtain ⟨b', hb'⟩ := Nat.minFac_dvd b
  set p1 := a.minFac
  set r := b.minFac
  have ha'2 : 2 ≤ a' := by
    rcases (by omega : a' = 0 ∨ a' = 1 ∨ 2 ≤ a') with h | h | h
    · rw [h, mul_zero] at ha'; omega
    · rw [h, mul_one] at ha'; exact absurd (ha' ▸ hp1) ha
    · exact h
  have hb'2 : 2 ≤ b' := by
    rcases (by omega : b' = 0 ∨ b' = 1 ∨ 2 ≤ b') with h | h | h
    · rw [h, mul_zero] at hb'; omega
    · rw [h, mul_one] at hb'; exact absurd (hb' ▸ hr) hb
    · exact h
  have hp1b : ¬ p1 ∣ b := hshare p1 hp1 (Nat.minFac_dvd a)
  have hra : ¬ r ∣ a := fun h => hshare r hr h (Nat.minFac_dvd b)
  have hprod : p1 * r * (a' * b') = n := by rw [← hab, ha', hb']; ring
  let c' : Factorization n := ⟨(p1 * r) ::ₘ (a' * b') ::ₘ 0,
    mem_two (by nlinarith [hp1.two_le, hr.two_le]) (by nlinarith) hprod⟩
  have hc'v : c'.val = (p1 * r) ::ₘ (a' * b') ::ₘ 0 := rfl
  have hne : c' ≠ c := by
    intro e
    have hm : p1 * r ∈ c.val := by rw [← e, hc'v]; exact Multiset.mem_cons_self _ _
    rw [hc] at hm
    rcases mem_pair hm with h | h
    · exact hra ⟨p1, by rw [← h]; ring⟩
    · exact hp1b ⟨r, by rw [← h]⟩
  rcases hU c' (by rw [hc'v]; rfl) with e | hadj
  · exact hne e
  obtain ⟨y, hy, P, hP, hyP⟩ := adj_part hadj hc2 hne
  rw [hc] at hP
  have hP' : P = a ∨ P = b := mem_pair hP
  rw [hc'v] at hy
  have hy' : y = p1 * r ∨ y = a' * b' := mem_pair hy
  rcases hy' with rfl | rfl <;> rcases hP' with rfl | rfl
  · exact hra (dvd_trans (dvd_mul_left r p1) hyP)
  · exact hp1b (dvd_trans (dvd_mul_right p1 r) hyP)
  · rw [ha', mul_comm p1 a'] at hyP
    have h' := Nat.dvd_of_mul_dvd_mul_left (by omega) hyP
    rcases hp1.eq_one_or_self_of_dvd b' h' with h | h
    · omega
    · exact hp1b (h ▸ (⟨r, by rw [hb', mul_comm]⟩ : b' ∣ b))
  · rw [hb'] at hyP
    have h' := Nat.dvd_of_mul_dvd_mul_right (by omega) hyP
    rcases hr.eq_one_or_self_of_dvd a' h' with h | h
    · omega
    · exact hra (h ▸ (⟨p1, by rw [ha', mul_comm]⟩ : a' ∣ a))

/-- **The paper's (C) for cube-free `n`**: every automorphism maps each singleton coatom to a
singleton coatom. -/
theorem map_singletonCoatom_cubefree {n : ℕ} (hn : ∀ p, p.Prime → ¬ p * p * p ∣ n)
    (ψ : Factorization n ≃o Factorization n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (h1 : 1 < n / q) :
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'} := by
  have U := universal_map ψ (singletonCoatom_universal hq hqn h1)
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp U.1
  have hv : (ψ (singletonCoatom hq hqn h1)).val = a ::ₘ b ::ₘ 0 := by rw [hab]; rfl
  obtain ⟨ha2, hb2, hab'⟩ := two_vals _ hv
  by_cases ha : a.Prime
  · refine ⟨a, ha, ⟨b, hab'.symm⟩, ?_⟩
    rw [hv, ← hab', Nat.mul_div_cancel_left _ ha.pos]
    rfl
  by_cases hb : b.Prime
  · refine ⟨b, hb, ⟨a, by rw [← hab', mul_comm]⟩, ?_⟩
    rw [hv, ← hab', Nat.mul_div_cancel _ hb.pos]
    exact Multiset.cons_swap _ _ _
  exact absurd U (not_universal_cubefree hn _ hv ha hb)

/-! ### The colour correction (`W4`), and Theorem 1.1 for squarefree `n`

If every automorphism maps each singleton coatom `c_q` to a singleton coatom `c_{q'}` with the
same exponent (`CoatomMapProp`, the paper's (C) plus exponent preservation), then the induced
map `q ↦ q'` of the primes (`coatomPerm`) is a bijection preserving exponents, the automorphism
`primeMapIso` it defines agrees with `ψ` on the singleton coatoms, and `CoreRigid n`
(`coreRigid_all`) forces them to be equal (`autFromPrimes_of_coatomMap`). For squarefree `n`
both hypotheses hold (`map_singletonCoatom_cubefree`), giving Theorem 1.1 for every squarefree
`n` (`autFromPrimes_sqfree`; the classical `Aut(Π_k) = S_k`). -/

theorem primeMap_inv {f g : ℕ → ℕ} {t : ℕ} (ht : t ≠ 0)
    (hf : ∀ q ∈ t.primeFactors, (f q).Prime) (hgf : ∀ q ∈ t.primeFactors, g (f q) = q) :
    primeMap g (primeMap f t) = t := by
  have key : primeMap f t = (Finsupp.mapDomain f t.factorization).prod (fun q e => q ^ e) := by
    unfold primeMap
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have hsupp : ∀ p ∈ (Finsupp.mapDomain f t.factorization).support, p.Prime := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact hf q (by rwa [Nat.support_factorization] at hq)
  have hfac : (primeMap f t).factorization = Finsupp.mapDomain f t.factorization := by
    rw [key]; exact Nat.prod_pow_factorization_eq_self hsupp
  show (primeMap f t).factorization.prod (fun q e => g q ^ e) = t
  rw [hfac, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ht]
  apply Finsupp.prod_congr
  intro q hq
  rw [hgf q (by rwa [Nat.support_factorization] at hq)]

theorem primeMap_eq_self {f g : ℕ → ℕ} {n : ℕ} (hn : n ≠ 0)
    (hf : ∀ q ∈ n.primeFactors, f q ∈ n.primeFactors)
    (hg : ∀ q ∈ n.primeFactors, g q ∈ n.primeFactors)
    (hgf : ∀ q ∈ n.primeFactors, g (f q) = q) (hfg : ∀ q ∈ n.primeFactors, f (g q) = q)
    (hexp : ∀ q ∈ n.primeFactors, n.factorization (f q) = n.factorization q) :
    primeMap f n = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold primeMap Finsupp.prod
  rw [Nat.support_factorization]
  exact Finset.prod_nbij' f g hf hg hgf hfg (fun q hq => by rw [hexp q hq])

theorem primeMap_prime (f : ℕ → ℕ) {q : ℕ} (hq : q.Prime) : primeMap f q = f q := by
  have := primeMap_prime_pow f hq 1
  rwa [pow_one, pow_one] at this

/-- **`W4`, the assembly.** If `ψ` maps every singleton coatom `c_q` to `c_{f q}`, where `f` is
a bijection of the primes of `n` (inverse `g`) preserving exponents, then `ψ` is the
automorphism induced by `f` (using `CoreRigid n`). -/
theorem eq_primeMapIso {n : ℕ} (hn : n ≠ 0) (hcore : CoreRigid n)
    (ψ : Factorization n ≃o Factorization n) (f g : ℕ → ℕ)
    (hf : ∀ q ∈ n.primeFactors, f q ∈ n.primeFactors)
    (hg : ∀ q ∈ n.primeFactors, g q ∈ n.primeFactors)
    (hgf : ∀ q ∈ n.primeFactors, g (f q) = q) (hfg : ∀ q ∈ n.primeFactors, f (g q) = q)
    (hexp : ∀ q ∈ n.primeFactors, n.factorization (f q) = n.factorization q)
    (hψ : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      (ψ (singletonCoatom hq hqn h1)).val = {f q, n / f q}) :
    ∃ (hfg' : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
      (hgf' : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn' : primeMap f n = n),
      ψ = primeMapIso f g hfg' hgf' hn' := by
  have hsub : ∀ t, t ∣ n → t.primeFactors ⊆ n.primeFactors :=
    fun t ht => Nat.primeFactors_mono ht hn
  have ht0 : ∀ t, t ∣ n → t ≠ 0 := fun t ht h0 => by
    subst h0; exact hn (Nat.eq_zero_of_zero_dvd ht)
  have hfg' : ∀ t, t ∣ n → primeMap g (primeMap f t) = t := fun t ht =>
    primeMap_inv (ht0 t ht) (fun q hq => Nat.prime_of_mem_primeFactors (hf q (hsub t ht hq)))
      (fun q hq => hgf q (hsub t ht hq))
  have hgf' : ∀ t, t ∣ n → primeMap f (primeMap g t) = t := fun t ht =>
    primeMap_inv (ht0 t ht) (fun q hq => Nat.prime_of_mem_primeFactors (hg q (hsub t ht hq)))
      (fun q hq => hfg q (hsub t ht hq))
  have hn' : primeMap f n = n := primeMap_eq_self hn hf hg hgf hfg hexp
  refine ⟨hfg', hgf', hn', ?_⟩
  set Φ := primeMapIso f g hfg' hgf' hn' with hΦ
  have hc : ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
      (ψ.trans Φ.symm) (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1 := by
    intro q hq hqn h1
    rw [OrderIso.trans_apply, OrderIso.symm_apply_eq]
    apply Subtype.ext
    rw [hψ q hq hqn h1, hΦ, primeMapIso_val]
    show _ = ({q, n / q} : Multiset ℕ).map (primeMap f)
    have hnq0 : n / q ≠ 0 := by omega
    have hfq := primeMap_prime f hq
    have hfq0 : 0 < f q :=
      (Nat.prime_of_mem_primeFactors (hf q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩))).pos
    have hm := primeMap_mul f hq.ne_zero hnq0
    rw [Nat.mul_div_cancel' hqn, hn', hfq] at hm
    have hfnq : primeMap f (n / q) = n / f q := by
      conv_rhs => rw [hm]
      exact (Nat.mul_div_cancel_left _ hfq0).symm
    rw [show ({q, n / q} : Multiset ℕ) = q ::ₘ (n / q) ::ₘ 0 from rfl, Multiset.map_cons,
      Multiset.map_cons, Multiset.map_zero, hfq, hfnq]
    rfl
  have h := hcore _ hc
  ext x
  have hx := congrArg (fun φ : Factorization n ≃o Factorization n => φ x) h
  simp only [OrderIso.trans_apply, OrderIso.refl_apply] at hx
  show ψ x = Φ x
  exact (OrderIso.symm_apply_eq _).mp hx

/-- The paper's (C) together with exponent preservation: every automorphism maps each
singleton coatom to a singleton coatom of a prime with the same exponent. -/
def CoatomMapProp (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
    ∃ q', q'.Prime ∧ q' ∣ n ∧ n.factorization q' = n.factorization q ∧
      (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'}

open Classical in
/-- The map of the primes induced by `ψ` on the singleton coatoms (fixed points kept). -/
noncomputable def coatomPerm {n : ℕ} (hPE : CoatomMapProp n)
    (ψ : Factorization n ≃o Factorization n) (q : ℕ) : ℕ :=
  if h : q.Prime ∧ q ∣ n ∧ 1 < n / q then
    (if ψ (singletonCoatom h.1 h.2.1 h.2.2) = singletonCoatom h.1 h.2.1 h.2.2 then q
      else Classical.choose (hPE ψ q h.1 h.2.1 h.2.2))
  else q

theorem coatomPerm_spec {n : ℕ} (hPE : CoatomMapProp n) (ψ : Factorization n ≃o Factorization n)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) :
    (coatomPerm hPE ψ q).Prime ∧ coatomPerm hPE ψ q ∣ n ∧
      n.factorization (coatomPerm hPE ψ q) = n.factorization q ∧
      (ψ (singletonCoatom hq hqn h1)).val =
        {coatomPerm hPE ψ q, n / coatomPerm hPE ψ q} := by
  unfold coatomPerm
  rw [dif_pos ⟨hq, hqn, h1⟩]
  split_ifs with hfix
  · exact ⟨hq, hqn, rfl, by rw [hfix]; rfl⟩
  · exact Classical.choose_spec (hPE ψ q hq hqn h1)

theorem coatomPerm_of_not {n : ℕ} (hPE : CoatomMapProp n) (ψ : Factorization n ≃o Factorization n)
    {q : ℕ} (h : ¬ (q.Prime ∧ q ∣ n ∧ 1 < n / q)) : coatomPerm hPE ψ q = q := by
  unfold coatomPerm
  rw [dif_neg h]

theorem coatomPerm_of_fix {n : ℕ} (hPE : CoatomMapProp n) (ψ : Factorization n ≃o Factorization n)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (hfix : ψ (singletonCoatom hq hqn h1) = singletonCoatom hq hqn h1) :
    coatomPerm hPE ψ q = q := by
  unfold coatomPerm
  rw [dif_pos ⟨hq, hqn, h1⟩, if_pos hfix]

theorem pair_eq {x u y v : ℕ} (h : ({x, u} : Multiset ℕ) = {y, v}) :
    (x = y ∧ u = v) ∨ (x = v ∧ u = y) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_eq_cons] at h
  rcases h with ⟨h1, h2⟩ | ⟨-, cs, h1, h2⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.mp h2⟩
  · right
    have hy : y ∈ ({u} : Multiset ℕ) := by rw [h1]; exact Multiset.mem_cons_self _ _
    have hx : x ∈ ({v} : Multiset ℕ) := by rw [h2]; exact Multiset.mem_cons_self _ _
    exact ⟨Multiset.mem_singleton.mp hx, (Multiset.mem_singleton.mp hy).symm⟩

theorem coatomPerm_inv {n : ℕ} (hPE : CoatomMapProp n) (ψ : Factorization n ≃o Factorization n)
    {q : ℕ} (hq : q ∈ n.primeFactors) :
    coatomPerm hPE ψ.symm (coatomPerm hPE ψ q) = q := by
  obtain ⟨hqp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hq
  by_cases h1 : 1 < n / q
  swap
  · have h : ¬ (q.Prime ∧ q ∣ n ∧ 1 < n / q) := fun h => h1 h.2.2
    rw [coatomPerm_of_not hPE ψ h, coatomPerm_of_not hPE ψ.symm h]
  by_cases hfix : ψ (singletonCoatom hqp hqn h1) = singletonCoatom hqp hqn h1
  · rw [coatomPerm_of_fix hPE ψ hqp hqn h1 hfix]
    exact coatomPerm_of_fix hPE ψ.symm hqp hqn h1 (ψ.symm_apply_eq.mpr hfix.symm)
  obtain ⟨hp', hd', -, hv⟩ := coatomPerm_spec hPE ψ hqp hqn h1
  set q' := coatomPerm hPE ψ q with hq'
  have h1' : 1 < n / q' := by
    have hm : n / q' ∈ (ψ (singletonCoatom hqp hqn h1)).val := by
      rw [hv]; simp
    have := factorization_factors (ψ (singletonCoatom hqp hqn h1)).property _ hm
    omega
  have hψ : ψ (singletonCoatom hqp hqn h1) = singletonCoatom hp' hd' h1' := Subtype.ext hv
  have hsymm : ψ.symm (singletonCoatom hp' hd' h1') = singletonCoatom hqp hqn h1 := by
    rw [← hψ, OrderIso.symm_apply_apply]
  have hnfix : ψ.symm (singletonCoatom hp' hd' h1') ≠ singletonCoatom hp' hd' h1' := by
    intro e
    rw [hsymm] at e
    exact hfix (hψ.trans e.symm)
  obtain ⟨hr, hrd, -, hv2⟩ := coatomPerm_spec hPE ψ.symm hp' hd' h1'
  rw [hsymm] at hv2
  rcases pair_eq hv2 with ⟨h, -⟩ | ⟨h, h'⟩
  · exact h.symm
  · exfalso
    apply hfix
    rw [hψ]
    apply Subtype.ext
    show ({q', n / q'} : Multiset ℕ) = {q, n / q}
    set r := coatomPerm hPE ψ.symm q'
    have hn : n = q * r := by rw [← h', Nat.mul_div_cancel' hqn]
    have hq'd : q' ∣ q * r := hn ▸ hd'
    rcases (Nat.Prime.dvd_mul hp').mp hq'd with hd | hd
    · have e := (Nat.prime_dvd_prime_iff_eq hp' hqp).mp hd
      rw [e]
    · have e := (Nat.prime_dvd_prime_iff_eq hp' hr).mp hd
      rw [e, h', ← h]
      exact Multiset.pair_comm _ _

/-- **Theorem 1.1 from (C) with exponents** (`W4`): if `CoatomMapProp n` and `CoreRigid n`,
every automorphism is induced by a permutation of the primes preserving exponents. -/
theorem autFromPrimes_of_coatomMap {n : ℕ} (hn : n ≠ 0) (hcore : CoreRigid n)
    (hPE : CoatomMapProp n) : AutFromPrimes n := by
  intro ψ
  have hmem : ∀ (φ : Factorization n ≃o Factorization n) q, q ∈ n.primeFactors →
      coatomPerm hPE φ q ∈ n.primeFactors := by
    intro φ q hq
    obtain ⟨hqp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hq
    by_cases h1 : 1 < n / q
    · obtain ⟨hp', hd', -, -⟩ := coatomPerm_spec hPE φ hqp hqn h1
      exact Nat.mem_primeFactors.mpr ⟨hp', hd', hn0⟩
    · rw [coatomPerm_of_not hPE φ (fun h => h1 h.2.2)]; exact hq
  have hexp : ∀ q ∈ n.primeFactors,
      n.factorization (coatomPerm hPE ψ q) = n.factorization q := by
    intro q hq
    obtain ⟨hqp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hq
    by_cases h1 : 1 < n / q
    · exact (coatomPerm_spec hPE ψ hqp hqn h1).2.2.1
    · rw [coatomPerm_of_not hPE ψ (fun h => h1 h.2.2)]
  obtain ⟨hfg', hgf', hn', e⟩ := eq_primeMapIso hn hcore ψ (coatomPerm hPE ψ)
    (coatomPerm hPE ψ.symm) (hmem ψ) (hmem ψ.symm) (fun q hq => coatomPerm_inv hPE ψ hq)
    (fun q hq => by
      have := coatomPerm_inv hPE ψ.symm hq
      rwa [OrderIso.symm_symm] at this)
    hexp (fun q hq hqn h1 => (coatomPerm_spec hPE ψ hq hqn h1).2.2.2)
  exact ⟨_, _, hfg', hgf', hn', e⟩

/-- **Theorem 1.1 of the paper for every squarefree `n`** (`W3` + `W4` for this family, with
the local (C) of `map_singletonCoatom_sqfree` and the core `coreRigid_all`): every automorphism
of the factorization poset of a squarefree `n` (the partition lattice `Π_k`) is induced by a
permutation of its primes. -/
theorem autFromPrimes_sqfree {n : ℕ} (hn : Squarefree n) : AutFromPrimes n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have hcore : CoreRigid n := coreRigid_all n (Nat.pos_of_ne_zero hn0) (fun q hq e => by
    have h := hn q (by rw [e]; exact ⟨q ^ 3, by ring⟩)
    exact hq.one_lt.ne' (Nat.isUnit_iff.mp h))
  have hone : ∀ q, q.Prime → q ∣ n → n.factorization q = 1 := fun q hq hqn =>
    le_antisymm (hn.natFactorization_le_one q) (hq.factorization_pos_of_dvd hn0 hqn)
  apply autFromPrimes_of_coatomMap hn0 hcore
  intro ψ q hq hqn h1
  have hcube : ∀ p, p.Prime → ¬ p * p * p ∣ n := fun p hp h =>
    hp.one_lt.ne' (Nat.isUnit_iff.mp (hn p (dvd_trans ⟨p, by ring⟩ h)))
  obtain ⟨q', hq', hq'n, hv⟩ := map_singletonCoatom_cubefree hcube ψ hq hqn h1
  exact ⟨q', hq', hq'n, by rw [hone q' hq' hq'n, hone q hq hqn], hv⟩

/-! ### Exponent preservation (`W4`) by atoms outside a singleton coatom, and Theorem 1.1 for
cube-free `n`

Local invariant: the atoms (upper covers of the bottom) that are *not* below a singleton
coatom `c_p` are the merges of two prime factors that use up every copy of `p`. If `p^2 ∣ n`
there is at most one (`atom_out_unique`: it must be `{p^2} ∪ rest`); if `p ∥ n` and `n` has two
further primes `r ≠ s`, the merges `{p r} ∪ …` and `{p s} ∪ …` give two
(`two_atoms_out`). Automorphisms fix the bottom and preserve covers, so they cannot map `c_q`
with `q ∥ n` to `c_p` with `p^2 ∣ n` (`not_sq_of_map`). For cube-free `n` this is exactly
exponent preservation, except for `n = p^2 q`, where the swap of the two coatoms is a genuine
non-prime automorphism (mass 3). This replaces the paper's shape recovery (H2) by a count of
atoms (one versus at least two). -/

theorem bot_map {n : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n) :
    ψ (factorizationBottom hn) = factorizationBottom hn := by
  apply le_antisymm
  · have h := ψ.monotone (factorizationBottom_le hn (ψ.symm (factorizationBottom hn)))
    rwa [OrderIso.apply_symm_apply] at h
  · exact factorizationBottom_le hn _

theorem prime_of_mem_bot {n : ℕ} (hn : 0 < n) {t : ℕ}
    (ht : t ∈ (factorizationBottom hn).val) : t.Prime :=
  Nat.prime_of_mem_primeFactorsList (by exact Multiset.mem_coe.mp ht)

theorem mem_bot {n t : ℕ} (hn : 0 < n) (ht : t.Prime) (htn : t ∣ n) :
    t ∈ (factorizationBottom hn).val := by
  show t ∈ (n.primeFactorsList : Multiset ℕ)
  rw [Multiset.mem_coe]
  exact (Nat.mem_primeFactorsList hn.ne').mpr ⟨ht, htn⟩

/-- **At most one atom avoids the prime `p` when `p^2 ∣ n`.** -/
theorem atom_out_unique {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpp : p * p ∣ n)
    {α β : Factorization n} (hα : Cov (factorizationBottom hn) α)
    (hβ : Cov (factorizationBottom hn) β) (hpα : p ∉ α.val) (hpβ : p ∉ β.val) : α = β := by
  have key : ∀ γ : Factorization n, Cov (factorizationBottom hn) γ → p ∉ γ.val →
      ∃ s, (factorizationBottom hn).val = p ::ₘ p ::ₘ s ∧ γ.val = (p * p) ::ₘ s := by
    intro γ hγ hpγ
    obtain ⟨a, b, s, hb, hg⟩ := merge_of_cov hγ
    have hps : p ∉ s := fun h => hpγ (by rw [hg]; exact Multiset.mem_cons_of_mem h)
    have hpr : n = a * b * s.prod := by
      have := factorization_prod (factorizationBottom hn).property
      rw [hb] at this
      simp only [Multiset.prod_cons] at this
      rw [← this, mul_assoc]
    have hsd : ¬ p ∣ s.prod := by
      intro h
      obtain ⟨t, ht, hpt⟩ := (Nat.Prime.prime hp).exists_mem_multiset_dvd h
      have htp : t.Prime := prime_of_mem_bot hn
        (by rw [hb]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))
      exact hps ((Nat.prime_dvd_prime_iff_eq hp htp).mp hpt ▸ ht)
    have ha : a.Prime := prime_of_mem_bot hn (by rw [hb]; exact Multiset.mem_cons_self _ _)
    have hb' : b.Prime := prime_of_mem_bot hn
      (by rw [hb]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hc : Nat.Coprime p s.prod := (Nat.Prime.coprime_iff_not_dvd hp).mpr hsd
    have hab : p * p ∣ a * b := (Nat.coprime_mul_iff_left.mpr ⟨hc, hc⟩).dvd_of_dvd_mul_right (hpr ▸ hpp)
    have h1 : p ∣ a * b := dvd_trans (dvd_mul_right p p) hab
    have hpa : p = a ∧ p = b := by
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
      · have e := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
        rw [← e] at hab
        exact ⟨e, (Nat.prime_dvd_prime_iff_eq hp hb').mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hab)⟩
      · have e := (Nat.prime_dvd_prime_iff_eq hp hb').mp h
        rw [← e] at hab
        exact ⟨(Nat.prime_dvd_prime_iff_eq hp ha).mp (Nat.dvd_of_mul_dvd_mul_right hp.pos hab), e⟩
    obtain ⟨e1, e2⟩ := hpa
    exact ⟨s, by rw [hb, ← e1, ← e2], by rw [hg, ← e1, ← e2]⟩
  obtain ⟨s, h1, h2⟩ := key α hα hpα
  obtain ⟨s', h1', h2'⟩ := key β hβ hpβ
  have e : s = s' :=
    (Multiset.cons_inj_right p).mp ((Multiset.cons_inj_right p).mp (h1.symm.trans h1'))
  exact Subtype.ext (by rw [h2, h2', e])

/-- The atom merging the prime `q` (with `q ∥ n`) and another prime `r`. -/
theorem atom_qr {n q r : ℕ} (hn : 0 < n) (hq : q.Prime) (hr : r.Prime) (hqn : q ∣ n)
    (hrn : r ∣ n) (hqq : ¬ q * q ∣ n) (hqr : q ≠ r) :
    ∃ α : Factorization n, Cov (factorizationBottom hn) α ∧ q ∉ α.val ∧ q * r ∈ α.val ∧
      ∀ t ∈ α.val, t ≠ q * r → t.Prime := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (mem_bot hn hq hqn)
  have hrt : r ∈ t := by
    have h := mem_bot hn hr hrn
    rw [ht] at h
    rcases Multiset.mem_cons.mp h with h | h
    · exact absurd h.symm hqr
    · exact h
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hrt
  have h : (factorizationBottom hn).val = q ::ₘ r ::ₘ u := by rw [ht, hu]
  refine ⟨mergeF _ q r u h, cov_mergeF _ q r u h, ?_, Multiset.mem_cons_self _ _, ?_⟩
  · intro hm
    rcases Multiset.mem_cons.mp hm with e | hm
    · have : q * r = q * 1 := by rw [mul_one]; exact e.symm
      have := Nat.eq_of_mul_eq_mul_left hq.pos this
      exact hr.one_lt.ne' this
    · apply hqq
      have hp := factorization_prod (factorizationBottom hn).property
      rw [h] at hp
      simp only [Multiset.prod_cons] at hp
      rw [← hp]
      exact mul_dvd_mul_left q (dvd_mul_of_dvd_right (Multiset.dvd_prod hm) r)
  · intro x hx hne
    rcases Multiset.mem_cons.mp hx with e | hx
    · exact absurd e hne
    · exact prime_of_mem_bot hn
        (by rw [h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))

/-- **Two atoms avoid `q` when `q ∥ n` and `n` has two further primes.** -/
theorem two_atoms_out {n q r s : ℕ} (hn : 0 < n) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqn : q ∣ n) (hrn : r ∣ n) (hsn : s ∣ n) (hqq : ¬ q * q ∣ n) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) :
    ∃ α β : Factorization n, Cov (factorizationBottom hn) α ∧ Cov (factorizationBottom hn) β ∧
      q ∉ α.val ∧ q ∉ β.val ∧ α ≠ β := by
  obtain ⟨α, hα, hqα, hmα, -⟩ := atom_qr hn hq hr hqn hrn hqq hqr
  obtain ⟨β, hβ, hqβ, hmβ, hpβ⟩ := atom_qr hn hq hs hqn hsn hqq hqs
  refine ⟨α, β, hα, hβ, hqα, hqβ, fun e => ?_⟩
  rw [e] at hmα
  by_cases h : q * r = q * s
  · exact hrs (Nat.eq_of_mul_eq_mul_left hq.pos h)
  · have := hpβ _ hmα h
    rcases Nat.prime_mul_iff.mp this with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hr.one_lt.ne' h1
    · exact hq.one_lt.ne' h1

/-- **Automorphisms do not map `c_q` with `q ∥ n` to `c_p` with `p^2 ∣ n`**, when `n` has two
primes other than `q`. -/
theorem not_sq_of_map {n q p r s : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hqq : ¬ q * q ∣ n) (hr : r.Prime) (hs : s.Prime) (hrn : r ∣ n) (hsn : s ∣ n)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) : ¬ p * p ∣ n := by
  intro hpp
  obtain ⟨α, β, hα, hβ, hqα, hqβ, hne⟩ := two_atoms_out hn hq hr hs hqn hrn hsn hqq hqr hqs hrs
  have hcov : ∀ γ, Cov (factorizationBottom hn) γ → Cov (factorizationBottom hn) (ψ γ) := by
    intro γ hγ
    have := cov_map ψ hγ
    rwa [bot_map hn ψ] at this
  have hout : ∀ γ : Factorization n, q ∉ γ.val → p ∉ (ψ γ).val := by
    intro γ hγ h
    have h' := (le_singletonCoatom_iff hp hpn h1p (ψ γ)).mpr h
    rw [← hmap] at h'
    exact hγ ((le_singletonCoatom_iff hq hqn h1q γ).mp (ψ.le_iff_le.mp h'))
  exact hne (ψ.injective
    (atom_out_unique hn hp hpp (hcov α hα) (hcov β hβ) (hout α hqα) (hout β hqβ)))

theorem fac_eq_of_sq_iff {n p q : ℕ} (hn : n ≠ 0) (hp3 : ¬ p * p * p ∣ n)
    (hq3 : ¬ q * q * q ∣ n) (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n) (h : p * p ∣ n ↔ q * q ∣ n) :
    n.factorization p = n.factorization q := by
  have ep := fun k => hp.pow_dvd_iff_le_factorization (k := k) hn
  have eq := fun k => hq.pow_dvd_iff_le_factorization (k := k) hn
  have p1 : 1 ≤ n.factorization p := (ep 1).mp (by rwa [pow_one])
  have q1 : 1 ≤ n.factorization q := (eq 1).mp (by rwa [pow_one])
  have p3 : ¬ 3 ≤ n.factorization p := fun h3 =>
    hp3 (by have := (ep 3).mpr h3; rwa [pow_succ, pow_two] at this)
  have q3 : ¬ 3 ≤ n.factorization q := fun h3 =>
    hq3 (by have := (eq 3).mpr h3; rwa [pow_succ, pow_two] at this)
  have h2 : 2 ≤ n.factorization p ↔ 2 ≤ n.factorization q := by
    rw [← ep 2, ← eq 2, pow_two, pow_two]; exact h
  omega

/-- For `n ≠ p^2 q`: a prime `q ∥ n` and a prime `p ∥^2 n` (`p^2 ∣ n`, `p^3 ∤ n`) leave two
further distinct primes `r ≠ s`, both different from `q`. -/
theorem two_others {n q p : ℕ} (hn : n ≠ 0)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hqq : ¬ q * q ∣ n) (hpp : p * p ∣ n)
    (hp3 : ¬ p * p * p ∣ n) :
    ∃ r s, r.Prime ∧ s.Prime ∧ r ∣ n ∧ s ∣ n ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  have hpq : p ≠ q := fun e => hqq (e ▸ hpp)
  have hcop : Nat.Coprime (p * p) q := by
    have := (Nat.coprime_primes hp hq).mpr hpq
    exact Nat.coprime_mul_iff_left.mpr ⟨this, this⟩
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hpp hqn
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hn hm
  have hm1 : m ≠ 1 := by rintro rfl; rw [mul_one] at hm; exact hshape p q hp hq hpq hm
  have hs := Nat.minFac_prime hm1
  have hsm := Nat.minFac_dvd m
  have hsn : m.minFac ∣ n := by rw [hm]; exact dvd_mul_of_dvd_right hsm _
  refine ⟨p, m.minFac, hp, hs, dvd_trans (dvd_mul_right p p) hpp, hsn, hpq.symm, ?_, ?_⟩
  · intro e
    obtain ⟨k, hk⟩ := hsm
    apply hqq
    rw [hm, hk, ← e]
    exact ⟨p * p * k, by ring⟩
  · intro e
    obtain ⟨k, hk⟩ := hsm
    apply hp3
    rw [hm, hk, ← e]
    exact ⟨q * k, by ring⟩

theorem one_lt_div_of_mem {n q : ℕ} (c : Factorization n) (hc : c.val = {q, n / q}) :
    1 < n / q := by
  have hm : n / q ∈ c.val := by rw [hc]; simp
  have := factorization_factors c.property _ hm
  omega

/-- **Theorem 1.1 of the paper for every cube-free `n` other than `p^2 q`** (all of `W1`–`W4`
for this family, by local arguments: `coreRigid_all`, `map_singletonCoatom_cubefree`,
`not_sq_of_map`). Every automorphism of the factorization poset is induced by a permutation of
the primes preserving exponents. (For `n = p^2 q` the statement is false.) -/
theorem autFromPrimes_cubefree {n : ℕ} (hn0 : n ≠ 0) (hcube : ∀ p, p.Prime → ¬ p * p * p ∣ n)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q) : AutFromPrimes n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hcore : CoreRigid n := coreRigid_all n hpos (fun q hq e =>
    hcube q hq (by rw [e]; exact ⟨q * q, by ring⟩))
  apply autFromPrimes_of_coatomMap hn0 hcore
  intro ψ q hq hqn h1
  obtain ⟨q', hq', hq'n, hv⟩ := map_singletonCoatom_cubefree hcube ψ hq hqn h1
  have h1' : 1 < n / q' := one_lt_div_of_mem _ hv
  have hmap : ψ (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'n h1' := Subtype.ext hv
  have hmap' : ψ.symm (singletonCoatom hq' hq'n h1') = singletonCoatom hq hqn h1 := by
    rw [← hmap, OrderIso.symm_apply_apply]
  refine ⟨q', hq', hq'n, fac_eq_of_sq_iff hn0 (hcube q' hq') (hcube q hq) hq' hq hq'n hqn
    ⟨fun h => ?_, fun h => ?_⟩, hv⟩
  · by_contra hqq
    obtain ⟨r, s, hr, hs, hrn, hsn, hqr, hqs, hrs⟩ :=
      two_others hn0 hshape hq hq' hqn hqq h (hcube q' hq')
    exact not_sq_of_map hpos ψ hq hq' hqn hq'n h1 h1' hmap hqq hr hs hrn hsn hqr hqs hrs h
  · by_contra hqq
    obtain ⟨r, s, hr, hs, hrn, hsn, hqr, hqs, hrs⟩ :=
      two_others hn0 hshape hq' hq hq'n hqq h (hcube q hq)
    exact not_sq_of_map hpos ψ.symm hq' hq hq'n hqn h1' h1 hmap' hqq hr hs hrn hsn hqr hqs hrs h

/-! ### Theorem 1.1 for one colour, and the general case from (C)

* One colour (`autFromPrimes_prime_pow`): from `one_colour_rigid`.
* General `n`: the atoms outside `c_p` number `ω - 1`, `1` or `0` according as `p ∥ n`,
  `p^2 ∥ n` or `p^3 ∣ n` (`atom_qr`, `atom_out_sq`, `no_atom_out`). So an automorphism with
  `ψ c_q = c_p` keeps the exponent class `min(e, 3)` (`cube_iff_of_map`, `not_sq_of_map`),
  except for `n = p^2 q`. Hence (C) alone gives Theorem 1.1 whenever all exponents `≥ 3` are
  equal (`autFromPrimes_of_C`). What remains open in this local approach is (C) itself when
  some exponent is `≥ 3` (universality no longer characterises singleton coatoms: `{p^2, n/p^2}`
  is also universal), and the separation of different exponents `≥ 3`. -/

theorem autFromPrimes_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 6 ≤ k) :
    AutFromPrimes (p ^ k) := by
  intro ψ
  have hn0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hid : ∀ t, t ∣ p ^ k → primeMap id (primeMap id t) = t := fun t ht => by
    have ht0 : t ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ ht))
    rw [primeMap_id ht0, primeMap_id ht0]
  refine ⟨id, id, hid, hid, primeMap_id hn0, ?_⟩
  rw [one_colour_rigid hp hk ψ]
  ext x
  apply Subtype.ext
  show x.val = x.val.map (primeMap id)
  conv_lhs => rw [← Multiset.map_id x.val]
  apply Multiset.map_congr rfl
  intro t ht
  have := factorization_factors x.property t ht
  exact (primeMap_id (t := t) (by omega)).symm

theorem cov_bot_map {n : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    {γ : Factorization n} (hγ : Cov (factorizationBottom hn) γ) :
    Cov (factorizationBottom hn) (ψ γ) := by
  have := cov_map ψ hγ
  rwa [bot_map hn ψ] at this

theorem out_map {n q p : ℕ} (ψ : Factorization n ≃o Factorization n) (hq : q.Prime)
    (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q) (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    {γ : Factorization n} (hγ : q ∉ γ.val) : p ∉ (ψ γ).val := by
  intro h
  have h' := (le_singletonCoatom_iff hp hpn h1p (ψ γ)).mpr h
  rw [← hmap] at h'
  exact hγ ((le_singletonCoatom_iff hq hqn h1q γ).mp (ψ.le_iff_le.mp h'))

/-- **No atom avoids `p` when `p^3 ∣ n`.** -/
theorem no_atom_out {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp3 : p * p * p ∣ n)
    {α : Factorization n} (hα : Cov (factorizationBottom hn) α) : p ∈ α.val := by
  by_contra hpα
  obtain ⟨a, b, s, hb, hg⟩ := merge_of_cov hα
  have hps : p ∉ s := fun h => hpα (by rw [hg]; exact Multiset.mem_cons_of_mem h)
  have hpr : n = a * b * s.prod := by
    have := factorization_prod (factorizationBottom hn).property
    rw [hb] at this
    simp only [Multiset.prod_cons] at this
    rw [← this, mul_assoc]
  have hsd : ¬ p ∣ s.prod := by
    intro h
    obtain ⟨t, ht, hpt⟩ := (Nat.Prime.prime hp).exists_mem_multiset_dvd h
    have htp : t.Prime := prime_of_mem_bot hn
      (by rw [hb]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))
    exact hps ((Nat.prime_dvd_prime_iff_eq hp htp).mp hpt ▸ ht)
  have ha : a.Prime := prime_of_mem_bot hn (by rw [hb]; exact Multiset.mem_cons_self _ _)
  have hb' : b.Prime := prime_of_mem_bot hn
    (by rw [hb]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hc : Nat.Coprime p s.prod := (Nat.Prime.coprime_iff_not_dvd hp).mpr hsd
  have hc3 : Nat.Coprime (p * p * p) s.prod :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hc, hc⟩, hc⟩
  have hab : p * p * p ∣ a * b := hc3.dvd_of_dvd_mul_right (hpr ▸ hp3)
  have h1 : p ∣ a * b := dvd_trans ⟨p * p, by ring⟩ hab
  have hsq : ∀ c : ℕ, c.Prime → ¬ p * p ∣ c := by
    intro c hc' h2
    rcases hc'.eq_one_or_self_of_dvd _ h2 with h3 | h3
    · nlinarith [hp.two_le]
    · have h4 : (p * p).Prime := by rw [h3]; exact hc'
      rcases Nat.prime_mul_iff.mp h4 with ⟨-, h5⟩ | ⟨-, h5⟩ <;> exact hp.one_lt.ne' h5
  rw [show p * p * p = p * (p * p) by ring] at hab
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
    rw [← e] at hab
    exact hsq b hb' (Nat.dvd_of_mul_dvd_mul_left hp.pos hab)
  · have e := (Nat.prime_dvd_prime_iff_eq hp hb').mp h
    rw [← e, mul_comm a p] at hab
    exact hsq a ha (Nat.dvd_of_mul_dvd_mul_left hp.pos hab)

/-- The atom `{p^2} ∪ rest` avoids `p` when `p^2 ∥ n`. -/
theorem atom_out_sq {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpp : p * p ∣ n)
    (hp3 : ¬ p * p * p ∣ n) : ∃ α : Factorization n, Cov (factorizationBottom hn) α ∧ p ∉ α.val := by
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (mem_bot hn hp hpn)
  have hprod : n = p * t.prod := by
    have := factorization_prod (factorizationBottom hn).property
    rw [ht, Multiset.prod_cons] at this
    exact this.symm
  have hpt : p ∈ t := by
    have h2 : p ∣ t.prod := by
      rw [hprod] at hpp
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
    obtain ⟨x, hx, hpx⟩ := (Nat.Prime.prime hp).exists_mem_multiset_dvd h2
    have hxp : x.Prime := prime_of_mem_bot hn (by rw [ht]; exact Multiset.mem_cons_of_mem hx)
    exact (Nat.prime_dvd_prime_iff_eq hp hxp).mp hpx ▸ hx
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hpt
  have h : (factorizationBottom hn).val = p ::ₘ p ::ₘ u := by rw [ht, hu]
  refine ⟨mergeF _ p p u h, cov_mergeF _ p p u h, ?_⟩
  intro hm
  rcases Multiset.mem_cons.mp hm with e | hm
  · nlinarith [hp.two_le]
  · apply hp3
    rw [hprod, hu, Multiset.prod_cons, mul_assoc]
    exact mul_dvd_mul_left p (mul_dvd_mul_left p (Multiset.dvd_prod hm))

/-- Some atom avoids `q` unless `q^3 ∣ n`. -/
theorem atom_out_of_not_cube {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (h1q : 1 < n / q) (hq3 : ¬ q * q * q ∣ n) :
    ∃ α : Factorization n, Cov (factorizationBottom hn) α ∧ q ∉ α.val := by
  by_cases hqq : q * q ∣ n
  · exact atom_out_sq hn hq hqq hq3
  · have hm1 : n / q ≠ 1 := by omega
    have hr := Nat.minFac_prime hm1
    have hrn : (n / q).minFac ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hqn)
    have hqr : q ≠ (n / q).minFac := by
      intro e
      apply hqq
      obtain ⟨k, hk⟩ := Nat.minFac_dvd (n / q)
      rw [← e] at hk
      rw [← Nat.mul_div_cancel' hqn, hk]
      exact ⟨k, by ring⟩
    obtain ⟨α, hα, hqα, -, -⟩ := atom_qr hn hq hr hqn hrn hqq hqr
    exact ⟨α, hα, hqα⟩

theorem cube_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hp3 : p * p * p ∣ n) : q * q * q ∣ n := by
  by_contra hq3
  obtain ⟨α, hα, hqα⟩ := atom_out_of_not_cube hn hq hqn h1q hq3
  exact out_map ψ hq hp hqn hpn h1q h1p hmap hqα (no_atom_out hn hp hp3 (cov_bot_map hn ψ hα))

/-- **Automorphisms keep the exponent class `min(e, 3)` of singleton coatoms** (for
`n ≠ p^2 q`). -/
theorem cube_iff_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p) :
    q * q * q ∣ n ↔ p * p * p ∣ n := by
  have hmap' : ψ.symm (singletonCoatom hp hpn h1p) = singletonCoatom hq hqn h1q := by
    rw [← hmap, OrderIso.symm_apply_apply]
  exact ⟨cube_of_map hn ψ.symm hp hq hpn hqn h1p h1q hmap',
    cube_of_map hn ψ hq hp hqn hpn h1q h1p hmap⟩

theorem sq_iff_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p)
    (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hq3 : ¬ q * q * q ∣ n) (hp3 : ¬ p * p * p ∣ n) : q * q ∣ n ↔ p * p ∣ n := by
  have hmap' : ψ.symm (singletonCoatom hp hpn h1p) = singletonCoatom hq hqn h1q := by
    rw [← hmap, OrderIso.symm_apply_apply]
  constructor
  · intro h
    by_contra hpp
    obtain ⟨r, s, hr, hs, hrn, hsn, hpr, hps, hrs⟩ :=
      two_others hn.ne' hshape hp hq hpn hpp h hq3
    exact not_sq_of_map hn ψ.symm hp hq hpn hqn h1p h1q hmap' hpp hr hs hrn hsn hpr hps hrs h
  · intro h
    by_contra hqq
    obtain ⟨r, s, hr, hs, hrn, hsn, hqr, hqs, hrs⟩ :=
      two_others hn.ne' hshape hq hp hqn hqq h hp3
    exact not_sq_of_map hn ψ hq hp hqn hpn h1q h1p hmap hqq hr hs hrn hsn hqr hqs hrs h

/-- The paper's (C): automorphisms map singleton coatoms to singleton coatoms. -/
def SingletonCoatomsPreserved (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'}

/-- **Theorem 1.1 from (C)** (`W4` without the paper's H2, for shapes whose exponents `≥ 3`
are all equal): if `n ≠ q^5`, `n ≠ p^2 q`, (C) holds, and any two primes with cubes dividing
`n` have the same exponent, then every automorphism is induced by a permutation of the primes
preserving exponents. -/
theorem autFromPrimes_of_C {n : ℕ} (hn0 : n ≠ 0) (h5 : ∀ q, q.Prime → n ≠ q ^ 5)
    (hshape : ∀ p q, p.Prime → q.Prime → p ≠ q → n ≠ p * p * q)
    (hbig : ∀ p q, p.Prime → q.Prime → p * p * p ∣ n → q * q * q ∣ n →
      n.factorization p = n.factorization q)
    (hC : SingletonCoatomsPreserved n) : AutFromPrimes n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  apply autFromPrimes_of_coatomMap hn0 (coreRigid_all n hpos h5)
  intro ψ q hq hqn h1
  obtain ⟨q', hq', hq'n, hv⟩ := hC ψ q hq hqn h1
  have h1' : 1 < n / q' := one_lt_div_of_mem _ hv
  have hmap : ψ (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'n h1' := Subtype.ext hv
  refine ⟨q', hq', hq'n, ?_, hv⟩
  have hc := cube_iff_of_map hpos ψ hq hq' hqn hq'n h1 h1' hmap
  by_cases h3 : q * q * q ∣ n
  · exact hbig q' q hq' hq (hc.mp h3) h3
  · have h3' : ¬ q' * q' * q' ∣ n := fun h => h3 (hc.mpr h)
    exact fac_eq_of_sq_iff hn0 h3' h3 hq' hq hq'n hqn
      (sq_iff_of_map hpos ψ hshape hq hq' hqn hq'n h1 h1' hmap h3 h3').symm

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.CoreRigid
#print axioms OMA.S_oeis_a369713.aut_eq_refl_of_inducedAut_eq_refl
#print axioms OMA.S_oeis_a369713.addPrime_injective
#print axioms OMA.S_oeis_a369713.mergeF
#print axioms OMA.S_oeis_a369713.cov_mergeF
#print axioms OMA.S_oeis_a369713.xqM_mem
#print axioms OMA.S_oeis_a369713.xqF
#print axioms OMA.S_oeis_a369713.cover_xq
#print axioms OMA.S_oeis_a369713.fix_xq_or
#print axioms OMA.S_oeis_a369713.fix_xq
#print axioms OMA.S_oeis_a369713.inducedAut_fix_all_of_xq
#print axioms OMA.S_oeis_a369713.inducedAut_fix_all
#print axioms OMA.S_oeis_a369713.inducedAut_fix_of_mem
#print axioms OMA.S_oeis_a369713.refl_of_allEq
#print axioms OMA.S_oeis_a369713.allEq_pow_le_one
#print axioms OMA.S_oeis_a369713.fix_hook_one
#print axioms OMA.S_oeis_a369713.rigid_pow_two
#print axioms OMA.S_oeis_a369713.rigid_pow_three
#print axioms OMA.S_oeis_a369713.coreRigid_prime_pow
#print axioms OMA.S_oeis_a369713.primeMap
#print axioms OMA.S_oeis_a369713.primeMap_mul
#print axioms OMA.S_oeis_a369713.primeMap_zero
#print axioms OMA.S_oeis_a369713.primeMap_one
#print axioms OMA.S_oeis_a369713.primeMap_prime_pow
#print axioms OMA.S_oeis_a369713.primeMap_id
#print axioms OMA.S_oeis_a369713.primeMap_prod
#print axioms OMA.S_oeis_a369713.refines_map_primeMap
#print axioms OMA.S_oeis_a369713.primeMap_mem
#print axioms OMA.S_oeis_a369713.primeMap_map_map
#print axioms OMA.S_oeis_a369713.primeMapIso
#print axioms OMA.S_oeis_a369713.primeMapIso_val
#print axioms OMA.S_oeis_a369713.AutFromPrimes
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_coreRigid
#print axioms OMA.S_oeis_a369713.splitF
#print axioms OMA.S_oeis_a369713.splitF_le
#print axioms OMA.S_oeis_a369713.not_refines_sq
#print axioms OMA.S_oeis_a369713.count_three_le
#print axioms OMA.S_oeis_a369713.not_mem_three
#print axioms OMA.S_oeis_a369713.not_square_div
#print axioms OMA.S_oeis_a369713.fix_xq_bad
#print axioms OMA.S_oeis_a369713.coreRigid_all
#print axioms OMA.S_oeis_a369713.Adj
#print axioms OMA.S_oeis_a369713.UniversalCoatom
#print axioms OMA.S_oeis_a369713.universal_map
#print axioms OMA.S_oeis_a369713.mem_two
#print axioms OMA.S_oeis_a369713.mem_three
#print axioms OMA.S_oeis_a369713.mem_pair
#print axioms OMA.S_oeis_a369713.two_vals
#print axioms OMA.S_oeis_a369713.adj_singleton_aux
#print axioms OMA.S_oeis_a369713.singletonCoatom_universal
#print axioms OMA.S_oeis_a369713.perm_three
#print axioms OMA.S_oeis_a369713.adj_part
#print axioms OMA.S_oeis_a369713.not_universal_cubefree
#print axioms OMA.S_oeis_a369713.map_singletonCoatom_cubefree
#print axioms OMA.S_oeis_a369713.primeMap_inv
#print axioms OMA.S_oeis_a369713.primeMap_eq_self
#print axioms OMA.S_oeis_a369713.primeMap_prime
#print axioms OMA.S_oeis_a369713.eq_primeMapIso
#print axioms OMA.S_oeis_a369713.CoatomMapProp
#print axioms OMA.S_oeis_a369713.coatomPerm_spec
#print axioms OMA.S_oeis_a369713.coatomPerm_of_not
#print axioms OMA.S_oeis_a369713.coatomPerm_of_fix
#print axioms OMA.S_oeis_a369713.pair_eq
#print axioms OMA.S_oeis_a369713.coatomPerm_inv
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_coatomMap
#print axioms OMA.S_oeis_a369713.autFromPrimes_sqfree
#print axioms OMA.S_oeis_a369713.bot_map
#print axioms OMA.S_oeis_a369713.prime_of_mem_bot
#print axioms OMA.S_oeis_a369713.mem_bot
#print axioms OMA.S_oeis_a369713.atom_out_unique
#print axioms OMA.S_oeis_a369713.atom_qr
#print axioms OMA.S_oeis_a369713.two_atoms_out
#print axioms OMA.S_oeis_a369713.not_sq_of_map
#print axioms OMA.S_oeis_a369713.fac_eq_of_sq_iff
#print axioms OMA.S_oeis_a369713.two_others
#print axioms OMA.S_oeis_a369713.one_lt_div_of_mem
#print axioms OMA.S_oeis_a369713.autFromPrimes_cubefree
#print axioms OMA.S_oeis_a369713.autFromPrimes_prime_pow
#print axioms OMA.S_oeis_a369713.cov_bot_map
#print axioms OMA.S_oeis_a369713.out_map
#print axioms OMA.S_oeis_a369713.no_atom_out
#print axioms OMA.S_oeis_a369713.atom_out_sq
#print axioms OMA.S_oeis_a369713.atom_out_of_not_cube
#print axioms OMA.S_oeis_a369713.cube_of_map
#print axioms OMA.S_oeis_a369713.cube_iff_of_map
#print axioms OMA.S_oeis_a369713.sq_iff_of_map
#print axioms OMA.S_oeis_a369713.SingletonCoatomsPreserved
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_C

namespace OMA.S_oeis_a369713

attribute [local irreducible] factorizations

/-! # Several colours, part 2: exponents, (C) for a second family, faithfulness

Results of this part (all by local arguments, no finite computation):
* `count_eq_of_map` (`X2`): an automorphism with `ψ c_q = c_p` has `e_q = e_p`, for every
  `n ≠ a^2 b`. Hence `autFromPrimes_of_SCP`: Theorem 1.1 follows from (C) alone, for every
  `n ≠ q^5, a^2 b`.
* `map_singleton_small`: (C) for every singleton coatom `c_q` with `e_q ≤ 2`, in every `n`.
* `scp_big`, `autFromPrimes_big` (`X1`, `X3` for a family): (C) and Theorem 1.1 when one prime
  has exponent `≥ 6` and all others `≤ 2`; with `autFromPrimes_cubefree` this gives
  `autFromPrimes_of_one_big`.
* `primeMapIso_faithful`, `cardFactors_eq_of_iso` (`X4`, parts).
Not reached: (C) when two primes have exponent `≥ 3`, or one prime has exponent `3`, `4` or `5`
(the induction of `fix_big_of_fix_small` removes the other primes one at a time and needs the
rigidity of the one-colour poset of `p^a`, proved only for `a ≥ 6`, and needs the other
singleton coatoms to be fixed first, known only for exponents `≤ 2`);
the full shape recovery of Theorem 1.2. -/

/-! ## Exponents from the elements outside a singleton coatom (`X2`)

Write `B` for the bottom (the prime factors with multiplicity), `Ω = card B`, `e = count q B`.
An element `x` is outside `c_q` iff `q ∉ x`. Writing `x` as products of blocks of `B`, a block
other than `{q}` holds at most `2 (card - 1)` copies of `q` (`block_count`), so
`e + 2 card x ≤ 2 Ω` for every `x` outside `c_q` (`count_add_card_le`). Equality forces every
block to be a prime `≠ q` or `{q, q}` (`block_eq`), so for even `e` there is exactly one
element outside `c_q` of card `Ω - e/2` (`out_unique_even`), while for odd `e ≥ 3` there are two
(`{q^3, q^2, …}` and `{q r, q^2, …}`), and for `e = 1` there are `ω - 1`. These are statements
about the order alone (`OutAt`, `UniqAt`), so an automorphism with `ψ c_q = c_p` gives
`⌈e_q/2⌉ = ⌈e_p/2⌉` and the same parity, i.e. `e_q = e_p`, except for `n = p^2 q`
(`count_eq_of_map`). This generalises the atom count of `not_sq_of_map` / `cube_iff_of_map`
(the case `⌈e/2⌉ = 1`) and replaces the paper's H2 by a local argument. -/

theorem block_count (q : ℕ) : ∀ bl : Multiset (Multiset ℕ), (∀ B ∈ bl, B ≠ 0) →
    (∀ B ∈ bl, B ≠ {q}) → bl.sum.count q + 2 * bl.card ≤ 2 * bl.sum.card := by
  intro bl
  induction bl using Multiset.induction_on with
  | empty => simp
  | cons B bl ih =>
    intro h0 hq
    have ih' := ih (fun C hC => h0 C (Multiset.mem_cons_of_mem hC))
      (fun C hC => hq C (Multiset.mem_cons_of_mem hC))
    have hB0 := h0 B (Multiset.mem_cons_self _ _)
    have hBq := hq B (Multiset.mem_cons_self _ _)
    have key : B.count q + 2 ≤ 2 * B.card := by
      rcases Nat.lt_or_ge B.card 2 with h | h
      · have h1 : B.card = 1 := by have := Multiset.card_pos.mpr hB0; omega
        obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp h1
        have ht : q ≠ t := fun e => hBq (by rw [e])
        simp [ht]
      · have := Multiset.count_le_card q B
        omega
    simp only [Multiset.sum_cons, Multiset.count_add, Multiset.card_add, Multiset.card_cons]
    omega

theorem block_eq (q : ℕ) : ∀ bl : Multiset (Multiset ℕ), (∀ B ∈ bl, B ≠ 0) →
    (∀ B ∈ bl, B ≠ {q}) → bl.sum.count q + 2 * bl.card = 2 * bl.sum.card →
    ∃ k, 2 * k = bl.sum.count q ∧
      bl.map Multiset.prod = Multiset.replicate k (q * q) + bl.sum.filter (· ≠ q) := by
  intro bl
  induction bl using Multiset.induction_on with
  | empty => intro _ _ _; exact ⟨0, by simp, by simp⟩
  | cons B bl ih =>
    intro h0 hq heq
    have h0' : ∀ C ∈ bl, C ≠ 0 := fun C hC => h0 C (Multiset.mem_cons_of_mem hC)
    have hq' : ∀ C ∈ bl, C ≠ {q} := fun C hC => hq C (Multiset.mem_cons_of_mem hC)
    have hle := block_count q bl h0' hq'
    have hB0 := h0 B (Multiset.mem_cons_self _ _)
    have hBq := hq B (Multiset.mem_cons_self _ _)
    have key : B.count q + 2 ≤ 2 * B.card := by
      have := block_count q {B} (by simpa using hB0) (by simpa using hBq)
      simpa using this
    simp only [Multiset.sum_cons, Multiset.count_add, Multiset.card_add,
      Multiset.card_cons] at heq
    have hBe : B.count q + 2 = 2 * B.card := by omega
    obtain ⟨k, hk, hmap⟩ := ih h0' hq' (by omega)
    rcases Nat.lt_or_ge B.card 2 with h | h
    · have h1 : B.card = 1 := by have := Multiset.card_pos.mpr hB0; omega
      obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp h1
      have ht : q ≠ t := fun e => hBq (by rw [e])
      refine ⟨k, ?_, ?_⟩
      · simp [Multiset.sum_cons, ht, hk]
      · rw [Multiset.map_cons, hmap, Multiset.sum_cons, Multiset.filter_add,
          Multiset.filter_singleton, if_pos (Ne.symm ht)]
        simp only [Multiset.prod_singleton, Multiset.singleton_add]
        rw [Multiset.add_cons]
    · have hc := Multiset.count_le_card q B
      have h2 : B.card = 2 := by omega
      have hcq : B.count q = B.card := by omega
      have hBr : B = Multiset.replicate 2 q :=
        Multiset.eq_replicate.mpr ⟨h2, fun b hb => (Multiset.count_eq_card.mp hcq b hb).symm⟩
      subst hBr
      refine ⟨k + 1, ?_, ?_⟩
      · simp only [Multiset.sum_cons, Multiset.count_add, Multiset.count_replicate_self]
        omega
      · have hf : (Multiset.replicate 2 q).filter (· ≠ q) = 0 :=
          Multiset.filter_eq_nil.mpr (fun a ha => by
            rw [Multiset.eq_of_mem_replicate ha]; exact fun h => h rfl)
        rw [Multiset.map_cons, hmap, Multiset.sum_cons, Multiset.filter_add, hf, zero_add,
          Multiset.replicate_succ (q * q) k, Multiset.cons_add]
        congr 1
        simp [Multiset.replicate_succ]

/-- An element of `Factorization n` from a multiset with product `n` and factors `≥ 2`. -/
def mkF {n : ℕ} (v : Multiset ℕ) (hp : v.prod = n) (h2 : ∀ t ∈ v, 2 ≤ t) : Factorization n :=
  ⟨v, mem_factorizations_iff.mpr ⟨hp, h2⟩⟩

theorem mkF_val {n : ℕ} (v : Multiset ℕ) (hp : v.prod = n) (h2 : ∀ t ∈ v, 2 ≤ t) :
    (mkF v hp h2).val = v := rfl

theorem count_bot {n : ℕ} (hn : 0 < n) (q : ℕ) :
    (factorizationBottom hn).val.count q = n.factorization q := by
  show (n.primeFactorsList : Multiset ℕ).count q = _
  rw [Multiset.coe_count, Nat.primeFactorsList_count_eq]

theorem bot_split {n : ℕ} (hn : 0 < n) (q : ℕ) :
    (factorizationBottom hn).val = Multiset.replicate ((factorizationBottom hn).val.count q) q +
      (factorizationBottom hn).val.filter (· ≠ q) := by
  rw [← Multiset.filter_eq']
  exact (Multiset.filter_add_not (fun a => a = q) _).symm

theorem bot_prod_split {n : ℕ} (hn : 0 < n) (q : ℕ) :
    q ^ (factorizationBottom hn).val.count q * ((factorizationBottom hn).val.filter (· ≠ q)).prod
      = n := by
  have h := factorization_prod (factorizationBottom hn).property
  rw [bot_split hn q, Multiset.prod_add, Multiset.prod_replicate] at h
  exact h

theorem bot_card_split {n : ℕ} (hn : 0 < n) (q : ℕ) :
    (factorizationBottom hn).val.count q + ((factorizationBottom hn).val.filter (· ≠ q)).card
      = (factorizationBottom hn).val.card := by
  conv_rhs => rw [bot_split hn q]
  rw [Multiset.card_add, Multiset.card_replicate]

theorem mem_filter_bot {n q t : ℕ} (hn : 0 < n)
    (ht : t ∈ (factorizationBottom hn).val.filter (· ≠ q)) : t.Prime ∧ t ≠ q :=
  ⟨prime_of_mem_bot hn (Multiset.mem_of_mem_filter ht), (Multiset.mem_filter.mp ht).2⟩

/-- **The bound**: an element outside `c_q` has `e + 2 card ≤ 2 Ω`. -/
theorem count_add_card_le {n q : ℕ} (hn : 0 < n) (x : Factorization n) (hq : q ∉ x.val) :
    (factorizationBottom hn).val.count q + 2 * x.val.card ≤
      2 * (factorizationBottom hn).val.card := by
  obtain ⟨bl, hsum, hmap⟩ := factorizationBottom_le hn x
  have h2 := factorization_factors x.property
  have hc : x.val.card = bl.card := by
    have : x.val = bl.map Multiset.prod := hmap.symm
    rw [this, Multiset.card_map]
  rw [hc, ← hsum]
  apply block_count q bl
  · intro B hB h0
    have : (1 : ℕ) ∈ x.val := by
      have := Multiset.mem_map_of_mem Multiset.prod hB
      rw [h0, Multiset.prod_zero] at this
      exact hmap ▸ this
    have := h2 1 this
    omega
  · intro B hB hq'
    apply hq
    have := Multiset.mem_map_of_mem Multiset.prod hB
    rw [hq', Multiset.prod_singleton] at this
    exact hmap ▸ this

/-- **Equality case**: such an element is `{q^2 (e/2 times)} ∪ (primes ≠ q)`. -/
theorem out_eq_of_eq {n q : ℕ} (hn : 0 < n) (x : Factorization n) (hq : q ∉ x.val)
    (heq : (factorizationBottom hn).val.count q + 2 * x.val.card =
      2 * (factorizationBottom hn).val.card) :
    ∃ k, 2 * k = (factorizationBottom hn).val.count q ∧
      x.val = Multiset.replicate k (q * q) + (factorizationBottom hn).val.filter (· ≠ q) := by
  obtain ⟨bl, hsum, hmap⟩ := factorizationBottom_le hn x
  have h2 := factorization_factors x.property
  have hc : x.val.card = bl.card := by
    have : x.val = bl.map Multiset.prod := hmap.symm
    rw [this, Multiset.card_map]
  rw [hc, ← hsum] at heq
  have h0 : ∀ B ∈ bl, B ≠ 0 := by
    intro B hB h0
    have : (1 : ℕ) ∈ x.val := by
      have := Multiset.mem_map_of_mem Multiset.prod hB
      rw [h0, Multiset.prod_zero] at this
      exact hmap ▸ this
    have := h2 1 this
    omega
  have hq' : ∀ B ∈ bl, B ≠ {q} := by
    intro B hB hq'
    apply hq
    have := Multiset.mem_map_of_mem Multiset.prod hB
    rw [hq', Multiset.prod_singleton] at this
    exact hmap ▸ this
  obtain ⟨k, hk, hm⟩ := block_eq q bl h0 hq' heq
  refine ⟨k, by rw [← hsum]; exact hk, ?_⟩
  rw [← hmap, hm, hsum]

/-- **Uniqueness for even `e`.** -/
theorem out_unique {n q : ℕ} (hn : 0 < n) (x y : Factorization n) (hqx : q ∉ x.val)
    (hqy : q ∉ y.val)
    (hx : (factorizationBottom hn).val.count q + 2 * x.val.card =
      2 * (factorizationBottom hn).val.card)
    (hy : (factorizationBottom hn).val.count q + 2 * y.val.card =
      2 * (factorizationBottom hn).val.card) : x = y := by
  obtain ⟨k, hk, hxv⟩ := out_eq_of_eq hn x hqx hx
  obtain ⟨k', hk', hyv⟩ := out_eq_of_eq hn y hqy hy
  have : k = k' := by omega
  subst this
  exact Subtype.ext (by rw [hxv, hyv])

theorem two_le_of_prime_filter {n q t : ℕ} (hn : 0 < n)
    (ht : t ∈ (factorizationBottom hn).val.filter (· ≠ q)) : 2 ≤ t :=
  (mem_filter_bot hn ht).1.two_le

/-- The even element `{q^2 (k times)} ∪ (primes ≠ q)` when `e = 2k`. -/
theorem out_even_exists {n q k : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hk : (factorizationBottom hn).val.count q = 2 * k) :
    ∃ x : Factorization n, q ∉ x.val ∧
      (factorizationBottom hn).val.count q + 2 * x.val.card =
        2 * (factorizationBottom hn).val.card := by
  have hp := bot_prod_split hn q
  have hc := bot_card_split hn q
  set F := (factorizationBottom hn).val.filter (· ≠ q) with hF
  rw [hk] at hp hc
  refine ⟨mkF (Multiset.replicate k (q * q) + F) ?_ ?_, ?_, ?_⟩
  · rw [Multiset.prod_add, Multiset.prod_replicate, ← hp, pow_mul, sq]
  · intro t ht
    rcases Multiset.mem_add.mp ht with ht | ht
    · rw [Multiset.eq_of_mem_replicate ht]; nlinarith [hq.two_le]
    · exact two_le_of_prime_filter hn ht
  · intro h
    rw [mkF_val] at h
    rcases Multiset.mem_add.mp h with h | h
    · have := Multiset.eq_of_mem_replicate h
      nlinarith [hq.two_le]
    · exact (mem_filter_bot hn h).2 rfl
  · show _ + 2 * (Multiset.replicate k (q * q) + F).card = _
    rw [Multiset.card_add, Multiset.card_replicate, hk]
    omega

/-- The element `{q r} ∪ {q^2 (k times)} ∪ (primes ≠ q, one `r` removed)` when `e = 2k + 1`. -/
theorem out_qr {n q r k : ℕ} (hn : 0 < n) (hq : q.Prime) (hr : r.Prime) (hrn : r ∣ n)
    (hqr : q ≠ r) (hk : (factorizationBottom hn).val.count q = 2 * k + 1) :
    ∃ x : Factorization n, q ∉ x.val ∧ q * r ∈ x.val ∧ (∀ t ∈ x.val, t ≠ q * r → t ≠ q * q →
        t.Prime) ∧
      (factorizationBottom hn).val.count q + 2 * x.val.card + 1 =
        2 * (factorizationBottom hn).val.card := by
  have hp := bot_prod_split hn q
  have hc := bot_card_split hn q
  set F := (factorizationBottom hn).val.filter (· ≠ q) with hF
  rw [hk] at hp hc
  have hrF : r ∈ F := Multiset.mem_filter.mpr ⟨mem_bot hn hr hrn, Ne.symm hqr⟩
  have hpe := Multiset.prod_erase hrF
  have hce := Multiset.card_erase_add_one hrF
  refine ⟨mkF ((q * r) ::ₘ (Multiset.replicate k (q * q) + F.erase r)) ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.prod_cons, Multiset.prod_add, Multiset.prod_replicate, ← hp, ← hpe, pow_succ,
      pow_mul, sq]
    ring
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · nlinarith [hq.two_le, hr.two_le]
    rcases Multiset.mem_add.mp ht with ht | ht
    · rw [Multiset.eq_of_mem_replicate ht]; nlinarith [hq.two_le]
    · exact two_le_of_prime_filter hn (Multiset.mem_of_mem_erase ht)
  · intro h
    rw [mkF_val] at h
    rcases Multiset.mem_cons.mp h with h | h
    · have : q * 1 = q * r := by rw [mul_one]; exact h
      exact hr.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hq.pos this).symm
    rcases Multiset.mem_add.mp h with h | h
    · have := Multiset.eq_of_mem_replicate h
      nlinarith [hq.two_le]
    · exact (mem_filter_bot hn (Multiset.mem_of_mem_erase h)).2 rfl
  · rw [mkF_val]; exact Multiset.mem_cons_self _ _
  · intro t ht h1 h2
    rw [mkF_val] at ht
    rcases Multiset.mem_cons.mp ht with h | ht
    · exact absurd h h1
    rcases Multiset.mem_add.mp ht with ht | ht
    · exact absurd (Multiset.eq_of_mem_replicate ht) h2
    · exact (mem_filter_bot hn (Multiset.mem_of_mem_erase ht)).1
  · show _ + 2 * ((q * r) ::ₘ (Multiset.replicate k (q * q) + F.erase r)).card + 1 = _
    rw [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, hk]
    omega

/-- The element `{q^3} ∪ {q^2 (k times)} ∪ (primes ≠ q)` when `e = 2k + 3`. -/
theorem out_cube {n q k : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hk : (factorizationBottom hn).val.count q = 2 * k + 3) :
    ∃ x : Factorization n, q ∉ x.val ∧ q * q * q ∈ x.val ∧
      (factorizationBottom hn).val.count q + 2 * x.val.card + 1 =
        2 * (factorizationBottom hn).val.card := by
  have hp := bot_prod_split hn q
  have hc := bot_card_split hn q
  set F := (factorizationBottom hn).val.filter (· ≠ q) with hF
  rw [hk] at hp hc
  refine ⟨mkF ((q * q * q) ::ₘ (Multiset.replicate k (q * q) + F)) ?_ ?_, ?_, ?_, ?_⟩
  · rw [Multiset.prod_cons, Multiset.prod_add, Multiset.prod_replicate, ← hp, pow_add, pow_mul,
      sq]
    ring
  · intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · nlinarith [hq.two_le]
    rcases Multiset.mem_add.mp ht with ht | ht
    · rw [Multiset.eq_of_mem_replicate ht]; nlinarith [hq.two_le]
    · exact two_le_of_prime_filter hn ht
  · intro h
    rw [mkF_val] at h
    rcases Multiset.mem_cons.mp h with h | h
    · nlinarith [hq.two_le]
    rcases Multiset.mem_add.mp h with h | h
    · have := Multiset.eq_of_mem_replicate h
      nlinarith [hq.two_le]
    · exact (mem_filter_bot hn h).2 rfl
  · rw [mkF_val]; exact Multiset.mem_cons_self _ _
  · show _ + 2 * ((q * q * q) ::ₘ (Multiset.replicate k (q * q) + F)).card + 1 = _
    rw [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, hk]
    omega

theorem pow_dvd_iff_count {n q k : ℕ} (hn : 0 < n) (hq : q.Prime) :
    q ^ k ∣ n ↔ k ≤ (factorizationBottom hn).val.count q := by
  rw [count_bot hn q]
  exact hq.pow_dvd_iff_le_factorization hn.ne'

/-- Some element outside `c_q` has card `Ω - ⌈e/2⌉`. -/
theorem out_exists {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) :
    ∃ x : Factorization n, q ∉ x.val ∧
      2 * (factorizationBottom hn).val.card ≤
        (factorizationBottom hn).val.count q + 2 * x.val.card + 1 := by
  rcases Nat.even_or_odd' ((factorizationBottom hn).val.count q) with ⟨k, hk | hk⟩
  · obtain ⟨x, hx, he⟩ := out_even_exists hn hq hk
    exact ⟨x, hx, by omega⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hm1 : n / q ≠ 1 := by omega
      have hr := Nat.minFac_prime hm1
      have hrn : (n / q).minFac ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hqn)
      have hqr : q ≠ (n / q).minFac := by
        intro e
        have h2 : q ^ 2 ∣ n := by
          obtain ⟨m, hm⟩ := Nat.minFac_dvd (n / q)
          rw [← e] at hm
          rw [← Nat.mul_div_cancel' hqn, hm]
          exact ⟨m, by ring⟩
        have := (pow_dvd_iff_count hn hq).mp h2
        omega
      obtain ⟨x, hx, -, -, he⟩ := out_qr hn hq hr hrn hqr (k := 0) (by omega)
      exact ⟨x, hx, by omega⟩
    · obtain ⟨x, hx, -, he⟩ := out_cube hn hq (k := k - 1) (by omega)
      exact ⟨x, hx, by omega⟩

theorem not_prime_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a * b).Prime := by
  intro h
  rcases Nat.prime_mul_iff.mp h with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

/-- Two elements outside `c_p` of card `Ω - ⌈e/2⌉` when `e` is odd (another prime `q`, and for
`e = 1` a third prime `s`). -/
theorem two_out {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hqn : q ∣ n)
    (hpq : p ≠ q) (hodd : (factorizationBottom hn).val.count p % 2 = 1)
    (h3 : (factorizationBottom hn).val.count p = 1 → ∃ s, s.Prime ∧ s ∣ n ∧ p ≠ s ∧ q ≠ s) :
    ∃ x y : Factorization n, x ≠ y ∧ p ∉ x.val ∧ p ∉ y.val ∧
      (factorizationBottom hn).val.count p + 2 * x.val.card + 1 =
        2 * (factorizationBottom hn).val.card ∧
      (factorizationBottom hn).val.count p + 2 * y.val.card + 1 =
        2 * (factorizationBottom hn).val.card := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  by_cases h1 : (factorizationBottom hn).val.count p = 1
  · obtain ⟨s, hs, hsn, hps, hqs⟩ := h3 h1
    obtain ⟨x, hx, hmx, -, hex⟩ := out_qr hn hp hq hqn hpq (k := 0) (by omega)
    obtain ⟨y, hy, -, hty, hey⟩ := out_qr hn hp hs hsn hps (k := 0) (by omega)
    refine ⟨x, y, fun e => ?_, hx, hy, hex, hey⟩
    rw [e] at hmx
    by_cases h : p * q = p * s
    · exact hqs (Nat.eq_of_mul_eq_mul_left hp.pos h)
    by_cases h' : p * q = p * p
    · exact hpq (Nat.eq_of_mul_eq_mul_left hp.pos h').symm
    exact not_prime_mul hp2 hq2 (hty _ hmx h h')
  · obtain ⟨k, hk⟩ : ∃ k, (factorizationBottom hn).val.count p = 2 * k + 3 :=
      ⟨((factorizationBottom hn).val.count p - 3) / 2, by omega⟩
    obtain ⟨x, hx, hmx, hex⟩ := out_cube hn hp hk
    obtain ⟨y, hy, -, hty, hey⟩ := out_qr hn hp hq hqn hpq (k := k + 1) (by omega)
    refine ⟨x, y, fun e => ?_, hx, hy, hex, hey⟩
    rw [e] at hmx
    by_cases h : p * p * p = p * q
    · rw [mul_assoc] at h
      exact not_prime_mul hp2 hp2 (Nat.eq_of_mul_eq_mul_left hp.pos h ▸ hq)
    by_cases h' : p * p * p = p * p
    · nlinarith
    exact not_prime_mul (by nlinarith) hp2 (hty _ hmx h h')

/-- If `ψ c_q = c_p` then `e_p ≤ e_q + 1`, and `e_p ≤ e_q` when `e_q` is even. -/
theorem count_le_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p) (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p) :
    (factorizationBottom hn).val.count p ≤ (factorizationBottom hn).val.count q + 1 ∧
      ((factorizationBottom hn).val.count q % 2 = 0 →
        (factorizationBottom hn).val.count p ≤ (factorizationBottom hn).val.count q) := by
  constructor
  · obtain ⟨x, hx, he⟩ := out_exists hn hq hqn h1q
    have h := count_add_card_le hn (ψ x) (out_map ψ hq hp hqn hpn h1q h1p hmap hx)
    rw [orderIso_card] at h
    omega
  · intro hev
    obtain ⟨x, hx, he⟩ := out_even_exists hn hq (k := (factorizationBottom hn).val.count q / 2)
      (by omega)
    have h := count_add_card_le hn (ψ x) (out_map ψ hq hp hqn hpn h1q h1p hmap hx)
    rw [orderIso_card] at h
    omega

/-- The even exponent `e_q` and the odd `e_p = e_q - 1` cannot be swapped. -/
theorem no_even_odd {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p) (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b)
    (hev : (factorizationBottom hn).val.count q % 2 = 0)
    (hpq1 : (factorizationBottom hn).val.count p + 1 = (factorizationBottom hn).val.count q) :
    False := by
  have hpq : p ≠ q := by rintro rfl; omega
  have hmap' : ψ.symm (singletonCoatom hp hpn h1p) = singletonCoatom hq hqn h1q := by
    rw [← hmap, OrderIso.symm_apply_apply]
  have h3 : (factorizationBottom hn).val.count p = 1 →
      ∃ s, s.Prime ∧ s ∣ n ∧ p ≠ s ∧ q ≠ s := by
    intro h1
    have hpp : ¬ p * p ∣ n := fun h => by
      have := (pow_dvd_iff_count hn hp (k := 2)).mp (by rwa [sq]); omega
    have hqq : q * q ∣ n := by
      rw [← sq]; exact (pow_dvd_iff_count hn hq).mpr (by omega)
    have hq3 : ¬ q * q * q ∣ n := fun h => by
      have := (pow_dvd_iff_count hn hq (k := 3)).mp (by rwa [pow_succ, sq]); omega
    obtain ⟨r, s, hr, hs, hrn, hsn, hpr, hps, hrs⟩ :=
      two_others hn.ne' hshape hp hq hpn hpp hqq hq3
    by_cases hqr : q = r
    · exact ⟨s, hs, hsn, hps, fun e => hrs (hqr ▸ e)⟩
    · exact ⟨r, hr, hrn, hpr, hqr⟩
  obtain ⟨x, y, hxy, hx, hy, hex, hey⟩ := two_out hn hp hq hqn hpq (by omega) h3
  have hx' := out_map ψ.symm hp hq hpn hqn h1p h1q hmap' hx
  have hy' := out_map ψ.symm hp hq hpn hqn h1p h1q hmap' hy
  apply hxy
  apply ψ.symm.injective
  apply out_unique hn _ _ hx' hy'
  · rw [orderIso_card]; omega
  · rw [orderIso_card]; omega

/-- **Exponent preservation (`X2`)**: if `ψ c_q = c_p` then `e_q = e_p`, for `n ≠ a^2 b`. -/
theorem count_eq_of_map {n q p : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hp : p.Prime) (hqn : q ∣ n) (hpn : p ∣ n) (h1q : 1 < n / q)
    (h1p : 1 < n / p) (hmap : ψ (singletonCoatom hq hqn h1q) = singletonCoatom hp hpn h1p)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b) :
    n.factorization q = n.factorization p := by
  have hmap' : ψ.symm (singletonCoatom hp hpn h1p) = singletonCoatom hq hqn h1q := by
    rw [← hmap, OrderIso.symm_apply_apply]
  rw [← count_bot hn q, ← count_bot hn p]
  obtain ⟨a1, a2⟩ := count_le_of_map hn ψ hq hp hqn hpn h1q h1p hmap
  obtain ⟨b1, b2⟩ := count_le_of_map hn ψ.symm hp hq hpn hqn h1p h1q hmap'
  by_contra hne
  rcases Nat.mod_two_eq_zero_or_one ((factorizationBottom hn).val.count q) with hq2 | hq2
  · exact no_even_odd hn ψ hq hp hqn hpn h1q h1p hmap hshape hq2 (by omega)
  · rcases Nat.mod_two_eq_zero_or_one ((factorizationBottom hn).val.count p) with hp2 | hp2
    · exact no_even_odd hn ψ.symm hp hq hpn hqn h1p h1q hmap' hshape hp2 (by omega)
    · omega

/-- **Theorem 1.1 from (C) alone (`X3`, conditional on (C)).** For `n ≠ q^5`, `n ≠ a^2 b`: if
every automorphism maps singleton coatoms to singleton coatoms, every automorphism is induced
by a permutation of the primes preserving exponents. -/
theorem autFromPrimes_of_SCP {n : ℕ} (hn0 : n ≠ 0) (h5 : ∀ q, q.Prime → n ≠ q ^ 5)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b)
    (hC : SingletonCoatomsPreserved n) : AutFromPrimes n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  apply autFromPrimes_of_coatomMap hn0 (coreRigid_all n hpos h5)
  intro ψ q hq hqn h1
  obtain ⟨q', hq', hq'n, hv⟩ := hC ψ q hq hqn h1
  have h1' : 1 < n / q' := one_lt_div_of_mem _ hv
  have hmap : ψ (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'n h1' := Subtype.ext hv
  exact ⟨q', hq', hq'n, (count_eq_of_map hpos ψ hq hq' hqn hq'n h1 h1' hmap hshape).symm, hv⟩

/-! ## (C) for every prime of exponent `≤ 2`, in every `n`

A non-singleton coatom `{a, b}` with an atom outside it is not universal
(`singleton_of_universal_out`): if the atom merges the primes `s, t`, then `s t ∤ a`, `s t ∤ b`
(else the atom lies below, `atom_le_of_dvd`), and the coatom `{s t, n / (s t)}` shares no
divisibility with `{a, b}`. A singleton coatom `c_q` with `e_q ≤ 2` has an atom outside
(`atom_out_of_not_cube`), and automorphisms preserve atoms, `≤` and universality, so they map
such `c_q` to singleton coatoms (`map_singleton_small`). -/

theorem atom_le_of_dvd {n s t a b : ℕ} (hn : 0 < n) {rest : Multiset ℕ}
    (hb0 : (factorizationBottom hn).val = s ::ₘ t ::ₘ rest) (α c : Factorization n)
    (hα : α.val = (s * t) ::ₘ rest) (hc : c.val = a ::ₘ b ::ₘ 0) (hst : s * t ∣ a) :
    α ≤ c := by
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  have ht : t.Prime := prime_of_mem_bot hn
    (by rw [hb0]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hs : s.Prime := prime_of_mem_bot hn (by rw [hb0]; exact Multiset.mem_cons_self _ _)
  have hAB : (factorizationBottom hn).val =
      (a.primeFactorsList : Multiset ℕ) + (b.primeFactorsList : Multiset ℕ) := by
    show (n.primeFactorsList : Multiset ℕ) = _
    rw [← hab]
    exact Quot.sound (Nat.perm_primeFactorsList_mul (by omega) (by omega))
  have hAprod : (a.primeFactorsList : Multiset ℕ).prod = a := by
    rw [Multiset.prod_coe]; exact Nat.prod_primeFactorsList (by omega)
  have hBprod : (b.primeFactorsList : Multiset ℕ).prod = b := by
    rw [Multiset.prod_coe]; exact Nat.prod_primeFactorsList (by omega)
  have hsA : s ∈ (a.primeFactorsList : Multiset ℕ) := Multiset.mem_coe.mpr
    ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hs, dvd_trans (dvd_mul_right s t) hst⟩)
  obtain ⟨A1, hA1⟩ := Multiset.exists_cons_of_mem hsA
  have hA1p : s * A1.prod = a := by rw [← hAprod, hA1, Multiset.prod_cons]
  have htA1 : t ∣ A1.prod := by
    rw [← hA1p] at hst
    exact Nat.dvd_of_mul_dvd_mul_left hs.pos hst
  obtain ⟨x, hx, htx⟩ := (Nat.Prime.prime ht).exists_mem_multiset_dvd htA1
  have hxp : x.Prime := by
    have : x ∈ (a.primeFactorsList : Multiset ℕ) := by
      rw [hA1]; exact Multiset.mem_cons_of_mem hx
    exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp this)
  have htx' := (Nat.prime_dvd_prime_iff_eq ht hxp).mp htx
  subst htx'
  obtain ⟨A', hA'⟩ := Multiset.exists_cons_of_mem hx
  have hrest : rest = A' + (b.primeFactorsList : Multiset ℕ) := by
    have h := hb0.symm.trans hAB
    rw [hA1, hA', Multiset.cons_add, Multiset.cons_add] at h
    exact (Multiset.cons_inj_right t).mp ((Multiset.cons_inj_right s).mp h)
  show Refines α.val c.val
  rw [hα, hc, hrest, ← Multiset.cons_add,
    show a ::ₘ b ::ₘ (0 : Multiset ℕ) = {a} + {b} by simp]
  apply refines_add
  · have h := refines_singleton ((s * t) ::ₘ A')
    have hp : ((s * t) ::ₘ A').prod = a := by
      rw [Multiset.prod_cons, ← hA1p, hA', Multiset.prod_cons, mul_assoc]
    rwa [hp] at h
  · have h := refines_singleton (b.primeFactorsList : Multiset ℕ)
    rwa [hBprod] at h

theorem prime_of_mul_eq {s t k b : ℕ} (hs : s.Prime) (ht : t.Prime) (h : k * b = s * t)
    (hk : 2 ≤ k) (hb2 : 2 ≤ b) : b.Prime := by
  have hsd : s ∣ k * b := ⟨t, h⟩
  rcases (Nat.Prime.dvd_mul hs).mp hsd with ⟨k', rfl⟩ | ⟨b', rfl⟩
  · have h' : k' * b = t := by
      apply Nat.eq_of_mul_eq_mul_left hs.pos; rw [← h]; ring
    rcases Nat.prime_mul_iff.mp (h' ▸ ht) with ⟨-, h1⟩ | ⟨h2, -⟩
    · omega
    · exact h2
  · have h' : k * b' = t := by
      apply Nat.eq_of_mul_eq_mul_left hs.pos; rw [← h]; ring
    rcases Nat.prime_mul_iff.mp (h' ▸ ht) with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1, mul_one]; exact hs
    · omega

/-- **A non-singleton coatom with an atom outside it is not universal.** -/
theorem singleton_of_universal_out {n : ℕ} (hn : 0 < n) (c : Factorization n)
    (hU : UniversalCoatom c) {α : Factorization n} (hα : Cov (factorizationBottom hn) α)
    (hout : ¬ α ≤ c) : ∃ q, q.Prime ∧ q ∣ n ∧ c.val = {q, n / q} := by
  obtain ⟨a, b, hab0⟩ := Multiset.card_eq_two.mp hU.1
  have hc : c.val = a ::ₘ b ::ₘ 0 := by rw [hab0]; rfl
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  by_cases ha : a.Prime
  · refine ⟨a, ha, ⟨b, hab.symm⟩, ?_⟩
    rw [hc, ← hab, Nat.mul_div_cancel_left _ ha.pos]; rfl
  by_cases hb : b.Prime
  · refine ⟨b, hb, ⟨a, by rw [← hab, mul_comm]⟩, ?_⟩
    rw [hc, ← hab, Nat.mul_div_cancel _ hb.pos]; exact Multiset.cons_swap _ _ _
  exfalso
  obtain ⟨s, t, rest, hb0, hg⟩ := merge_of_cov hα
  have hs : s.Prime := prime_of_mem_bot hn (by rw [hb0]; exact Multiset.mem_cons_self _ _)
  have ht : t.Prime := prime_of_mem_bot hn
    (by rw [hb0]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hsa : ¬ s * t ∣ a := fun h => hout (atom_le_of_dvd hn hb0 α c hg hc h)
  have hsb : ¬ s * t ∣ b := fun h => hout (atom_le_of_dvd hn hb0 α c hg
    (by rw [hc]; exact Multiset.cons_swap _ _ _) h)
  set R := rest.prod with hR
  have hnR : s * t * R = n := by
    have := factorization_prod (factorizationBottom hn).property
    rw [hb0] at this
    simp only [Multiset.prod_cons] at this
    rw [← this, mul_assoc]
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, mul_zero] at hnR; omega
    · exact h
  have hs2 := hs.two_le
  have ht2 := ht.two_le
  have hR2 : 2 ≤ R := by
    by_contra hR1
    have hR1 : R = 1 := by omega
    rw [hR1, mul_one, ← hab] at hnR
    have hd : s ∣ a * b := ⟨t, hnR.symm⟩
    rcases (Nat.Prime.dvd_mul hs).mp hd with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · have ha' : 2 ≤ a' := by
        rcases (by omega : a' = 0 ∨ a' = 1 ∨ 2 ≤ a') with h | h | h
        · rw [h] at ha2; omega
        · rw [h, mul_one] at ha; exact absurd hs ha
        · exact h
      have : a' * b = t := by
        apply Nat.eq_of_mul_eq_mul_left hs.pos; rw [hnR]; ring
      exact not_prime_mul ha' hb2 (this ▸ ht)
    · have hb' : 2 ≤ b' := by
        rcases (by omega : b' = 0 ∨ b' = 1 ∨ 2 ≤ b') with h | h | h
        · rw [h] at hb2; omega
        · rw [h, mul_one] at hb; exact absurd hs hb
        · exact h
      have : a * b' = t := by
        apply Nat.eq_of_mul_eq_mul_left hs.pos; rw [hnR]; ring
      exact not_prime_mul ha2 hb' (this ▸ ht)
  let c' : Factorization n := mkF ((s * t) ::ₘ R ::ₘ 0)
    (by simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one]; exact hnR)
    (by
      intro x hx
      rcases mem_pair hx with rfl | rfl
      · nlinarith
      · exact hR2)
  have hc'v : c'.val = (s * t) ::ₘ R ::ₘ 0 := rfl
  have hne : c' ≠ c := by
    intro e
    have hm : s * t ∈ c.val := by rw [← e, hc'v]; exact Multiset.mem_cons_self _ _
    rw [hc] at hm
    rcases mem_pair hm with h | h
    · exact hsa (h ▸ dvd_refl _)
    · exact hsb (h ▸ dvd_refl _)
  rcases hU.2 c' (by rw [hc'v]; rfl) with e | hadj
  · exact hne e
  obtain ⟨y, hy, P, hP, hyP⟩ := adj_part hadj hU.1 hne
  rw [hc'v] at hy
  rw [hc] at hP
  rcases mem_pair hy with hy' | hy' <;> rcases mem_pair hP with hP' | hP' <;>
    rw [hy', hP'] at hyP
  · exact hsa hyP
  · exact hsb hyP
  · obtain ⟨k, hk⟩ := hyP
    have hk2 : k * b = s * t := by
      apply Nat.eq_of_mul_eq_mul_left hR0
      calc R * (k * b) = R * k * b := by ring
        _ = n := by rw [← hk, hab]
        _ = R * (s * t) := by rw [← hnR]; ring
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
    · rw [h, mul_zero] at hk; omega
    · rw [h, one_mul] at hk2; exact hsb (hk2 ▸ dvd_refl _)
    · exact hb (prime_of_mul_eq hs ht hk2 h hb2)
  · obtain ⟨k, hk⟩ := hyP
    have hk2 : k * a = s * t := by
      apply Nat.eq_of_mul_eq_mul_left hR0
      calc R * (k * a) = a * (R * k) := by ring
        _ = n := by rw [← hk, hab]
        _ = R * (s * t) := by rw [← hnR]; ring
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
    · rw [h, mul_zero] at hk; omega
    · rw [h, one_mul] at hk2; exact hsa (hk2 ▸ dvd_refl _)
    · exact ha (prime_of_mul_eq hs ht hk2 h ha2)

/-- **(C) for primes of exponent `≤ 2`, in every `n`.** -/
theorem map_singleton_small {n q : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) (hq3 : ¬ q * q * q ∣ n) :
    ∃ q', q'.Prime ∧ q' ∣ n ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', n / q'} := by
  obtain ⟨α, hα, hqα⟩ := atom_out_of_not_cube hn hq hqn h1 hq3
  have hout : ¬ ψ α ≤ ψ (singletonCoatom hq hqn h1) := by
    rw [ψ.le_iff_le, le_singletonCoatom_iff]; exact hqα
  exact singleton_of_universal_out hn _ (universal_map ψ (singletonCoatom_universal hq hqn h1))
    (cov_bot_map hn ψ hα) hout

/-! ## (C) when exactly one prime has exponent `≥ 3`, and it is `≥ 6` (`X1`, a family)

Local argument, by strong induction on `n` (`fix_big_of_fix_small`): let `p` be the only prime
with `p^3 ∣ n` (and `p^6 ∣ n`), and let `ψ` fix `c_s` for every other prime `s`. Take such an
`s = r`. The induced `τ_r` on `n / r` fixes `c'_s` for `s ≠ r, p` (Lemma 3.1(c)) and `c'_r`
(it maps `c'_r` to a singleton coatom by `map_singleton_small`, of the same exponent by
`count_eq_of_map`, and the others are taken); by induction it fixes `c'_p`, so `τ_r = id` by
`coreRigid_all`, and `ψ` fixes every factorization containing `r`. In particular it fixes
`y = {p, r, n / (p r)} < c_p`, so `ψ c_p` is an upper cover of `y`: `c_p`, `c_r` (taken) or
`{p r, n / (p r)}`. The last is excluded by the elements outside: every atom lies below `c_p`
(`p^3 ∣ n`), but if `r^2 ∥ n` the atom `{r^2, …}` is not below `{p r, n/(p r)}`, and if `r ∥ n`
the element `{p^2 r, …}` of card `Ω - 2` is not, while every element of card `Ω - 2` lies below
`c_p` (`e_p ≥ 5`, `count_add_card_le`). The base is one colour (`one_colour_rigid`). -/

theorem factor_dvd_of_le {n : ℕ} {x c : Factorization n} (h : x ≤ c) {t : ℕ}
    (ht : t ∈ x.val) : ∃ P ∈ c.val, t ∣ P := by
  obtain ⟨bl, hsum, hmap⟩ := h
  rw [← hsum] at ht
  obtain ⟨B, hB, htB⟩ := Multiset.mem_join.mp ht
  exact ⟨B.prod, hmap ▸ Multiset.mem_map_of_mem _ hB, Multiset.dvd_prod htB⟩

theorem eq_of_le_card {n : ℕ} {x y : Factorization n} (h : x ≤ y)
    (hc : x.val.card = y.val.card) : x = y :=
  Subtype.ext ((refines_card y.property h).2 hc.symm)

theorem bot_cons_cons {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpp : p * p ∣ n) :
    ∃ t, (factorizationBottom hn).val = p ::ₘ p ::ₘ t := by
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (mem_bot hn hp hpn)
  have hprod : n = p * t.prod := by
    have := factorization_prod (factorizationBottom hn).property
    rw [ht, Multiset.prod_cons] at this
    exact this.symm
  have hpt : p ∈ t := by
    have h2 : p ∣ t.prod := by
      rw [hprod] at hpp
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
    obtain ⟨x, hx, hpx⟩ := (Nat.Prime.prime hp).exists_mem_multiset_dvd h2
    have hxp : x.Prime := prime_of_mem_bot hn (by rw [ht]; exact Multiset.mem_cons_of_mem hx)
    exact (Nat.prime_dvd_prime_iff_eq hp hxp).mp hpx ▸ hx
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hpt
  exact ⟨u, by rw [ht, hu]⟩

theorem atom_sq_mem {n r : ℕ} (hn : 0 < n) (hr : r.Prime) (hrr : r * r ∣ n) :
    ∃ α : Factorization n, Cov (factorizationBottom hn) α ∧ r * r ∈ α.val := by
  obtain ⟨u, hu⟩ := bot_cons_cons hn hr hrr
  exact ⟨mergeF _ r r u hu, cov_mergeF _ r r u hu, Multiset.mem_cons_self _ _⟩

theorem elem_ppr {n p r : ℕ} (hn : 0 < n) (hp : p.Prime) (hr : r.Prime) (hpp : p * p ∣ n)
    (hrn : r ∣ n) (hpr : p ≠ r) :
    ∃ x : Factorization n, x.val.card + 2 = (factorizationBottom hn).val.card ∧
      p * p * r ∈ x.val := by
  obtain ⟨u, hu⟩ := bot_cons_cons hn hp hpp
  have hru : r ∈ u := by
    have h := mem_bot hn hr hrn
    rw [hu] at h
    rcases Multiset.mem_cons.mp h with h | h
    · exact absurd h.symm hpr
    rcases Multiset.mem_cons.mp h with h | h
    · exact absurd h.symm hpr
    · exact h
  obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hru
  have h0 : (factorizationBottom hn).val = p ::ₘ p ::ₘ r ::ₘ w := by rw [hu, hw]
  let x1 := mergeF _ p p (r ::ₘ w) h0
  have h1 : x1.val = (p * p) ::ₘ r ::ₘ w := rfl
  refine ⟨mergeF x1 (p * p) r w h1, ?_, Multiset.mem_cons_self _ _⟩
  show ((p * p * r) ::ₘ w).card + 2 = _
  rw [h0]
  simp only [Multiset.card_cons]

theorem not_sq_mul_of_pow {m p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h6 : p ^ 4 ∣ m) : m ≠ a * a * b := by
  intro e
  rw [e] at h6
  have hf := (hp.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne_zero ha.ne_zero) hb.ne_zero)).mp h6
  rw [Nat.factorization_mul (Nat.mul_ne_zero ha.ne_zero ha.ne_zero) hb.ne_zero, Nat.factorization_mul ha.ne_zero
    ha.ne_zero, Finsupp.add_apply, Finsupp.add_apply, ha.factorization, hb.factorization,
    Finsupp.single_apply, Finsupp.single_apply] at hf
  split_ifs at hf <;> omega

theorem not_pow_five_of_pow {m p : ℕ} (hp : p.Prime) (h6 : p ^ 6 ∣ m) :
    ∀ q, q.Prime → m ≠ q ^ 5 := by
  intro q hq e
  rw [e] at h6
  have hpq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p
      (by norm_num)) h6))
  subst hpq
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h6
  omega

/-- **The exclusion step.** `ψ c_p` is not `{p r, n / (p r)}`. -/
theorem exclude_pr {n p r M : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hpn : p ∣ n) (h1p : 1 < n / p)
    (h5 : p ^ 5 ∣ n) (hr3 : ¬ r * r * r ∣ n) (hM : p * r * M = n)
    (hv : (ψ (singletonCoatom hp hpn h1p)).val = (p * r) ::ₘ M ::ₘ 0) : False := by
  have hp3 : p * p * p ∣ n := dvd_trans ⟨p * p, by ring⟩ h5
  have hpp : p * p ∣ n := dvd_trans (dvd_mul_right _ p) hp3
  have hrn : r ∣ n := ⟨p * M, by rw [← hM]; ring⟩
  have hdiv : ∀ {t : ℕ}, t ∣ p * r ∨ t ∣ M → ∀ x : Factorization n, t ∈ x.val →
      x ≤ ψ (singletonCoatom hp hpn h1p) → True := fun _ _ _ _ => trivial
  clear hdiv
  have hfac : ∀ x : Factorization n, x ≤ ψ (singletonCoatom hp hpn h1p) → ∀ t ∈ x.val,
      t ∣ p * r ∨ t ∣ M := by
    intro x hx t ht
    obtain ⟨P, hP, htP⟩ := factor_dvd_of_le hx ht
    rw [hv] at hP
    rcases mem_pair hP with rfl | rfl
    · exact Or.inl htP
    · exact Or.inr htP
  by_cases hrr : r * r ∣ n
  · obtain ⟨α, hα, hmem⟩ := atom_sq_mem hn hr hrr
    have hle : α ≤ ψ (singletonCoatom hp hpn h1p) := by
      have h1 := cov_bot_map hn ψ.symm hα
      have h2 := no_atom_out hn hp hp3 h1
      have h3 := (le_singletonCoatom_iff hp hpn h1p _).mpr h2
      have h4 := ψ.monotone h3
      rwa [OrderIso.apply_symm_apply] at h4
    rcases hfac α hle _ hmem with h | h
    · have : r ∣ p := Nat.dvd_of_mul_dvd_mul_right hr.pos h
      exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp this).symm
    · exact hr3 (by rw [← hM]; exact ⟨p * (M / (r * r)), by
        obtain ⟨k, hk⟩ := h
        rw [hk, Nat.mul_div_cancel_left _ (Nat.mul_pos hr.pos hr.pos)]; ring⟩)
  · obtain ⟨x, hxc, hmem⟩ := elem_ppr hn hp hr hpp hrn hpr
    have hnot : ¬ x ≤ ψ (singletonCoatom hp hpn h1p) := by
      intro hle
      rcases hfac x hle _ hmem with h | h
      · have h' : p * r * p ∣ p * r * 1 := by rw [mul_one]; rwa [show p * p * r = p * r * p by ring] at h
        have := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hr.pos) h'
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      · apply hrr
        have : r ∣ M := dvd_trans ⟨p * p, by ring⟩ h
        obtain ⟨k, hk⟩ := this
        exact ⟨p * k, by rw [← hM, hk]; ring⟩
    have hnot' : p ∉ (ψ.symm x).val := by
      intro h
      apply hnot
      have h3 := (le_singletonCoatom_iff hp hpn h1p _).mpr h
      have h4 := ψ.monotone h3
      rwa [OrderIso.apply_symm_apply] at h4
    have hb := count_add_card_le hn (ψ.symm x) hnot'
    rw [orderIso_card] at hb
    have h5' := (pow_dvd_iff_count hn hp).mp h5
    omega

theorem one_lt_div_of_sq {m p : ℕ} (hp : p.Prime) (hm : 0 < m) (h : p * p ∣ m) : 1 < m / p := by
  obtain ⟨k, hk⟩ := h
  have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> [simp [h] at hk; skip] <;> omega
  rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  nlinarith [hp.two_le]

theorem ne_mul_of_pow {n p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (h6 : p ^ 2 ∣ n) :
    n ≠ p * r := by
  intro e
  rw [e, sq] at h6
  have := Nat.dvd_of_mul_dvd_mul_left hp.pos h6
  exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp this)

/-- **The big singleton coatom is fixed (`X1` for the family).** If `p^6 ∣ n`, every other
prime has exponent `≤ 2`, and `ψ` fixes `c_s` for every prime `s ≠ p`, then `ψ` fixes `c_p`. -/
theorem fix_big_of_fix_small : ∀ n, 0 < n → ∀ p (hp : p.Prime), p ^ 6 ∣ n →
    (∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n) →
    ∀ ψ : Factorization n ≃o Factorization n,
    (∀ s (hs : s.Prime) (hsn : s ∣ n) (h1 : 1 < n / s), s ≠ p →
      ψ (singletonCoatom hs hsn h1) = singletonCoatom hs hsn h1) →
    ∀ (hpn : p ∣ n) (h1p : 1 < n / p),
      ψ (singletonCoatom hp hpn h1p) = singletonCoatom hp hpn h1p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn p hp h6 hsmall ψ hfix hpn h1p
  by_cases hex : ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ p
  · obtain ⟨r, hr, hrn, hrp⟩ := hex
    have hpr : p ≠ r := Ne.symm hrp
    have hr3 := hsmall r hr hrp
    have hrpos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd hn hrn) hr.pos
    have h6m : p ^ 6 ∣ n / r := by
      have hcop : Nat.Coprime (p ^ 6) r :=
        Nat.Coprime.pow_left 6 ((Nat.coprime_primes hp hr).mpr hpr)
      apply hcop.dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' hrn]; exact h6
    have hpp_m : p * p ∣ n / r := dvd_trans ⟨p ^ 4, by ring⟩ h6m
    have h1r : 1 < n / r := by
      have := Nat.le_of_dvd hrpos hpp_m
      nlinarith [hp.two_le]
    have hcr := hfix r hr hrn h1r hrp
    set τ := inducedAut hr hrn h1r ψ hcr with hτdef
    have hsmall' : ∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n / r := fun s hs hsp h =>
      hsmall s hs hsp (dvd_trans h (Nat.div_dvd_of_dvd hrn))
    have hτs : ∀ s (hs : s.Prime) (hsm : s ∣ n / r) (h1s : 1 < n / r / s), s ≠ p → s ≠ r →
        τ (singletonCoatom hs hsm h1s) = singletonCoatom hs hsm h1s := by
      intro s hs hsm h1s hsp hsr
      exact inducedAut_fix hr hs (Ne.symm hsr) hrn h1r ψ hcr hsm h1s
        (fun hsn h1 => hfix s hs hsn h1 hsp)
    have hτr : ∀ (hrm : r ∣ n / r) (h1rm : 1 < n / r / r),
        τ (singletonCoatom hr hrm h1rm) = singletonCoatom hr hrm h1rm := by
      intro hrm h1rm
      obtain ⟨t, ht, htm, hv⟩ := map_singleton_small hrpos τ hr hrm h1rm (hsmall' r hr hrp)
      have h1t : 1 < n / r / t := one_lt_div_of_mem _ hv
      have hmapτ : τ (singletonCoatom hr hrm h1rm) = singletonCoatom ht htm h1t :=
        Subtype.ext hv
      have hce := count_eq_of_map hrpos τ hr ht hrm htm h1rm h1t hmapτ
        (fun a b ha hb _ => not_sq_mul_of_pow hp ha hb (dvd_trans (pow_dvd_pow p (by norm_num)) h6m))
      have htp : t ≠ p := by
        rintro rfl
        have h1 := (ht.pow_dvd_iff_le_factorization hrpos.ne').mp h6m
        have h2 : ¬ 3 ≤ (n / r).factorization r := fun h3 =>
          hsmall' r hr hrp (by
            have := (hr.pow_dvd_iff_le_factorization hrpos.ne').mpr h3
            rwa [pow_succ, sq] at this)
        omega
      by_cases htr : t = r
      · subst htr; exact hmapτ
      · have h2 := hτs t ht htm h1t htp htr
        have he : singletonCoatom hr hrm h1rm = singletonCoatom ht htm h1t :=
          τ.injective (hmapτ.trans h2.symm)
        have hv2 := congrArg Subtype.val he
        rcases pair_eq hv2 with ⟨h, -⟩ | ⟨h, h'⟩
        · exact absurd h.symm htr
        · exfalso
          have hmt : n / r = t * r := by
            rw [← Nat.mul_div_cancel' htm, ← h]
          have : p ∣ t * r := dvd_trans (dvd_pow_self p (by norm_num)) (hmt ▸ h6m)
          rcases (Nat.Prime.dvd_mul hp).mp this with h3 | h3
          · exact htp ((Nat.prime_dvd_prime_iff_eq hp ht).mp h3).symm
          · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h3)
    have hpm : p ∣ n / r := dvd_trans (dvd_mul_right p p) hpp_m
    have h1pm : 1 < n / r / p := one_lt_div_of_sq hp hrpos hpp_m
    have hτp : τ (singletonCoatom hp hpm h1pm) = singletonCoatom hp hpm h1pm := by
      apply ih (n / r) (Nat.div_lt_self hn hr.one_lt) hrpos p hp h6m hsmall' τ
      intro s hs hsm h1s hsp
      by_cases hsr : s = r
      · subst hsr; exact hτr hsm h1s
      · exact hτs s hs hsm h1s hsp hsr
    have hτid : τ = OrderIso.refl _ := by
      apply coreRigid_all (n / r) hrpos (not_pow_five_of_pow hp h6m) τ
      intro u hu hum h1u
      by_cases hup : u = p
      · subst hup; exact hτp
      by_cases hur : u = r
      · subst hur; exact hτr hum h1u
      · exact hτs u hu hum h1u hup hur
    have hbelow := fix_below_of_inducedAut_eq_refl hr hrn h1r ψ hcr hτid
    -- the element `y = {p, r, n / (p r)}`
    have hprn : p * r ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes hp hr).mpr hpr) hpn hrn
    obtain ⟨M, hM0⟩ := hprn
    have hM : p * r * M = n := hM0.symm
    have hM2 : 2 ≤ M := by
      rcases (by omega : M = 0 ∨ M = 1 ∨ 2 ≤ M) with h | h | h
      · rw [h, mul_zero] at hM; omega
      · rw [h, mul_one] at hM
        exact absurd hM.symm (ne_mul_of_pow hp hr hpr (dvd_trans (pow_dvd_pow p (by norm_num)) h6))
      · exact h
    let y : Factorization n := ⟨p ::ₘ r ::ₘ M ::ₘ 0, mem_three hp.two_le hr.two_le hM2 hM⟩
    have hyv : y.val = p ::ₘ r ::ₘ M ::ₘ 0 := rfl
    have hyr : y ≤ singletonCoatom hr hrn h1r := (le_singletonCoatom_iff hr hrn h1r y).mpr
      (by rw [hyv]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hψy := hbelow y hyr
    have hyp : y ≤ singletonCoatom hp hpn h1p := (le_singletonCoatom_iff hp hpn h1p y).mpr
      (by rw [hyv]; exact Multiset.mem_cons_self _ _)
    have hle : y ≤ ψ (singletonCoatom hp hpn h1p) := by
      have := ψ.monotone hyp; rwa [hψy] at this
    have hcard2 : (ψ (singletonCoatom hp hpn h1p)).val.card = 2 := by
      rw [orderIso_card]; show ({p, n / p} : Multiset ℕ).card = 2; simp
    have hcov : Cov y (ψ (singletonCoatom hp hpn h1p)) := ⟨hle, by rw [hcard2, hyv]; rfl⟩
    obtain ⟨a, b, s, hys, hcs⟩ := merge_of_cov hcov
    have hs1 : s.card = 1 := by
      have := congrArg Multiset.card hys
      rw [hyv] at this
      simp only [Multiset.card_cons, Multiset.card_zero] at this
      omega
    obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp hs1
    have hwy : w ∈ y.val := by
      rw [hys]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
        (Multiset.mem_singleton_self w))
    have hwmem : w ∈ (ψ (singletonCoatom hp hpn h1p)).val := by
      rw [hcs]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self w)
    have hcp2 : (singletonCoatom hp hpn h1p).val.card = 2 := by
      show ({p, n / p} : Multiset ℕ).card = 2; simp
    rw [hyv] at hwy
    rcases Multiset.mem_cons.mp hwy with hw | hwy
    · subst hw
      exact eq_of_le_card ((le_singletonCoatom_iff hp hpn h1p _).mpr hwmem)
        (by rw [hcard2, hcp2])
    rcases Multiset.mem_cons.mp hwy with hw | hwy
    · rw [hw] at hwmem
      exfalso
      have hcr2 : (singletonCoatom hr hrn h1r).val.card = 2 := by
        show ({r, n / r} : Multiset ℕ).card = 2; simp
      have h1 := eq_of_le_card ((le_singletonCoatom_iff hr hrn h1r _).mpr hwmem)
        (by rw [hcard2, hcr2])
      have h2 := ψ.injective (h1.trans hcr.symm)
      have h3 : r ∈ (singletonCoatom hp hpn h1p).val := by
        rw [h2]; show r ∈ ({r, n / r} : Multiset ℕ); simp
      have h4 : r = p ∨ r = n / p := by
        have : r ∈ ({p, n / p} : Multiset ℕ) := h3
        simpa using this
      rcases h4 with h4 | h4
      · exact hpr h4.symm
      · exact ne_mul_of_pow hp hr hpr (dvd_trans (pow_dvd_pow p (by norm_num)) h6)
          (by rw [h4, Nat.mul_div_cancel' hpn])
    · have hwM : w = M := by simpa using hwy
      subst hwM
      exfalso
      have hab : a * b = p * r := by
        have h1 := congrArg Multiset.prod hys
        rw [hyv] at h1
        simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one,
          Multiset.prod_singleton] at h1
        have h2 : p * r * w = a * b * w := by
          calc p * r * w = p * (r * w) := by ring
            _ = a * (b * w) := h1
            _ = a * b * w := by ring
        exact (Nat.eq_of_mul_eq_mul_right (by omega) h2).symm
      have hv : (ψ (singletonCoatom hp hpn h1p)).val = (p * r) ::ₘ w ::ₘ 0 := by
        rw [hcs, hab]; rfl
      exact exclude_pr hn ψ hp hr hpr hpn h1p (dvd_trans (pow_dvd_pow p (by norm_num)) h6) hr3 hM hv
  · push Not at hex
    obtain ⟨k, hk⟩ : ∃ k, n = p ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne'
      (fun {d} hd hdn => hex d hd hdn)⟩
    subst hk
    have h6k : 6 ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h6
    rw [one_colour_rigid hp h6k ψ]
    rfl

/-- The automorphism of a bijection `f` of the primes preserving exponents, and its values on
the singleton coatoms. -/
theorem exists_primeMapIso {n : ℕ} (hn : n ≠ 0) (f g : ℕ → ℕ)
    (hf : ∀ q ∈ n.primeFactors, f q ∈ n.primeFactors)
    (hg : ∀ q ∈ n.primeFactors, g q ∈ n.primeFactors)
    (hgf : ∀ q ∈ n.primeFactors, g (f q) = q) (hfg : ∀ q ∈ n.primeFactors, f (g q) = q)
    (hexp : ∀ q ∈ n.primeFactors, n.factorization (f q) = n.factorization q) :
    ∃ (hfg' : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
      (hgf' : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn' : primeMap f n = n),
      ∀ q (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (primeMapIso f g hfg' hgf' hn' (singletonCoatom hq hqn h1)).val = {f q, n / f q} := by
  have hsub : ∀ t, t ∣ n → t.primeFactors ⊆ n.primeFactors :=
    fun t ht => Nat.primeFactors_mono ht hn
  have ht0 : ∀ t, t ∣ n → t ≠ 0 := fun t ht h0 => by
    subst h0; exact hn (Nat.eq_zero_of_zero_dvd ht)
  have hfg' : ∀ t, t ∣ n → primeMap g (primeMap f t) = t := fun t ht =>
    primeMap_inv (ht0 t ht) (fun q hq => Nat.prime_of_mem_primeFactors (hf q (hsub t ht hq)))
      (fun q hq => hgf q (hsub t ht hq))
  have hgf' : ∀ t, t ∣ n → primeMap f (primeMap g t) = t := fun t ht =>
    primeMap_inv (ht0 t ht) (fun q hq => Nat.prime_of_mem_primeFactors (hg q (hsub t ht hq)))
      (fun q hq => hfg q (hsub t ht hq))
  have hn' : primeMap f n = n := primeMap_eq_self hn hf hg hgf hfg hexp
  refine ⟨hfg', hgf', hn', ?_⟩
  intro q hq hqn h1
  rw [primeMapIso_val]
  show ({q, n / q} : Multiset ℕ).map (primeMap f) = _
  have hnq0 : n / q ≠ 0 := by omega
  have hfq := primeMap_prime f hq
  have hfq0 : 0 < f q :=
    (Nat.prime_of_mem_primeFactors (hf q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩))).pos
  have hm := primeMap_mul f hq.ne_zero hnq0
  rw [Nat.mul_div_cancel' hqn, hn', hfq] at hm
  have hfnq : primeMap f (n / q) = n / f q := by
    conv_rhs => rw [hm]
    exact (Nat.mul_div_cancel_left _ hfq0).symm
  rw [show ({q, n / q} : Multiset ℕ) = q ::ₘ (n / q) ::ₘ 0 from rfl, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_zero, hfq, hfnq]
  rfl

/-- Two primes with the same singleton coatom are equal (when `n ≠ t t'`). -/
theorem prime_eq_of_val {n t t' : ℕ} (ht' : t' ∣ n) (h : ({t, n / t} : Multiset ℕ) = {t', n / t'})
    (hne : n ≠ t * t') : t = t' := by
  rcases pair_eq h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exfalso; apply hne
    rw [h1, Nat.div_mul_cancel ht']

open Classical in
/-- The map of the primes of exponent `≤ 2` induced by `ψ` (other numbers fixed). -/
noncomputable def smallPerm {n : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (s : ℕ) : ℕ :=
  if h : s.Prime ∧ s ∣ n ∧ 1 < n / s ∧ ¬ s * s * s ∣ n then
    Classical.choose (map_singleton_small hn ψ h.1 h.2.1 h.2.2.1 h.2.2.2)
  else s

theorem smallPerm_spec {n s : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (hs : s.Prime) (hsn : s ∣ n) (h1 : 1 < n / s) (h3 : ¬ s * s * s ∣ n) :
    (smallPerm hn ψ s).Prime ∧ smallPerm hn ψ s ∣ n ∧
      (ψ (singletonCoatom hs hsn h1)).val = {smallPerm hn ψ s, n / smallPerm hn ψ s} := by
  unfold smallPerm
  rw [dif_pos ⟨hs, hsn, h1, h3⟩]
  exact Classical.choose_spec (map_singleton_small hn ψ hs hsn h1 h3)

theorem smallPerm_of_not {n s : ℕ} (hn : 0 < n) (ψ : Factorization n ≃o Factorization n)
    (h : ¬ (s.Prime ∧ s ∣ n ∧ 1 < n / s ∧ ¬ s * s * s ∣ n)) : smallPerm hn ψ s = s := by
  unfold smallPerm
  rw [dif_neg h]

/-- **(C) for the family**: if `p^6 ∣ n` and every other prime has exponent `≤ 2`, every
automorphism maps singleton coatoms to singleton coatoms. The small ones by
`map_singleton_small`; for `c_p`, compose `ψ` with the inverse of the prime automorphism of
`smallPerm` and apply `fix_big_of_fix_small`. -/
theorem scp_big {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h6 : p ^ 6 ∣ n)
    (hsmall : ∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n) : SingletonCoatomsPreserved n := by
  have hp3 : p * p * p ∣ n := dvd_trans ⟨p ^ 3, by ring⟩ h6
  have hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b :=
    fun a b ha hb _ => not_sq_mul_of_pow hp ha hb (dvd_trans (pow_dvd_pow p (by norm_num)) h6)
  have hnpq : ∀ t t', t.Prime → t'.Prime → n ≠ t * t' := by
    intro t t' ht ht' e
    have h2 : p ^ 2 ∣ t * t' := e ▸ dvd_trans (pow_dvd_pow p (by norm_num)) h6
    have hpt : p ∣ t * t' := dvd_trans (dvd_pow_self p (by norm_num)) h2
    rcases (Nat.Prime.dvd_mul hp).mp hpt with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp ht).mp h; subst this
      rw [sq] at h2
      have := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
      have := (Nat.prime_dvd_prime_iff_eq hp ht').mp this; subst this
      have h3 : p ^ 3 ∣ p ^ 2 := by
        rw [sq]; exact e ▸ dvd_trans (pow_dvd_pow p (by norm_num)) h6
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp ht').mp h; subst this
      rw [sq, mul_comm t p] at h2
      have := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
      have := (Nat.prime_dvd_prime_iff_eq hp ht).mp this; subst this
      have h3 : p ^ 3 ∣ p ^ 2 := by
        rw [sq]; exact e ▸ dvd_trans (pow_dvd_pow p (by norm_num)) h6
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h3; omega
  have h1s : ∀ s, s.Prime → s ∣ n → s ≠ p → 1 < n / s := by
    intro s hs hsn hsp
    have hcop : Nat.Coprime (p * p) s :=
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes hp hs).mpr (Ne.symm hsp),
        (Nat.coprime_primes hp hs).mpr (Ne.symm hsp)⟩
    have hd : p * p ∣ n / s := by
      apply hcop.dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' hsn]; exact dvd_trans ⟨p ^ 4, by ring⟩ h6
    have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hsn) hs.pos) hd
    nlinarith [hp.two_le]
  have hcond : ∀ s, s.Prime → s ∣ n →
      ((s.Prime ∧ s ∣ n ∧ 1 < n / s ∧ ¬ s * s * s ∣ n) ↔ s ≠ p) := by
    intro s hs hsn
    constructor
    · rintro ⟨-, -, -, h⟩ rfl; exact h hp3
    · intro hsp; exact ⟨hs, hsn, h1s s hs hsn hsp, hsmall s hs hsp⟩
  -- properties of the induced map for any automorphism
  have key : ∀ φ : Factorization n ≃o Factorization n, ∀ s, s.Prime → s ∣ n → s ≠ p →
      (smallPerm hn φ s).Prime ∧ smallPerm hn φ s ∣ n ∧ smallPerm hn φ s ≠ p ∧
      n.factorization (smallPerm hn φ s) = n.factorization s ∧
      ∃ h1' : 1 < n / smallPerm hn φ s, ∀ (hs : s.Prime) (hsn : s ∣ n) (h1 : 1 < n / s)
        (hs' : (smallPerm hn φ s).Prime) (hsn' : smallPerm hn φ s ∣ n),
        φ (singletonCoatom hs hsn h1) = singletonCoatom hs' hsn' h1' := by
    intro φ s hs hsn hsp
    obtain ⟨hs', hsn', hv⟩ := smallPerm_spec hn φ hs hsn (h1s s hs hsn hsp) (hsmall s hs hsp)
    have h1' : 1 < n / smallPerm hn φ s := one_lt_div_of_mem _ hv
    have hmap : φ (singletonCoatom hs hsn (h1s s hs hsn hsp)) = singletonCoatom hs' hsn' h1' :=
      Subtype.ext hv
    have hce := count_eq_of_map hn φ hs hs' hsn hsn' _ h1' hmap hshape
    have hne : smallPerm hn φ s ≠ p := by
      intro e
      have h1 := (hp.pow_dvd_iff_le_factorization hn.ne').mp h6
      have h2 : ¬ 3 ≤ n.factorization s := fun h3 => hsmall s hs hsp (by
        have := (hs.pow_dvd_iff_le_factorization hn.ne').mpr h3
        rwa [pow_succ, sq] at this)
      rw [e] at hce
      omega
    exact ⟨hs', hsn', hne, hce.symm, h1', fun _ _ _ _ _ => hmap⟩
  intro ψ q hq hqn h1
  by_cases hqp : q ≠ p
  · exact map_singleton_small hn ψ hq hqn h1 (hsmall q hq hqp)
  push Not at hqp
  subst hqp
  set f := smallPerm hn ψ with hfdef
  set g := smallPerm hn ψ.symm with hgdef
  have hfp : f q = q := smallPerm_of_not hn ψ (fun h => (hcond q hq hqn).mp h rfl)
  have hgp : g q = q := smallPerm_of_not hn ψ.symm (fun h => (hcond q hq hqn).mp h rfl)
  have hmemf : ∀ (φ : Factorization n ≃o Factorization n), ∀ s ∈ n.primeFactors,
      smallPerm hn φ s ∈ n.primeFactors := by
    intro φ s hs
    obtain ⟨hsp, hsn, -⟩ := Nat.mem_primeFactors.mp hs
    by_cases hsq : s = q
    · rw [hsq, smallPerm_of_not hn φ (fun h => (hcond q hq hqn).mp h rfl)]
      exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
    · obtain ⟨h1, h2, -⟩ := key φ s hsp hsn hsq
      exact Nat.mem_primeFactors.mpr ⟨h1, h2, hn.ne'⟩
  have hinv : ∀ (φ : Factorization n ≃o Factorization n), ∀ s ∈ n.primeFactors,
      smallPerm hn φ.symm (smallPerm hn φ s) = s := by
    intro φ s hs
    obtain ⟨hsp, hsn, -⟩ := Nat.mem_primeFactors.mp hs
    by_cases hsq : s = q
    · rw [hsq, smallPerm_of_not hn φ (fun h => (hcond q hq hqn).mp h rfl),
        smallPerm_of_not hn φ.symm (fun h => (hcond q hq hqn).mp h rfl)]
    obtain ⟨hs', hsn', hne', -, h1', hmap⟩ := key φ s hsp hsn hsq
    have hm := hmap hsp hsn (h1s s hsp hsn hsq) hs' hsn'
    obtain ⟨ht, htn, -, -, h1t, hmap2⟩ := key φ.symm _ hs' hsn' hne'
    have hm2 := hmap2 hs' hsn' h1' ht htn
    have hback : φ.symm (singletonCoatom hs' hsn' h1') = singletonCoatom hsp hsn
        (h1s s hsp hsn hsq) := by rw [← hm, OrderIso.symm_apply_apply]
    rw [hback] at hm2
    exact prime_eq_of_val hsn (congrArg Subtype.val hm2).symm (hnpq _ _ ht hsp)
  obtain ⟨hfg', hgf', hn', hval⟩ := exists_primeMapIso hn.ne' f g (hmemf ψ) (hmemf ψ.symm)
    (hinv ψ) (fun s hs => by have := hinv ψ.symm s hs; rwa [OrderIso.symm_symm] at this)
    (fun s hs => by
      obtain ⟨hsp, hsn, -⟩ := Nat.mem_primeFactors.mp hs
      by_cases hsq : s = q
      · rw [hsq, hfp]
      · exact (key ψ s hsp hsn hsq).2.2.2.1)
  set Φ := primeMapIso f g hfg' hgf' hn' with hΦ
  have hfix : ∀ s (hs : s.Prime) (hsn : s ∣ n) (h1 : 1 < n / s), s ≠ q →
      (ψ.trans Φ.symm) (singletonCoatom hs hsn h1) = singletonCoatom hs hsn h1 := by
    intro s hs hsn h1s' hsq
    rw [OrderIso.trans_apply, OrderIso.symm_apply_eq]
    apply Subtype.ext
    rw [hval s hs hsn h1s']
    obtain ⟨hs', hsn', -, -, h1', hmap⟩ := key ψ s hs hsn hsq
    rw [hmap hs hsn h1s' hs' hsn']
    rfl
  have hbig := fix_big_of_fix_small n hn q hq h6 hsmall (ψ.trans Φ.symm) hfix hqn h1
  rw [OrderIso.trans_apply, OrderIso.symm_apply_eq] at hbig
  refine ⟨q, hq, hqn, ?_⟩
  rw [hbig, hval q hq hqn h1, hfp]

/-- **Theorem 1.1 for the family** (`X3`): if `p^6 ∣ n` and every other prime has exponent
`≤ 2`, every automorphism of the factorization poset of `n` is induced by a permutation of the
primes preserving exponents. Together with `autFromPrimes_cubefree` this covers every `n` in
which at most one prime has exponent `≥ 3`, that one having exponent `≥ 6` (`n ≠ p^2 q`). -/
theorem autFromPrimes_big {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h6 : p ^ 6 ∣ n)
    (hsmall : ∀ s, s.Prime → s ≠ p → ¬ s * s * s ∣ n) : AutFromPrimes n :=
  autFromPrimes_of_SCP hn.ne' (not_pow_five_of_pow hp h6)
    (fun a b ha hb _ => not_sq_mul_of_pow hp ha hb (dvd_trans (pow_dvd_pow p (by norm_num)) h6))
    (scp_big hn hp h6 hsmall)

/-! ## Summary theorem (`X3`) and faithfulness (`X4`) -/

/-- **Theorem 1.1 for every `n` with at most one prime of exponent `≥ 3`, that one of exponent
`≥ 6`** (and `n ≠ a^2 b`, where it is false). Cube-free `n`: `autFromPrimes_cubefree`;
otherwise `autFromPrimes_big`. -/
theorem autFromPrimes_of_one_big {n : ℕ} (hn : 0 < n)
    (hone : ∀ p q, p.Prime → q.Prime → p ≠ q → p * p * p ∣ n → ¬ q * q * q ∣ n)
    (hsix : ∀ p, p.Prime → p * p * p ∣ n → p ^ 6 ∣ n)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b) : AutFromPrimes n := by
  by_cases h : ∃ p, p.Prime ∧ p * p * p ∣ n
  · obtain ⟨p, hp, hp3⟩ := h
    exact autFromPrimes_big hn hp (hsix p hp hp3)
      (fun s hs hsp => hone p s hp hs (Ne.symm hsp) hp3)
  · push Not at h
    exact autFromPrimes_cubefree hn.ne' h hshape

/-- **Faithfulness**: a prime automorphism that is the identity comes from a map fixing every
prime of `n`, when `n` is not a prime or a product of two primes (for `n = p q` the swap acts
trivially). -/
theorem primeMapIso_faithful {n : ℕ} (hn : 0 < n) (hnp : ¬ n.Prime)
    (h2 : ∀ t t', t.Prime → t'.Prime → n ≠ t * t') (f g : ℕ → ℕ)
    (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn' : primeMap f n = n)
    (hf : ∀ q, q.Prime → q ∣ n → (f q).Prime)
    (hid : primeMapIso f g hfg hgf hn' = OrderIso.refl _) :
    ∀ q, q.Prime → q ∣ n → f q = q := by
  intro q hq hqn
  have h1 : 1 < n / q := by
    rcases Nat.lt_trichotomy (n / q) 1 with h | h | h
    · have := Nat.div_mul_cancel hqn; rw [Nat.lt_one_iff.mp h, zero_mul] at this; omega
    · have := Nat.div_mul_cancel hqn; rw [h, one_mul] at this; exact absurd (this ▸ hq) hnp
    · exact h
  have hv := congrArg (fun φ : Factorization n ≃o Factorization n =>
    (φ (singletonCoatom hq hqn h1)).val) hid
  simp only [OrderIso.refl_apply] at hv
  rw [primeMapIso_val] at hv
  change ({q, n / q} : Multiset ℕ).map (primeMap f) = {q, n / q} at hv
  rw [show ({q, n / q} : Multiset ℕ) = q ::ₘ (n / q) ::ₘ 0 from rfl, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_zero, primeMap_prime f hq] at hv
  have hfq := hf q hq hqn
  have hm := primeMap_mul f hq.ne_zero (Nat.pos_iff_ne_zero.mp (lt_trans Nat.zero_lt_one h1))
  rw [Nat.mul_div_cancel' hqn, hn', primeMap_prime f hq] at hm
  have hv' : ({f q, primeMap f (n / q)} : Multiset ℕ) = {q, n / q} := hv
  rcases pair_eq hv' with ⟨h, -⟩ | ⟨h, h'⟩
  · exact h
  · exfalso
    apply h2 (f q) q hfq hq
    rw [hm, h']

/-- An order isomorphism between factorization posets maps the bottom to the bottom. -/
theorem iso_bot {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (e : Factorization n ≃o Factorization m) :
    e (factorizationBottom hn) = factorizationBottom hm := by
  apply le_antisymm
  · have h := e.monotone (factorizationBottom_le hn (e.symm (factorizationBottom hm)))
    rwa [OrderIso.apply_symm_apply] at h
  · exact factorizationBottom_le hm _

/-- **Part of Theorem 1.2 (`X4`)**: isomorphic factorization posets have the same number of
prime factors with multiplicity, `Ω(n) = Ω(m)` (for `n, m ≥ 2`). -/
theorem cardFactors_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) :
    n.primeFactorsList.length = m.primeFactorsList.length := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have h := Order.coheight_orderIso e (factorizationBottom hn0)
  rw [iso_bot hn0 hm0 e, coheight_eq_card_sub_one _ _ rfl,
    coheight_eq_card_sub_one _ (factorizationBottom hn0) rfl] at h
  have h' : (factorizationBottom hm0).val.card - 1 = (factorizationBottom hn0).val.card - 1 := by
    exact_mod_cast h
  have c1 : (factorizationBottom hn0).val.card = n.primeFactorsList.length := Multiset.coe_card _
  have c2 : (factorizationBottom hm0).val.card = m.primeFactorsList.length := Multiset.coe_card _
  have l1 : n.primeFactorsList ≠ [] := fun h => by
    rcases (Nat.primeFactorsList_eq_nil n).mp h with h | h <;> omega
  have l2 : m.primeFactorsList ≠ [] := fun h => by
    rcases (Nat.primeFactorsList_eq_nil m).mp h with h | h <;> omega
  have p1 := List.length_pos_of_ne_nil l1
  have p2 := List.length_pos_of_ne_nil l2
  omega

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.block_count
#print axioms OMA.S_oeis_a369713.block_eq
#print axioms OMA.S_oeis_a369713.mkF
#print axioms OMA.S_oeis_a369713.mkF_val
#print axioms OMA.S_oeis_a369713.count_bot
#print axioms OMA.S_oeis_a369713.bot_split
#print axioms OMA.S_oeis_a369713.bot_prod_split
#print axioms OMA.S_oeis_a369713.bot_card_split
#print axioms OMA.S_oeis_a369713.mem_filter_bot
#print axioms OMA.S_oeis_a369713.count_add_card_le
#print axioms OMA.S_oeis_a369713.out_eq_of_eq
#print axioms OMA.S_oeis_a369713.out_unique
#print axioms OMA.S_oeis_a369713.two_le_of_prime_filter
#print axioms OMA.S_oeis_a369713.out_even_exists
#print axioms OMA.S_oeis_a369713.out_qr
#print axioms OMA.S_oeis_a369713.out_cube
#print axioms OMA.S_oeis_a369713.pow_dvd_iff_count
#print axioms OMA.S_oeis_a369713.out_exists
#print axioms OMA.S_oeis_a369713.not_prime_mul
#print axioms OMA.S_oeis_a369713.two_out
#print axioms OMA.S_oeis_a369713.count_le_of_map
#print axioms OMA.S_oeis_a369713.no_even_odd
#print axioms OMA.S_oeis_a369713.count_eq_of_map
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_SCP
#print axioms OMA.S_oeis_a369713.atom_le_of_dvd
#print axioms OMA.S_oeis_a369713.prime_of_mul_eq
#print axioms OMA.S_oeis_a369713.singleton_of_universal_out
#print axioms OMA.S_oeis_a369713.map_singleton_small
#print axioms OMA.S_oeis_a369713.factor_dvd_of_le
#print axioms OMA.S_oeis_a369713.eq_of_le_card
#print axioms OMA.S_oeis_a369713.bot_cons_cons
#print axioms OMA.S_oeis_a369713.atom_sq_mem
#print axioms OMA.S_oeis_a369713.elem_ppr
#print axioms OMA.S_oeis_a369713.not_sq_mul_of_pow
#print axioms OMA.S_oeis_a369713.not_pow_five_of_pow
#print axioms OMA.S_oeis_a369713.exclude_pr
#print axioms OMA.S_oeis_a369713.one_lt_div_of_sq
#print axioms OMA.S_oeis_a369713.ne_mul_of_pow
#print axioms OMA.S_oeis_a369713.fix_big_of_fix_small
#print axioms OMA.S_oeis_a369713.exists_primeMapIso
#print axioms OMA.S_oeis_a369713.prime_eq_of_val
#print axioms OMA.S_oeis_a369713.smallPerm_spec
#print axioms OMA.S_oeis_a369713.smallPerm_of_not
#print axioms OMA.S_oeis_a369713.scp_big
#print axioms OMA.S_oeis_a369713.autFromPrimes_big
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_one_big
#print axioms OMA.S_oeis_a369713.primeMapIso_faithful
#print axioms OMA.S_oeis_a369713.iso_bot
#print axioms OMA.S_oeis_a369713.cardFactors_eq_of_iso

namespace OMA.S_oeis_a369713

/-! ## (C) for every `n` with two distinct primes except `n = p^3 r`; Theorems 1.1 and 1.2

Plan (after the paper proof `ANS-255`, "condition (C), local proof"; differences are noted):

* **Universal coatoms** (`universal_form`, `ANS-255` Lemmas A1, A2): a universal coatom is
  `c_{p,k} = {p^k, n/p^k}` with `k = 1` (a singleton coatom) or `p ∣ n/p^k`. Non-universality is
  shown by exhibiting a coatom `{u, n/u}` with `u` incomparable under divisibility to both
  factors (`not_universal_of_quad`). In case (i) of A1, `u = s t` suffices (ANS-255 uses
  `u = s t^{e_t}`).
* **Common lower covers** (`common_lower_eq`, Lemma C1 in the case used, one side a singleton
  coatom; `two_common_generic`, Lemma C2): `c_p` and `c_{p,k}` (`k ≥ 2`) have two common lower
  covers, while `c_q` and `{r^j, n/r^j}` (`r ≠ q`) have at most one.
* **Lower-cover count** `L = lowerCount` (Lemmas L0, L1): `L({a, b}) = coat(a) + coat(b)` for
  `a ≠ b` (`lowerCount_pair`), `coat(x) = ⌊(τ(x) - 1)/2⌋` (`coat_formula`), hence
  `L(c_{p,k}) = ⌊k/2⌋ + ⌊((e-k+1) T - 1)/2⌋` (`lowerCount_pk`) and `L(c_{p,k}) ≤ L(c_p)`, with
  equality only for `k = 2`, `T = τ(R_p) ∈ {2, 3}` (`3` only for even `e`) (`L_ineq`).
* **(C)** (`scp_general`): if `ψ c_q = c_{p,k}` with `k ≥ 2`, then `ψ⁻¹ c_p = c_{q,j}`, `j ≥ 2`,
  and `L(c_p) = L(c_{q,j}) ≤ L(c_q) = L(c_{p,k}) ≤ L(c_p)`. `ANS-255` needs strict inequality and
  so excludes `n = p^e r` (`e ≥ 3`) and `n = p^e r^2` (`e` even), treating `(5,1)`, `(4,2)` by
  hand with a count `D2`. Here the equality case is closed for all such `n` by a new invariant
  (`TwoThin`): `c_{p,2}` has two lower covers with at most two upper covers each
  (`{p, p, n/p^2}`, `{p^2, p^2, n/p^4}`, needs `p^4 ∣ n`, `twoThin_p2`), while `c_q` has at
  most one unless `n / q` is a square (`not_twoThin_singleton`), and `τ(n/q) = e_q τ(R_q)` is
  even in the equality case. The only remaining exception is `n = p^3 r`, where (C) is false.
* **Theorem 1.1** (`autFromPrimes_multi`, `autFromPrimes_of_six`): with `autFromPrimes_of_SCP`
  and `autFromPrimes_prime_pow`, every automorphism comes from the primes when `Ω(n) ≥ 6`,
  and for every `n` with two distinct primes other than `a^2 b` and `p^3 r`.
* **Theorem 1.2** (`expMultiset_eq_of_iso`): the same argument works for isomorphisms
  `Factorization n ≃o Factorization m` (`scp_iso`); singleton coatoms correspond, their lower
  intervals give `Factorization (n/q) ≃o Factorization (m/σ q)` (`quotIso`), and a strong
  induction on `Ω` with a counting step (`count_step`) recovers the exponents. -/

instance factorization_finite (n : ℕ) : Finite (Factorization n) :=
  (factorizations n).finite_toSet.to_subtype

/-- A coatom given by a pair of factors. -/
def pairF {n : ℕ} (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) : Factorization n :=
  ⟨a ::ₘ b ::ₘ 0, mem_two ha hb h⟩

theorem pair_eq' {x u y v : ℕ} (h : x ::ₘ u ::ₘ 0 = y ::ₘ v ::ₘ 0) :
    (x = y ∧ u = v) ∨ (x = v ∧ u = y) := pair_eq h

theorem dvd_of_mul_eq_of_dvd {a b u v : ℕ} (h : u * v = a * b) (ha : 0 < a) (hva : v ∣ a) :
    b ∣ u := by
  obtain ⟨w, rfl⟩ := hva
  have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  refine ⟨w, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hv
  rw [mul_comm v u, h]; ring

/-- **Non-adjacency test** (`ANS-255`, Lemma 0b, one direction): if `u v = n` and `u` is
incomparable under divisibility with both `a` and `b`, the coatom `{a, b}` is not universal
(the coatom `{u, v}` is not adjacent to it). -/
theorem not_universal_of_quad {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (u v : ℕ) (huv : u * v = n)
    (h1 : ¬ u ∣ a) (h2 : ¬ u ∣ b) (h3 : ¬ a ∣ u) (h4 : ¬ b ∣ u) : ¬ UniversalCoatom c := by
  rintro ⟨hc2, hU⟩
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  have hu2 : 2 ≤ u := by
    rcases Nat.lt_or_ge u 2 with h | h
    · interval_cases u
      · exact absurd (dvd_zero a) h3
      · exact absurd (one_dvd a) h1
    · exact h
  have hv2 : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with h | h
    · interval_cases v
      · simp at huv; subst huv; nlinarith
      · rw [mul_one] at huv
        exact absurd ⟨b, by rw [huv, hab]⟩ h3
    · exact h
  let c' : Factorization n := pairF u v hu2 hv2 huv
  have hne : c' ≠ c := by
    intro e
    have : u ∈ c.val := by rw [← e]; show u ∈ u ::ₘ v ::ₘ 0; exact Multiset.mem_cons_self _ _
    rw [hc] at this
    rcases mem_pair this with h | h
    · exact h1 (h ▸ dvd_rfl)
    · exact h2 (h ▸ dvd_rfl)
  rcases hU c' (by simp [c', pairF]) with e | hadj
  · exact hne e
  obtain ⟨y, hy, P, hP, hyP⟩ := adj_part hadj hc2 hne
  rw [hc] at hP
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  rcases mem_pair hy with hy | hy <;> rcases mem_pair hP with hP | hP <;> rw [hy, hP] at hyP
  · exact h1 hyP
  · exact h2 hyP
  · exact h4 (dvd_of_mul_eq_of_dvd (huv.trans hab.symm) ha0 hyP)
  · exact h3 (dvd_of_mul_eq_of_dvd (by rw [huv, ← hab, mul_comm]) hb0 hyP)

theorem prime_eq_of_dvd_pow {s t k : ℕ} (hs : s.Prime) (ht : t.Prime) (h : s ∣ t ^ k) : s = t :=
  (Nat.prime_dvd_prime_iff_eq hs ht).mp (hs.dvd_of_dvd_pow h)

/-- Case (ii) of `ANS-255`, Lemma A1: two distinct primes dividing both `a` and `b`. -/
theorem not_universal_shared {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t)
    (hsa : s ∣ a) (hsb : s ∣ b) (hta : t ∣ a) (htb : t ∣ b) : ¬ UniversalCoatom c := by
  intro hU
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hn0 : n ≠ 0 := by rw [← hab]; exact mul_ne_zero ha0 hb0
  set M := max (a.factorization s) (b.factorization s) with hM
  have hfa : 1 ≤ a.factorization s := (hs.pow_dvd_iff_le_factorization ha0).mp (by simpa using hsa)
  have hfb : 1 ≤ b.factorization s := (hs.pow_dvd_iff_le_factorization hb0).mp (by simpa using hsb)
  have hun : s ^ (M + 1) ∣ n := by
    rw [hs.pow_dvd_iff_le_factorization hn0, ← hab, Nat.factorization_mul ha0 hb0]
    simp only [Finsupp.add_apply]
    omega
  refine not_universal_of_quad c hc (s ^ (M + 1)) (n / s ^ (M + 1)) (Nat.mul_div_cancel' hun)
    ?_ ?_ ?_ ?_ hU
  · rw [hs.pow_dvd_iff_le_factorization ha0]; omega
  · rw [hs.pow_dvd_iff_le_factorization hb0]; omega
  · intro h
    exact hst (prime_eq_of_dvd_pow ht hs (dvd_trans hta h)).symm
  · intro h
    exact hst (prime_eq_of_dvd_pow ht hs (dvd_trans htb h)).symm

theorem other_prime {x s : ℕ} (hx : 2 ≤ x) (hpp : ∀ p k, p.Prime → x ≠ p ^ k) :
    ∃ t, t.Prime ∧ t ∣ x ∧ t ≠ s := by
  by_contra h
  push Not at h
  exact hpp s _ (by
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    have := h p hp hpx; subst this; exact hp)
    (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hd hdx => h _ hd hdx))

/-- **`ANS-255`, Lemma A1**: in a universal coatom `{a, b}`, `a` or `b` is a prime power. -/
theorem universal_primePow {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hU : UniversalCoatom c) :
    ∃ p k, p.Prime ∧ (a = p ^ k ∨ b = p ^ k) := by
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  by_contra hno
  push Not at hno
  have hpa : ∀ p k, p.Prime → a ≠ p ^ k := fun p k hp => (hno p k hp).1
  have hpb : ∀ p k, p.Prime → b ≠ p ^ k := fun p k hp => (hno p k hp).2
  have hc' : c.val = b ::ₘ a ::ₘ 0 := by rw [hc]; exact Multiset.cons_swap _ _ _
  by_cases hi : ∃ s, s.Prime ∧ s ∣ a ∧ ¬ s ∣ b
  · obtain ⟨s, hs, hsa, hsb⟩ := hi
    by_cases hj : ∃ t, t.Prime ∧ t ∣ b ∧ ¬ t ∣ a
    · obtain ⟨t, ht, htb, hta⟩ := hj
      obtain ⟨s2, hs2, hs2a, hs2s⟩ := other_prime ha2 hpa (s := s)
      obtain ⟨t2, ht2, ht2b, ht2t⟩ := other_prime hb2 hpb (s := t)
      have hst : s * t ∣ n := hab ▸ mul_dvd_mul hsa htb
      refine not_universal_of_quad c hc (s * t) (n / (s * t)) (Nat.mul_div_cancel' hst)
        ?_ ?_ ?_ ?_ hU
      · exact fun h => hta (dvd_trans (dvd_mul_left t s) h)
      · exact fun h => hsb (dvd_trans (dvd_mul_right s t) h)
      · intro h
        rcases (Nat.Prime.dvd_mul hs2).mp (dvd_trans hs2a h) with h' | h'
        · exact hs2s ((Nat.prime_dvd_prime_iff_eq hs2 hs).mp h')
        · exact hta ((Nat.prime_dvd_prime_iff_eq hs2 ht).mp h' ▸ hs2a)
      · intro h
        rcases (Nat.Prime.dvd_mul ht2).mp (dvd_trans ht2b h) with h' | h'
        · exact hsb ((Nat.prime_dvd_prime_iff_eq ht2 hs).mp h' ▸ ht2b)
        · exact ht2t ((Nat.prime_dvd_prime_iff_eq ht2 ht).mp h')
    · push Not at hj
      obtain ⟨t, ht, htb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
      obtain ⟨t2, ht2, ht2b, ht2t⟩ := other_prime hb2 hpb (s := t)
      exact not_universal_shared c hc' ht ht2 (Ne.symm ht2t) htb (hj t ht htb) ht2b
        (hj t2 ht2 ht2b) hU
  · push Not at hi
    obtain ⟨s, hs, hsa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    obtain ⟨s2, hs2, hs2a, hs2s⟩ := other_prime ha2 hpa (s := s)
    exact not_universal_shared c hc hs hs2 (Ne.symm hs2s) hsa (hi s hs hsa) hs2a
      (hi s2 hs2 hs2a) hU

theorem universal_form_aux {n : ℕ} (c : Factorization n) {a b p k : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hU : UniversalCoatom c) (hp : p.Prime) (ha : a = p ^ k) :
    ∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0 ∧
      (k = 1 ∨ p ∣ n / p ^ k) := by
  obtain ⟨ha2, hb2, hab⟩ := two_vals c hc
  subst ha
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at ha2
    · exact h
  have hpk : p ^ k ∣ n := ⟨b, hab.symm⟩
  have hb : n / p ^ k = b := by rw [← hab, Nat.mul_div_cancel_left _ (by positivity)]
  by_cases hk1 : k = 1
  · exact ⟨p, k, hp, hk, hpk, by rw [hb, hc], Or.inl hk1⟩
  by_cases hpb : p ∣ b
  · exact ⟨p, k, hp, hk, hpk, by rw [hb, hc], Or.inr (hb ▸ hpb)⟩
  by_cases hbp : b.Prime
  · refine ⟨b, 1, hbp, le_rfl, ⟨p ^ k, by rw [← hab, mul_comm, pow_one]⟩, ?_, Or.inl rfl⟩
    rw [pow_one, hc, ← hab, Nat.mul_div_cancel _ hbp.pos]
    exact Multiset.cons_swap _ _ _
  exfalso
  obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hrp : r ≠ p := fun e => hpb (e ▸ hrb)
  have hk2 : 2 ≤ k := by omega
  have hprn : p * r ∣ n := hab ▸ mul_dvd_mul (dvd_pow_self p (by omega)) hrb
  apply not_universal_of_quad c hc (p * r) (n / (p * r)) (Nat.mul_div_cancel' hprn) _ _ _ _ hU
  · exact fun h => hrp (prime_eq_of_dvd_pow hr hp (dvd_trans (dvd_mul_left r p) h))
  · exact fun h => hpb (dvd_trans (dvd_mul_right p r) h)
  · intro h
    have h2 : p * p ∣ p * r := dvd_trans (by rw [← pow_two]; exact pow_dvd_pow p hk2) h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos h2)).symm
  · intro h
    have hcop : Nat.Coprime b p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb))
    have hbr : b ∣ r := hcop.dvd_of_dvd_mul_left h
    rcases (Nat.dvd_prime hr).mp hbr with h' | h'
    · omega
    · exact hbp (h' ▸ hr)

/-- **Universal coatoms** (`ANS-255`, Lemmas A1 and A2): every universal coatom is
`{p^k, n / p^k}` with `k = 1` (a singleton coatom) or `p ∣ n / p^k`. -/
theorem universal_form {n : ℕ} (c : Factorization n) (hU : UniversalCoatom c) :
    ∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0 ∧
      (k = 1 ∨ p ∣ n / p ^ k) := by
  obtain ⟨a, b, hab0⟩ := Multiset.card_eq_two.mp hU.1
  have hc : c.val = a ::ₘ b ::ₘ 0 := by rw [hab0]; rfl
  obtain ⟨p, k, hp, h | h⟩ := universal_primePow c hc hU
  · exact universal_form_aux c hc hU hp h
  · exact universal_form_aux c (by rw [hc]; exact Multiset.cons_swap _ _ _) hU hp h

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- Two coatoms with two distinct common lower covers (`ANS-255`'s double adjacency DA). -/
def TwoCommon {n : ℕ} (c c' : Factorization n) : Prop :=
  ∃ x x', x ≠ x' ∧ Cov x c ∧ Cov x c' ∧ Cov x' c ∧ Cov x' c'

theorem cov_map_iff {m : ℕ} (ψ : Factorization m ≃o Factorization m) {x y : Factorization m} :
    Cov (ψ x) (ψ y) ↔ Cov x y := by
  refine ⟨fun h => ?_, cov_map ψ⟩
  have := cov_map ψ.symm h
  simpa using this

theorem twoCommon_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c c' : Factorization n}
    (h : TwoCommon c c') : TwoCommon (ψ c) (ψ c') := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨ψ x, ψ x', fun e => hne (ψ.injective e), cov_map ψ h1, cov_map ψ h2, cov_map ψ h3,
    cov_map ψ h4⟩

theorem card_of_cov_pair {n : ℕ} {x c : Factorization n} (h : Cov x c) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) :
    ∃ s1 s2 t, x.val = s1 ::ₘ s2 ::ₘ t ::ₘ 0 ∧ c.val = (s1 * s2) ::ₘ t ::ₘ 0 := by
  obtain ⟨s1, s2, S, hx, hcv⟩ := merge_of_cov h
  have hS : S.card = 1 := by
    have := congrArg Multiset.card (hcv.symm.trans hc)
    simp at this; omega
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hS
  exact ⟨s1, s2, t, hx, hcv⟩

theorem eq_three_of_mem {x : Multiset ℕ} (hc : x.card = 3) {a b : ℕ} (ha : a ∈ x) (hb : b ∈ x)
    (hab : a ≠ b) : ∃ w, x = a ::ₘ b ::ₘ w ::ₘ 0 := by
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb' : b ∈ s := (Multiset.mem_cons.mp hb).resolve_left (Ne.symm hab)
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb'
  simp only [Multiset.card_cons] at hc
  obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp (by omega : s'.card = 1)
  exact ⟨w, rfl⟩

theorem mem_three' {x a b c : ℕ} (h : x ∈ a ::ₘ b ::ₘ c ::ₘ 0) : x = a ∨ x = b ∨ x = c := by
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
  exact h

/-- **`ANS-255`, Lemma C1** (the case used: one side a singleton coatom `c_q`, the other
`{r^j, n / r^j}` with `r ≠ q`, different from `c_q`): every common lower cover is
`{q, r^j, n / (q r^j)}`, so there is at most one. -/
theorem common_lower_eq {n q r j : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hqn : q ∣ n) (h1 : 1 < n / q) (d : Factorization n)
    (hd : d.val = r ^ j ::ₘ (n / r ^ j) ::ₘ 0) (hne : d ≠ singletonCoatom hq hqn h1)
    {x : Factorization n} (hx1 : Cov x (singletonCoatom hq hqn h1)) (hx2 : Cov x d) :
    x.val = q ::ₘ r ^ j ::ₘ (n / (q * r ^ j)) ::ₘ 0 := by
  have hqx : q ∈ x.val := (le_singletonCoatom_iff hq hqn h1 x).mp hx1.1
  obtain ⟨s1, s2, t, hx, hdv⟩ := card_of_cov_pair hx2 hd
  have hx3 : x.val.card = 3 := by rw [hx]; simp
  have hxp := factorization_prod x.property
  have hx2' := factorization_factors x.property
  have hn0 : n ≠ 0 := by
    intro h; subst h
    have := hx2' q hqx
    have h0 : (0 : ℕ) ∈ x.val := by
      rw [hx] at hxp ⊢
      simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
      rcases Nat.mul_eq_zero.mp hxp with h | h
      · rw [h]; exact Multiset.mem_cons_self _ _
      rcases Nat.mul_eq_zero.mp h with h | h
      · rw [h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      · rw [h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (Multiset.mem_cons_self _ _))
    have := hx2' 0 h0; omega
  have hrj : r ^ j ∈ x.val := by
    rcases pair_eq' (hdv.symm.trans hd) with ⟨h12, ht⟩ | ⟨h12, ht⟩
    · exfalso
      rw [hx] at hqx
      rcases mem_three' hqx with e | e | e
      · exact hqr (prime_eq_of_dvd_pow hq hr (by rw [← h12, e]; exact dvd_mul_right _ _))
      · exact hqr (prime_eq_of_dvd_pow hq hr (by rw [← h12, e]; exact dvd_mul_left _ _))
      · apply hne
        apply Subtype.ext
        rw [hd]
        show _ = ({q, n / q} : Multiset ℕ)
        have hnq : n = r ^ j * q := by
          rw [e, ht]; exact (two_vals d hd).2.2.symm
        have hq' : n / q = r ^ j := by rw [hnq, Nat.mul_div_cancel _ hq.pos]
        rw [hq', e, ht]
        exact Multiset.cons_swap _ _ _
    · rw [hx, ← ht]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hqrj : q ≠ r ^ j := by
    intro e
    rcases Nat.eq_zero_or_pos j with hj | hj
    · rw [hj, pow_zero] at e; exact hq.one_lt.ne' e
    · exact hqr (prime_eq_of_dvd_pow hq hr ⟨1, by rw [mul_one, e]⟩)
  obtain ⟨w, hw⟩ := eq_three_of_mem hx3 hqx hrj hqrj
  rw [hw]
  congr 2
  rw [hw] at hxp
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
  have hpos : 0 < q * r ^ j := Nat.mul_pos hq.pos (pow_pos hr.pos _)
  rw [← hxp, ← mul_assoc, Nat.mul_div_cancel_left _ hpos]

/-- **`ANS-255`, Lemma C2** in a generic form: with `n = p A (p m')`, the coatoms `c_p` and
`{p A, p m'}` have the two distinct common lower covers `{p, A, p m'}` and `{p, p A, m'}`
(provided `m' ≠ A`). -/
theorem two_common_generic {n p A m' : ℕ} (hp : p.Prime) (hA : 2 ≤ A) (hm' : 2 ≤ m')
    (hne : m' ≠ A) (hn : p * A * (p * m') = n) (hpn : p ∣ n) (h1 : 1 < n / p)
    (c : Factorization n) (hc : c.val = (p * A) ::ₘ (p * m') ::ₘ 0) :
    TwoCommon (singletonCoatom hp hpn h1) c := by
  have hp2 := hp.two_le
  have hnp : n / p = A * (p * m') := by
    rw [← hn, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hcp : (singletonCoatom hp hpn h1).val = p ::ₘ (n / p) ::ₘ 0 := rfl
  let x : Factorization n := ⟨p ::ₘ A ::ₘ (p * m') ::ₘ 0,
    mem_three hp2 hA (by nlinarith) hn⟩
  let x' : Factorization n := ⟨p ::ₘ (p * A) ::ₘ m' ::ₘ 0,
    mem_three hp2 (by nlinarith) hm' (by rw [← hn]; ring)⟩
  refine ⟨x, x', ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have e0 : p ::ₘ A ::ₘ (p * m') ::ₘ 0 = p ::ₘ (p * A) ::ₘ m' ::ₘ 0 := congrArg Subtype.val e
    have e' := (Multiset.cons_inj_right p).mp e0
    rcases pair_eq' e' with ⟨h, -⟩ | ⟨h, -⟩
    · nlinarith
    · exact hne h.symm
  · apply cov_of_merge
    refine ⟨A, p * m', p ::ₘ 0, ?_, ?_⟩
    · show p ::ₘ A ::ₘ (p * m') ::ₘ 0 = A ::ₘ (p * m') ::ₘ p ::ₘ 0
      rw [Multiset.cons_swap p A, Multiset.cons_swap p (p * m')]
    · rw [hcp, hnp]; exact Multiset.cons_swap _ _ _
  · apply cov_of_merge
    exact ⟨p, A, (p * m') ::ₘ 0, rfl, hc⟩
  · apply cov_of_merge
    refine ⟨p * A, m', p ::ₘ 0, ?_, ?_⟩
    · show p ::ₘ (p * A) ::ₘ m' ::ₘ 0 = (p * A) ::ₘ m' ::ₘ p ::ₘ 0
      rw [Multiset.cons_swap p (p * A), Multiset.cons_swap p m']
    · rw [hcp, hnp, show p * A * m' = A * (p * m') by ring]; exact Multiset.cons_swap _ _ _
  · apply cov_of_merge
    refine ⟨p, m', (p * A) ::ₘ 0, ?_, ?_⟩
    · show p ::ₘ (p * A) ::ₘ m' ::ₘ 0 = p ::ₘ m' ::ₘ (p * A) ::ₘ 0
      rw [Multiset.cons_swap (p * A) m']
    · rw [hc]; exact Multiset.cons_swap _ _ _

/-- The number of lower covers of an element (`ANS-255`'s `L`). -/
noncomputable def lowerCount {n : ℕ} (c : Factorization n) : ℕ :=
  Nat.card {x : Factorization n // Cov x c}

theorem lowerCount_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) (c : Factorization n) :
    lowerCount (ψ c) = lowerCount c := by
  unfold lowerCount
  refine Nat.card_congr (Equiv.subtypeEquiv ψ.symm.toEquiv (fun x => ?_))
  have := (cov_map_iff ψ (x := ψ.symm x) (y := c))
  simpa using this

/-- `x` has at most two upper covers. -/
def AtMostTwoUp {n : ℕ} (x : Factorization n) : Prop :=
  ∀ y1 y2 y3 : Factorization n, Cov x y1 → Cov x y2 → Cov x y3 → y1 = y2 ∨ y1 = y3 ∨ y2 = y3

theorem atMostTwoUp_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {x : Factorization n}
    (h : AtMostTwoUp x) : AtMostTwoUp (ψ x) := by
  intro y1 y2 y3 h1 h2 h3
  have k1 := cov_map ψ.symm h1
  have k2 := cov_map ψ.symm h2
  have k3 := cov_map ψ.symm h3
  simp only [OrderIso.symm_apply_apply] at k1 k2 k3
  rcases h _ _ _ k1 k2 k3 with e | e | e
  · left; exact ψ.symm.injective e
  · right; left; exact ψ.symm.injective e
  · right; right; exact ψ.symm.injective e

/-- A coatom with two distinct lower covers having at most two upper covers each. -/
def TwoThin {n : ℕ} (c : Factorization n) : Prop :=
  ∃ x x', x ≠ x' ∧ Cov x c ∧ Cov x' c ∧ AtMostTwoUp x ∧ AtMostTwoUp x'

theorem twoThin_map {n : ℕ} (ψ : Factorization n ≃o Factorization n) {c : Factorization n}
    (h : TwoThin c) : TwoThin (ψ c) := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨ψ x, ψ x', fun e => hne (ψ.injective e), cov_map ψ h1, cov_map ψ h2,
    atMostTwoUp_map ψ h3, atMostTwoUp_map ψ h4⟩

/-- An element `{a, a, b}` has at most two upper covers, `{a a, b}` and `{a b, a}`. -/
theorem atMostTwoUp_of_rep {n : ℕ} (x : Factorization n) {a b : ℕ}
    (hx : x.val = a ::ₘ a ::ₘ b ::ₘ 0) : AtMostTwoUp x := by
  have hx2 := factorization_factors x.property
  have hxp := factorization_prod x.property
  rw [hx] at hx2 hxp
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
  have ha : 2 ≤ a := hx2 a (Multiset.mem_cons_self _ _)
  have hb : 2 ≤ b := hx2 b (by simp)
  have key : ∀ y : Factorization n, Cov x y →
      y.val = (a * a) ::ₘ b ::ₘ 0 ∨ y.val = (a * b) ::ₘ a ::ₘ 0 := by
    intro y hy
    obtain ⟨s1, s2, S, hx', hy'⟩ := merge_of_cov hy
    rw [hx] at hx'
    have hS : S.card = 1 := by
      have := congrArg Multiset.card hx'; simp at this; omega
    obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hS
    have hpr := congrArg Multiset.prod hx'
    simp only [Multiset.prod_cons, Multiset.prod_zero, Multiset.prod_singleton, mul_one] at hpr
    have ht : t ∈ a ::ₘ a ::ₘ b ::ₘ 0 := by rw [hx']; simp
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [hy']
    rcases mem_three' ht with e | e | e <;> rw [e] at hpr ⊢
    · right
      have : s1 * s2 = a * b := by
        apply Nat.eq_of_mul_eq_mul_right ha0
        rw [show s1 * s2 * a = s1 * (s2 * a) by ring, ← hpr]; ring
      rw [this]; rfl
    · right
      have : s1 * s2 = a * b := by
        apply Nat.eq_of_mul_eq_mul_right ha0
        rw [show s1 * s2 * a = s1 * (s2 * a) by ring, ← hpr]; ring
      rw [this]; rfl
    · left
      have : s1 * s2 = a * a := by
        apply Nat.eq_of_mul_eq_mul_right hb0
        rw [show s1 * s2 * b = s1 * (s2 * b) by ring, ← hpr]; ring
      rw [this]; rfl
  intro y1 y2 y3 h1 h2 h3
  have e : ∀ y z : Factorization n, y.val = z.val → y = z := fun y z h => Subtype.ext h
  rcases key y1 h1 with k1 | k1 <;> rcases key y2 h2 with k2 | k2 <;>
    rcases key y3 h3 with k3 | k3
  all_goals first
    | exact Or.inl (e _ _ (k1.trans k2.symm))
    | exact Or.inr (Or.inl (e _ _ (k1.trans k3.symm)))
    | exact Or.inr (Or.inr (e _ _ (k2.trans k3.symm)))

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The factorizations `{d, x / d}` of `x` into two factors, indexed by the smaller factor
`d` (`2 ≤ d`, `d * d ≤ x`). Their number is `ANS-255`'s `coat(x)`. -/
def coatSet (x : ℕ) : Finset ℕ := x.divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ x)

theorem mem_coatSet {x d : ℕ} : d ∈ coatSet x ↔ d ∣ x ∧ x ≠ 0 ∧ 2 ≤ d ∧ d * d ≤ x := by
  simp [coatSet, Nat.mem_divisors, and_assoc]

theorem tau_split {x : ℕ} (hx : x ≠ 0) :
    x.divisors.card = 2 * (x.divisors.filter (fun d => d * d < x)).card +
      (x.divisors.filter (fun d => d * d = x)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := x.divisors) (fun d => d * d < x)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := x.divisors.filter (fun d => ¬ d * d < x)) (fun d => d * d = x)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : x.divisors.filter (fun d => ¬ d * d < x ∧ d * d = x) =
      x.divisors.filter (fun d => d * d = x) :=
    Finset.filter_congr (fun d _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact lt_irrefl _, h⟩⟩)
  have e2 : x.divisors.filter (fun d => ¬ d * d < x ∧ ¬ d * d = x) =
      x.divisors.filter (fun d => x < d * d) :=
    Finset.filter_congr (fun d _ => ⟨fun h => lt_of_le_of_ne (not_lt.mp h.1) (Ne.symm h.2),
      fun h => ⟨not_lt.mpr h.le, ne_of_gt h⟩⟩)
  rw [e1, e2] at h2
  have e3 : (x.divisors.filter (fun d => d * d < x)).card =
      (x.divisors.filter (fun d => x < d * d)).card := by
    apply Finset.card_nbij' (fun d => x / d) (fun d => x / d)
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨had, -⟩, hlt⟩ := ha
      refine ⟨⟨Nat.div_dvd_of_dvd had, hx⟩, ?_⟩
      have hab := Nat.mul_div_cancel' had
      set b := x / a
      have hlt' : a < b := by
        by_contra h; push Not at h
        have : a * b ≤ a * a := Nat.mul_le_mul_left a h
        omega
      nlinarith
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hb ⊢
      obtain ⟨⟨hbd, -⟩, hlt⟩ := hb
      refine ⟨⟨Nat.div_dvd_of_dvd hbd, hx⟩, ?_⟩
      have hab := Nat.mul_div_cancel' hbd
      set a := x / b
      have hlt' : a < b := by
        by_contra h; push Not at h
        have : b * b ≤ b * a := Nat.mul_le_mul_left b h
        omega
      have hb0 : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at hab; omega
        · exact h
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0]; omega
      · have := Nat.mul_lt_mul_of_pos_right hlt' h0; omega
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 hx
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 hx
  omega

theorem sq_card_le_one (x : ℕ) : (x.divisors.filter (fun d => d * d = x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact Nat.mul_self_inj.mp (ha.2.trans hb.2.symm)

theorem coat_split {x : ℕ} (hx : 2 ≤ x) :
    (coatSet x).card + 1 = (x.divisors.filter (fun d => d * d < x)).card +
      (x.divisors.filter (fun d => d * d = x)).card := by
  have hx0 : x ≠ 0 := by omega
  have h1 := Finset.card_filter_add_card_filter_not
    (s := x.divisors.filter (fun d => d * d ≤ x)) (fun d => d * d < x)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have e1 : x.divisors.filter (fun d => d * d ≤ x ∧ d * d < x) =
      x.divisors.filter (fun d => d * d < x) :=
    Finset.filter_congr (fun d _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩)
  have e2 : x.divisors.filter (fun d => d * d ≤ x ∧ ¬ d * d < x) =
      x.divisors.filter (fun d => d * d = x) :=
    Finset.filter_congr (fun d _ => ⟨fun h => le_antisymm h.1 (not_lt.mp h.2),
      fun h => ⟨h.le, by rw [h]; exact lt_irrefl _⟩⟩)
  rw [e1, e2] at h1
  have h2 := Finset.card_filter_add_card_filter_not
    (s := x.divisors.filter (fun d => d * d ≤ x)) (fun d => 2 ≤ d)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e3 : x.divisors.filter (fun d => d * d ≤ x ∧ 2 ≤ d) = coatSet x :=
    Finset.filter_congr (fun d _ => and_comm)
  have e4 : (x.divisors.filter (fun d => d * d ≤ x ∧ ¬ 2 ≤ d)).card = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨1, ?_⟩
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, -, h2⟩
      rcases Nat.lt_or_ge d 1 with h | h
      · have : d = 0 := by omega
        subst this; simp at hd; omega
      · omega
    · rintro rfl
      exact ⟨⟨one_dvd _, hx0⟩, by omega, by omega⟩
  rw [e3, e4] at h2
  omega

/-- `coat(x) = ⌊(τ(x) - 1) / 2⌋` (`ANS-255`, Lemma L0). -/
theorem coat_formula {x : ℕ} (hx : 2 ≤ x) : (coatSet x).card = (x.divisors.card - 1) / 2 := by
  have h1 := tau_split (show x ≠ 0 by omega)
  have h2 := coat_split hx
  have h3 := sq_card_le_one x
  omega

/-- A square has an odd number of divisors. -/
theorem tau_sq_odd {y : ℕ} (hy : y ≠ 0) : (y * y).divisors.card % 2 = 1 := by
  have hx : y * y ≠ 0 := mul_ne_zero hy hy
  have h1 := tau_split hx
  have h3 := sq_card_le_one (y * y)
  have h4 : 1 ≤ ((y * y).divisors.filter (fun d => d * d = y * y)).card := by
    apply Finset.card_pos.mpr
    exact ⟨y, by simp [Nat.mem_divisors, hy]⟩
  omega

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]; simp

theorem rot3 (u v w : ℕ) : u ::ₘ v ::ₘ w ::ₘ 0 = w ::ₘ u ::ₘ v ::ₘ 0 := by
  rw [Multiset.cons_swap v w, Multiset.cons_swap u w]

theorem eq_of_coat_pair {a d d' : ℕ} (hd : d ∈ coatSet a) (hd' : d' ∈ coatSet a)
    (h : d ::ₘ (a / d) ::ₘ 0 = d' ::ₘ (a / d') ::ₘ 0) : d = d' := by
  rw [mem_coatSet] at hd hd'
  rcases pair_eq' h with ⟨e, -⟩ | ⟨e1, e2⟩
  · exact e
  · have l1 : d ≤ a / d := (Nat.le_div_iff_mul_le (by omega)).mpr hd.2.2.2
    have l2 : d' ≤ a / d' := (Nat.le_div_iff_mul_le (by omega)).mpr hd'.2.2.2
    omega

/-- **`ANS-255`, Lemma L0**: the lower covers of `{a, b}` (`a ≠ b`) are `{d, a/d, b}` and
`{a, d, b/d}`, so their number is `coat(a) + coat(b)`. -/
theorem lowerCount_pair {n : ℕ} (c : Factorization n) {a b : ℕ}
    (hc : c.val = a ::ₘ b ::ₘ 0) (hab : a ≠ b) :
    lowerCount c = (coatSet a).card + (coatSet b).card := by
  obtain ⟨ha2, hb2, hprod⟩ := two_vals c hc
  have big : ∀ {u d : ℕ}, d ∈ coatSet u → 2 ≤ d ∧ 2 ≤ u / d ∧ d * (u / d) = u := by
    intro u d hd
    rw [mem_coatSet] at hd
    obtain ⟨hdu, hu0, hd2, hdd⟩ := hd
    have l1 : d ≤ u / d := (Nat.le_div_iff_mul_le (by omega)).mpr hdd
    exact ⟨hd2, by omega, Nat.mul_div_cancel' hdu⟩
  let F : {d // d ∈ coatSet a} ⊕ {d // d ∈ coatSet b} → {x : Factorization n // Cov x c} :=
    Sum.elim
      (fun d => ⟨⟨d.1 ::ₘ (a / d.1) ::ₘ b ::ₘ 0, mem_three (big d.2).1 (big d.2).2.1 hb2
          (by rw [(big d.2).2.2, hprod])⟩,
        cov_of_merge ⟨d.1, a / d.1, b ::ₘ 0, rfl, by rw [hc, (big d.2).2.2]⟩⟩)
      (fun d => ⟨⟨d.1 ::ₘ (b / d.1) ::ₘ a ::ₘ 0, mem_three (big d.2).1 (big d.2).2.1 ha2
          (by rw [(big d.2).2.2, mul_comm, hprod])⟩,
        cov_of_merge ⟨d.1, b / d.1, a ::ₘ 0, rfl, by
          rw [hc, (big d.2).2.2]; exact Multiset.cons_swap _ _ _⟩⟩)
  have Fval : ∀ s, (F s).1.val = Sum.elim (fun d : {d // d ∈ coatSet a} =>
      d.1 ::ₘ (a / d.1) ::ₘ b ::ₘ 0) (fun d : {d // d ∈ coatSet b} =>
      d.1 ::ₘ (b / d.1) ::ₘ a ::ₘ 0) s := by
    intro s; cases s <;> rfl
  have mixed : ∀ (d : {d // d ∈ coatSet a}) (d' : {d // d ∈ coatSet b}),
      d.1 ::ₘ (a / d.1) ::ₘ b ::ₘ 0 ≠ d'.1 ::ₘ (b / d'.1) ::ₘ a ::ₘ 0 := by
    intro d d' h
    have hbm : b ∈ d'.1 ::ₘ (b / d'.1) ::ₘ a ::ₘ 0 := by rw [← h]; simp
    have hd' := d'.2
    rw [mem_coatSet] at hd'
    obtain ⟨-, -, hd2, hdd⟩ := hd'
    rcases mem_three' hbm with e | e | e
    · rw [← e] at hdd; nlinarith
    · have : b / d'.1 < b := Nat.div_lt_self (by omega) (by omega)
      omega
    · exact hab e.symm
  have hinj : Function.Injective F := by
    intro s s' h
    have hv := congrArg (fun z : {x : Factorization n // Cov x c} => z.1.val) h
    simp only [Fval] at hv
    rcases s with d | d <;> rcases s' with d' | d' <;> simp only [Sum.elim_inl, Sum.elim_inr] at hv
    · congr 1; apply Subtype.ext
      rw [rot3, rot3 d'.1] at hv
      exact eq_of_coat_pair d.2 d'.2 ((Multiset.cons_inj_right b).mp hv)
    · exact absurd hv (mixed d d')
    · exact absurd hv.symm (mixed d' d)
    · congr 1; apply Subtype.ext
      rw [rot3, rot3 d'.1] at hv
      exact eq_of_coat_pair d.2 d'.2 ((Multiset.cons_inj_right a).mp hv)
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨s1, s2, t, hxv, hcv⟩ := card_of_cov_pair hx hc
    have hx2 := factorization_factors x.property
    rw [hxv] at hx2
    have hs1 : 2 ≤ s1 := hx2 s1 (by simp)
    have hs2 : 2 ≤ s2 := hx2 s2 (by simp)
    have key : ∀ u, s1 * s2 = u →
        ∃ d ∈ coatSet u, d ::ₘ (u / d) ::ₘ 0 = s1 ::ₘ s2 ::ₘ 0 := by
      intro u hu
      by_cases h : s1 * s1 ≤ u
      · refine ⟨s1, mem_coatSet.mpr ⟨⟨s2, hu.symm⟩, by nlinarith, hs1, h⟩, ?_⟩
        rw [← hu, Nat.mul_div_cancel_left _ (by omega)]
      · have hlt : s2 < s1 := by
          by_contra h'; push Not at h'
          exact h (hu ▸ Nat.mul_le_mul_left s1 h')
        refine ⟨s2, mem_coatSet.mpr ⟨⟨s1, by rw [← hu, mul_comm]⟩, by nlinarith, hs2,
          by rw [← hu]; exact Nat.mul_le_mul_right s2 hlt.le⟩, ?_⟩
        rw [← hu, Nat.mul_div_cancel _ (by omega)]
        exact Multiset.cons_swap _ _ _
    rcases pair_eq' (hcv.symm.trans hc) with ⟨h12, ht⟩ | ⟨h12, ht⟩
    · obtain ⟨d, hd, hdv⟩ := key a h12
      refine ⟨Sum.inl ⟨d, hd⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [Fval]
      simp only [Sum.elim_inl]
      rw [hxv, ht, rot3, rot3 s1, hdv]
    · obtain ⟨d, hd, hdv⟩ := key b h12
      refine ⟨Sum.inr ⟨d, hd⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [Fval]
      simp only [Sum.elim_inr]
      rw [hxv, ht, rot3, rot3 s1, hdv]
  unfold lowerCount
  rw [← Nat.card_eq_of_bijective F ⟨hinj, hsurj⟩, Nat.card_sum]
  simp

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- `n = p^e R` with `R = n / p^e` coprime to `p`, and `R ≥ 2` when another prime divides `n`. -/
theorem ordCompl_facts {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime) (hrn : r ∣ n)
    (hrp : r ≠ p) :
    p ^ n.factorization p * (n / p ^ n.factorization p) = n ∧
      Nat.Coprime p (n / p ^ n.factorization p) ∧ r ∣ n / p ^ n.factorization p ∧
      2 ≤ n / p ^ n.factorization p := by
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n p
  have h2 := Nat.coprime_ordCompl hp hn
  have hcop : Nat.Coprime r (p ^ n.factorization p) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have h3 : r ∣ n / p ^ n.factorization p := by
    rw [← h1] at hrn; exact hcop.dvd_of_dvd_mul_left hrn
  have hR0 : n / p ^ n.factorization p ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact hn h1.symm
  exact ⟨h1, h2, h3, le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hR0) h3)⟩

theorem div_pow_eq {n p k : ℕ} (hp : p.Prime) (hk : k ≤ n.factorization p) :
    n / p ^ k = p ^ (n.factorization p - k) * (n / p ^ n.factorization p) := by
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpk : 0 < p ^ k := pow_pos hp.pos _
  set e := n.factorization p
  set R := n / p ^ e
  rw [show n = p ^ k * (p ^ (e - k) * R) by
    rw [← mul_assoc, ← pow_add, show k + (e - k) = e by omega, h1]]
  exact Nat.mul_div_cancel_left _ hpk

theorem tau_div_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hk : k ≤ n.factorization p) :
    (n / p ^ k).divisors.card =
      (n.factorization p - k + 1) * (n / p ^ n.factorization p).divisors.card := by
  rw [div_pow_eq hp hk, Nat.Coprime.card_divisors_mul
    (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn)), tau_prime_pow hp]

/-- **`ANS-255`, Lemma L1 (formula)**: `L(c_{p,k}) = ⌊k/2⌋ + ⌊((e-k+1) T - 1)/2⌋`. -/
theorem lowerCount_pk {n p r k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime) (hrn : r ∣ n)
    (hrp : r ≠ p) (hk : 1 ≤ k) (hke : k ≤ n.factorization p) (c : Factorization n)
    (hc : c.val = p ^ k ::ₘ (n / p ^ k) ::ₘ 0) :
    lowerCount c = k / 2 + ((n.factorization p - k + 1) *
      (n / p ^ n.factorization p).divisors.card - 1) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ordCompl_facts hn hp hr hrn hrp
  have hne : p ^ k ≠ n / p ^ k := by
    intro e
    rw [div_pow_eq hp hke] at e
    have hR : n / p ^ n.factorization p ∣ p ^ k := e ▸ dvd_mul_left _ _
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (Nat.coprime_comm.mp h2)) hR
    omega
  obtain ⟨ha2, hb2, -⟩ := two_vals c hc
  rw [lowerCount_pair c hc hne, coat_formula ha2, coat_formula hb2, tau_prime_pow hp,
    tau_div_pow hn hp hke]
  simp

/-- **`ANS-255`, Lemma L1 (inequality)**, as arithmetic. -/
theorem L_ineq {e k T : ℕ} (hk : 2 ≤ k) (hke : k + 1 ≤ e) (hT : 2 ≤ T) :
    k / 2 + ((e - k + 1) * T - 1) / 2 ≤ (e * T - 1) / 2 ∧
    (k / 2 + ((e - k + 1) * T - 1) / 2 = (e * T - 1) / 2 →
      k = 2 ∧ (T = 2 ∨ (T = 3 ∧ e % 2 = 0))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = m + 3 + f := ⟨e - (m + 3), by omega⟩
  have he : m + 3 + f - (m + 2) + 1 = f + 2 := by omega
  rw [he]
  have hsplit : (m + 3 + f) * T = (f + 2) * T + (m + 1) * T := by ring
  rw [hsplit]
  rcases (show T = 2 ∨ T = 3 ∨ 4 ≤ T by omega) with rfl | rfl | hT4
  · constructor
    · omega
    · intro h; omega
  · constructor
    · omega
    · intro h; omega
  · have hD : 4 * (m + 1) ≤ (m + 1) * T := by nlinarith
    have hA : 2 ≤ (f + 2) * T := by nlinarith
    generalize (m + 1) * T = D at hD ⊢
    generalize (f + 2) * T = A at hA ⊢
    constructor
    · omega
    · intro h; omega

/-- A number with exactly two divisors is prime. -/
theorem prime_of_tau_two {R : ℕ} (h : R.divisors.card = 2) : R.Prime := by
  have hR0 : R ≠ 0 := by rintro rfl; simp at h
  have hR1 : R ≠ 1 := by rintro rfl; simp at h
  have hsub : ({1, R} : Finset ℕ) ⊆ R.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors, hR0]
  have hc : ({1, R} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hR1)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, hc])
  refine Nat.prime_def.mpr ⟨by omega, fun m hm => ?_⟩
  have : m ∈ R.divisors := Nat.mem_divisors.mpr ⟨hm, hR0⟩
  rw [← heq] at this
  simpa using this

theorem two_le_tau {R : ℕ} (hR : 2 ≤ R) : 2 ≤ R.divisors.card := by
  have hsub : ({1, R} : Finset ℕ) ⊆ R.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  have hc : ({1, R} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  exact hc ▸ Finset.card_le_card hsub

/-- **`c_{p,2}` has two thin lower covers** when `p^4 ∣ n` and `n / p^4` has a prime other
than `p`: `{p, p, n/p^2}` and `{p^2, p^2, n/p^4}`, each with at most two upper covers.
(This replaces `ANS-255`'s count `D2` for the shapes `(5,1)`, `(4,2)`, and covers every
`n = p^e r`, `p^e r^2` with `e ≥ 4`.) -/
theorem twoThin_p2 {n p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) (h4 : p ^ 4 ∣ n)
    (hrw : r ∣ n / p ^ 4) (hn : n ≠ 0) (c : Factorization n)
    (hc : c.val = p ^ 2 ::ₘ (n / p ^ 2) ::ₘ 0) : TwoThin c := by
  set w := n / p ^ 4 with hw
  have hp2 := hp.two_le
  have hnw : p ^ 4 * w = n := Nat.mul_div_cancel' h4
  have hw0 : w ≠ 0 := by intro h; rw [h, mul_zero] at hnw; exact hn hnw.symm
  have hw2 : 2 ≤ w := le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hrw)
  have hn2 : n / p ^ 2 = p ^ 2 * w := by
    rw [← hnw, show p ^ 4 = p ^ 2 * p ^ 2 by ring, mul_assoc,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
  have hpp : 2 ≤ p ^ 2 := by nlinarith
  let x1 : Factorization n := ⟨p ::ₘ p ::ₘ (n / p ^ 2) ::ₘ 0,
    mem_three hp2 hp2 (by rw [hn2]; nlinarith) (by rw [hn2, ← hnw]; ring)⟩
  let x2 : Factorization n := ⟨p ^ 2 ::ₘ p ^ 2 ::ₘ w ::ₘ 0,
    mem_three hpp hpp hw2 (by rw [← hnw]; ring)⟩
  refine ⟨x1, x2, ?_, ?_, ?_, atMostTwoUp_of_rep x1 rfl, atMostTwoUp_of_rep x2 rfl⟩
  · intro e
    have hm : p ∈ p ^ 2 ::ₘ p ^ 2 ::ₘ w ::ₘ 0 := by
      have : p ∈ x1.val := by
        show p ∈ p ::ₘ p ::ₘ (n / p ^ 2) ::ₘ 0; exact Multiset.mem_cons_self _ _
      rw [e] at this; exact this
    rcases mem_three' hm with h | h | h
    · nlinarith
    · nlinarith
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (h ▸ hrw))
  · apply cov_of_merge
    exact ⟨p, p, (n / p ^ 2) ::ₘ 0, rfl, by rw [hc, sq]⟩
  · apply cov_of_merge
    refine ⟨p ^ 2, w, p ^ 2 ::ₘ 0, ?_, ?_⟩
    · show p ^ 2 ::ₘ p ^ 2 ::ₘ w ::ₘ 0 = p ^ 2 ::ₘ w ::ₘ p ^ 2 ::ₘ 0
      rw [Multiset.cons_swap (p ^ 2) w]
    · rw [hc, hn2]; exact Multiset.cons_swap _ _ _

/-- A lower cover of `c_q` with at most two upper covers is `{q, q, n/q^2}`, unless `n / q`
is a square. -/
theorem thin_lower_singleton {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (x : Factorization n) (hx : Cov x (singletonCoatom hq hqn h1)) (hT : AtMostTwoUp x) :
    x.val = q ::ₘ q ::ₘ (n / q / q) ::ₘ 0 ∨ ∃ y, n / q = y * y := by
  have hqx : q ∈ x.val := (le_singletonCoatom_iff hq hqn h1 x).mp hx.1
  have hx3 : x.val.card = 3 := by
    have := hx.2; rw [← this]; rfl
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hqx
  have hS2 : S.card = 2 := by rw [hS] at hx3; simp at hx3; omega
  obtain ⟨y, z, hyz⟩ := Multiset.card_eq_two.mp hS2
  have hxv : x.val = q ::ₘ y ::ₘ z ::ₘ 0 := by rw [hS, hyz]; rfl
  have hx2 := factorization_factors x.property
  have hxp := factorization_prod x.property
  rw [hxv] at hx2 hxp
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hxp
  have hy2 : 2 ≤ y := hx2 y (by simp)
  have hz2 : 2 ≤ z := hx2 z (by simp)
  have hq2 := hq.two_le
  have hnq : n / q = y * z := by rw [← hxp, Nat.mul_div_cancel_left _ hq.pos]
  by_cases hyz' : y = z
  · exact Or.inr ⟨y, by rw [hnq, hyz']⟩
  by_cases hyq : y = q
  · left
    rw [hxv, hyq, hnq, hyq, Nat.mul_div_cancel_left _ hq.pos]
  by_cases hzq : z = q
  · left
    rw [hxv, hzq, hnq, hzq, Nat.mul_div_cancel _ hq.pos, Multiset.cons_swap y q]
  exfalso
  let Y1 : Factorization n := pairF (q * y) z (by nlinarith) hz2 (by rw [← hxp]; ring)
  let Y2 : Factorization n := pairF (q * z) y (by nlinarith) hy2 (by rw [← hxp]; ring)
  let Y3 : Factorization n := pairF (y * z) q (by nlinarith) hq2 (by rw [← hxp]; ring)
  have c1 : Cov x Y1 := cov_of_merge ⟨q, y, z ::ₘ 0, hxv, rfl⟩
  have c2 : Cov x Y2 := cov_of_merge ⟨q, z, y ::ₘ 0, by rw [hxv, Multiset.cons_swap y z], rfl⟩
  have c3 : Cov x Y3 := cov_of_merge ⟨y, z, q ::ₘ 0, by rw [hxv, rot3 y z q], rfl⟩
  rcases hT Y1 Y2 Y3 c1 c2 c3 with e | e | e
  · have e' : (q * y) ::ₘ z ::ₘ 0 = (q * z) ::ₘ y ::ₘ 0 := congrArg Subtype.val e
    rcases pair_eq' e' with ⟨h, -⟩ | ⟨h, -⟩
    · exact hyz' (Nat.eq_of_mul_eq_mul_left hq.pos h)
    · nlinarith
  · have e' : (q * y) ::ₘ z ::ₘ 0 = (y * z) ::ₘ q ::ₘ 0 := congrArg Subtype.val e
    rcases pair_eq' e' with ⟨-, h⟩ | ⟨h, -⟩
    · exact hzq h
    · nlinarith
  · have e' : (q * z) ::ₘ y ::ₘ 0 = (y * z) ::ₘ q ::ₘ 0 := congrArg Subtype.val e
    rcases pair_eq' e' with ⟨-, h⟩ | ⟨h, -⟩
    · exact hyq h
    · nlinarith

theorem not_twoThin_singleton {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q)
    (hsq : ¬ ∃ y, n / q = y * y) : ¬ TwoThin (singletonCoatom hq hqn h1) := by
  rintro ⟨x, x', hne, h1x, h2x, t1, t2⟩
  rcases thin_lower_singleton hq hqn h1 x h1x t1 with e1 | e1
  · rcases thin_lower_singleton hq hqn h1 x' h2x t2 with e2 | e2
    · exact hne (Subtype.ext (e1.trans e2.symm))
    · exact hsq e2
  · exact hsq e1

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem one_lt_div_prime {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime)
    (hrn : r ∣ n) (hrp : r ≠ p) : 1 < n / p := by
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hrp
  have h1 : r ∣ n / p := by
    rw [← Nat.mul_div_cancel' hpn] at hrn; exact hcop.dvd_of_dvd_mul_left hrn
  have h0 : n / p ≠ 0 := by
    intro h; have := Nat.mul_div_cancel' hpn; rw [h, mul_zero] at this; exact hn this.symm
  exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h1)

/-- **(C) for every `n` with two distinct primes, except `n = p^3 r`** (`ANS-255`,
Theorem C-local, extended). Let `ψ c_q = c_{p,k}` with `k ≥ 2`. By `C2`, `c_p` and `c_{p,k}`
have two common lower covers, so `d = ψ⁻¹ c_p` (universal) and `c_q` do too; by `C1`,
`d = c_{q,j}` with `j ≥ 2`. Then `L(c_p) = L(d) ≤ L(c_q) = L(c_{p,k}) ≤ L(c_p)` (`L1`), so both
inequalities are equalities: `k = j = 2` and `τ(R_p), τ(R_q) ∈ {2, 3}` (`3` only with even
exponent). Equality is where `ANS-255` stops (its excluded families); here it is closed by a
new invariant: `c_{p,2}` has two lower covers with at most two upper covers each
(`twoThin_p2`, needs `e_p ≥ 4`, which fails only for `n = p^3 r`), while `c_q` has at most one
when `n / q` is not a square (`not_twoThin_singleton`), and `τ(n / q) = e_q τ(R_q)` is even. -/
theorem scp_general {n : ℕ} (hn : n ≠ 0)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r) :
    SingletonCoatomsPreserved n := by
  intro ψ q hq hqn h1
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htwo
  have other : ∀ p, ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ p := fun p => by
    by_cases h : a0 = p
    · exact ⟨b0, hb0, hb0n, fun e => hab0 (h.trans e.symm)⟩
    · exact ⟨a0, ha0, ha0n, h⟩
  set c' := ψ (singletonCoatom hq hqn h1) with hc'def
  have hU' : UniversalCoatom c' := universal_map ψ (singletonCoatom_universal hq hqn h1)
  obtain ⟨p, k, hp, hk1, hpk, hc', hk⟩ := universal_form c' hU'
  by_cases hk1' : k = 1
  · subst hk1'
    refine ⟨p, hp, by simpa using hpk, ?_⟩
    rw [hc', pow_one]; rfl
  exfalso
  have hpm : p ∣ n / p ^ k := hk.resolve_left hk1'
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r, hr, hrn, hrp⟩ := other p
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpk
  have h1p : 1 < n / p := one_lt_div_prime hn hp hpn hr hrn hrp
  have hnk : p ^ k * (n / p ^ k) = n := Nat.mul_div_cancel' hpk
  have hcop_r : ∀ i, Nat.Coprime r (p ^ i) :=
    fun i => Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  -- `C2`: `c_p` and `c' = c_{p,k}` have two common lower covers
  have hTC : TwoCommon (singletonCoatom hp hpn h1p) c' := by
    have hm : p * (n / p ^ k / p) = n / p ^ k := Nat.mul_div_cancel' hpm
    have hA : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ']; congr 1; omega
    have hn' : p ^ (k + 1) * (n / p ^ k / p) = n := by
      rw [pow_succ, mul_assoc, hm, hnk]
    have hrm : r ∣ n / p ^ k / p := by
      have := hrn; rw [← hn'] at this; exact (hcop_r _).dvd_of_dvd_mul_left this
    have hm0 : n / p ^ k / p ≠ 0 := by
      intro h; rw [h, mul_zero] at hn'; exact hn hn'.symm
    apply two_common_generic hp (A := p ^ (k - 1)) (m' := n / p ^ k / p)
    · exact le_trans hp.two_le (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega))
    · exact le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hrm)
    · intro e
      rw [e] at hrm
      exact hrp (prime_eq_of_dvd_pow hr hp hrm)
    · rw [hA, hm, hnk]
    · rw [hc', hA, hm]
  set d := ψ.symm (singletonCoatom hp hpn h1p) with hd_def
  have hψd : ψ d = singletonCoatom hp hpn h1p := by simp [hd_def]
  have hψc : ψ.symm c' = singletonCoatom hq hqn h1 := by simp [hc'def]
  have hTC' : TwoCommon d (singletonCoatom hq hqn h1) := by
    have := twoCommon_map ψ.symm hTC
    rwa [hψc] at this
  have hUd : UniversalCoatom d := universal_map ψ.symm (singletonCoatom_universal hp hpn h1p)
  obtain ⟨r', j, hr', hj1, hrj, hd, hj⟩ := universal_form d hUd
  have hdne : d ≠ singletonCoatom hq hqn h1 := by
    intro e
    have hcc : c' = singletonCoatom hp hpn h1p := by rw [hc'def, ← e, hψd]
    have hv : p ^ k ::ₘ (n / p ^ k) ::ₘ 0 = p ::ₘ (n / p) ::ₘ 0 := by
      rw [← hc', hcc]; rfl
    rcases pair_eq' hv with ⟨h, -⟩ | ⟨-, h'⟩
    · have : p ^ k = p ^ 1 := by rw [h, pow_one]
      exact hk1' (Nat.pow_right_injective hp.two_le this)
    · have : r ∣ n / p ^ k := by
        have := hrn; rw [← hnk] at this; exact (hcop_r k).dvd_of_dvd_mul_left this
      rw [h'] at this
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp this)
  by_cases hr'q : r' = q
  · subst hr'q
    have hj1' : j ≠ 1 := by
      rintro rfl
      apply hdne
      apply Subtype.ext
      rw [hd, pow_one]; rfl
    have hqm : r' ∣ n / r' ^ j := hj.resolve_left hj1'
    have hj2 : 2 ≤ j := by omega
    obtain ⟨s, hs, hsn, hsq⟩ := other r'
    -- exponents
    have hep : k + 1 ≤ n.factorization p := by
      have : p ^ (k + 1) ∣ n := by
        rw [pow_succ, ← hnk]; exact Nat.mul_dvd_mul_left _ hpm
      exact (hp.pow_dvd_iff_le_factorization hn).mp this
    have heq : j + 1 ≤ n.factorization r' := by
      have : r' ^ (j + 1) ∣ n := by
        rw [pow_succ, ← Nat.mul_div_cancel' hrj]; exact Nat.mul_dvd_mul_left _ hqm
      exact (hq.pow_dvd_iff_le_factorization hn).mp this
    obtain ⟨-, -, hrR, hR2⟩ := ordCompl_facts hn hp hr hrn hrp
    obtain ⟨-, -, hsR, hS2⟩ := ordCompl_facts hn hq hs hsn hsq
    have hTp := two_le_tau hR2
    have hTq := two_le_tau hS2
    -- the four lower-cover counts
    have Lc' := lowerCount_pk hn hp hr hrn hrp hk1 (by omega) c' hc'
    have Lcp := lowerCount_pk hn hp hr hrn hrp le_rfl (by omega) (singletonCoatom hp hpn h1p)
      (by rw [pow_one]; rfl)
    have Ld := lowerCount_pk hn hq hs hsn hsq hj1 (by omega) d hd
    have Lcq := lowerCount_pk hn hq hs hsn hsq le_rfl (by omega) (singletonCoatom hq hqn h1)
      (by rw [pow_one]; rfl)
    have m1 := lowerCount_map ψ d
    have m2 := lowerCount_map ψ (singletonCoatom hq hqn h1)
    rw [hψd] at m1
    rw [← hc'def] at m2
    have ip := L_ineq hk2 hep hTp
    have iq := L_ineq hj2 heq hTq
    have e1 : n.factorization p - 1 + 1 = n.factorization p := by omega
    have e2 : n.factorization r' - 1 + 1 = n.factorization r' := by omega
    rw [e1] at Lcp
    rw [e2] at Lcq
    simp only [Nat.reduceDiv, zero_add] at Lcp Lcq
    have eqp := ip.2 (by omega)
    have eqq := iq.2 (by omega)
    obtain ⟨rfl, hTp'⟩ := eqp
    obtain ⟨-, hTq'⟩ := eqq
    -- `e_p ≥ 4`
    have he4 : 4 ≤ n.factorization p := by
      by_contra hlt
      have he3 : n.factorization p = 3 := by omega
      have hT2 : (n / p ^ n.factorization p).divisors.card = 2 := by omega
      have hRp := prime_of_tau_two hT2
      have hRne : n / p ^ n.factorization p ≠ p := by
        intro e
        have h2 := Nat.coprime_ordCompl hp hn
        rw [e] at h2
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h2 dvd_rfl)
      apply h31 p _ hp hRp (Ne.symm hRne)
      have := Nat.ordProj_mul_ordCompl_eq_self n p
      rw [he3] at this ⊢
      exact this.symm
    have hthin : TwoThin c' := by
      apply twoThin_p2 hp hr hrp ((hp.pow_dvd_iff_le_factorization hn).mpr he4) _ hn c' hc'
      rw [div_pow_eq hp he4]; exact dvd_mul_of_dvd_right hrR _
    have hthin' : TwoThin (singletonCoatom hq hqn h1) := by
      have := twoThin_map ψ.symm hthin; rwa [hψc] at this
    apply not_twoThin_singleton hq hqn h1 _ hthin'
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; omega
    have hodd := tau_sq_odd hy0
    rw [← hy] at hodd
    have ht := tau_div_pow hn hq (k := 1) (by omega)
    rw [pow_one, e2] at ht
    rw [ht] at hodd
    rcases hTq' with h | ⟨h, he⟩
    · rw [h] at hodd; omega
    · rw [h] at hodd
      have : n.factorization r' * 3 % 2 = 0 := by omega
      omega
  · obtain ⟨x, x', hne, hx1, hx2, hx1', hx2'⟩ := hTC'
    have e1 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2 hx1
    have e2 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2' hx1'
    exact hne (Subtype.ext (e1.trans e2.symm))

/-- **Theorem 1.1 for every `n` with two distinct primes**, except `n = a^2 b` and
`n = p^3 r` (where it is false: both have exceptional automorphisms). -/
theorem autFromPrimes_multi {n : ℕ} (hn : n ≠ 0)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (hshape : ∀ a b, a.Prime → b.Prime → a ≠ b → n ≠ a * a * b)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r) : AutFromPrimes n := by
  refine autFromPrimes_of_SCP hn ?_ hshape (scp_general hn htwo h31)
  intro q hq e
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htwo
  rw [e] at ha0n hb0n
  exact hab0 ((prime_eq_of_dvd_pow ha0 hq ha0n).trans (prime_eq_of_dvd_pow hb0 hq hb0n).symm)

theorem length_pfl_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

/-- **Theorem 1.1 for `Ω(n) ≥ 6`** (the paper's main theorem, now without the computer
check): every automorphism of the factorization poset of `n` is induced by a permutation of
the primes. -/
theorem autFromPrimes_of_six {n : ℕ} (hn : n ≠ 0) (h6 : 6 ≤ n.primeFactorsList.length) :
    AutFromPrimes n := by
  have hn1 : n ≠ 1 := by rintro rfl; simp at h6
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  by_cases hone : ∀ d, d.Prime → d ∣ n → d = p
  · have e := Nat.eq_prime_pow_of_unique_prime_dvd hn (fun hd hdn => hone _ hd hdn)
    rw [e]
    exact autFromPrimes_prime_pow hp h6
  push Not at hone
  obtain ⟨d, hd, hdn, hdp⟩ := hone
  have hlp : ∀ {t : ℕ}, t.Prime → t.primeFactorsList.length = 1 := fun ht => by
    rw [Nat.primeFactorsList_prime ht]; rfl
  apply autFromPrimes_multi hn ⟨d, p, hd, hp, hdp, hdn, hpn⟩
  · intro a b ha hb _ e
    rw [e, length_pfl_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hb.ne_zero,
      length_pfl_mul ha.ne_zero ha.ne_zero, hlp ha, hlp hb] at h6
    omega
  · intro a b ha hb _ e
    rw [e, length_pfl_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero,
      Nat.Prime.primeFactorsList_pow ha, List.length_replicate, hlp hb] at h6
    omega

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Isomorphisms between different `n` and `m` (towards the shape theorem 1.2)

The local invariants above are order-theoretic, so they transfer along any order isomorphism
`Factorization n ≃o Factorization m`; the proof of `scp_general` then shows that such an
isomorphism maps singleton coatoms to singleton coatoms (`scp_iso`). -/

theorem one_le_card_of_two_le {n : ℕ} (hn : 2 ≤ n) (w : Factorization n) : 1 ≤ w.val.card := by
  by_contra h0
  have h0' : w.val = 0 := Multiset.card_eq_zero.mp (by omega)
  have := factorization_prod w.property
  rw [h0', Multiset.prod_zero] at this
  omega

theorem iso_card {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    (x : Factorization n) : (e x).val.card = x.val.card := by
  have h := Order.coheight_orderIso e x
  rw [coheight_eq_card_sub_one _ (e x) rfl, coheight_eq_card_sub_one _ x rfl] at h
  have h' : (e x).val.card - 1 = x.val.card - 1 := by exact_mod_cast h
  have := one_le_card_of_two_le hn x
  have := one_le_card_of_two_le hm (e x)
  omega

theorem cov_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {x y : Factorization n} (h : Cov x y) : Cov (e x) (e y) :=
  ⟨e.monotone h.1, by rw [iso_card hn hm, iso_card hn hm]; exact h.2⟩

theorem cov_iso_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {x y : Factorization n} : Cov (e x) (e y) ↔ Cov x y := by
  refine ⟨fun h => ?_, cov_iso hn hm e⟩
  have := cov_iso hm hn e.symm h
  simpa using this

theorem universal_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {c : Factorization n} (h : UniversalCoatom c) : UniversalCoatom (e c) := by
  refine ⟨by rw [iso_card hn hm]; exact h.1, fun c' hc' => ?_⟩
  rcases h.2 (e.symm c') (by rw [iso_card hm hn]; exact hc') with h' | ⟨x, h1, h2⟩
  · left
    rw [← h', OrderIso.apply_symm_apply]
  · right
    refine ⟨e x, cov_iso hn hm e h1, ?_⟩
    have := cov_iso hn hm e h2
    rwa [OrderIso.apply_symm_apply] at this

theorem twoCommon_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) {c c' : Factorization n} (h : TwoCommon c c') :
    TwoCommon (e c) (e c') := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨e x, e x', fun h => hne (e.injective h), cov_iso hn hm e h1, cov_iso hn hm e h2,
    cov_iso hn hm e h3, cov_iso hn hm e h4⟩

theorem lowerCount_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) (c : Factorization n) :
    lowerCount (e c) = lowerCount c := by
  unfold lowerCount
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv (fun x => ?_))
  have := cov_iso_iff hn hm e (x := e.symm x) (y := c)
  simpa using this

theorem atMostTwoUp_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Factorization n ≃o Factorization m) {x : Factorization n} (h : AtMostTwoUp x) :
    AtMostTwoUp (e x) := by
  intro y1 y2 y3 h1 h2 h3
  have k1 := cov_iso hm hn e.symm h1
  have k2 := cov_iso hm hn e.symm h2
  have k3 := cov_iso hm hn e.symm h3
  simp only [OrderIso.symm_apply_apply] at k1 k2 k3
  rcases h _ _ _ k1 k2 k3 with h | h | h
  · left; exact e.symm.injective h
  · right; left; exact e.symm.injective h
  · right; right; exact e.symm.injective h

theorem twoThin_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    {c : Factorization n} (h : TwoThin c) : TwoThin (e c) := by
  obtain ⟨x, x', hne, h1, h2, h3, h4⟩ := h
  exact ⟨e x, e x', fun h => hne (e.injective h), cov_iso hn hm e h1, cov_iso hn hm e h2,
    atMostTwoUp_iso hn hm e h3, atMostTwoUp_iso hn hm e h4⟩

/-- **(C) for isomorphisms**: if `n` and `m` both have two distinct primes and `m` is not of the
form `p^3 r`, every order isomorphism `Factorization n ≃o Factorization m` maps singleton
coatoms to singleton coatoms. Same proof as `scp_general`. -/
theorem scp_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htwo : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (htwo' : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m)
    (h31 : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r)
    (ψ : Factorization n ≃o Factorization m) (q : ℕ) (hq : q.Prime) (hqn : q ∣ n)
    (h1 : 1 < n / q) :
    ∃ q', q'.Prime ∧ q' ∣ m ∧ (ψ (singletonCoatom hq hqn h1)).val = {q', m / q'} := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htwo
  obtain ⟨a1, b1, ha1, hb1, hab1, ha1m, hb1m⟩ := htwo'
  have other : ∀ p, ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ p := fun p => by
    by_cases h : a0 = p
    · exact ⟨b0, hb0, hb0n, fun e => hab0 (h.trans e.symm)⟩
    · exact ⟨a0, ha0, ha0n, h⟩
  have other' : ∀ p, ∃ r, r.Prime ∧ r ∣ m ∧ r ≠ p := fun p => by
    by_cases h : a1 = p
    · exact ⟨b1, hb1, hb1m, fun e => hab1 (h.trans e.symm)⟩
    · exact ⟨a1, ha1, ha1m, h⟩
  set c' := ψ (singletonCoatom hq hqn h1) with hc'def
  have hU' : UniversalCoatom c' := universal_iso hn hm ψ (singletonCoatom_universal hq hqn h1)
  obtain ⟨p, k, hp, hk1, hpk, hc', hk⟩ := universal_form c' hU'
  by_cases hk1' : k = 1
  · subst hk1'
    refine ⟨p, hp, by simpa using hpk, ?_⟩
    rw [hc', pow_one]; rfl
  exfalso
  have hpm : p ∣ m / p ^ k := hk.resolve_left hk1'
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r, hr, hrn, hrp⟩ := other' p
  have hpn : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpk
  have h1p : 1 < m / p := one_lt_div_prime hm0 hp hpn hr hrn hrp
  have hnk : p ^ k * (m / p ^ k) = m := Nat.mul_div_cancel' hpk
  have hcop_r : ∀ i, Nat.Coprime r (p ^ i) :=
    fun i => Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have hTC : TwoCommon (singletonCoatom hp hpn h1p) c' := by
    have hm : p * (m / p ^ k / p) = m / p ^ k := Nat.mul_div_cancel' hpm
    have hA : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ']; congr 1; omega
    have hn' : p ^ (k + 1) * (m / p ^ k / p) = m := by
      rw [pow_succ, mul_assoc, hm, hnk]
    have hrm : r ∣ m / p ^ k / p := by
      have := hrn; rw [← hn'] at this; exact (hcop_r _).dvd_of_dvd_mul_left this
    have hm0' : m / p ^ k / p ≠ 0 := by
      intro h; rw [h, mul_zero] at hn'; exact hm0 hn'.symm
    apply two_common_generic hp (A := p ^ (k - 1)) (m' := m / p ^ k / p)
    · exact le_trans hp.two_le (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega))
    · exact le_trans hr.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0') hrm)
    · intro e
      rw [e] at hrm
      exact hrp (prime_eq_of_dvd_pow hr hp hrm)
    · rw [hA, hm, hnk]
    · rw [hc', hA, hm]
  set d := ψ.symm (singletonCoatom hp hpn h1p) with hd_def
  have hψd : ψ d = singletonCoatom hp hpn h1p := by simp [hd_def]
  have hψc : ψ.symm c' = singletonCoatom hq hqn h1 := by simp [hc'def]
  have hTC' : TwoCommon d (singletonCoatom hq hqn h1) := by
    have := twoCommon_iso hm hn ψ.symm hTC
    rwa [hψc] at this
  have hUd : UniversalCoatom d :=
    universal_iso hm hn ψ.symm (singletonCoatom_universal hp hpn h1p)
  obtain ⟨r', j, hr', hj1, hrj, hd, hj⟩ := universal_form d hUd
  have hdne : d ≠ singletonCoatom hq hqn h1 := by
    intro e
    have hcc : c' = singletonCoatom hp hpn h1p := by rw [hc'def, ← e, hψd]
    have hv : p ^ k ::ₘ (m / p ^ k) ::ₘ 0 = p ::ₘ (m / p) ::ₘ 0 := by
      rw [← hc', hcc]; rfl
    rcases pair_eq' hv with ⟨h, -⟩ | ⟨-, h'⟩
    · have : p ^ k = p ^ 1 := by rw [h, pow_one]
      exact hk1' (Nat.pow_right_injective hp.two_le this)
    · have : r ∣ m / p ^ k := by
        have := hrn; rw [← hnk] at this; exact (hcop_r k).dvd_of_dvd_mul_left this
      rw [h'] at this
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp this)
  by_cases hr'q : r' = q
  · subst hr'q
    have hj1' : j ≠ 1 := by
      rintro rfl
      apply hdne
      apply Subtype.ext
      rw [hd, pow_one]; rfl
    have hqm : r' ∣ n / r' ^ j := hj.resolve_left hj1'
    have hj2 : 2 ≤ j := by omega
    obtain ⟨s, hs, hsn, hsq⟩ := other r'
    have hep : k + 1 ≤ m.factorization p := by
      have : p ^ (k + 1) ∣ m := by
        rw [pow_succ, ← hnk]; exact Nat.mul_dvd_mul_left _ hpm
      exact (hp.pow_dvd_iff_le_factorization hm0).mp this
    have heq : j + 1 ≤ n.factorization r' := by
      have : r' ^ (j + 1) ∣ n := by
        rw [pow_succ, ← Nat.mul_div_cancel' hrj]; exact Nat.mul_dvd_mul_left _ hqm
      exact (hq.pow_dvd_iff_le_factorization hn0).mp this
    obtain ⟨-, -, hrR, hR2⟩ := ordCompl_facts hm0 hp hr hrn hrp
    obtain ⟨-, -, hsR, hS2⟩ := ordCompl_facts hn0 hq hs hsn hsq
    have hTp := two_le_tau hR2
    have hTq := two_le_tau hS2
    have Lc' := lowerCount_pk hm0 hp hr hrn hrp hk1 (by omega) c' hc'
    have Lcp := lowerCount_pk hm0 hp hr hrn hrp le_rfl (by omega) (singletonCoatom hp hpn h1p)
      (by rw [pow_one]; rfl)
    have Ld := lowerCount_pk hn0 hq hs hsn hsq hj1 (by omega) d hd
    have Lcq := lowerCount_pk hn0 hq hs hsn hsq le_rfl (by omega) (singletonCoatom hq hqn h1)
      (by rw [pow_one]; rfl)
    have m1 := lowerCount_iso hn hm ψ d
    have m2 := lowerCount_iso hn hm ψ (singletonCoatom hq hqn h1)
    rw [hψd] at m1
    rw [← hc'def] at m2
    have ip := L_ineq hk2 hep hTp
    have iq := L_ineq hj2 heq hTq
    have e1 : m.factorization p - 1 + 1 = m.factorization p := by omega
    have e2 : n.factorization r' - 1 + 1 = n.factorization r' := by omega
    rw [e1] at Lcp
    rw [e2] at Lcq
    simp only [Nat.reduceDiv, zero_add] at Lcp Lcq
    have eqp := ip.2 (by omega)
    have eqq := iq.2 (by omega)
    obtain ⟨rfl, hTp'⟩ := eqp
    obtain ⟨-, hTq'⟩ := eqq
    have he4 : 4 ≤ m.factorization p := by
      by_contra hlt
      have he3 : m.factorization p = 3 := by omega
      have hT2 : (m / p ^ m.factorization p).divisors.card = 2 := by omega
      have hRp := prime_of_tau_two hT2
      have hRne : m / p ^ m.factorization p ≠ p := by
        intro e
        have h2 := Nat.coprime_ordCompl hp hm0
        rw [e] at h2
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h2 dvd_rfl)
      apply h31 p _ hp hRp (Ne.symm hRne)
      have := Nat.ordProj_mul_ordCompl_eq_self m p
      rw [he3] at this ⊢
      exact this.symm
    have hthin : TwoThin c' := by
      apply twoThin_p2 hp hr hrp ((hp.pow_dvd_iff_le_factorization hm0).mpr he4) _ hm0 c' hc'
      rw [div_pow_eq hp he4]; exact dvd_mul_of_dvd_right hrR _
    have hthin' : TwoThin (singletonCoatom hq hqn h1) := by
      have := twoThin_iso hm hn ψ.symm hthin; rwa [hψc] at this
    apply not_twoThin_singleton hq hqn h1 _ hthin'
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; omega
    have hodd := tau_sq_odd hy0
    rw [← hy] at hodd
    have ht := tau_div_pow hn0 hq (k := 1) (by omega)
    rw [pow_one, e2] at ht
    rw [ht] at hodd
    rcases hTq' with h | ⟨h, he⟩
    · rw [h] at hodd; omega
    · rw [h] at hodd
      have : n.factorization r' * 3 % 2 = 0 := by omega
      omega
  · obtain ⟨x, x', hne, hx1, hx2, hx1', hx2'⟩ := hTC'
    have e1 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2 hx1
    have e2 := common_lower_eq hq hr' (Ne.symm hr'q) hqn h1 d hd hdne hx2' hx1'
    exact hne (Subtype.ext (e1.trans e2.symm))

/-- An order isomorphism restricts to the lower sets. -/
def iicIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β) (a : α) :
    Set.Iic a ≃o Set.Iic (e a) where
  toFun x := ⟨e x.1, e.monotone x.2⟩
  invFun y := ⟨e.symm y.1, by
    have := e.symm.monotone y.2; simpa using this⟩
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' := by
    intro x y
    show e x.1 ≤ e y.1 ↔ x.1 ≤ y.1
    exact e.le_iff_le

/-- If `e c_q = c'_{q'}`, then `e` induces `Factorization (n / q) ≃o Factorization (m / q')`
(Lemma 3.1(b), `lowerIntervalIso`, on both sides). -/
noncomputable def quotIso {n m q q' : ℕ} (e : Factorization n ≃o Factorization m)
    (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q) (hq' : q'.Prime) (hq'm : q' ∣ m)
    (h1' : 1 < m / q') (he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1') :
    Factorization (n / q) ≃o Factorization (m / q') :=
  ((lowerIntervalIso hq hqn h1).trans (iicIso e _)).trans
    ((OrderIso.setCongr _ _ (by rw [he])).trans (lowerIntervalIso hq' hq'm h1').symm)

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Exponent counts and atoms (for the shape theorem) -/

/-- The number of primes whose exponent in `n` is at least `t`. Two numbers have the same
multiset of exponents iff these counts agree for every `t ≥ 1`. -/
def expCount (n t : ℕ) : ℕ := (n.primeFactors.filter (fun p => t ≤ n.factorization p)).card

theorem omega_sum (x : ℕ) :
    x.primeFactorsList.length = ∑ p ∈ x.primeFactors, x.factorization p := by
  rw [← Multiset.coe_card, ← Multiset.toFinset_sum_count_eq]
  simp only [Multiset.coe_count, Nat.primeFactorsList_count_eq]
  rfl

theorem mem_expFilter {x t p : ℕ} (ht : 1 ≤ t) :
    p ∈ x.primeFactors.filter (fun p => t ≤ x.factorization p) ↔ t ≤ x.factorization p := by
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega

theorem expCount_div {n q t : ℕ} (hq : q.Prime) (hqn : q ∣ n) (ht : 1 ≤ t) :
    expCount (n / q) t + (if n.factorization q = t then 1 else 0) = expCount n t := by
  have hf : ∀ p, (n / q).factorization p = n.factorization p - (if p = q then 1 else 0) := by
    intro p
    rw [Nat.factorization_div hqn, hq.factorization, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [Ne.symm h, h]
  unfold expCount
  by_cases he : n.factorization q = t
  · rw [if_pos he]
    have hmem : q ∈ n.primeFactors.filter (fun p => t ≤ n.factorization p) :=
      (mem_expFilter ht).mpr he.ge
    have hs : (n / q).primeFactors.filter (fun p => t ≤ (n / q).factorization p) =
        (n.primeFactors.filter (fun p => t ≤ n.factorization p)).erase q := by
      ext p
      rw [mem_expFilter ht, Finset.mem_erase, mem_expFilter ht, hf]
      by_cases h : p = q
      · subst h; simp only [if_true, ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · simp [h]
    rw [hs, Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr ⟨q, hmem⟩
    omega
  · rw [if_neg he, add_zero]
    congr 1
    ext p
    rw [mem_expFilter ht, mem_expFilter ht, hf]
    by_cases h : p = q
    · subst h; simp only [if_true]; omega
    · simp [h]

theorem expCount_pow {p k t : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    expCount (p ^ k) t = if t ≤ k then 1 else 0 := by
  unfold expCount
  rw [Nat.primeFactors_prime_pow hk hp, Finset.filter_singleton]
  have : (p ^ k).factorization p = k := by simp [Nat.factorization_pow, hp.factorization]
  rw [this]
  split_ifs <;> simp

/-- **The counting step**: if, for every `i ∈ P`, removing one unit from the exponent `a i`
and from `b i` changes the counts in the same way, then the counts agree. Needs `|P| ≥ 2`. -/
theorem count_step_lt {P : Finset ℕ} (hP : 2 ≤ P.card) (a b : ℕ → ℕ) (hb : ∀ i ∈ P, 1 ≤ b i)
    (H : ∀ i ∈ P, ∀ t, 1 ≤ t → (P.filter (fun j => t ≤ a j)).card + (if b i = t then 1 else 0) =
      (P.filter (fun j => t ≤ b j)).card + (if a i = t then 1 else 0))
    (t : ℕ) (ht : 1 ≤ t) :
    ¬ (P.filter (fun j => t ≤ b j)).card < (P.filter (fun j => t ≤ a j)).card := by
  intro hlt
  have hall : ∀ i ∈ P, a i = t ∧ b i ≠ t := by
    intro i hi
    have := H i hi t ht
    by_cases h1 : a i = t <;> by_cases h2 : b i = t <;> simp only [h1, h2, if_true, if_false] at this
    · omega
    · exact ⟨h1, h2⟩
    · omega
    · omega
  obtain ⟨i0, hi0⟩ : ∃ i, i ∈ P := Finset.card_pos.mp (by omega)
  have hf : b i0 ≠ t := (hall i0 hi0).2
  have hf1 : 1 ≤ b i0 := hb i0 hi0
  have H0 := H i0 hi0 (b i0) hf1
  rw [if_pos rfl, if_neg (by rw [(hall i0 hi0).1]; exact Ne.symm hf)] at H0
  have hallb : ∀ i ∈ P, b i = b i0 := by
    intro i hi
    have := H i hi (b i0) hf1
    have hai : a i ≠ b i0 := by rw [(hall i hi).1]; exact Ne.symm hf
    by_contra h
    simp only [if_neg hai, if_neg h] at this
    omega
  rcases Nat.lt_or_gt_of_ne hf with hlt' | hgt
  · have h1 : (P.filter (fun j => t ≤ b j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi; rw [hallb i hi]; omega
    have h2 : (P.filter (fun j => t ≤ a j)).card = P.card := by
      rw [Finset.filter_true_of_mem]; intro i hi; rw [(hall i hi).1]
    have := H i0 hi0 t ht
    rw [if_neg hf, if_pos (hall i0 hi0).1, h1, h2] at this
    omega
  · have h1 : (P.filter (fun j => b i0 ≤ a j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi; rw [(hall i hi).1]; omega
    have h2 : (P.filter (fun j => b i0 ≤ b j)).card = P.card := by
      rw [Finset.filter_true_of_mem]; intro i hi; rw [hallb i hi]
    rw [h1, h2] at H0
    omega

theorem count_step {P : Finset ℕ} (hP : 2 ≤ P.card) (a b : ℕ → ℕ) (ha : ∀ i ∈ P, 1 ≤ a i)
    (hb : ∀ i ∈ P, 1 ≤ b i)
    (H : ∀ i ∈ P, ∀ t, 1 ≤ t → (P.filter (fun j => t ≤ a j)).card + (if b i = t then 1 else 0) =
      (P.filter (fun j => t ≤ b j)).card + (if a i = t then 1 else 0))
    (t : ℕ) (ht : 1 ≤ t) :
    (P.filter (fun j => t ≤ a j)).card = (P.filter (fun j => t ≤ b j)).card := by
  have h1 := count_step_lt hP a b hb H t ht
  have h2 := count_step_lt hP b a ha (fun i hi s hs => (H i hi s hs).symm) t ht
  omega

/-! ### Atoms -/

/-- Two distinct atoms. -/
def TwoAtoms {n : ℕ} (hn : 0 < n) : Prop :=
  ∃ a1 a2 : Factorization n, a1 ≠ a2 ∧ Cov (factorizationBottom hn) a1 ∧
    Cov (factorizationBottom hn) a2

theorem twoAtoms_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Factorization n ≃o Factorization m)
    (h : TwoAtoms (show 0 < n by omega)) : TwoAtoms (show 0 < m by omega) := by
  obtain ⟨a1, a2, hne, h1, h2⟩ := h
  have hb := iso_bot (show 0 < n by omega) (show 0 < m by omega) e
  refine ⟨e a1, e a2, fun h => hne (e.injective h), ?_, ?_⟩
  · have := cov_iso hn hm e h1; rwa [hb] at this
  · have := cov_iso hn hm e h2; rwa [hb] at this

/-- A prime power has exactly one atom. -/
theorem not_twoAtoms_pow {p k : ℕ} (hp : p.Prime) (hpos : 0 < p ^ k) : ¬ TwoAtoms hpos := by
  have hbot : (factorizationBottom hpos).val = Multiset.replicate k p := by
    show ((p ^ k).primeFactorsList : Multiset ℕ) = _
    rw [Nat.Prime.primeFactorsList_pow hp, Multiset.coe_replicate]
  have key : ∀ a : Factorization (p ^ k), Cov (factorizationBottom hpos) a →
      a.val = (p * p) ::ₘ Multiset.replicate (k - 1 - 1) p := by
    intro a ha
    obtain ⟨s1, s2, S, hx, hy⟩ := merge_of_cov ha
    rw [hbot] at hx
    obtain ⟨e1, -, hX⟩ := replicate_eq_cons hx
    obtain ⟨e2, -, hX'⟩ := replicate_eq_cons hX.symm
    rw [hy, e1, e2, hX']
  rintro ⟨a1, a2, hne, h1, h2⟩
  exact hne (Subtype.ext ((key a1 h1).trans (key a2 h2).symm))

/-- With two distinct primes and `Ω ≥ 3`, there are two distinct atoms. -/
theorem twoAtoms_multi {n p r : ℕ} (hn : 0 < n) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpn : p ∣ n) (hrn : r ∣ n) (h3 : 3 ≤ n.primeFactorsList.length) : TwoAtoms hn := by
  set B := factorizationBottom hn
  have hcard : B.val.card = n.primeFactorsList.length := Multiset.coe_card _
  obtain ⟨B1, hB1⟩ := Multiset.exists_cons_of_mem (mem_bot hn hp hpn)
  have hrB1 : r ∈ B1 := by
    have := mem_bot hn hr hrn
    rw [hB1] at this
    exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hpr)
  obtain ⟨B2, hB2⟩ := Multiset.exists_cons_of_mem hrB1
  have hB2c : 1 ≤ B2.card := by
    rw [hB1, hB2] at hcard; simp at hcard; omega
  obtain ⟨s, B3, hB3⟩ : ∃ s B3, B2 = s ::ₘ B3 := by
    obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B2.card)
    obtain ⟨B3, h⟩ := Multiset.exists_cons_of_mem hs
    exact ⟨s, B3, h⟩
  have hBv : B.val = p ::ₘ r ::ₘ s ::ₘ B3 := by rw [hB1, hB2, hB3]
  have hprime : ∀ t ∈ B3, t.Prime := fun t ht => prime_of_mem_bot hn (by
    rw [hBv]; simp [ht])
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  let a1 := mergeF B p r (s ::ₘ B3) hBv
  have ha1 : p * r ∈ a1.val := Multiset.mem_cons_self _ _
  have hpr1 : ¬ (p * r).Prime := not_prime_mul hp2 hr2
  by_cases hsr : s = r
  · have hBv' : B.val = r ::ₘ s ::ₘ p ::ₘ B3 := by
      rw [hBv, hsr, Multiset.cons_swap p r, Multiset.cons_swap p r]
    let a2 := mergeF B r s (p ::ₘ B3) hBv'
    refine ⟨a1, a2, ?_, cov_mergeF B p r _ hBv, cov_mergeF B r s _ hBv'⟩
    intro e
    have : p * r ∈ (r * s) ::ₘ p ::ₘ B3 := by
      have h := ha1; rw [e] at h; exact h
    rw [hsr] at this
    rcases Multiset.mem_cons.mp this with h | h
    · exact hpr (Nat.eq_of_mul_eq_mul_right hr.pos h)
    rcases Multiset.mem_cons.mp h with h | h
    · nlinarith
    · exact hpr1 (hprime _ h)
  · have hBv' : B.val = p ::ₘ s ::ₘ r ::ₘ B3 := by
      rw [hBv, Multiset.cons_swap r s]
    let a2 := mergeF B p s (r ::ₘ B3) hBv'
    refine ⟨a1, a2, ?_, cov_mergeF B p r _ hBv, cov_mergeF B p s _ hBv'⟩
    intro e
    have : p * r ∈ (p * s) ::ₘ r ::ₘ B3 := by
      have h := ha1; rw [e] at h; exact h
    rcases Multiset.mem_cons.mp this with h | h
    · exact hsr (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
    rcases Multiset.mem_cons.mp h with h | h
    · nlinarith
    · exact hpr1 (hprime _ h)

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem one_le_fac_of_mem {x p : ℕ} (h : p ∈ x.primeFactors) : 1 ≤ x.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h; omega

/-- For `Ω(x) = 3` with at least two distinct primes, the counts depend only on `ω(x)`. -/
theorem expCount_three {x : ℕ} (h3 : x.primeFactorsList.length = 3)
    (hw : 2 ≤ x.primeFactors.card) (t : ℕ) (ht : 1 ≤ t) :
    expCount x t = if t = 1 then x.primeFactors.card else if t = 2 then 3 - x.primeFactors.card
      else 0 := by
  set P := x.primeFactors
  have hsum : ∑ p ∈ P, x.factorization p = 3 := (omega_sum x).symm.trans h3
  have hpos : ∀ p ∈ P, 1 ≤ x.factorization p := fun p hp => one_le_fac_of_mem hp
  have hsum' : ∑ p ∈ P, (x.factorization p - 1) + P.card = 3 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← hsum]
    exact Finset.sum_congr rfl (fun p hp => by have := hpos p hp; omega)
  unfold expCount
  by_cases h1 : t = 1
  · subst h1
    rw [if_pos rfl, Finset.filter_true_of_mem (fun p hp => hpos p hp)]
  rw [if_neg h1]
  set F := P.filter (fun p => t ≤ x.factorization p)
  have hF : F.card • (t - 1) ≤ ∑ p ∈ F, (x.factorization p - 1) :=
    Finset.card_nsmul_le_sum F _ _ (fun p hp => by
      have := (Finset.mem_filter.mp hp).2; omega)
  have hFP : ∑ p ∈ F, (x.factorization p - 1) ≤ ∑ p ∈ P, (x.factorization p - 1) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [smul_eq_mul] at hF
  by_cases h2 : t = 2
  · subst h2
    rw [if_pos rfl]
    have hle : F.card ≤ 3 - P.card := by omega
    by_cases hw3 : P.card = 2
    · have hne : ∑ p ∈ P, (x.factorization p - 1) ≠ 0 := by omega
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have : p ∈ F := Finset.mem_filter.mpr ⟨hp, by omega⟩
      have := Finset.card_pos.mpr ⟨p, this⟩
      omega
    · omega
  · rw [if_neg h2]
    have : F.card * 2 ≤ F.card * (t - 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem len_div {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hn : n ≠ 0) :
    n.primeFactorsList.length = (n / q).primeFactorsList.length + 1 := by
  have hd : n / q ≠ 0 := by
    intro h; have := Nat.mul_div_cancel' hqn; rw [h, mul_zero] at this; exact hn this.symm
  conv_lhs => rw [← Nat.mul_div_cancel' hqn]
  rw [length_pfl_mul hq.ne_zero hd, Nat.primeFactorsList_prime hq]
  simp; omega

theorem pp_or_two {x : ℕ} (hx : 2 ≤ x) :
    (∃ p, p.Prime ∧ x = p ^ x.primeFactorsList.length) ∨
      ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ x ∧ b ∣ x := by
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  by_cases h : ∀ d, d.Prime → d ∣ x → d = p
  · exact Or.inl ⟨p, hp, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun hd hdx => h _ hd hdx)⟩
  · push Not at h
    obtain ⟨d, hd, hdx, hdp⟩ := h
    exact Or.inr ⟨d, p, hd, hp, hdp, hdx, hpx⟩

theorem not_twoAtoms_of_eq {n p k : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n = p ^ k) :
    ¬ TwoAtoms hn := by
  subst h; exact not_twoAtoms_pow hp hn

theorem len_pow {p k : ℕ} (hp : p.Prime) : (p ^ k).primeFactorsList.length = k := by
  rw [Nat.Prime.primeFactorsList_pow hp, List.length_replicate]

theorem expCount_cube_mul {a b t : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ht : 1 ≤ t) : expCount (a ^ 3 * b) t = (if t ≤ 3 then 1 else 0) + if t ≤ 1 then 1 else 0 := by
  have h := expCount_div (n := a ^ 3 * b) hb (dvd_mul_left b _) ht
  rw [Nat.mul_div_cancel _ hb.pos, expCount_pow ha (by norm_num)] at h
  have hf : (a ^ 3 * b).factorization b = 1 := by
    rw [Nat.factorization_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow, ha.factorization, hb.factorization]
    simp [Finsupp.single_apply, hab]
  rw [hf] at h
  rw [← h]
  congr 1
  by_cases h1 : t = 1
  · simp [h1]
  · rw [if_neg (Ne.symm h1), if_neg (by omega)]

/-- The singleton coatoms of `n` and `m` correspond under an isomorphism (both directions of
`scp_iso`). -/
theorem sigma_exists {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htn : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (htm : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m)
    (h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r)
    (h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r)
    (h3n : 3 ≤ n.primeFactorsList.length) (h3m : 3 ≤ m.primeFactorsList.length)
    (e : Factorization n ≃o Factorization m) :
    ∃ σ : ℕ → ℕ, (∀ q ∈ n.primeFactors, σ q ∈ m.primeFactors) ∧
      (∀ q ∈ n.primeFactors, ∀ q2 ∈ n.primeFactors, σ q = σ q2 → q = q2) ∧
      (∀ q' ∈ m.primeFactors, ∃ q ∈ n.primeFactors, σ q = q') ∧
      ∀ q ∈ n.primeFactors, ∀ (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (e (singletonCoatom hq hqn h1)).val = {σ q, m / σ q} := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have h1of : ∀ {x : ℕ}, x ≠ 0 → (∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ x ∧ b ∣ x) →
      ∀ q, q.Prime → q ∣ x → 1 < x / q := by
    intro x hx ⟨a, b, ha, hb, hab, hax, hbx⟩ q hq hqx
    by_cases h : a = q
    · exact one_lt_div_prime hx hq hqx hb hbx (fun e => hab (h.trans e.symm))
    · exact one_lt_div_prime hx hq hqx ha hax h
  have hnq2 : ∀ {x : ℕ}, 3 ≤ x.primeFactorsList.length → ∀ q q2, q.Prime → q2.Prime →
      x ≠ q * q2 := by
    intro x h3 q q2 hq hq2 e
    rw [e, length_pfl_mul hq.ne_zero hq2.ne_zero, Nat.primeFactorsList_prime hq,
      Nat.primeFactorsList_prime hq2] at h3
    simp at h3
  have hex : ∀ q ∈ n.primeFactors, ∃ q', q' ∈ m.primeFactors ∧
      ∀ (hq : q.Prime) (hqn : q ∣ n) (h1 : 1 < n / q),
        (e (singletonCoatom hq hqn h1)).val = {q', m / q'} := by
    intro q hqP
    have hq := Nat.prime_of_mem_primeFactors hqP
    have hqn := Nat.dvd_of_mem_primeFactors hqP
    obtain ⟨q', hq', hq'm, hv⟩ := scp_iso hn hm htn htm h31m e q hq hqn (h1of hn0 htn q hq hqn)
    exact ⟨q', Nat.mem_primeFactors.mpr ⟨hq', hq'm, hm0⟩, fun _ _ _ => hv⟩
  choose! σ hσP hσv using hex
  refine ⟨σ, hσP, ?_, ?_, fun q hq hq' hqn h1 => hσv q hq hq' hqn h1⟩
  · intro q hqP q2 hq2P hσ
    have hq := Nat.prime_of_mem_primeFactors hqP
    have hqn := Nat.dvd_of_mem_primeFactors hqP
    have hq2 := Nat.prime_of_mem_primeFactors hq2P
    have hq2n := Nat.dvd_of_mem_primeFactors hq2P
    have h1 := h1of hn0 htn q hq hqn
    have h12 := h1of hn0 htn q2 hq2 hq2n
    have he : e (singletonCoatom hq hqn h1) = e (singletonCoatom hq2 hq2n h12) := by
      apply Subtype.ext
      rw [hσv q hqP hq hqn h1, hσv q2 hq2P hq2 hq2n h12, hσ]
    have hc := congrArg Subtype.val (e.injective he)
    exact prime_eq_of_val hq2n hc (hnq2 h3n q q2 hq hq2)
  · intro q' hq'P
    have hq' := Nat.prime_of_mem_primeFactors hq'P
    have hq'm := Nat.dvd_of_mem_primeFactors hq'P
    have h1' := h1of hm0 htm q' hq' hq'm
    obtain ⟨q, hq, hqn, hv⟩ := scp_iso hm hn htm htn h31n e.symm q' hq' hq'm h1'
    have h1 := h1of hn0 htn q hq hqn
    have hqP : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    refine ⟨q, hqP, ?_⟩
    have hs : e.symm (singletonCoatom hq' hq'm h1') = singletonCoatom hq hqn h1 :=
      Subtype.ext hv
    have he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1' := by
      rw [← hs]; simp
    have hv2 := hσv q hqP hq hqn h1
    rw [he] at hv2
    have hσm := Nat.dvd_of_mem_primeFactors (hσP q hqP)
    exact (prime_eq_of_val hσm hv2 (hnq2 h3m q' (σ q) hq'
      (Nat.prime_of_mem_primeFactors (hσP q hqP)))).symm

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem two_le_card_primeFactors {x : ℕ} (hx : x ≠ 0)
    (h : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ x ∧ b ∣ x) : 2 ≤ x.primeFactors.card := by
  obtain ⟨a, b, ha, hb, hab, hax, hbx⟩ := h
  have hsub : ({a, b} : Finset ℕ) ⊆ x.primeFactors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨ha, hax, hx⟩
    · exact Nat.mem_primeFactors.mpr ⟨hb, hbx, hx⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hab] at this

/-- An `n` with two primes, not of the form `p^3 r`, is not isomorphic to an `a^3 b`. -/
theorem no_iso_cube {n m a b : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (htn : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ n ∧ b ∣ n)
    (h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hmab : m = a ^ 3 * b)
    (e : Factorization n ≃o Factorization m) : False := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have htm : ∃ a b, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m :=
    ⟨a, b, ha, hb, hab, hmab ▸ dvd_mul_of_dvd_left (dvd_pow_self a (by norm_num)) b,
      hmab ▸ dvd_mul_left b _⟩
  have hbm : b ∣ m := hmab ▸ dvd_mul_left b _
  have h1b : 1 < m / b := one_lt_div_prime hm0 hb hbm ha
    (hmab ▸ dvd_mul_of_dvd_left (dvd_pow_self a (by norm_num)) b) hab
  have hmb : m / b = a ^ 3 := by rw [hmab, Nat.mul_div_cancel _ hb.pos]
  have hlm : m.primeFactorsList.length = 4 := by
    rw [hmab, length_pfl_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero, len_pow ha,
      Nat.primeFactorsList_prime hb]; rfl
  have hln : n.primeFactorsList.length = 4 := (cardFactors_eq_of_iso hn hm e).trans hlm
  obtain ⟨q, hq, hqn, hv⟩ := scp_iso hm hn htm htn h31n e.symm b hb hbm h1b
  obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htn
  have h1q : 1 < n / q := by
    by_cases h : a0 = q
    · exact one_lt_div_prime hn0 hq hqn hb0 hb0n (fun e => hab0 (h.trans e.symm))
    · exact one_lt_div_prime hn0 hq hqn ha0 ha0n h
  have he : e.symm (singletonCoatom hb hbm h1b) = singletonCoatom hq hqn h1q := Subtype.ext hv
  have e' := quotIso e.symm hb hbm h1b hq hqn h1q he
  have hlq : (n / q).primeFactorsList.length = 3 := by
    have := len_div hq hqn hn0; omega
  rcases pp_or_two (show 2 ≤ n / q by omega) with ⟨s, hs, hqs⟩ | ⟨c, d, hc, hd, hcd, hcn, hdn⟩
  · rw [hlq] at hqs
    have hnq : n = s ^ 3 * q := by rw [← hqs, Nat.div_mul_cancel hqn]
    by_cases hsq : s = q
    · subst hsq
      have hn4 : n = s ^ 4 := by rw [hnq]; ring
      rw [hn4] at ha0n hb0n
      exact hab0 ((prime_eq_of_dvd_pow ha0 hs ha0n).trans (prime_eq_of_dvd_pow hb0 hs hb0n).symm)
    · exact h31n s q hs hq hsq hnq
  · have h2 := twoAtoms_multi (show 0 < n / q by omega) hc hd hcd hcn hdn (by omega)
    have h2' := twoAtoms_iso (by omega) (by omega) e'.symm h2
    exact not_twoAtoms_of_eq ha (show 0 < m / b by omega) hmb h2'

/-- **Theorem 1.2 (shape recovery), counting form**: if `Factorization n ≃o Factorization m`
with `Ω(n) ≥ 3`, then for every `t ≥ 1` the numbers of primes of exponent `≥ t` agree, i.e.
`n` and `m` have the same multiset of exponents. (For `Ω(n) ≤ 2` the only exceptions are
`1, p` and `p q, r^2`.) Strong induction on `Ω`: singleton coatoms correspond (`scp_iso`,
`sigma_exists`), the lower intervals give `Factorization (n / q) ≃o Factorization (m / σ q)`
(`quotIso`), and `count_step` recovers the counts; the base `Ω = 3` uses `ω`, prime powers are
separated by atoms, and `p^3 r` by `no_iso_cube`. -/
theorem shape_aux (N : ℕ) : ∀ n m : ℕ, n.primeFactorsList.length = N → 3 ≤ N → 2 ≤ n →
    2 ≤ m → (Factorization n ≃o Factorization m) → ∀ t, 1 ≤ t → expCount n t = expCount m t := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n m hN h3 hn hm e t ht
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hNm : m.primeFactorsList.length = N := (cardFactors_eq_of_iso hn hm e).symm.trans hN
  rcases pp_or_two hn with ⟨p, hp, hnp⟩ | htn <;> rcases pp_or_two hm with ⟨r, hr, hmr⟩ | htm
  · rw [hnp, hmr, expCount_pow hp (by omega), expCount_pow hr (by omega), hN, hNm]
  · exfalso
    obtain ⟨a, b, ha, hb, hab, han, hbn⟩ := htm
    have := twoAtoms_iso hm hn e.symm
      (twoAtoms_multi (show 0 < m by omega) ha hb hab han hbn (by omega))
    exact not_twoAtoms_of_eq hp _ hnp this
  · exfalso
    obtain ⟨a, b, ha, hb, hab, han, hbn⟩ := htn
    have := twoAtoms_iso hn hm e
      (twoAtoms_multi (show 0 < n by omega) ha hb hab han hbn (by omega))
    exact not_twoAtoms_of_eq hr _ hmr this
  · by_cases h31n : ∀ p r, p.Prime → r.Prime → p ≠ r → n ≠ p ^ 3 * r
    · by_cases h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r
      · obtain ⟨σ, hσP, hσinj, hσsurj, hσv⟩ :=
          sigma_exists hn hm htn htm h31n h31m (by omega) (by omega) e
        have hwn := two_le_card_primeFactors hn0 htn
        have hcount : ∀ s, expCount m s =
            (n.primeFactors.filter (fun q => s ≤ m.factorization (σ q))).card := by
          intro s
          unfold expCount
          symm
          apply Finset.card_bij (fun q _ => σ q)
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            exact ⟨hσP q hq.1, hq.2⟩
          · intro a ha b hb h
            exact hσinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h
          · intro q' hq'
            obtain ⟨q, hq, hqq⟩ := hσsurj q' (Finset.mem_filter.mp hq').1
            refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hqq⟩
            rw [hqq]; exact (Finset.mem_filter.mp hq').2
        have hcard : n.primeFactors.card = m.primeFactors.card :=
          Finset.card_bij (fun q _ => σ q) hσP (fun a ha b hb h => hσinj a ha b hb h)
            (fun q' hq' => by obtain ⟨q, hq, h⟩ := hσsurj q' hq'; exact ⟨q, hq, h⟩)
        rcases (show N = 3 ∨ 4 ≤ N by omega) with hN3 | hN4
        · rw [expCount_three (hN.trans hN3) hwn t ht,
            expCount_three (hNm.trans hN3) (hcard ▸ hwn) t ht, hcard]
        · rw [hcount t]
          refine count_step hwn n.factorization (fun q => m.factorization (σ q))
            (fun i hi => one_le_fac_of_mem hi) (fun i hi => one_le_fac_of_mem (hσP i hi))
            ?_ t ht
          intro q hqP s hs
          have hq := Nat.prime_of_mem_primeFactors hqP
          have hqn := Nat.dvd_of_mem_primeFactors hqP
          have hq' := Nat.prime_of_mem_primeFactors (hσP q hqP)
          have hq'm := Nat.dvd_of_mem_primeFactors (hσP q hqP)
          obtain ⟨a0, b0, ha0, hb0, hab0, ha0n, hb0n⟩ := htn
          obtain ⟨a1, b1, ha1, hb1, hab1, ha1m, hb1m⟩ := htm
          have h1 : 1 < n / q := by
            by_cases h : a0 = q
            · exact one_lt_div_prime hn0 hq hqn hb0 hb0n (fun e => hab0 (h.trans e.symm))
            · exact one_lt_div_prime hn0 hq hqn ha0 ha0n h
          have h1' : 1 < m / σ q := by
            by_cases h : a1 = σ q
            · exact one_lt_div_prime hm0 hq' hq'm hb1 hb1m (fun e => hab1 (h.trans e.symm))
            · exact one_lt_div_prime hm0 hq' hq'm ha1 ha1m h
          have he : e (singletonCoatom hq hqn h1) = singletonCoatom hq' hq'm h1' :=
            Subtype.ext (hσv q hqP hq hqn h1)
          have e' := quotIso e hq hqn h1 hq' hq'm h1' he
          have hlq := len_div hq hqn hn0
          have hIH := ih (N - 1) (by omega) (n / q) (m / σ q) (by omega) (by omega) (by omega)
            (by omega) e' s hs
          have d1 := expCount_div hq hqn hs
          have d2 := expCount_div hq' hq'm hs
          have hc := hcount s
          change expCount n s + _ = _ + _
          rw [← hc]
          split_ifs at d1 d2 ⊢ <;> omega
      · exfalso
        push Not at h31m
        obtain ⟨a, b, ha, hb, hab, hmab⟩ := h31m
        exact no_iso_cube hn hm htn h31n ha hb hab hmab e
    · push Not at h31n
      obtain ⟨a, b, ha, hb, hab, hnab⟩ := h31n
      by_cases h31m : ∀ p r, p.Prime → r.Prime → p ≠ r → m ≠ p ^ 3 * r
      · exact (no_iso_cube hm hn htm h31m ha hb hab hnab e.symm).elim
      · push Not at h31m
        obtain ⟨c, d, hc, hd, hcd, hmcd⟩ := h31m
        rw [hnab, hmcd, expCount_cube_mul ha hb hab ht, expCount_cube_mul hc hd hcd ht]

/-- **Theorem 1.2 (shape recovery)**: isomorphic factorization posets with `Ω ≥ 3` have the
same exponents: for every `t`, the same number of primes of exponent `≥ t`. -/
theorem expCount_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h3 : 3 ≤ n.primeFactorsList.length) (e : Factorization n ≃o Factorization m) (t : ℕ) :
    expCount n t = expCount m t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h1 := shape_aux _ n m rfl h3 hn hm e 1 le_rfl
    have z : ∀ x, expCount x 0 = expCount x 1 := by
      intro x
      unfold expCount
      congr 1
      ext p
      simp only [Finset.mem_filter, zero_le, and_true]
      exact ⟨fun h => ⟨h, one_le_fac_of_mem h⟩, fun h => h.1⟩
    rw [z, z, h1]
  · exact shape_aux _ n m rfl h3 hn hm e t ht

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-- The multiset of exponents of `n` (the "shape" `λ`). -/
def expMultiset (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem count_expMultiset (n v : ℕ) :
    (expMultiset n).count v + expCount n (v + 1) = expCount n v := by
  unfold expMultiset expCount
  rw [Multiset.count_map]
  have h := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors.filter (fun p => v ≤ n.factorization p)) (fun p => v = n.factorization p)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : n.primeFactors.filter (fun p => v ≤ n.factorization p ∧ v = n.factorization p) =
      n.primeFactors.filter (fun p => v = n.factorization p) :=
    Finset.filter_congr (fun p _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩)
  have e2 : n.primeFactors.filter (fun p => v ≤ n.factorization p ∧ ¬ v = n.factorization p) =
      n.primeFactors.filter (fun p => v + 1 ≤ n.factorization p) :=
    Finset.filter_congr (fun p _ => ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩)
  rw [e1, e2] at h
  rw [← h]
  rfl

/-- **Theorem 1.2 (shape recovery)**: if the factorization posets of `n` and `m` are
isomorphic and `Ω(n) ≥ 3`, then `n` and `m` have the same multiset of exponents. -/
theorem expMultiset_eq_of_iso {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h3 : 3 ≤ n.primeFactorsList.length) (e : Factorization n ≃o Factorization m) :
    expMultiset n = expMultiset m := by
  ext v
  have h1 := count_expMultiset n v
  have h2 := count_expMultiset m v
  have k1 := expCount_eq_of_iso hn hm h3 e v
  have k2 := expCount_eq_of_iso hn hm h3 e (v + 1)
  omega

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.factorization_finite
#print axioms OMA.S_oeis_a369713.pairF
#print axioms OMA.S_oeis_a369713.pair_eq'
#print axioms OMA.S_oeis_a369713.dvd_of_mul_eq_of_dvd
#print axioms OMA.S_oeis_a369713.not_universal_of_quad
#print axioms OMA.S_oeis_a369713.prime_eq_of_dvd_pow
#print axioms OMA.S_oeis_a369713.not_universal_shared
#print axioms OMA.S_oeis_a369713.other_prime
#print axioms OMA.S_oeis_a369713.universal_primePow
#print axioms OMA.S_oeis_a369713.universal_form_aux
#print axioms OMA.S_oeis_a369713.universal_form
#print axioms OMA.S_oeis_a369713.TwoCommon
#print axioms OMA.S_oeis_a369713.cov_map_iff
#print axioms OMA.S_oeis_a369713.twoCommon_map
#print axioms OMA.S_oeis_a369713.card_of_cov_pair
#print axioms OMA.S_oeis_a369713.eq_three_of_mem
#print axioms OMA.S_oeis_a369713.mem_three'
#print axioms OMA.S_oeis_a369713.common_lower_eq
#print axioms OMA.S_oeis_a369713.two_common_generic
#print axioms OMA.S_oeis_a369713.lowerCount
#print axioms OMA.S_oeis_a369713.lowerCount_map
#print axioms OMA.S_oeis_a369713.AtMostTwoUp
#print axioms OMA.S_oeis_a369713.atMostTwoUp_map
#print axioms OMA.S_oeis_a369713.TwoThin
#print axioms OMA.S_oeis_a369713.twoThin_map
#print axioms OMA.S_oeis_a369713.atMostTwoUp_of_rep
#print axioms OMA.S_oeis_a369713.coatSet
#print axioms OMA.S_oeis_a369713.mem_coatSet
#print axioms OMA.S_oeis_a369713.tau_split
#print axioms OMA.S_oeis_a369713.sq_card_le_one
#print axioms OMA.S_oeis_a369713.coat_split
#print axioms OMA.S_oeis_a369713.coat_formula
#print axioms OMA.S_oeis_a369713.tau_sq_odd
#print axioms OMA.S_oeis_a369713.tau_prime_pow
#print axioms OMA.S_oeis_a369713.rot3
#print axioms OMA.S_oeis_a369713.eq_of_coat_pair
#print axioms OMA.S_oeis_a369713.lowerCount_pair
#print axioms OMA.S_oeis_a369713.ordCompl_facts
#print axioms OMA.S_oeis_a369713.div_pow_eq
#print axioms OMA.S_oeis_a369713.tau_div_pow
#print axioms OMA.S_oeis_a369713.lowerCount_pk
#print axioms OMA.S_oeis_a369713.L_ineq
#print axioms OMA.S_oeis_a369713.prime_of_tau_two
#print axioms OMA.S_oeis_a369713.two_le_tau
#print axioms OMA.S_oeis_a369713.twoThin_p2
#print axioms OMA.S_oeis_a369713.thin_lower_singleton
#print axioms OMA.S_oeis_a369713.not_twoThin_singleton
#print axioms OMA.S_oeis_a369713.one_lt_div_prime
#print axioms OMA.S_oeis_a369713.scp_general
#print axioms OMA.S_oeis_a369713.autFromPrimes_multi
#print axioms OMA.S_oeis_a369713.length_pfl_mul
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_six
#print axioms OMA.S_oeis_a369713.one_le_card_of_two_le
#print axioms OMA.S_oeis_a369713.iso_card
#print axioms OMA.S_oeis_a369713.cov_iso
#print axioms OMA.S_oeis_a369713.cov_iso_iff
#print axioms OMA.S_oeis_a369713.universal_iso
#print axioms OMA.S_oeis_a369713.twoCommon_iso
#print axioms OMA.S_oeis_a369713.lowerCount_iso
#print axioms OMA.S_oeis_a369713.atMostTwoUp_iso
#print axioms OMA.S_oeis_a369713.twoThin_iso
#print axioms OMA.S_oeis_a369713.scp_iso
#print axioms OMA.S_oeis_a369713.iicIso
#print axioms OMA.S_oeis_a369713.quotIso
#print axioms OMA.S_oeis_a369713.expCount
#print axioms OMA.S_oeis_a369713.omega_sum
#print axioms OMA.S_oeis_a369713.mem_expFilter
#print axioms OMA.S_oeis_a369713.expCount_div
#print axioms OMA.S_oeis_a369713.expCount_pow
#print axioms OMA.S_oeis_a369713.count_step_lt
#print axioms OMA.S_oeis_a369713.count_step
#print axioms OMA.S_oeis_a369713.TwoAtoms
#print axioms OMA.S_oeis_a369713.twoAtoms_iso
#print axioms OMA.S_oeis_a369713.not_twoAtoms_pow
#print axioms OMA.S_oeis_a369713.twoAtoms_multi
#print axioms OMA.S_oeis_a369713.one_le_fac_of_mem
#print axioms OMA.S_oeis_a369713.expCount_three
#print axioms OMA.S_oeis_a369713.len_div
#print axioms OMA.S_oeis_a369713.pp_or_two
#print axioms OMA.S_oeis_a369713.not_twoAtoms_of_eq
#print axioms OMA.S_oeis_a369713.len_pow
#print axioms OMA.S_oeis_a369713.expCount_cube_mul
#print axioms OMA.S_oeis_a369713.sigma_exists
#print axioms OMA.S_oeis_a369713.two_le_card_primeFactors
#print axioms OMA.S_oeis_a369713.no_iso_cube
#print axioms OMA.S_oeis_a369713.shape_aux
#print axioms OMA.S_oeis_a369713.expCount_eq_of_iso
#print axioms OMA.S_oeis_a369713.expMultiset
#print axioms OMA.S_oeis_a369713.count_expMultiset
#print axioms OMA.S_oeis_a369713.expMultiset_eq_of_iso

namespace OMA.S_oeis_a369713

/-! ## The exceptions are necessary; the classification of `AutFromPrimes` (Theorem 1.1(b))

For a shape whose primes have pairwise different exponents (or one prime), a prime
automorphism must fix the bottom `{p, …, p, r, …, r}`, so its map of primes fixes `p` and `r`,
and the automorphism is the identity (`refl_of_autFromPrimes_pr`, `_pow`). Hence a
non-identity automorphism refutes `AutFromPrimes`. Such automorphisms of `12, 24, 16, 32` are
exchanges of two elements, checked by `decide` on explicit lists (`swap_aut`), and are moved to
`p^2 r`, `p^3 r`, `p^4`, `p^5` by conjugating with a prime-renaming isomorphism. -/

theorem primeMap_fix {f : ℕ → ℕ} {t : ℕ} (ht : t ≠ 0) (h : ∀ q ∈ t.primeFactors, f q = q) :
    primeMap f t = t := by
  unfold primeMap
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self ht]
  apply Finsupp.prod_congr
  intro q hq
  rw [h q (by rwa [Nat.support_factorization] at hq)]

/-- If every prime automorphism must fix the primes of `n`, `AutFromPrimes n` forces every
automorphism to be the identity. -/
theorem refl_of_autFromPrimes {n : ℕ} (hn : 0 < n) (hA : AutFromPrimes n)
    (hfix : ∀ f : ℕ → ℕ, (factorizationBottom hn).val.map (primeMap f) =
      (factorizationBottom hn).val → ∀ q ∈ n.primeFactors, f q = q)
    (ψ : Factorization n ≃o Factorization n) : ψ = OrderIso.refl _ := by
  obtain ⟨f, g, hfg, hgf, hn', rfl⟩ := hA ψ
  have hb := bot_map hn (primeMapIso f g hfg hgf hn')
  have hbv : (factorizationBottom hn).val.map (primeMap f) = (factorizationBottom hn).val := by
    have := congrArg Subtype.val hb
    rwa [primeMapIso_val] at this
  have hf := hfix f hbv
  ext x
  apply Subtype.ext
  show (x.val.map (primeMap f)) = x.val
  conv_rhs => rw [← Multiset.map_id x.val]
  apply Multiset.map_congr rfl
  intro t ht
  have ht0 : t ≠ 0 := by have := factorization_factors x.property t ht; omega
  have htn : t ∣ n := by
    have h := Multiset.dvd_prod ht
    rwa [factorization_prod x.property] at h
  apply primeMap_fix ht0
  intro q hq
  exact hf q (Nat.primeFactors_mono htn hn.ne' hq)

theorem bot_val_pow {p k : ℕ} (hp : p.Prime) (hpos : 0 < p ^ k) :
    (factorizationBottom hpos).val = Multiset.replicate k p := by
  show ((p ^ k).primeFactorsList : Multiset ℕ) = _
  rw [Nat.Prime.primeFactorsList_pow hp, Multiset.coe_replicate]

theorem bot_val_pr {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hpos : 0 < p ^ a * r ^ b) :
    (factorizationBottom hpos).val = Multiset.replicate a p + Multiset.replicate b r := by
  show ((p ^ a * r ^ b).primeFactorsList : Multiset ℕ) = _
  rw [Multiset.coe_eq_coe.mpr (Nat.perm_primeFactorsList_mul (pow_ne_zero a hp.ne_zero)
    (pow_ne_zero b hr.ne_zero)), ← Multiset.coe_add, Nat.Prime.primeFactorsList_pow hp,
    Nat.Prime.primeFactorsList_pow hr, Multiset.coe_replicate, Multiset.coe_replicate]

/-- **One prime**: `AutFromPrimes (p^k)` forces every automorphism to be the identity. -/
theorem refl_of_autFromPrimes_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hA : AutFromPrimes (p ^ k)) (ψ : Factorization (p ^ k) ≃o Factorization (p ^ k)) :
    ψ = OrderIso.refl _ := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  refine refl_of_autFromPrimes hpos hA (fun f hf q hq => ?_) ψ
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.mem_singleton] at hq
  subst hq
  rw [bot_val_pow hp hpos, Multiset.map_replicate, primeMap_prime f hp] at hf
  have hm : primeMap f q ∈ Multiset.replicate k (primeMap f q) := Multiset.mem_replicate.mpr
    ⟨by omega, rfl⟩
  rw [primeMap_prime f hp, hf] at hm
  exact Multiset.eq_of_mem_replicate hm

/-- **Two primes with different exponents**: `AutFromPrimes (p^a r^b)` forces every
automorphism to be the identity. -/
theorem refl_of_autFromPrimes_pr {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (hA : AutFromPrimes (p ^ a * r ^ b))
    (ψ : Factorization (p ^ a * r ^ b) ≃o Factorization (p ^ a * r ^ b)) :
    ψ = OrderIso.refl _ := by
  have hpos : 0 < p ^ a * r ^ b := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hr.pos b)
  refine refl_of_autFromPrimes hpos hA (fun f hf q hq => ?_) ψ
  rw [bot_val_pr hp hr hpos, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
    primeMap_prime f hp, primeMap_prime f hr] at hf
  have cp := congrArg (Multiset.count p) hf
  have cr := congrArg (Multiset.count r) hf
  simp only [Multiset.count_add, Multiset.count_replicate] at cp cr
  have hrp : r ≠ p := Ne.symm hpr
  have key : f p = p ∧ f r = r := by
    by_cases h1 : f p = p
    · refine ⟨h1, ?_⟩
      by_contra h2
      simp [h1, hpr, hrp, h2, Ne.symm h2] at cr
      omega
    · exfalso
      by_cases h4 : f r = p
      · simp [h1, Ne.symm h1, h4, hrp] at cp
        omega
      · simp [h1, Ne.symm h1, h4, Ne.symm h4, hrp] at cp
        omega
  have hqd : q ∣ p ^ a * r ^ b := Nat.dvd_of_mem_primeFactors hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
  · rw [prime_eq_of_dvd_pow hqp hp h]; exact key.1
  · rw [prime_eq_of_dvd_pow hqp hr h]; exact key.2

theorem not_autFromPrimes_of_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (h : ∃ ψ : Factorization (p ^ k) ≃o Factorization (p ^ k), ψ ≠ OrderIso.refl _) :
    ¬ AutFromPrimes (p ^ k) := by
  intro hA
  obtain ⟨ψ, hψ⟩ := h
  exact hψ (refl_of_autFromPrimes_pow hp hk hA ψ)

theorem not_autFromPrimes_of_pr {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (h : ∃ ψ : Factorization (p ^ a * r ^ b) ≃o Factorization (p ^ a * r ^ b),
      ψ ≠ OrderIso.refl _) : ¬ AutFromPrimes (p ^ a * r ^ b) := by
  intro hA
  obtain ⟨ψ, hψ⟩ := h
  exact hψ (refl_of_autFromPrimes_pr hp hr hpr ha hb hab hA ψ)

/-- Conjugation keeps an automorphism non-trivial. -/
theorem conj_ne_refl {α β : Type*} [PartialOrder α] [PartialOrder β] (φ : α ≃o β)
    {ψ : β ≃o β} (h : ψ ≠ OrderIso.refl _) :
    (φ.trans ψ).trans φ.symm ≠ OrderIso.refl _ := by
  intro e
  apply h
  ext x
  have := congrArg (fun χ : α ≃o α => φ (χ (φ.symm x))) e
  simpa using this

/-- Renaming the two primes: `Factorization (p^a r^b) ≃o Factorization (s^a u^b)`. -/
theorem iso_rename {p r s u a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hs : s.Prime) (hu : u.Prime) (hsu : s ≠ u) :
    Nonempty (Factorization (p ^ a * r ^ b) ≃o Factorization (s ^ a * u ^ b)) := by
  classical
  let f : ℕ → ℕ := fun q => if q = p then s else if q = r then u else q
  let g : ℕ → ℕ := fun q => if q = s then p else if q = u then r else q
  have fp : f p = s := by simp [f]
  have fr : f r = u := by simp [f, Ne.symm hpr]
  have gs : g s = p := by simp [g]
  have gu : g u = r := by simp [g, Ne.symm hsu]
  have two : ∀ {x y z q : ℕ}, x.Prime → y.Prime → q.Prime → q ∣ x ^ a * y ^ b → q = x ∨ q = y := by
    intro x y z q hx hy hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inl (prime_eq_of_dvd_pow hq hx h)
    · exact Or.inr (prime_eq_of_dvd_pow hq hy h)
  have hfg : ∀ t, t ∣ p ^ a * r ^ b → primeMap g (primeMap f t) = t := by
    intro t ht
    have ht0 : t ≠ 0 := fun h => by
      rw [h] at ht
      exact (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hr.pos b)).ne' (Nat.eq_zero_of_zero_dvd ht)
    apply primeMap_inv ht0
    · intro q hq
      rcases two (z := 0) hp hr (Nat.prime_of_mem_primeFactors hq)
        (dvd_trans (Nat.dvd_of_mem_primeFactors hq) ht) with rfl | rfl
      · rw [fp]; exact hs
      · rw [fr]; exact hu
    · intro q hq
      rcases two (z := 0) hp hr (Nat.prime_of_mem_primeFactors hq)
        (dvd_trans (Nat.dvd_of_mem_primeFactors hq) ht) with rfl | rfl
      · rw [fp, gs]
      · rw [fr, gu]
  have hgf : ∀ t, t ∣ s ^ a * u ^ b → primeMap f (primeMap g t) = t := by
    intro t ht
    have ht0 : t ≠ 0 := fun h => by
      rw [h] at ht
      exact (Nat.mul_pos (pow_pos hs.pos a) (pow_pos hu.pos b)).ne' (Nat.eq_zero_of_zero_dvd ht)
    apply primeMap_inv ht0
    · intro q hq
      rcases two (z := 0) hs hu (Nat.prime_of_mem_primeFactors hq)
        (dvd_trans (Nat.dvd_of_mem_primeFactors hq) ht) with rfl | rfl
      · rw [gs]; exact hp
      · rw [gu]; exact hr
    · intro q hq
      rcases two (z := 0) hs hu (Nat.prime_of_mem_primeFactors hq)
        (dvd_trans (Nat.dvd_of_mem_primeFactors hq) ht) with rfl | rfl
      · rw [gs, fp]
      · rw [gu, fr]
  have hn : primeMap f (p ^ a * r ^ b) = s ^ a * u ^ b := by
    rw [primeMap_mul f (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hr.ne_zero),
      primeMap_prime_pow f hp, primeMap_prime_pow f hr, fp, fr]
  exact ⟨primeMapIso f g hfg hgf hn⟩

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

theorem exists_list_of {N : ℕ} (hN : 0 < N) (b : List ℕ) (hb : Nat.primeFactorsList N = b)
    (z : Factorization N) : ∃ y ∈ coarseL b, (y : Multiset ℕ) = z.val := by
  have hb' : Refines ((Nat.primeFactorsList N : List ℕ) : Multiset ℕ) z.val :=
    factorizationBottom_le hN z
  rw [hb] at hb'
  exact exists_coarseL_of_refines _
    (fun x hx => (Nat.prime_of_mem_primeFactorsList (hb ▸ hx)).two_le) z.val hb'
    (fun h => by have := factorization_factors z.property 1 h; omega)

theorem le_list_iff' {N : ℕ} (z : Factorization N) (y : List ℕ) (hy : (y : Multiset ℕ) = z.val)
    (m : List ℕ) (hm : m.prod = N) (hm2 : ∀ x ∈ m, 2 ≤ x) :
    (z ≤ facOfList m hm hm2 ↔
      ∃ w ∈ coarseL y, (w : Multiset ℕ) = (m : Multiset ℕ)) ∧
    (facOfList m hm hm2 ≤ z ↔
      ∃ w ∈ coarseL m, (w : Multiset ℕ) = (y : Multiset ℕ)) := by
  have hz2 := factorization_factors z.property
  have hy2 : ∀ x ∈ y, 2 ≤ x := fun x hx => hz2 x (by rw [← hy]; exact Multiset.mem_coe.mpr hx)
  have hy1 : 1 ∉ y := fun h => by have := hy2 1 h; omega
  have hm1 : 1 ∉ m := fun h => by have := hm2 1 h; omega
  constructor
  · show Refines z.val (m : Multiset ℕ) ↔ _
    rw [← hy]
    exact refines_coe_iff y m hy2 hm1
  · show Refines (m : Multiset ℕ) z.val ↔ _
    rw [← hy]
    exact refines_coe_iff m y hm2 hy1

/-- **Exchanging two explicit factorizations** (the certificate of `aut16`, for any `N`):
if the lists `l1`, `l2` are incomparable and every other coarsening of the bottom `b` is below
(above) `l1` iff it is below (above) `l2`, their exchange is an automorphism. -/
theorem swap_aut {N : ℕ} (hN : 0 < N) (b : List ℕ) (hb : Nat.primeFactorsList N = b)
    (l1 l2 : List ℕ) (h1 : l1.prod = N) (h12 : ∀ x ∈ l1, 2 ≤ x) (h2 : l2.prod = N)
    (h22 : ∀ x ∈ l2, 2 ≤ x)
    (hinc : (¬ ∃ w ∈ coarseL l1, (w : Multiset ℕ) = (l2 : Multiset ℕ)) ∧
      (¬ ∃ w ∈ coarseL l2, (w : Multiset ℕ) = (l1 : Multiset ℕ)))
    (hfacts : ∀ y ∈ coarseL b, (y : Multiset ℕ) ≠ (l1 : Multiset ℕ) →
      (y : Multiset ℕ) ≠ (l2 : Multiset ℕ) →
      (((∃ w ∈ coarseL y, (w : Multiset ℕ) = (l1 : Multiset ℕ)) ↔
        (∃ w ∈ coarseL y, (w : Multiset ℕ) = (l2 : Multiset ℕ))) ∧
       ((∃ w ∈ coarseL l1, (w : Multiset ℕ) = (y : Multiset ℕ)) ↔
        (∃ w ∈ coarseL l2, (w : Multiset ℕ) = (y : Multiset ℕ))))) :
    ∃ ψ : Factorization N ≃o Factorization N, ψ (facOfList l1 h1 h12) = facOfList l2 h2 h22 ∧
      ψ (facOfList l2 h2 h22) = facOfList l1 h1 h12 ∧
      ∀ z, z ≠ facOfList l1 h1 h12 → z ≠ facOfList l2 h2 h22 → ψ z = z := by
  classical
  set u := facOfList l1 h1 h12
  set v := facOfList l2 h2 h22
  have huv : ¬ u ≤ v := fun h => hinc.1 (((le_list_iff' v l2 rfl l1 h1 h12).2).mp h)
  have hvu : ¬ v ≤ u := fun h => hinc.2 (((le_list_iff' u l1 rfl l2 h2 h22).2).mp h)
  have hfacts' : ∀ z : Factorization N, z ≠ u → z ≠ v →
      (z ≤ u ↔ z ≤ v) ∧ (u ≤ z ↔ v ≤ z) := by
    intro z hzu hzv
    obtain ⟨y, hy, hyz⟩ := exists_list_of hN b hb z
    have hyu : (y : Multiset ℕ) ≠ (l1 : Multiset ℕ) := by
      intro h; apply hzu; apply Subtype.ext; rw [← hyz, h]; rfl
    have hyv : (y : Multiset ℕ) ≠ (l2 : Multiset ℕ) := by
      intro h; apply hzv; apply Subtype.ext; rw [← hyz, h]; rfl
    obtain ⟨f1, f2⟩ := hfacts y hy hyu hyv
    have A := le_list_iff' z y hyz l1 h1 h12
    have B := le_list_iff' z y hyz l2 h2 h22
    exact ⟨A.1.trans (f1.trans B.1.symm), A.2.trans (f2.trans B.2.symm)⟩
  refine ⟨swapOrderIso u v huv hvu (fun z h1 h2 => (hfacts' z h1 h2).1)
    (fun z h1 h2 => (hfacts' z h1 h2).2), ?_, ?_, ?_⟩
  · exact swapOrderIso_apply_left _ _ _ _ _ _
  · show Equiv.swap u v v = u
    exact Equiv.swap_apply_right u v
  · intro z h1 h2
    show Equiv.swap u v z = z
    exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem swap_ne_refl {N : ℕ} {l1 l2 : List ℕ} {h1 : l1.prod = N} {h12 : ∀ x ∈ l1, 2 ≤ x}
    {h2 : l2.prod = N} {h22 : ∀ x ∈ l2, 2 ≤ x} (hne : (l1 : Multiset ℕ) ≠ (l2 : Multiset ℕ))
    {ψ : Factorization N ≃o Factorization N}
    (hψ : ψ (facOfList l1 h1 h12) = facOfList l2 h2 h22) : ψ ≠ OrderIso.refl _ := by
  intro e
  rw [e] at hψ
  exact hne (congrArg Subtype.val hψ)

/-! ### The four exceptional automorphisms -/

/-- `12 = 2^2 · 3`: exchanging `{4, 3}` and `{2, 6}`. -/
theorem aut12 : ∃ ψ : Factorization 12 ≃o Factorization 12,
    ψ (facOfList [4, 3] (by norm_num) (by decide)) = facOfList [2, 6] (by norm_num) (by decide) ∧
    ψ (facOfList [2, 6] (by norm_num) (by decide)) = facOfList [4, 3] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [4, 3] (by norm_num) (by decide) →
      z ≠ facOfList [2, 6] (by norm_num) (by decide) → ψ z = z :=
  swap_aut (by norm_num) [2, 2, 3] (by simp) _ _ _ _ _ _ (by decide) (by decide)

/-- `24 = 2^3 · 3`: exchanging `{2, 12}` and `{4, 6}`. -/
theorem aut24 : ∃ ψ : Factorization 24 ≃o Factorization 24,
    ψ (facOfList [2, 12] (by norm_num) (by decide)) = facOfList [4, 6] (by norm_num) (by decide) ∧
    ψ (facOfList [4, 6] (by norm_num) (by decide)) = facOfList [2, 12] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [2, 12] (by norm_num) (by decide) →
      z ≠ facOfList [4, 6] (by norm_num) (by decide) → ψ z = z :=
  swap_aut (by norm_num) [2, 2, 2, 3] (by simp) _ _ _ _ _ _ (by decide) (by decide)

/-- `32 = 2^5`: exchanging the coatoms `{2, 16}` and `{4, 8}`. -/
theorem aut32a : ∃ ψ : Factorization 32 ≃o Factorization 32,
    ψ (facOfList [2, 16] (by norm_num) (by decide)) = facOfList [4, 8] (by norm_num) (by decide) ∧
    ψ (facOfList [4, 8] (by norm_num) (by decide)) = facOfList [2, 16] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [2, 16] (by norm_num) (by decide) →
      z ≠ facOfList [4, 8] (by norm_num) (by decide) → ψ z = z :=
  swap_aut (by norm_num) [2, 2, 2, 2, 2] (by simp) _ _ _ _ _ _ (by decide) (by decide)

/-- `32 = 2^5`: exchanging `{2, 2, 8}` and `{2, 4, 4}`. -/
theorem aut32b : ∃ ψ : Factorization 32 ≃o Factorization 32,
    ψ (facOfList [2, 2, 8] (by norm_num) (by decide)) =
      facOfList [2, 4, 4] (by norm_num) (by decide) ∧
    ψ (facOfList [2, 4, 4] (by norm_num) (by decide)) =
      facOfList [2, 2, 8] (by norm_num) (by decide) ∧
    ∀ z, z ≠ facOfList [2, 2, 8] (by norm_num) (by decide) →
      z ≠ facOfList [2, 4, 4] (by norm_num) (by decide) → ψ z = z :=
  swap_aut (by norm_num) [2, 2, 2, 2, 2] (by simp) _ _ _ _ _ _ (by decide) (by decide)

/-! ### `AutFromPrimes` fails exactly at the exceptions -/

theorem not_autFromPrimes_12 : ¬ AutFromPrimes 12 := by
  have := not_autFromPrimes_of_pr (p := 2) (r := 3) (a := 2) (b := 1) Nat.prime_two
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ψ, h, -⟩ := aut12
  exact this ⟨ψ, swap_ne_refl (by decide) h⟩

theorem not_autFromPrimes_24 : ¬ AutFromPrimes 24 := by
  have := not_autFromPrimes_of_pr (p := 2) (r := 3) (a := 3) (b := 1) Nat.prime_two
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ψ, h, -⟩ := aut24
  exact this ⟨ψ, swap_ne_refl (by decide) h⟩

theorem not_autFromPrimes_16 : ¬ AutFromPrimes 16 := by
  have := not_autFromPrimes_of_pow (p := 2) (k := 4) Nat.prime_two (by norm_num)
  exact this aut16_ne_refl

theorem not_autFromPrimes_32 : ¬ AutFromPrimes 32 := by
  have := not_autFromPrimes_of_pow (p := 2) (k := 5) Nat.prime_two (by norm_num)
  obtain ⟨ψ, h, -⟩ := aut32a
  exact this ⟨ψ, swap_ne_refl (by decide) h⟩

/-- **The exception `p^2 r`** (any primes `p ≠ r`). -/
theorem not_autFromPrimes_sq_mul {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    ¬ AutFromPrimes (p * p * r) := by
  have e : p * p * r = p ^ 2 * r ^ 1 := by ring
  rw [e]
  apply not_autFromPrimes_of_pr hp hr hpr (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨φ⟩ := iso_rename (a := 2) (b := 1) hp hr hpr Nat.prime_two Nat.prime_three (by norm_num)
  obtain ⟨ψ, h, -⟩ := aut12
  exact ⟨(φ.trans ψ).trans φ.symm, conj_ne_refl φ (swap_ne_refl (by decide) h)⟩

/-- **The exception `p^3 r`** (any primes `p ≠ r`). -/
theorem not_autFromPrimes_cube_mul {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    ¬ AutFromPrimes (p ^ 3 * r) := by
  have e : p ^ 3 * r = p ^ 3 * r ^ 1 := by ring
  rw [e]
  apply not_autFromPrimes_of_pr hp hr hpr (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨φ⟩ := iso_rename (a := 3) (b := 1) hp hr hpr Nat.prime_two Nat.prime_three (by norm_num)
  obtain ⟨ψ, h, -⟩ := aut24
  exact ⟨(φ.trans ψ).trans φ.symm, conj_ne_refl φ (swap_ne_refl (by decide) h)⟩

/-- **The exception `p^4`**. -/
theorem not_autFromPrimes_pow_four {p : ℕ} (hp : p.Prime) : ¬ AutFromPrimes (p ^ 4) := by
  apply not_autFromPrimes_of_pow hp (by norm_num)
  obtain ⟨ψ, hψ⟩ := aut16_ne_refl
  let φ := powOrderIso hp Nat.prime_two 4
  exact ⟨(φ.trans ψ).trans φ.symm, conj_ne_refl φ hψ⟩

/-- **The exception `p^5`**. -/
theorem not_autFromPrimes_pow_five {p : ℕ} (hp : p.Prime) : ¬ AutFromPrimes (p ^ 5) := by
  apply not_autFromPrimes_of_pow hp (by norm_num)
  obtain ⟨ψ, h, -⟩ := aut32a
  let φ := powOrderIso hp Nat.prime_two 5
  exact ⟨(φ.trans ψ).trans φ.symm, conj_ne_refl φ (swap_ne_refl (by decide) h)⟩

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ### The classification of `AutFromPrimes` (paper 4, Theorem 1.1(b)) -/

/-- If the identity is the only automorphism, `AutFromPrimes` holds (with `f = g = id`). -/
theorem autFromPrimes_of_rigid {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ ψ : Factorization n ≃o Factorization n, ψ = OrderIso.refl _) : AutFromPrimes n := by
  intro ψ
  have hid : ∀ t, t ∣ n → primeMap id (primeMap id t) = t := fun t ht => by
    have ht0 : t ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ ht))
    rw [primeMap_id ht0, primeMap_id ht0]
  refine ⟨id, id, hid, hid, primeMap_id hn0, ?_⟩
  rw [h ψ]
  ext x
  apply Subtype.ext
  show x.val = x.val.map (primeMap id)
  conv_lhs => rw [← Multiset.map_id x.val]
  apply Multiset.map_congr rfl
  intro t ht
  have := factorization_factors x.property t ht
  exact (primeMap_id (t := t) (by omega)).symm

/-- Rigidity from a finite certificate: if the coarsenings of the bottom are determined by
their length, every automorphism is the identity. -/
theorem rigid_of_cert {N : ℕ} (hN : 0 < N) (b : List ℕ) (hb : Nat.primeFactorsList N = b)
    (hdet : ∀ y ∈ coarseL b, ∀ z ∈ coarseL b, y.length = z.length →
      (y : Multiset ℕ) = (z : Multiset ℕ))
    (ψ : Factorization N ≃o Factorization N) : ψ = OrderIso.refl _ := by
  ext x
  apply Subtype.ext
  obtain ⟨y, hy, hyx⟩ := exists_list_of hN b hb x
  obtain ⟨z, hz, hzx⟩ := exists_list_of hN b hb (ψ x)
  have hl : z.length = y.length := by
    have := orderIso_card ψ x
    rw [← hyx, ← hzx, Multiset.coe_card, Multiset.coe_card] at this
    exact this
  show (ψ x).val = x.val
  rw [← hyx, ← hzx]
  exact hdet z hz y hy hl

theorem rigid_transport {α β : Type*} [PartialOrder α] [PartialOrder β] (φ : α ≃o β)
    (h : ∀ χ : β ≃o β, χ = OrderIso.refl _) (ψ : α ≃o α) : ψ = OrderIso.refl _ := by
  ext x
  have := congrArg (fun χ : β ≃o β => φ.symm (χ (φ x))) (h ((φ.symm.trans ψ).trans φ))
  simpa using this

/-- `p`, `p^2`, `p^3`: the factorization poset is a chain, so it is rigid. -/
theorem rigid_pow_small {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk3 : k ≤ 3)
    (ψ : Factorization (p ^ k) ≃o Factorization (p ^ k)) : ψ = OrderIso.refl _ := by
  refine rigid_transport (powOrderIso hp Nat.prime_two k) ?_ ψ
  interval_cases k
  · exact rigid_of_cert (by norm_num) [2] (by norm_num) (by decide)
  · exact rigid_of_cert (by norm_num) [2, 2] (by norm_num; simp) (by decide)
  · exact rigid_of_cert (by norm_num) [2, 2, 2] (by norm_num; simp) (by decide)

theorem autFromPrimes_pow_small {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    AutFromPrimes (p ^ k) :=
  autFromPrimes_of_rigid (pow_ne_zero k hp.ne_zero) (rigid_pow_small hp hk hk3)

/-- The exceptional shapes `(2,1)`, `(3,1)`, `(4)`, `(5)` of Theorem 1.1(b). -/
def ExceptionalShape (n : ℕ) : Prop :=
  (∃ p r, p.Prime ∧ r.Prime ∧ p ≠ r ∧ (n = p * p * r ∨ n = p ^ 3 * r)) ∨
    ∃ p, p.Prime ∧ (n = p ^ 4 ∨ n = p ^ 5)

/-- **Theorem 1.1(b), the classification.** For `n ≥ 2`, every automorphism of the
factorization poset of `n` comes from a permutation of the primes exactly when `n` is not of
the shape `p^2 r`, `p^3 r`, `p^4` or `p^5`. -/
theorem autFromPrimes_iff {n : ℕ} (hn : 2 ≤ n) : AutFromPrimes n ↔ ¬ ExceptionalShape n := by
  constructor
  · rintro hA (⟨p, r, hp, hr, hpr, rfl | rfl⟩ | ⟨p, hp, rfl | rfl⟩)
    · exact not_autFromPrimes_sq_mul hp hr hpr hA
    · exact not_autFromPrimes_cube_mul hp hr hpr hA
    · exact not_autFromPrimes_pow_four hp hA
    · exact not_autFromPrimes_pow_five hp hA
  · intro hE
    have hn0 : n ≠ 0 := by omega
    rcases pp_or_two hn with ⟨p, hp, e⟩ | htwo
    · set k := n.primeFactorsList.length with hk
      rw [e]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, pow_zero] at e; omega
        · exact h
      by_cases h3 : k ≤ 3
      · exact autFromPrimes_pow_small hp hk1 h3
      by_cases h4 : k = 4
      · exact absurd (Or.inr ⟨p, hp, Or.inl (by rw [e, h4])⟩) hE
      by_cases h5 : k = 5
      · exact absurd (Or.inr ⟨p, hp, Or.inr (by rw [e, h5])⟩) hE
      exact autFromPrimes_prime_pow hp (by omega)
    · refine autFromPrimes_multi hn0 htwo ?_ ?_
      · intro a b ha hb hab e
        exact hE (Or.inl ⟨a, b, ha, hb, hab, Or.inl e⟩)
      · intro a b ha hb hab e
        exact hE (Or.inl ⟨a, b, ha, hb, hab, Or.inr e⟩)

/-- The four exceptions of smallest mass, as instances. -/
theorem autFromPrimes_small_table :
    AutFromPrimes 2 ∧ AutFromPrimes 4 ∧ AutFromPrimes 6 ∧ AutFromPrimes 8 ∧
    ¬ AutFromPrimes 12 ∧ ¬ AutFromPrimes 16 ∧ ¬ AutFromPrimes 24 ∧ ¬ AutFromPrimes 32 := by
  refine ⟨?_, ?_, ?_, ?_, not_autFromPrimes_12, not_autFromPrimes_16, not_autFromPrimes_24,
    not_autFromPrimes_32⟩
  · simpa using autFromPrimes_pow_small (k := 1) Nat.prime_two le_rfl (by norm_num)
  · simpa using autFromPrimes_pow_small (k := 2) Nat.prime_two (by norm_num) (by norm_num)
  · refine autFromPrimes_multi (by norm_num) ⟨2, 3, Nat.prime_two, Nat.prime_three,
      by norm_num, by norm_num, by norm_num⟩ ?_ ?_
    · intro a b ha hb hab e
      have h1 := length_pfl_mul (Nat.mul_ne_zero ha.ne_zero ha.ne_zero) hb.ne_zero
      rw [length_pfl_mul ha.ne_zero ha.ne_zero, ← e] at h1
      rw [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at h1
      have : Nat.primeFactorsList 6 = [2, 3] := by simp
      rw [this] at h1
      simp at h1
    · intro a b ha hb hab e
      have h1 := length_pfl_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero
      rw [len_pow ha, ← e, Nat.primeFactorsList_prime hb] at h1
      have : Nat.primeFactorsList 6 = [2, 3] := by simp
      rw [this] at h1
      simp at h1
  · simpa using autFromPrimes_pow_small (k := 3) Nat.prime_two (by norm_num) (by norm_num)

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ### The automorphism groups of the exceptional shapes (Theorem 1.1(b))

`(2,1)`, `(3,1)`, `(4)` have exactly two automorphisms and `(5)` has exactly four, shown on
`12`, `24`, `16`, `32`. -/

section abstract

variable {α : Type*} [PartialOrder α]

/-- An automorphism fixing everything outside `{u, v}` fixes or exchanges `u` and `v`. -/
theorem fix_or_swap {ψ : α ≃o α} {u v : α} (huv : u ≠ v)
    (hout : ∀ z, z ≠ u → z ≠ v → ψ z = z) :
    (ψ u = u ∧ ψ v = v) ∨ (ψ u = v ∧ ψ v = u) := by
  have key : ∀ a, (a = u ∨ a = v) → (ψ a = u ∨ ψ a = v) := by
    intro a ha
    by_contra h
    push Not at h
    have e := hout (ψ a) h.1 h.2
    have : ψ a = a := ψ.injective e
    rw [this] at h
    rcases ha with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  have hne : ψ u ≠ ψ v := fun e => huv (ψ.injective e)
  rcases key u (Or.inl rfl) with h1 | h1 <;> rcases key v (Or.inr rfl) with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hne

/-- If `σ` exchanges `u ≠ v` and fixes everything else, every automorphism fixing everything
outside `{u, v}` is the identity or `σ`. -/
theorem refl_or_swap {σ ψ : α ≃o α} {u v : α} (huv : u ≠ v) (hσu : σ u = v) (hσv : σ v = u)
    (hσ : ∀ z, z ≠ u → z ≠ v → σ z = z) (hout : ∀ z, z ≠ u → z ≠ v → ψ z = z) :
    ψ = OrderIso.refl _ ∨ ψ = σ := by
  rcases fix_or_swap huv hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    ext x
    by_cases hxu : x = u
    · rw [hxu, h1]; rfl
    by_cases hxv : x = v
    · rw [hxv, h2]; rfl
    · exact hout x hxu hxv
  · right
    ext x
    by_cases hxu : x = u
    · rw [hxu, h1, hσu]
    by_cases hxv : x = v
    · rw [hxv, h2, hσv]
    · rw [hout x hxu hxv, hσ x hxu hxv]

/-- Two automorphisms, as a count. -/
theorem card_two {σ : α ≃o α} {u v : α} (huv : u ≠ v) (hσu : σ u = v) (hσv : σ v = u)
    (hσ : ∀ z, z ≠ u → z ≠ v → σ z = z)
    (hall : ∀ ψ : α ≃o α, ∀ z, z ≠ u → z ≠ v → ψ z = z) : Nat.card (α ≃o α) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨OrderIso.refl _, σ, ?_, ?_⟩
  · intro e
    apply huv
    have := congrArg (fun χ : α ≃o α => χ u) e
    simp only [OrderIso.refl_apply] at this
    rw [this, hσu]
  · ext ψ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact refl_or_swap huv hσu hσv hσ (hall ψ)

/-- Four automorphisms: two commuting exchanges of disjoint pairs. -/
theorem card_four {σ τ : α ≃o α} {u v s t : α} (huv : u ≠ v) (hst : s ≠ t)
    (hus : u ≠ s) (hut : u ≠ t) (hvs : v ≠ s) (hvt : v ≠ t)
    (hσu : σ u = v) (hσv : σ v = u) (hσ : ∀ z, z ≠ u → z ≠ v → σ z = z)
    (hτs : τ s = t) (hτt : τ t = s) (hτ : ∀ z, z ≠ s → z ≠ t → τ z = z)
    (hall : ∀ ψ : α ≃o α, (∀ z, z ≠ u → z ≠ v → z ≠ s → z ≠ t → ψ z = z) ∧
      (ψ u = u ∨ ψ u = v) ∧ (ψ v = u ∨ ψ v = v) ∧ (ψ s = s ∨ ψ s = t) ∧
      (ψ t = s ∨ ψ t = t)) :
    Nat.card (α ≃o α) = 4 := by
  let f : Fin 4 → (α ≃o α) := ![OrderIso.refl _, σ, τ, σ.trans τ]
  have hτu : τ u = u := hτ u hus hut
  have hτv : τ v = v := hτ v hvs hvt
  have hσs : σ s = s := hσ s hus.symm hvs.symm
  have hσt : σ t = t := hσ t hut.symm hvt.symm
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hu := congrArg (fun χ : α ≃o α => χ u) hij
      have hs := congrArg (fun χ : α ≃o α => χ s) hij
      fin_cases i <;> fin_cases j <;>
        simp [f, hσu, hτu, hσs, hτs, hτv, hσt] at hu hs ⊢ <;>
        first | exact huv hu | exact huv hu.symm | exact hst hs | exact hst hs.symm
    · intro ψ
      obtain ⟨hout, h1, h2, h3, h4⟩ := hall ψ
      have hne1 : ψ u ≠ ψ v := fun e => huv (ψ.injective e)
      have hne2 : ψ s ≠ ψ t := fun e => hst (ψ.injective e)
      have pa : (ψ u = u ∧ ψ v = v) ∨ (ψ u = v ∧ ψ v = u) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne1
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne1
      have pb : (ψ s = s ∧ ψ t = t) ∨ (ψ s = t ∧ ψ t = s) := by
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (h3.trans h4.symm) hne2
        · exact Or.inl ⟨h3, h4⟩
        · exact Or.inr ⟨h3, h4⟩
        · exact absurd (h3.trans h4.symm) hne2
      have gen : ∀ χ : α ≃o α, (∀ z, z ≠ u → z ≠ v → z ≠ s → z ≠ t → χ z = z) →
          ψ u = χ u → ψ v = χ v → ψ s = χ s → ψ t = χ t → ψ = χ := by
        intro χ hχ e1 e2 e3 e4
        ext x
        by_cases a1 : x = u
        · rw [a1, e1]
        by_cases a2 : x = v
        · rw [a2, e2]
        by_cases a3 : x = s
        · rw [a3, e3]
        by_cases a4 : x = t
        · rw [a4, e4]
        rw [hout x a1 a2 a3 a4, hχ x a1 a2 a3 a4]
      have hστ : ∀ z, z ≠ u → z ≠ v → z ≠ s → z ≠ t → (σ.trans τ) z = z := by
        intro z a1 a2 a3 a4
        show τ (σ z) = z
        rw [hσ z a1 a2, hτ z a3 a4]
      rcases pa with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases pb with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact ⟨0, (gen _ (fun z _ _ _ _ => rfl) e1 e2 e3 e4).symm⟩
      · exact ⟨2, (gen τ (fun z _ _ a3 a4 => hτ z a3 a4) (by rw [e1, hτu])
          (by rw [e2, hτv]) (by rw [e3, hτs]) (by rw [e4, hτt])).symm⟩
      · exact ⟨1, (gen σ (fun z a1 a2 _ _ => hσ z a1 a2) (by rw [e1, hσu])
          (by rw [e2, hσv]) (by rw [e3, hσs]) (by rw [e4, hσt])).symm⟩
      · refine ⟨3, (gen _ hστ ?_ ?_ ?_ ?_).symm⟩
        · show ψ u = τ (σ u); rw [e1, hσu, hτv]
        · show ψ v = τ (σ v); rw [e2, hσv, hτu]
        · show ψ s = τ (σ s); rw [e3, hσs, hτs]
        · show ψ t = τ (σ t); rw [e4, hσt, hτt]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

end abstract

/-- Classes of factorizations that every automorphism preserves, from a finite certificate:
the coarsenings of the bottom are covered by the classes, and elements of different classes have
different numbers of factors. -/
theorem class_cert {N : ℕ} (hN : 0 < N) (b : List ℕ) (hb : Nat.primeFactorsList N = b)
    (cls : List (List (Multiset ℕ)))
    (hcov : ∀ y ∈ coarseL b, ∃ c ∈ cls, (y : Multiset ℕ) ∈ c)
    (hsep : ∀ c ∈ cls, ∀ c' ∈ cls, ∀ m ∈ c, ∀ m' ∈ c', Multiset.card m = Multiset.card m' →
      c = c')
    (ψ : Factorization N ≃o Factorization N) (x : Factorization N) :
    ∃ c ∈ cls, x.val ∈ c ∧ (ψ x).val ∈ c := by
  obtain ⟨y, hy, hyx⟩ := exists_list_of hN b hb x
  obtain ⟨z, hz, hzx⟩ := exists_list_of hN b hb (ψ x)
  obtain ⟨c, hc, hyc⟩ := hcov y hy
  obtain ⟨c', hc', hzc⟩ := hcov z hz
  have hcard : Multiset.card (y : Multiset ℕ) = Multiset.card (z : Multiset ℕ) := by
    rw [hyx, hzx]; exact (orderIso_card ψ x).symm
  have e := hsep c hc c' hc' _ hyc _ hzc hcard
  subst e
  exact ⟨c, hc, hyx ▸ hyc, hzx ▸ hzc⟩

/-- Everything outside the non-singleton classes is fixed. -/
theorem class_fix {N : ℕ} {ψ : Factorization N ≃o Factorization N} (cls : List (List (Multiset ℕ))) (S : List (Multiset ℕ))
    (hshape : ∀ c ∈ cls, c.length = 1 ∨ ∀ m ∈ c, m ∈ S)
    (hcl : ∀ x : Factorization N, ∃ c ∈ cls, x.val ∈ c ∧ (ψ x).val ∈ c)
    (x : Factorization N) (hx : x.val ∉ S) : ψ x = x := by
  obtain ⟨c, hc, h1, h2⟩ := hcl x
  rcases hshape c hc with h | h
  · obtain ⟨m, rfl⟩ := List.length_eq_one_iff.mp h
    rw [List.mem_singleton] at h1 h2
    exact Subtype.ext (h2.trans h1.symm)
  · exact absurd (h _ h1) hx

/-- An element of a class whose members lie in `{m1, m2}` (for both `m0 = m1` and `m0 = m2`)
is sent into `{m1, m2}`. -/
theorem class_pair {N : ℕ} {ψ : Factorization N ≃o Factorization N}
    (cls : List (List (Multiset ℕ))) (m1 m2 : Multiset ℕ)
    (hp1 : ∀ c ∈ cls, m1 ∈ c → ∀ m ∈ c, m = m1 ∨ m = m2)
    (hp2 : ∀ c ∈ cls, m2 ∈ c → ∀ m ∈ c, m = m1 ∨ m = m2)
    (hcl : ∀ x : Factorization N, ∃ c ∈ cls, x.val ∈ c ∧ (ψ x).val ∈ c)
    (x : Factorization N) (hx : x.val = m1 ∨ x.val = m2) :
    (ψ x).val = m1 ∨ (ψ x).val = m2 := by
  obtain ⟨c, hc, hxc, hψc⟩ := hcl x
  rcases hx with hx | hx
  · exact hp1 c hc (hx ▸ hxc) _ hψc
  · exact hp2 c hc (hx ▸ hxc) _ hψc

/-! #### `12 = 2^2 · 3` -/

def u12 : Factorization 12 := facOfList [4, 3] (by norm_num) (by decide)
def v12 : Factorization 12 := facOfList [2, 6] (by norm_num) (by decide)

def cls12 : List (List (Multiset ℕ)) :=
  [[(([12] : List ℕ) : Multiset ℕ)], [(([4, 3] : List ℕ) : Multiset ℕ), (([2, 6] : List ℕ) : Multiset ℕ)],
    [(([2, 2, 3] : List ℕ) : Multiset ℕ)]]

theorem card_aut12 : Nat.card (Factorization 12 ≃o Factorization 12) = 2 := by
  obtain ⟨σ, h1, h2, h3⟩ := aut12
  have huv : u12 ≠ v12 := facOfList_ne _ _ _ _ _ _ (by decide)
  have hall : ∀ ψ : Factorization 12 ≃o Factorization 12, ∀ z, z ≠ u12 → z ≠ v12 → ψ z = z := by
    intro ψ z hzu hzv
    refine class_fix cls12 [(([4, 3] : List ℕ) : Multiset ℕ), (([2, 6] : List ℕ) : Multiset ℕ)]
      (by decide) (class_cert (by norm_num) [2, 2, 3] (by simp) cls12 (by decide) (by decide) ψ)
      z ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact hzu (Subtype.ext h)
    · exact hzv (Subtype.ext h)
  exact card_two huv h1 h2 h3 hall

/-! #### `16 = 2^4` -/

def cls16 : List (List (Multiset ℕ)) :=
  [[(([16] : List ℕ) : Multiset ℕ)], [(([2, 8] : List ℕ) : Multiset ℕ), (([4, 4] : List ℕ) : Multiset ℕ)],
    [(([2, 2, 4] : List ℕ) : Multiset ℕ)], [(([2, 2, 2, 2] : List ℕ) : Multiset ℕ)]]

theorem card_aut16 : Nat.card (Factorization 16 ≃o Factorization 16) = 2 := by
  obtain ⟨σ, h1, h2, h3⟩ := aut16
  have hall : ∀ ψ : Factorization 16 ≃o Factorization 16, ∀ z, z ≠ u16 → z ≠ v16 → ψ z = z := by
    intro ψ z hzu hzv
    refine class_fix cls16 [(([2, 8] : List ℕ) : Multiset ℕ), (([4, 4] : List ℕ) : Multiset ℕ)]
      (by decide)
      (class_cert (by norm_num) [2, 2, 2, 2] (by simp) cls16 (by decide) (by decide) ψ) z ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact hzu (Subtype.ext h)
    · exact hzv (Subtype.ext h)
  exact card_two u16_ne_v16 h1 h2 h3 hall

/-! #### `32 = 2^5` -/

def a32 : Factorization 32 := facOfList [2, 16] (by norm_num) (by decide)
def b32 : Factorization 32 := facOfList [4, 8] (by norm_num) (by decide)
def c32 : Factorization 32 := facOfList [2, 2, 8] (by norm_num) (by decide)
def d32 : Factorization 32 := facOfList [2, 4, 4] (by norm_num) (by decide)

def cls32 : List (List (Multiset ℕ)) :=
  [[(([32] : List ℕ) : Multiset ℕ)], [(([2, 16] : List ℕ) : Multiset ℕ), (([4, 8] : List ℕ) : Multiset ℕ)],
    [(([2, 2, 8] : List ℕ) : Multiset ℕ), (([2, 4, 4] : List ℕ) : Multiset ℕ)],
    [(([2, 2, 2, 4] : List ℕ) : Multiset ℕ)], [(([2, 2, 2, 2, 2] : List ℕ) : Multiset ℕ)]]

theorem card_aut32 : Nat.card (Factorization 32 ≃o Factorization 32) = 4 := by
  obtain ⟨σ, h1, h2, h3⟩ := aut32a
  obtain ⟨τ, h4, h5, h6⟩ := aut32b
  have ne : a32 ≠ b32 ∧ c32 ≠ d32 ∧ a32 ≠ c32 ∧ a32 ≠ d32 ∧ b32 ≠ c32 ∧ b32 ≠ d32 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact facOfList_ne _ _ _ _ _ _ (by decide)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne
  refine card_four n1 n2 n3 n4 n5 n6 h1 h2 h3 h4 h5 h6 ?_
  intro ψ
  have hcl := class_cert (by norm_num) [2, 2, 2, 2, 2] (by simp) cls32 (by decide) (by decide) ψ
  have P1 : ∀ x : Factorization 32, (x = a32 ∨ x = b32) → (ψ x = a32 ∨ ψ x = b32) := by
    intro x hx
    have hx' : x.val = (([2, 16] : List ℕ) : Multiset ℕ) ∨ x.val = (([4, 8] : List ℕ) : Multiset ℕ) := by
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases class_pair cls32 _ _ (by decide) (by decide) hcl x hx' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have P2 : ∀ x : Factorization 32, (x = c32 ∨ x = d32) → (ψ x = c32 ∨ ψ x = d32) := by
    intro x hx
    have hx' : x.val = (([2, 2, 8] : List ℕ) : Multiset ℕ) ∨
        x.val = (([2, 4, 4] : List ℕ) : Multiset ℕ) := by
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases class_pair cls32 _ _ (by decide) (by decide) hcl x hx' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  refine ⟨fun z hz1 hz2 hz3 hz4 => class_fix cls32 [(([2, 16] : List ℕ) : Multiset ℕ),
      (([4, 8] : List ℕ) : Multiset ℕ), (([2, 2, 8] : List ℕ) : Multiset ℕ),
      (([2, 4, 4] : List ℕ) : Multiset ℕ)] (by decide) hcl z ?_,
    P1 _ (Or.inl rfl), P1 _ (Or.inr rfl), P2 _ (Or.inl rfl), P2 _ (Or.inr rfl)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h | h)
  · exact hz1 (Subtype.ext h)
  · exact hz2 (Subtype.ext h)
  · exact hz3 (Subtype.ext h)
  · exact hz4 (Subtype.ext h)

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! #### `24 = 2^3 · 3` -/

def u24 : Factorization 24 := facOfList [2, 12] (by norm_num) (by decide)
def v24 : Factorization 24 := facOfList [4, 6] (by norm_num) (by decide)
def w24 : Factorization 24 := facOfList [3, 8] (by norm_num) (by decide)
def A24 : Factorization 24 := facOfList [2, 2, 6] (by norm_num) (by decide)
def B24 : Factorization 24 := facOfList [2, 3, 4] (by norm_num) (by decide)

def cls24 : List (List (Multiset ℕ)) :=
  [[(([24] : List ℕ) : Multiset ℕ)],
    [(([2, 12] : List ℕ) : Multiset ℕ), (([3, 8] : List ℕ) : Multiset ℕ),
      (([4, 6] : List ℕ) : Multiset ℕ)],
    [(([2, 2, 6] : List ℕ) : Multiset ℕ), (([2, 3, 4] : List ℕ) : Multiset ℕ)],
    [(([2, 2, 2, 3] : List ℕ) : Multiset ℕ)]]

/-- A union of classes is preserved. -/
theorem class_sub {N : ℕ} {ψ : Factorization N ≃o Factorization N}
    (cls : List (List (Multiset ℕ))) (S : List (Multiset ℕ))
    (hp : ∀ c ∈ cls, ∀ m ∈ S, m ∈ c → ∀ m' ∈ c, m' ∈ S)
    (hcl : ∀ x : Factorization N, ∃ c ∈ cls, x.val ∈ c ∧ (ψ x).val ∈ c)
    (x : Factorization N) (hx : x.val ∈ S) : (ψ x).val ∈ S := by
  obtain ⟨c, hc, hxc, hψc⟩ := hcl x
  exact hp c hc _ hx hxc _ hψc

theorem order_facts24 :
    A24 ≤ u24 ∧ A24 ≤ v24 ∧ ¬ A24 ≤ w24 ∧ B24 ≤ u24 ∧ B24 ≤ v24 ∧ B24 ≤ w24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact (facOfList_le_iff _ _ _ _ _ _).mpr (by decide)
    | exact fun h => absurd ((facOfList_le_iff _ _ _ _ _ _).mp h) (by decide)

theorem card_aut24 : Nat.card (Factorization 24 ≃o Factorization 24) = 2 := by
  obtain ⟨σ, h1, h2, h3⟩ := aut24
  obtain ⟨hAu, hAv, hAw, hBu, hBv, hBw⟩ := order_facts24
  have ne : u24 ≠ v24 ∧ u24 ≠ w24 ∧ v24 ≠ w24 ∧ A24 ≠ B24 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact facOfList_ne _ _ _ _ _ _ (by decide)
  obtain ⟨nuv, nuw, nvw, nAB⟩ := ne
  refine card_two nuv h1 h2 h3 ?_
  intro ψ z hzu hzv
  have hcl := class_cert (by norm_num) [2, 2, 2, 3] (by simp) cls24 (by decide) (by decide) ψ
  have inT : ∀ x : Factorization 24, (x = u24 ∨ x = w24 ∨ x = v24) →
      (ψ x = u24 ∨ ψ x = w24 ∨ ψ x = v24) := by
    intro x hx
    have h := class_sub cls24 [(([2, 12] : List ℕ) : Multiset ℕ), (([3, 8] : List ℕ) : Multiset ℕ),
      (([4, 6] : List ℕ) : Multiset ℕ)] (by decide) hcl x (by
        rcases hx with rfl | rfl | rfl <;> simp [u24, v24, w24, facOfList])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have inQ : ∀ x : Factorization 24, (x = A24 ∨ x = B24) → (ψ x = A24 ∨ ψ x = B24) := by
    intro x hx
    have h := class_sub cls24 [(([2, 2, 6] : List ℕ) : Multiset ℕ),
      (([2, 3, 4] : List ℕ) : Multiset ℕ)] (by decide) hcl x (by
        rcases hx with rfl | rfl <;> simp [A24, B24, facOfList])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  -- Step 1: `ψ B = B`.
  have hB : ψ B24 = B24 := by
    rcases inQ B24 (Or.inr rfl) with hb | hb
    · exfalso
      have up : ∀ x, B24 ≤ x → (x = u24 ∨ x = w24 ∨ x = v24) → ψ x = u24 ∨ ψ x = v24 := by
        intro x hx hxT
        have hle : A24 ≤ ψ x := by rw [← hb]; exact ψ.monotone hx
        rcases inT x hxT with h | h | h
        · exact Or.inl h
        · rw [h] at hle; exact absurd hle hAw
        · exact Or.inr h
      have iu := up u24 hBu (Or.inl rfl)
      have iw := up w24 hBw (Or.inr (Or.inl rfl))
      have iv := up v24 hBv (Or.inr (Or.inr rfl))
      have d1 : ψ u24 ≠ ψ w24 := fun e => nuw (ψ.injective e)
      have d2 : ψ u24 ≠ ψ v24 := fun e => nuv (ψ.injective e)
      have d3 : ψ v24 ≠ ψ w24 := fun e => nvw (ψ.injective e)
      rcases iu with a | a <;> rcases iw with b | b <;> rcases iv with c | c <;>
        first
        | exact d1 (a.trans b.symm) | exact d2 (a.trans c.symm) | exact d3 (c.trans b.symm)
    · exact hb
  -- Step 2: `ψ A = A`.
  have hA : ψ A24 = A24 := by
    rcases inQ A24 (Or.inl rfl) with ha | ha
    · exact ha
    · exact absurd (ψ.injective (ha.trans hB.symm)) nAB
  -- Step 3: `ψ w = w`.
  have hw : ψ w24 = w24 := by
    rcases inT w24 (Or.inr (Or.inl rfl)) with h | h | h
    · exfalso
      have : ψ A24 ≤ ψ w24 := by rw [hA, h]; exact hAu
      exact hAw (ψ.le_iff_le.mp this)
    · exact h
    · exfalso
      have : ψ A24 ≤ ψ w24 := by rw [hA, h]; exact hAv
      exact hAw (ψ.le_iff_le.mp this)
  by_cases e1 : z = w24
  · rw [e1, hw]
  by_cases e2 : z = A24
  · rw [e2, hA]
  by_cases e3 : z = B24
  · rw [e3, hB]
  refine class_fix cls24 [(([2, 12] : List ℕ) : Multiset ℕ), (([3, 8] : List ℕ) : Multiset ℕ),
      (([4, 6] : List ℕ) : Multiset ℕ), (([2, 2, 6] : List ℕ) : Multiset ℕ),
      (([2, 3, 4] : List ℕ) : Multiset ℕ)] (by decide) hcl z ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h | h | h)
  · exact hzu (Subtype.ext h)
  · exact e1 (Subtype.ext h)
  · exact hzv (Subtype.ext h)
  · exact e2 (Subtype.ext h)
  · exact e3 (Subtype.ext h)

/-- **Theorem 1.1(b), the orders.** The exceptional shapes `(2,1)`, `(3,1)`, `(4)` have
automorphism groups of order 2 and `(5)` of order 4 (shown on `12`, `24`, `16`, `32`). -/
theorem card_aut_exceptions :
    Nat.card (Factorization 12 ≃o Factorization 12) = 2 ∧
    Nat.card (Factorization 24 ≃o Factorization 24) = 2 ∧
    Nat.card (Factorization 16 ≃o Factorization 16) = 2 ∧
    Nat.card (Factorization 32 ≃o Factorization 32) = 4 :=
  ⟨card_aut12, card_aut24, card_aut16, card_aut32⟩

/-! ### Shape recovery for `Ω ≤ 2`: the only coincidence is `p q` and `r^2` -/

/-- Two posets each consisting of a bottom `a0` and a top `a1` (possibly equal) are isomorphic
as soon as both or neither collapse. -/
theorem two_point_iso {α β : Type*} [PartialOrder α] [PartialOrder β] (a0 a1 : α) (b0 b1 : β)
    (ha : ∀ x, x = a0 ∨ x = a1) (hb : ∀ y, y = b0 ∨ y = b1) (hal : a0 ≤ a1) (hbl : b0 ≤ b1)
    (he : a0 = a1 ↔ b0 = b1) : Nonempty (α ≃o β) := by
  classical
  by_cases h : a0 = a1
  · have h' := he.mp h
    have ua : ∀ x, x = a0 := fun x => (ha x).elim id (fun e => e.trans h.symm)
    have ub : ∀ y, y = b0 := fun y => (hb y).elim id (fun e => e.trans h'.symm)
    exact ⟨{
      toFun := fun _ => b0
      invFun := fun _ => a0
      left_inv := fun x => (ua x).symm
      right_inv := fun y => (ub y).symm
      map_rel_iff' := by
        intro x y
        show b0 ≤ b0 ↔ x ≤ y
        rw [ua x, ua y]
        exact iff_of_true le_rfl le_rfl }⟩
  · have h' : b0 ≠ b1 := fun e => h (he.mpr e)
    have nla : ¬ a1 ≤ a0 := fun e => h (le_antisymm hal e)
    have nlb : ¬ b1 ≤ b0 := fun e => h' (le_antisymm hbl e)
    refine ⟨{
      toFun := fun x => if x = a1 then b1 else b0
      invFun := fun y => if y = b1 then a1 else a0
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }⟩
    · intro x
      rcases ha x with rfl | rfl
      · simp [h, h']
      · simp
    · intro y
      rcases hb y with rfl | rfl
      · simp [h, h']
      · simp
    · intro x y
      rcases ha x with rfl | rfl <;> rcases ha y with rfl | rfl <;>
        simp [h, h', hal, hbl, nla, nlb]

/-- The top `{n}`. -/
def topF {n : ℕ} (hn : 2 ≤ n) : Factorization n :=
  facOfList [n] (by simp) (fun x hx => by simp at hx; omega)

theorem bot_card {n : ℕ} (hn : 0 < n) :
    (factorizationBottom hn).val.card = n.primeFactorsList.length := rfl

/-- For `Ω(n) ≤ 2` every factorization is the top or the bottom. -/
theorem top_or_bot {n : ℕ} (hn : 2 ≤ n) (hΩ : n.primeFactorsList.length ≤ 2)
    (x : Factorization n) : x = factorizationBottom (by omega) ∨ x = topF hn := by
  have h0 : 0 < n := by omega
  have h1 := one_le_card_of_two_le hn x
  have hle := (refines_card x.property (factorizationBottom_le h0 x)).1
  rw [bot_card] at hle
  rcases Nat.lt_or_ge x.val.card 2 with h | h
  · right
    have hx1 : x.val.card = 1 := by omega
    have hxt : x ≤ topF hn := by
      show Refines x.val (([n] : List ℕ) : Multiset ℕ)
      have h := refines_top x.property
      rw [show top n = {n} from if_neg (by omega)] at h
      simpa using h
    exact eq_of_le_card hxt (by rw [hx1]; rfl)
  · left
    exact (eq_of_le_card (factorizationBottom_le h0 x) (by rw [bot_card]; omega)).symm

theorem bot_eq_top_iff {n : ℕ} (hn : 2 ≤ n) :
    factorizationBottom (by omega : 0 < n) = topF hn ↔ n.primeFactorsList.length = 1 := by
  constructor
  · intro e
    have := congrArg (fun x : Factorization n => x.val.card) e
    rw [bot_card] at this
    rw [this]; rfl
  · intro e
    apply eq_of_le_card (factorizationBottom_le (by omega) _)
    rw [bot_card, e]; rfl

/-- **Shape recovery for `Ω ≤ 2`.** For `n, m ≥ 2` with at most two prime factors (with
multiplicity), the factorization posets are isomorphic iff `Ω(n) = Ω(m)`. -/
theorem iso_iff_small {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hΩn : n.primeFactorsList.length ≤ 2) (hΩm : m.primeFactorsList.length ≤ 2) :
    Nonempty (Factorization n ≃o Factorization m) ↔
      n.primeFactorsList.length = m.primeFactorsList.length := by
  constructor
  · rintro ⟨e⟩
    exact cardFactors_eq_of_iso hn hm e
  · intro hΩ
    refine two_point_iso _ _ _ _ (top_or_bot hn hΩn) (top_or_bot hm hΩm)
      (factorizationBottom_le _ _) (factorizationBottom_le _ _) ?_
    rw [bot_eq_top_iff, bot_eq_top_iff, hΩ]

/-- **The coincidence `(1,1) ~ (2)`**: `Factorization (p q) ≃o Factorization (r^2)`. -/
theorem iso_pq_sq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    Nonempty (Factorization (p * q) ≃o Factorization (r ^ 2)) := by
  have h1 : (p * q).primeFactorsList.length = 2 := by
    rw [length_pfl_mul hp.ne_zero hq.ne_zero, Nat.primeFactorsList_prime hp,
      Nat.primeFactorsList_prime hq]; rfl
  have h2 : (r ^ 2).primeFactorsList.length = 2 := len_pow hr
  have hpq : 2 ≤ p * q := le_trans hp.two_le (Nat.le_mul_of_pos_right p hq.pos)
  have hr2 : 2 ≤ r ^ 2 := le_trans hr.two_le (Nat.le_self_pow (by norm_num) r)
  exact (iso_iff_small hpq hr2 (by omega) (by omega)).mpr (h1.trans h2.symm)

/-- No other coincidence among `Ω ≤ 2`: a prime is not matched with `Ω = 2`. -/
theorem not_iso_prime_two {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hΩm : m.primeFactorsList.length = 2) :
    IsEmpty (Factorization p ≃o Factorization m) := by
  refine ⟨fun e => ?_⟩
  have := cardFactors_eq_of_iso hp.two_le hm e
  rw [Nat.primeFactorsList_prime hp, hΩm] at this
  simp at this

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.primeMap_fix
#print axioms OMA.S_oeis_a369713.refl_of_autFromPrimes
#print axioms OMA.S_oeis_a369713.bot_val_pow
#print axioms OMA.S_oeis_a369713.bot_val_pr
#print axioms OMA.S_oeis_a369713.refl_of_autFromPrimes_pow
#print axioms OMA.S_oeis_a369713.refl_of_autFromPrimes_pr
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_of_pow
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_of_pr
#print axioms OMA.S_oeis_a369713.conj_ne_refl
#print axioms OMA.S_oeis_a369713.iso_rename
#print axioms OMA.S_oeis_a369713.exists_list_of
#print axioms OMA.S_oeis_a369713.le_list_iff'
#print axioms OMA.S_oeis_a369713.swap_aut
#print axioms OMA.S_oeis_a369713.swap_ne_refl
#print axioms OMA.S_oeis_a369713.aut12
#print axioms OMA.S_oeis_a369713.aut24
#print axioms OMA.S_oeis_a369713.aut32a
#print axioms OMA.S_oeis_a369713.aut32b
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_12
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_24
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_16
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_32
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_sq_mul
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_cube_mul
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_pow_four
#print axioms OMA.S_oeis_a369713.not_autFromPrimes_pow_five
#print axioms OMA.S_oeis_a369713.autFromPrimes_of_rigid
#print axioms OMA.S_oeis_a369713.rigid_of_cert
#print axioms OMA.S_oeis_a369713.rigid_transport
#print axioms OMA.S_oeis_a369713.rigid_pow_small
#print axioms OMA.S_oeis_a369713.autFromPrimes_pow_small
#print axioms OMA.S_oeis_a369713.ExceptionalShape
#print axioms OMA.S_oeis_a369713.autFromPrimes_iff
#print axioms OMA.S_oeis_a369713.autFromPrimes_small_table
#print axioms OMA.S_oeis_a369713.fix_or_swap
#print axioms OMA.S_oeis_a369713.refl_or_swap
#print axioms OMA.S_oeis_a369713.card_two
#print axioms OMA.S_oeis_a369713.card_four
#print axioms OMA.S_oeis_a369713.class_cert
#print axioms OMA.S_oeis_a369713.class_fix
#print axioms OMA.S_oeis_a369713.class_pair
#print axioms OMA.S_oeis_a369713.u12
#print axioms OMA.S_oeis_a369713.v12
#print axioms OMA.S_oeis_a369713.cls12
#print axioms OMA.S_oeis_a369713.card_aut12
#print axioms OMA.S_oeis_a369713.cls16
#print axioms OMA.S_oeis_a369713.card_aut16
#print axioms OMA.S_oeis_a369713.a32
#print axioms OMA.S_oeis_a369713.b32
#print axioms OMA.S_oeis_a369713.c32
#print axioms OMA.S_oeis_a369713.d32
#print axioms OMA.S_oeis_a369713.cls32
#print axioms OMA.S_oeis_a369713.card_aut32
#print axioms OMA.S_oeis_a369713.u24
#print axioms OMA.S_oeis_a369713.v24
#print axioms OMA.S_oeis_a369713.w24
#print axioms OMA.S_oeis_a369713.A24
#print axioms OMA.S_oeis_a369713.B24
#print axioms OMA.S_oeis_a369713.cls24
#print axioms OMA.S_oeis_a369713.class_sub
#print axioms OMA.S_oeis_a369713.order_facts24
#print axioms OMA.S_oeis_a369713.card_aut24
#print axioms OMA.S_oeis_a369713.card_aut_exceptions
#print axioms OMA.S_oeis_a369713.two_point_iso
#print axioms OMA.S_oeis_a369713.topF
#print axioms OMA.S_oeis_a369713.bot_card
#print axioms OMA.S_oeis_a369713.top_or_bot
#print axioms OMA.S_oeis_a369713.bot_eq_top_iff
#print axioms OMA.S_oeis_a369713.iso_iff_small
#print axioms OMA.S_oeis_a369713.iso_pq_sq
#print axioms OMA.S_oeis_a369713.not_iso_prime_two

namespace OMA.S_oeis_a369713

/-! ## The factorization poset is the paper's `V_λ` (paper 4, §2)

`MultisetPartition s` is the set of partitions of a multiset `s` of colours into nonempty
blocks (multisets of nonempty multisets with sum `s`), ordered by refinement exactly as
`Refines` orders factorizations, with `Multiset.sum` (union of blocks) in place of
`Multiset.prod`: `P ≤ Q` iff the blocks of `P` can be grouped so that the groups' unions are the
blocks of `Q`. For `s` the prime factors of `n` it is order isomorphic to `Factorization n`
(`d ↦ d.primeFactorsList`, `B ↦ B.prod`), and for any colour type it is order isomorphic to
`Factorization n` for an `n` of the same shape (`multisetPartition_iso_factorization`). -/

/-- Refinement of multiset partitions: `P` refines `Q` if the blocks of `P` can be grouped so
that the unions of the groups are the blocks of `Q`. -/
def PRefines {α : Type*} (P Q : Multiset (Multiset α)) : Prop :=
  ∃ blocks : Multiset (Multiset (Multiset α)), blocks.sum = P ∧ blocks.map Multiset.sum = Q

/-- The partitions of the multiset `s` into nonempty blocks. -/
@[ext] structure MultisetPartition {α : Type*} (s : Multiset α) where
  /-- The blocks. -/
  blocks : Multiset (Multiset α)
  sum_blocks : blocks.sum = s
  blocks_ne_zero : ∀ B ∈ blocks, B ≠ 0

theorem mem_sum_of_mem {α : Type*} {P : Multiset (Multiset α)} {B : Multiset α} {a : α}
    (hB : B ∈ P) (ha : a ∈ B) : a ∈ P.sum :=
  Multiset.mem_of_le (Multiset.le_sum_of_mem hB) ha

section partitions

variable {α : Type*}

theorem prefines_refl (P : Multiset (Multiset α)) : PRefines P P :=
  ⟨P.map (fun a => ({a} : Multiset (Multiset α))), Multiset.sum_map_singleton P, by simp⟩

theorem map_split_gen {β γ : Type*} (f : β → γ) (s : Multiset β)
    (u v : Multiset γ) (h : s.map f = u + v) :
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

theorem sum_sum_gen (s : Multiset (Multiset (Multiset α))) :
    s.sum.sum = (s.map Multiset.sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem prefines_group (c b : Multiset (Multiset (Multiset α)))
    (h : b.map Multiset.sum = c.sum) : PRefines b.sum (c.map Multiset.sum) := by
  induction c using Multiset.induction_on generalizing b with
  | empty =>
    have hb : b = 0 := by simpa using h
    subst b
    exact ⟨0, by simp, by simp⟩
  | cons a c ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := map_split_gen Multiset.sum b a c.sum (by simpa using h)
    obtain ⟨d, hd, he⟩ := ih v hv
    refine ⟨u.sum ::ₘ d, ?_, ?_⟩
    · simp [hd]
    · simp [he, sum_sum_gen, hu]

theorem prefines_trans {P Q R : Multiset (Multiset α)} (hPQ : PRefines P Q)
    (hQR : PRefines Q R) : PRefines P R := by
  obtain ⟨b, rfl, hb⟩ := hPQ
  obtain ⟨c, hc, rfl⟩ := hQR
  exact prefines_group c b (hb.trans hc.symm)

theorem blocks_card_gen (b : Multiset (Multiset (Multiset α)))
    (hb : ∀ s ∈ b, s ≠ 0) :
    b.card ≤ b.sum.card ∧ (b.card = b.sum.card → b.map Multiset.sum = b.sum) := by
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

theorem prefines_card {P Q : Multiset (Multiset α)} (hQ : ∀ B ∈ Q, B ≠ 0)
    (h : PRefines P Q) : Q.card ≤ P.card ∧ (Q.card = P.card → P = Q) := by
  obtain ⟨b, rfl, rfl⟩ := h
  have hb : ∀ s ∈ b, s ≠ 0 := by
    intro s hs he
    exact hQ s.sum (Multiset.mem_map_of_mem _ hs) (by simp [he])
  have := blocks_card_gen b hb
  simp only [Multiset.card_map]
  exact ⟨this.1, fun h => (this.2 h).symm⟩

instance multisetPartitionOrder (s : Multiset α) : PartialOrder (MultisetPartition s) where
  le P Q := PRefines P.blocks Q.blocks
  lt P Q := PRefines P.blocks Q.blocks ∧ ¬ PRefines Q.blocks P.blocks
  le_refl P := prefines_refl P.blocks
  le_trans _ _ _ := prefines_trans
  le_antisymm P Q hPQ hQP := by
    apply MultisetPartition.ext
    obtain ⟨h1, h2⟩ := prefines_card Q.blocks_ne_zero hPQ
    exact h2 (Nat.le_antisymm h1 (prefines_card P.blocks_ne_zero hQP).1)

theorem multisetPartition_le_iff {s : Multiset α} (P Q : MultisetPartition s) :
    P ≤ Q ↔ PRefines P.blocks Q.blocks := Iff.rfl

theorem psum_map_map {β : Type*} (f : α → β) (B : Multiset (Multiset α)) :
    (B.map (Multiset.map f)).sum = B.sum.map f := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => simp [ih]

theorem prefines_map {β : Type*} (f : α → β) {P Q : Multiset (Multiset α)} (h : PRefines P Q) :
    PRefines (P.map (Multiset.map f)) (Q.map (Multiset.map f)) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨b.map (Multiset.map (Multiset.map f)), ?_, ?_⟩
  · rw [psum_map_map]
  · rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c _
    exact psum_map_map f c

/-- Renaming the colours by a map injective on the colours of `s`. -/
theorem multisetPartition_map_iso {β : Type*} [Nonempty α] (s : Multiset α) (f : α → β)
    (hf : Set.InjOn f {a | a ∈ s}) :
    Nonempty (MultisetPartition s ≃o MultisetPartition (s.map f)) := by
  classical
  let g : β → α := Function.invFunOn f {a | a ∈ s}
  have hgf : ∀ a ∈ s, g (f a) = a := fun a ha => hf.leftInvOn_invFunOn ha
  have memP : ∀ (P : MultisetPartition s), ∀ B ∈ P.blocks, ∀ a ∈ B, a ∈ s := by
    intro P B hB a ha
    rw [← P.sum_blocks]
    exact mem_sum_of_mem hB ha
  have back : ∀ (P : MultisetPartition s),
      (P.blocks.map (Multiset.map f)).map (Multiset.map g) = P.blocks := by
    intro P
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id P.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl (fun a ha => hgf a (memP P B hB a ha))
  let F : MultisetPartition s → MultisetPartition (s.map f) := fun P =>
    ⟨P.blocks.map (Multiset.map f), by rw [psum_map_map, P.sum_blocks], by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
      simpa using P.blocks_ne_zero C hC⟩
  have gs : (s.map f).map g = s := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl (fun a ha => hgf a ha)
  let G : MultisetPartition (s.map f) → MultisetPartition s := fun Q =>
    ⟨Q.blocks.map (Multiset.map g), by rw [psum_map_map, Q.sum_blocks, gs], by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
      simpa using Q.blocks_ne_zero C hC⟩
  have memQ : ∀ (Q : MultisetPartition (s.map f)), ∀ B ∈ Q.blocks, ∀ b ∈ B, b ∈ s.map f := by
    intro Q B hB b hb
    rw [← Q.sum_blocks]
    exact mem_sum_of_mem hB hb
  have fg : ∀ b ∈ s.map f, f (g b) = b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    rw [hgf a ha]
  have FG : ∀ Q, F (G Q) = Q := by
    intro Q
    apply MultisetPartition.ext
    show (Q.blocks.map (Multiset.map g)).map (Multiset.map f) = Q.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Q.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    simp only [Function.comp_apply, Multiset.map_map, id]
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl (fun b hb => fg b (memQ Q B hB b hb))
  have GF : ∀ P, G (F P) = P := fun P => MultisetPartition.ext (back P)
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := GF
    right_inv := FG
    map_rel_iff' := ?_ }⟩
  intro P Q
  constructor
  · intro h
    have := prefines_map g h
    show PRefines P.blocks Q.blocks
    have e1 := back P
    have e2 := back Q
    change PRefines ((P.blocks.map (Multiset.map f)).map (Multiset.map g))
      ((Q.blocks.map (Multiset.map f)).map (Multiset.map g)) at this
    rw [e1, e2] at this
    exact this
  · intro h
    exact prefines_map f h

end partitions

/-! ### `Factorization n ≃o MultisetPartition (prime factors of n)` -/

/-- The prime factors of `d`, as a multiset. -/
def pfm (d : ℕ) : Multiset ℕ := (d.primeFactorsList : Multiset ℕ)

theorem pfm_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : pfm (a * b) = pfm a + pfm b := by
  unfold pfm
  rw [Multiset.coe_add, Multiset.coe_eq_coe]
  exact Nat.perm_primeFactorsList_mul ha hb

theorem sum_map_pfm (c : Multiset ℕ) (hc : ∀ a ∈ c, a ≠ 0) :
    (c.map pfm).sum = pfm c.prod := by
  induction c using Multiset.induction_on with
  | empty => simp [pfm]
  | cons a c ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [ih (fun x hx => hc x (Multiset.mem_cons_of_mem hx)),
      pfm_mul (hc a (Multiset.mem_cons_self a c))]
    exact Multiset.prod_ne_zero (fun h => hc 0 (Multiset.mem_cons_of_mem h) rfl)

theorem pfm_prod_of_primes (B : Multiset ℕ) (hB : ∀ p ∈ B, p.Prime) : pfm B.prod = B := by
  obtain ⟨l, hl⟩ := Quot.exists_rep B
  have hl' : (l : Multiset ℕ) = B := hl
  subst hl'
  unfold pfm
  rw [Multiset.prod_coe, Multiset.coe_eq_coe]
  exact (Nat.primeFactorsList_unique rfl (fun p hp => hB p (Multiset.mem_coe.mpr hp))).symm

theorem prod_pfm {d : ℕ} (hd : d ≠ 0) : (pfm d).prod = d := by
  unfold pfm
  rw [Multiset.prod_coe]
  exact Nat.prod_primeFactorsList hd

theorem prod_sum_gen (s : Multiset (Multiset ℕ)) :
    s.sum.prod = (s.map Multiset.prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- **The factorization poset is `V_λ`.** `Factorization n` is order isomorphic to the poset of
partitions of the multiset of prime factors of `n`, by `d ↦ d.primeFactorsList` and
`B ↦ B.prod`. -/
def factorizationPartitionIso {n : ℕ} (hn : 0 < n) :
    Factorization n ≃o MultisetPartition (n.primeFactorsList : Multiset ℕ) where
  toFun x := ⟨x.val.map pfm, by
      rw [sum_map_pfm x.val (fun a ha => by have := factorization_factors x.property a ha; omega),
        factorization_prod x.property]; rfl, by
      intro B hB
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hB
      have h2 := factorization_factors x.property d hd
      intro h0
      have := prod_pfm (d := d) (by omega)
      rw [h0, Multiset.prod_zero] at this
      omega⟩
  invFun P := ⟨P.blocks.map Multiset.prod, by
      have hprime : ∀ B ∈ P.blocks, ∀ p ∈ B, p.Prime := by
        intro B hB p hp
        have : p ∈ (n.primeFactorsList : Multiset ℕ) := by
          rw [← P.sum_blocks]; exact mem_sum_of_mem hB hp
        exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp this)
      apply mem_factorizations_iff.mpr
      refine ⟨?_, ?_⟩
      · rw [← prod_sum_gen, P.sum_blocks, Multiset.prod_coe]
        exact Nat.prod_primeFactorsList hn.ne'
      · intro t ht
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp ht
        obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (P.blocks_ne_zero B hB)
        obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hp
        rw [Multiset.prod_cons]
        have h1 := (hprime _ hB p hp).two_le
        have h2 : 0 < C.prod := Nat.pos_of_ne_zero (Multiset.prod_ne_zero (fun h0 =>
          Nat.not_prime_zero (hprime _ hB 0 (Multiset.mem_cons_of_mem h0))))
        nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    show (x.val.map pfm).map Multiset.prod = x.val
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id x.val]
    apply Multiset.map_congr rfl
    intro d hd
    have := factorization_factors x.property d hd
    exact prod_pfm (by omega)
  right_inv P := by
    apply MultisetPartition.ext
    show (P.blocks.map Multiset.prod).map pfm = P.blocks
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id P.blocks]
    apply Multiset.map_congr rfl
    intro B hB
    apply pfm_prod_of_primes
    intro p hp
    have : p ∈ (n.primeFactorsList : Multiset ℕ) := by
      rw [← P.sum_blocks]; exact mem_sum_of_mem hB hp
    exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp this)
  map_rel_iff' := by
    intro x y
    show PRefines (x.val.map pfm) (y.val.map pfm) ↔ Refines x.val y.val
    constructor
    · rintro ⟨bb, hbb, hbm⟩
      refine ⟨bb.map (Multiset.map Multiset.prod), ?_, ?_⟩
      · rw [psum_map_map, hbb, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id x.val]
        apply Multiset.map_congr rfl
        intro d hd
        have := factorization_factors x.property d hd
        exact prod_pfm (by omega)
      · have e : (bb.map Multiset.sum).map Multiset.prod = y.val := by
          rw [hbm, Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id y.val]
          apply Multiset.map_congr rfl
          intro d hd
          have := factorization_factors y.property d hd
          exact prod_pfm (by omega)
        rw [← e, Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro c _
        simp only [Function.comp_apply]
        exact (prod_sum_gen c).symm
    · rintro ⟨b, hb, hbm⟩
      refine ⟨b.map (Multiset.map pfm), ?_, ?_⟩
      · rw [psum_map_map, hb]
      · rw [← hbm, Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro c hc
        simp only [Function.comp_apply]
        apply sum_map_pfm
        intro a ha h0
        have hax : a ∈ x.val := by
          rw [← hb]; exact mem_sum_of_mem hc ha
        have := factorization_factors x.property a hax
        omega

theorem factorizationPartitionIso_apply {n : ℕ} (hn : 0 < n) (x : Factorization n) :
    (factorizationPartitionIso hn x).blocks = x.val.map (fun d => (d.primeFactorsList : Multiset ℕ)) :=
  rfl

/-- **`V_λ` for any colours.** For a multiset `s` of colours of any type there is an `n` (with
the same multiplicities, one prime per colour) such that the partitions of `s` are order
isomorphic to the factorizations of `n`. -/
theorem multisetPartition_iso_factorization {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∃ ι : α → ℕ, Set.InjOn ι {a | a ∈ s} ∧ (∀ a, (ι a).Prime) ∧
      ∃ n, 0 < n ∧ (n.primeFactorsList : Multiset ℕ) = s.map ι ∧
        Nonempty (MultisetPartition s ≃o Factorization n) := by
  classical
  rcases Multiset.empty_or_exists_mem s with rfl | ⟨a0, ha0⟩
  · refine ⟨fun _ => 2, fun a ha => absurd ha (Multiset.notMem_zero a), fun _ => Nat.prime_two,
      1, one_pos, by simp, ?_⟩
    have hP : ∀ P : MultisetPartition (0 : Multiset α), P.blocks = 0 := by
      intro P
      apply Multiset.eq_zero_of_forall_notMem
      intro B hB
      apply P.blocks_ne_zero B hB
      have := Multiset.le_sum_of_mem hB
      rw [P.sum_blocks] at this
      exact Multiset.le_zero.mp this
    let P0 : MultisetPartition (0 : Multiset α) := ⟨0, by simp, by simp⟩
    let x0 : Factorization 1 := ⟨0, mem_factorizations_iff.mpr ⟨by simp, by simp⟩⟩
    have uP : ∀ P : MultisetPartition (0 : Multiset α), P = P0 := fun P => MultisetPartition.ext (hP P)
    have ux : ∀ x : Factorization 1, x = x0 := fun x => Subtype.ext (factorization_one x.property)
    exact ⟨{
      toFun := fun _ => x0
      invFun := fun _ => P0
      left_inv := fun P => (uP P).symm
      right_inv := fun x => (ux x).symm
      map_rel_iff' := by
        intro P Q
        show x0 ≤ x0 ↔ P ≤ Q
        rw [uP P, uP Q]
        exact iff_of_true le_rfl le_rfl }⟩
  · haveI : Nonempty α := ⟨a0⟩
    haveI : Infinite {p : ℕ | p.Prime} := Nat.infinite_setOf_prime.to_subtype
    let l := s.toFinset.toList
    let e := Infinite.natEmbedding {p : ℕ | p.Prime}
    let ι : α → ℕ := fun a => (e (l.idxOf a)).val
    have hι : Set.InjOn ι {a | a ∈ s} := by
      intro a ha b hb h
      have h' := e.injective (Subtype.ext h)
      exact (List.idxOf_inj (by simpa [l] using ha)).mp h'
    have hprime : ∀ a, (ι a).Prime := fun a => (e (l.idxOf a)).property
    obtain ⟨φ⟩ := multisetPartition_map_iso s ι hι
    have hpos : 0 < (s.map ι).prod :=
      Nat.pos_of_ne_zero (Multiset.prod_ne_zero (fun h => by
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h
        exact Nat.not_prime_zero (ha ▸ hprime a)))
    have hpf : (((s.map ι).prod).primeFactorsList : Multiset ℕ) = s.map ι := by
      have := pfm_prod_of_primes (s.map ι) (fun p hp => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
        exact hprime a)
      exact this
    refine ⟨ι, hι, hprime, (s.map ι).prod, hpos, hpf, ?_⟩
    have ψ := (factorizationPartitionIso hpos).symm
    rw [hpf] at ψ
    exact ⟨φ.trans ψ⟩

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## The readable form of Theorem 1.1: permutations of the primes preserving exponents

`AutFromPrimes n` only asks for maps `f, g : ℕ → ℕ` with `primeMap g ∘ primeMap f = id` on the
divisors of `n` (and back) and `primeMap f n = n`. Here: such an `f` permutes the primes of `n`
and preserves their exponents (`perm_of_autFromPrimes_data`), so `AutFromPrimes n` is
equivalent to `AutFromPrimePerm n` (`autFromPrimes_iff_perm`): every automorphism replaces each
factor `d` of a factorization by `primeMap σ d` (`σ` extended multiplicatively) for a permutation
`σ` of `ℕ` that permutes the primes of `n`, preserves their exponents and fixes everything
else. -/

theorem primeMap_congr {f f' : ℕ → ℕ} {t : ℕ} (h : ∀ q ∈ t.primeFactors, f q = f' q) :
    primeMap f t = primeMap f' t := by
  unfold primeMap
  apply Finsupp.prod_congr
  intro q hq
  rw [h q (by rwa [Nat.support_factorization] at hq)]

theorem primeMap_dvd_of_dvd {f : ℕ → ℕ} {n t : ℕ} (hn0 : n ≠ 0) (hn : primeMap f n = n)
    (ht : t ∣ n) : primeMap f t ∣ n := by
  obtain ⟨k, rfl⟩ := ht
  have ht0 : t ≠ 0 := left_ne_zero_of_mul hn0
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hn0
  rw [primeMap_mul f ht0 hk0] at hn
  exact ⟨primeMap f k, hn.symm⟩

theorem factorization_primeMap {f : ℕ → ℕ} {t : ℕ}
    (hf : ∀ q ∈ t.primeFactors, (f q).Prime) :
    (primeMap f t).factorization = Finsupp.mapDomain f t.factorization := by
  have key : primeMap f t = (Finsupp.mapDomain f t.factorization).prod (fun q e => q ^ e) := by
    unfold primeMap
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have hsupp : ∀ p ∈ (Finsupp.mapDomain f t.factorization).support, p.Prime := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact hf q (by rwa [Nat.support_factorization] at hq)
  rw [key]; exact Nat.prod_pow_factorization_eq_self hsupp

/-- **The data of `AutFromPrimes` is a permutation of the primes preserving exponents.** -/
theorem perm_of_autFromPrimes_data {n : ℕ} (hn0 : n ≠ 0) {f g : ℕ → ℕ}
    (hfg : ∀ t, t ∣ n → primeMap g (primeMap f t) = t)
    (hgf : ∀ t, t ∣ n → primeMap f (primeMap g t) = t) (hn : primeMap f n = n) :
    ∀ p ∈ n.primeFactors, f p ∈ n.primeFactors ∧ g (f p) = p ∧
      n.factorization (f p) = n.factorization p := by
  have hgn : primeMap g n = n := by have := hfg n dvd_rfl; rwa [hn] at this
  have hprime : ∀ p ∈ n.primeFactors, (f p).Prime ∧ f p ∣ n := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hF : primeMap f p = f p := primeMap_prime f hpp
    have hfd : f p ∣ n := hF ▸ primeMap_dvd_of_dvd hn0 hn hpn
    have hG : primeMap g (f p) = p := by have := hfg p hpn; rwa [hF] at this
    refine ⟨?_, hfd⟩
    have hf0 : f p ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hfd))
    have hf1 : f p ≠ 1 := fun h => by
      rw [h, primeMap_one] at hG; exact hpp.one_lt.ne hG
    by_contra hnp
    set a := (f p).minFac
    have ha : a.Prime := Nat.minFac_prime hf1
    obtain ⟨b, hb⟩ := Nat.minFac_dvd (f p)
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hf0 hb
    have hb1 : b ≠ 1 := by rintro rfl; rw [mul_one] at hb; exact hnp (hb ▸ ha)
    have had : a ∣ n := dvd_trans (Nat.minFac_dvd _) hfd
    have hbd : b ∣ n := dvd_trans ⟨a, by rw [hb, mul_comm]⟩ hfd
    have hGa : primeMap g a ≠ 1 := fun h => by
      have := hgf a had; rw [h, primeMap_one] at this; exact ha.one_lt.ne this
    have hGb : primeMap g b ≠ 1 := fun h => by
      have := hgf b hbd; rw [h, primeMap_one] at this; exact hb1 this.symm
    rw [hb, primeMap_mul g ha.ne_zero hb0] at hG
    rw [← hG] at hpp
    rcases Nat.prime_mul_iff.mp hpp with ⟨_, h⟩ | ⟨_, h⟩
    · exact hGb h
    · exact hGa h
  have hinj : ∀ p ∈ n.primeFactors, g (f p) = p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have := hfg p (Nat.dvd_of_mem_primeFactors hp)
    rwa [primeMap_prime f hpp, primeMap_prime g (hprime p hp).1] at this
  intro p hp
  obtain ⟨hfp, hfd⟩ := hprime p hp
  refine ⟨Nat.mem_primeFactors.mpr ⟨hfp, hfd, hn0⟩, hinj p hp, ?_⟩
  have hfac := factorization_primeMap (fun q hq => (hprime q hq).1) (f := f) (t := n)
  rw [hn] at hfac
  refine (congrArg (fun F : ℕ →₀ ℕ => F (f p)) hfac).trans ?_
  refine Finsupp.mapDomain_apply' (n.primeFactors : Set ℕ) n.factorization ?_ ?_ hp
  · intro q hq; rwa [Nat.support_factorization] at hq
  · intro q hq r hr e
    have := congrArg g e
    rwa [hinj q hq, hinj r hr] at this

/-- **Theorem 1.1, the readable form.** Every automorphism `ψ` comes from a permutation `σ` of
`ℕ` which permutes the primes of `n`, preserves their exponents and fixes all other numbers:
each factor `d` of `x` becomes `primeMap σ d`, the multiplicative extension of `σ`. -/
def AutFromPrimePerm (n : ℕ) : Prop :=
  ∀ ψ : Factorization n ≃o Factorization n, ∃ σ : Equiv.Perm ℕ,
    (∀ p ∈ n.primeFactors, σ p ∈ n.primeFactors ∧ n.factorization (σ p) = n.factorization p) ∧
    (∀ q, q ∉ n.primeFactors → σ q = q) ∧
    ∀ x : Factorization n, (ψ x).val = x.val.map (primeMap σ)

theorem dvd_of_mem_fac {n t : ℕ} (x : Factorization n) (ht : t ∈ x.val) : t ∣ n := by
  have h := Multiset.dvd_prod ht
  rwa [factorization_prod x.property] at h

/-- The permutation-of-primes data, packaged: from an exponent-preserving self-map of the primes
of `n` (fixing everything else) to the inverse pair needed by `primeMapIso`. -/
theorem perm_data {n : ℕ} (hn0 : n ≠ 0) (σ : Equiv.Perm ℕ)
    (hσ : ∀ p ∈ n.primeFactors, σ p ∈ n.primeFactors ∧ n.factorization (σ p) = n.factorization p)
    (hout : ∀ q, q ∉ n.primeFactors → σ q = q) :
    (∀ t, t ∣ n → primeMap σ.symm (primeMap σ t) = t) ∧
    (∀ t, t ∣ n → primeMap σ (primeMap σ.symm t) = t) ∧ primeMap σ n = n := by
  have hinv : ∀ q ∈ n.primeFactors, σ.symm q ∈ n.primeFactors := by
    intro q hq
    by_contra h
    have := hout _ h
    rw [Equiv.apply_symm_apply] at this
    rw [this] at hq
    exact h hq
  have sub : ∀ t, t ∣ n → ∀ q ∈ t.primeFactors, q ∈ n.primeFactors :=
    fun t ht q hq => Nat.primeFactors_mono ht hn0 hq
  have t0 : ∀ t, t ∣ n → t ≠ 0 := fun t ht h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ ht))
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact primeMap_inv (t0 t ht)
      (fun q hq => Nat.prime_of_mem_primeFactors (hσ q (sub t ht q hq)).1)
      (fun q _ => by simp)
  · exact primeMap_inv (t0 t ht)
      (fun q hq => Nat.prime_of_mem_primeFactors (hinv q (sub t ht q hq)))
      (fun q _ => by simp)
  · exact primeMap_eq_self hn0 (fun q hq => (hσ q hq).1) hinv (fun q _ => by simp)
      (fun q _ => by simp) (fun q hq => (hσ q hq).2)

/-- **`AutFromPrimes` is the readable statement.** -/
theorem autFromPrimes_iff_perm {n : ℕ} (hn0 : n ≠ 0) : AutFromPrimes n ↔ AutFromPrimePerm n := by
  classical
  constructor
  · intro hA ψ
    obtain ⟨f, g, hfg, hgf, hn, rfl⟩ := hA ψ
    have hgn : primeMap g n = n := by have := hfg n dvd_rfl; rwa [hn] at this
    have Pf := perm_of_autFromPrimes_data hn0 hfg hgf hn
    have Pg := perm_of_autFromPrimes_data hn0 hgf hfg hgn
    let S := n.primeFactors
    let σ : Equiv.Perm ℕ :=
      { toFun := fun x => if x ∈ S then f x else x
        invFun := fun x => if x ∈ S then g x else x
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · simp only [if_pos hx]; rw [if_pos (Pf x hx).1]; exact (Pf x hx).2.1
          · simp only [if_neg hx]
        right_inv := fun x => by
          by_cases hx : x ∈ S
          · simp only [if_pos hx]; rw [if_pos (Pg x hx).1]; exact (Pg x hx).2.1
          · simp only [if_neg hx] }
    have hσS : ∀ p ∈ S, σ p = f p := fun p hp => if_pos hp
    refine ⟨σ, fun p hp => ?_, fun q hq => if_neg hq, fun x => ?_⟩
    · rw [hσS p hp]; exact ⟨(Pf p hp).1, (Pf p hp).2.2⟩
    · rw [primeMapIso_val]
      apply Multiset.map_congr rfl
      intro t ht
      apply primeMap_congr
      intro q hq
      exact (hσS q (Nat.primeFactors_mono (dvd_of_mem_fac x ht) hn0 hq)).symm
  · intro hP ψ
    obtain ⟨σ, hσ, hout, hψ⟩ := hP ψ
    obtain ⟨hfg, hgf, hn⟩ := perm_data hn0 σ hσ hout
    refine ⟨σ, σ.symm, hfg, hgf, hn, ?_⟩
    ext x
    apply Subtype.ext
    rw [primeMapIso_val]
    exact hψ x

/-- **Theorem 1.1(b) in the readable form.** -/
theorem autFromPrimePerm_iff {n : ℕ} (hn : 2 ≤ n) :
    AutFromPrimePerm n ↔ ¬ ExceptionalShape n :=
  (autFromPrimes_iff_perm (by omega)).symm.trans (autFromPrimes_iff hn)

/-! ## The automorphism group as a group of permutations of the primes

`ExpPerm n` is the subgroup of `Equiv.Perm ℕ` of permutations that permute the primes of `n`
preserving exponents and fix everything else; `expPermAut` sends it to automorphisms,
multiplicatively (`expPermAut_mul`, `expPermAut_one`). It is injective once `Ω(n) ≥ 3`
(faithfulness) and surjective exactly when `n` is not exceptional (Theorem 1.1(b)). -/

/-- The exponent-preserving permutations of the primes of `n`. -/
def ExpPerm (n : ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | (∀ p ∈ n.primeFactors, σ p ∈ n.primeFactors ∧
      n.factorization (σ p) = n.factorization p) ∧ ∀ q, q ∉ n.primeFactors → σ q = q}
  one_mem' := ⟨fun p hp => ⟨hp, rfl⟩, fun q _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, hσo⟩ ⟨hτ, hτo⟩
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · obtain ⟨h1, h2⟩ := hτ p hp
      obtain ⟨h3, h4⟩ := hσ _ h1
      exact ⟨h3, h4.trans h2⟩
    · show σ (τ q) = q
      rw [hτo q hq, hσo q hq]
  inv_mem' := by
    rintro σ ⟨hσ, hσo⟩
    have hinv : ∀ q ∈ n.primeFactors, σ.symm q ∈ n.primeFactors := by
      intro q hq
      by_contra h
      have := hσo _ h
      rw [Equiv.apply_symm_apply] at this
      rw [this] at hq
      exact h hq
    refine ⟨fun p hp => ⟨hinv p hp, ?_⟩, fun q hq => ?_⟩
    · have := (hσ _ (hinv p hp)).2
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show σ.symm q = q
      have := hσo q hq
      exact (Equiv.symm_apply_eq σ).mpr this.symm

/-- The automorphism induced by an exponent-preserving permutation of the primes. -/
def expPermAut {n : ℕ} (hn0 : n ≠ 0) (σ : ExpPerm n) : Factorization n ≃o Factorization n :=
  primeMapIso (σ : Equiv.Perm ℕ) (σ : Equiv.Perm ℕ).symm
    (perm_data hn0 σ.1 σ.2.1 σ.2.2).1 (perm_data hn0 σ.1 σ.2.1 σ.2.2).2.1
    (perm_data hn0 σ.1 σ.2.1 σ.2.2).2.2

theorem expPermAut_val {n : ℕ} (hn0 : n ≠ 0) (σ : ExpPerm n) (x : Factorization n) :
    (expPermAut hn0 σ x).val = x.val.map (primeMap (σ : Equiv.Perm ℕ)) := rfl

theorem primeMap_comp {σ τ : ℕ → ℕ} {t : ℕ} (hτ : ∀ q ∈ t.primeFactors, (τ q).Prime) :
    primeMap σ (primeMap τ t) = primeMap (σ ∘ τ) t := by
  show (primeMap τ t).factorization.prod (fun q e => σ q ^ e) = _
  rw [factorization_primeMap hτ,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem expPermAut_one {n : ℕ} (hn0 : n ≠ 0) : expPermAut hn0 1 = OrderIso.refl _ := by
  ext x
  apply Subtype.ext
  rw [expPermAut_val]
  show _ = x.val
  conv_rhs => rw [← Multiset.map_id x.val]
  apply Multiset.map_congr rfl
  intro t ht
  have := factorization_factors x.property t ht
  exact primeMap_id (by omega)

/-- `expPermAut` is multiplicative: `σ τ` acts as `τ` followed by `σ`. -/
theorem expPermAut_mul {n : ℕ} (hn0 : n ≠ 0) (σ τ : ExpPerm n) :
    expPermAut hn0 (σ * τ) = (expPermAut hn0 τ).trans (expPermAut hn0 σ) := by
  ext x
  apply Subtype.ext
  rw [OrderIso.trans_apply, expPermAut_val, expPermAut_val, expPermAut_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro t ht
  simp only [Function.comp_apply]
  rw [primeMap_comp]
  · rfl
  · intro q hq
    exact Nat.prime_of_mem_primeFactors
      (τ.2.1 q (Nat.primeFactors_mono (dvd_of_mem_fac x ht) hn0 hq)).1

/-- Surjectivity is Theorem 1.1(b). -/
theorem expPermAut_surjective {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n) :
    Function.Surjective (expPermAut (n := n) (by omega)) := by
  intro ψ
  obtain ⟨σ, hσ, hout, hψ⟩ := (autFromPrimePerm_iff hn).mpr hE ψ
  refine ⟨⟨σ, hσ, hout⟩, ?_⟩
  ext x
  apply Subtype.ext
  rw [expPermAut_val]
  exact (hψ x).symm

/-- Injectivity (faithfulness) once `n` is neither a prime nor a product of two primes. -/
theorem expPermAut_injective {n : ℕ} (hn0 : n ≠ 0) (hnp : ¬ n.Prime)
    (h2 : ∀ t t', t.Prime → t'.Prime → n ≠ t * t') :
    Function.Injective (expPermAut (n := n) hn0) := by
  intro σ τ e
  have key : expPermAut hn0 (τ⁻¹ * σ) = OrderIso.refl _ := by
    rw [expPermAut_mul, e, ← expPermAut_mul, inv_mul_cancel, expPermAut_one]
  have hfix := primeMapIso_faithful (Nat.pos_of_ne_zero hn0) hnp h2 _ _ _ _ _
    (fun q hq hqn => Nat.prime_of_mem_primeFactors
      ((τ⁻¹ * σ).2.1 q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)).1) key
  have : τ⁻¹ * σ = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro q
    by_cases hq : q ∈ n.primeFactors
    · exact hfix q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    · exact (τ⁻¹ * σ).2.2 q hq
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- **The automorphism group, as a group.** For `n` not exceptional with `Ω(n) ≥ 3`, the
exponent-preserving permutations of the primes of `n` correspond bijectively and
multiplicatively to the automorphisms of the factorization poset. -/
theorem expPermAut_bijective {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n)
    (h3 : 3 ≤ n.primeFactorsList.length) :
    Function.Bijective (expPermAut (n := n) (by omega)) := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨expPermAut_injective hn0 ?_ ?_, expPermAut_surjective hn hE⟩
  · intro hp
    rw [Nat.primeFactorsList_prime hp] at h3
    simp at h3
  · intro t t' ht ht' e
    rw [e, length_pfl_mul ht.ne_zero ht'.ne_zero, Nat.primeFactorsList_prime ht,
      Nat.primeFactorsList_prime ht'] at h3
    simp at h3

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.PRefines
#print axioms OMA.S_oeis_a369713.MultisetPartition
#print axioms OMA.S_oeis_a369713.mem_sum_of_mem
#print axioms OMA.S_oeis_a369713.prefines_refl
#print axioms OMA.S_oeis_a369713.map_split_gen
#print axioms OMA.S_oeis_a369713.sum_sum_gen
#print axioms OMA.S_oeis_a369713.prefines_group
#print axioms OMA.S_oeis_a369713.prefines_trans
#print axioms OMA.S_oeis_a369713.blocks_card_gen
#print axioms OMA.S_oeis_a369713.prefines_card
#print axioms OMA.S_oeis_a369713.multisetPartitionOrder
#print axioms OMA.S_oeis_a369713.multisetPartition_le_iff
#print axioms OMA.S_oeis_a369713.psum_map_map
#print axioms OMA.S_oeis_a369713.prefines_map
#print axioms OMA.S_oeis_a369713.multisetPartition_map_iso
#print axioms OMA.S_oeis_a369713.pfm
#print axioms OMA.S_oeis_a369713.pfm_mul
#print axioms OMA.S_oeis_a369713.sum_map_pfm
#print axioms OMA.S_oeis_a369713.pfm_prod_of_primes
#print axioms OMA.S_oeis_a369713.prod_pfm
#print axioms OMA.S_oeis_a369713.prod_sum_gen
#print axioms OMA.S_oeis_a369713.factorizationPartitionIso
#print axioms OMA.S_oeis_a369713.factorizationPartitionIso_apply
#print axioms OMA.S_oeis_a369713.multisetPartition_iso_factorization
#print axioms OMA.S_oeis_a369713.primeMap_congr
#print axioms OMA.S_oeis_a369713.primeMap_dvd_of_dvd
#print axioms OMA.S_oeis_a369713.factorization_primeMap
#print axioms OMA.S_oeis_a369713.perm_of_autFromPrimes_data
#print axioms OMA.S_oeis_a369713.AutFromPrimePerm
#print axioms OMA.S_oeis_a369713.dvd_of_mem_fac
#print axioms OMA.S_oeis_a369713.perm_data
#print axioms OMA.S_oeis_a369713.autFromPrimes_iff_perm
#print axioms OMA.S_oeis_a369713.autFromPrimePerm_iff
#print axioms OMA.S_oeis_a369713.ExpPerm
#print axioms OMA.S_oeis_a369713.expPermAut
#print axioms OMA.S_oeis_a369713.expPermAut_val
#print axioms OMA.S_oeis_a369713.primeMap_comp
#print axioms OMA.S_oeis_a369713.expPermAut_one
#print axioms OMA.S_oeis_a369713.expPermAut_mul
#print axioms OMA.S_oeis_a369713.expPermAut_surjective
#print axioms OMA.S_oeis_a369713.expPermAut_injective
#print axioms OMA.S_oeis_a369713.expPermAut_bijective

namespace OMA.S_oeis_a369713

/-- **Theorem 1.1 as an isomorphism of groups.** For `n ≥ 2` not of the shape `p^2 r`, `p^3 r`,
`p^4`, `p^5` and with `Ω(n) ≥ 3`, the group of exponent-preserving permutations of the primes of
`n` is isomorphic to the automorphism group of the factorization poset of `n` (with Mathlib's
group structure on order automorphisms, `(ψ * φ) x = ψ (φ x)`). -/
noncomputable def expPermMulEquiv {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n)
    (h3 : 3 ≤ n.primeFactorsList.length) :
    ExpPerm n ≃* (Factorization n ≃o Factorization n) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (expPermAut (n := n) (by omega)) (fun σ τ => by
      rw [expPermAut_mul]; rfl))
    (expPermAut_bijective hn hE h3)

theorem expPermMulEquiv_apply {n : ℕ} (hn : 2 ≤ n) (hE : ¬ ExceptionalShape n)
    (h3 : 3 ≤ n.primeFactorsList.length) (σ : ExpPerm n) (x : Factorization n) :
    (expPermMulEquiv hn hE h3 σ x).val = x.val.map (primeMap (σ : Equiv.Perm ℕ)) :=
  expPermAut_val (by omega) σ x

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.expPermMulEquiv
#print axioms OMA.S_oeis_a369713.expPermMulEquiv_apply
