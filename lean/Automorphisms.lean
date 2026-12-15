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
