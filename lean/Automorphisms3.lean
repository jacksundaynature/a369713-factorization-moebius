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
