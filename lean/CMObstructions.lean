import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cover
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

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

theorem factorization_le_iff {n : ℕ} (x y : Factorization n) : x ≤ y ↔ Refines x.val y.val := Iff.rfl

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

#print axioms OMA.S_oeis_a369713.coarseL
#print axioms OMA.S_oeis_a369713.refines_of_mem_coarseL
#print axioms OMA.S_oeis_a369713.exists_coarseL_of_refines
#print axioms OMA.S_oeis_a369713.refines_coe_iff
#print axioms OMA.S_oeis_a369713.u92_mem
#print axioms OMA.S_oeis_a369713.openInterval92_eq
#print axioms OMA.S_oeis_a369713.card_openInterval92
#print axioms OMA.S_oeis_a369713.refines_iff_relL
#print axioms OMA.S_oeis_a369713.openInterval92_degree
#print axioms OMA.S_oeis_a369713.openInterval92_components
