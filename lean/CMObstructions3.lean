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

/-! ## Closed intervals by enumeration

The paper's Proposition 3.1 describes an interval `[u, v]` as a union of images: distribute the
blocks of `u` among the blocks of `v` and coarsen inside each block of `v`. The list
`intervalL` below is this enumeration for factor lists; `mem_intervalL_iff` shows that it
produces exactly the elements of the interval (with repetitions), and `closedInterval_card`
turns a duplicate-free list of sorted representatives into the number of elements. -/

namespace OMA.S_oeis_a369713

/-- All ways of distributing the entries of a list into two lists (position by position). -/
def splitsL : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: l => (splitsL l).flatMap fun p => [(a :: p.1, p.2), (p.1, a :: p.2)]

theorem splitsL_sound : ∀ (l : List ℕ) (p : List ℕ × List ℕ), p ∈ splitsL l →
    (l : Multiset ℕ) = (p.1 : Multiset ℕ) + (p.2 : Multiset ℕ)
  | [], p, hp => by
    simp only [splitsL, List.mem_singleton] at hp
    subst hp
    rfl
  | a :: l, p, hp => by
    simp only [splitsL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨q, hq, rfl | rfl⟩ := hp
    · rw [← Multiset.cons_coe, ← Multiset.cons_coe, splitsL_sound l q hq, Multiset.cons_add]
    · rw [← Multiset.cons_coe, ← Multiset.cons_coe, splitsL_sound l q hq, Multiset.add_cons]

theorem splitsL_complete : ∀ (l : List ℕ) (m1 m2 : Multiset ℕ), (l : Multiset ℕ) = m1 + m2 →
    ∃ p ∈ splitsL l, (p.1 : Multiset ℕ) = m1 ∧ (p.2 : Multiset ℕ) = m2
  | [], m1, m2, h => by
    have hc := congrArg Multiset.card h
    simp only [Multiset.coe_nil, Multiset.card_zero, Multiset.card_add] at hc
    have e1 : m1 = 0 := Multiset.card_eq_zero.mp (by omega)
    have e2 : m2 = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨([], []), by simp [splitsL], by rw [e1]; rfl, by rw [e2]; rfl⟩
  | a :: l, m1, m2, h => by
    have ha : a ∈ m1 + m2 := by rw [← h]; simp
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨m1', rfl⟩ := Multiset.exists_cons_of_mem ha
      have h' : (l : Multiset ℕ) = m1' + m2 := by
        rw [← Multiset.cons_coe, Multiset.cons_add] at h
        exact (Multiset.cons_inj_right a).mp h
      obtain ⟨q, hq, h1, h2⟩ := splitsL_complete l m1' m2 h'
      refine ⟨(a :: q.1, q.2), ?_, by rw [← Multiset.cons_coe, h1], h2⟩
      simp only [splitsL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨q, hq, Or.inl rfl⟩
    · obtain ⟨m2', rfl⟩ := Multiset.exists_cons_of_mem ha
      have h' : (l : Multiset ℕ) = m1 + m2' := by
        rw [← Multiset.cons_coe, Multiset.add_cons] at h
        exact (Multiset.cons_inj_right a).mp h
      obtain ⟨q, hq, h1, h2⟩ := splitsL_complete l m1 m2' h'
      refine ⟨(q.1, a :: q.2), ?_, h1, by rw [← Multiset.cons_coe, h2]⟩
      simp only [splitsL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨q, hq, Or.inr rfl⟩

/-- The elements of `[u, v]` (with repetitions), for a factor list `uL` and the list `vL`
of the blocks of `v`: send a sublist of `uL` with product `v_1` to the first block,
coarsen it, and recurse on the rest. -/
def intervalL (uL : List ℕ) : List ℕ → List (List ℕ)
  | [] => if uL = [] then [[]] else []
  | v :: vs => (splitsL uL).dedup.flatMap fun p =>
      if p.1.prod = v then (coarseL p.1).dedup.flatMap fun c => (intervalL p.2 vs).map (c ++ ·)
      else []

theorem refines_prod {x y : Multiset ℕ} (h : Refines x y) : x.prod = y.prod := by
  obtain ⟨B, rfl, rfl⟩ := h
  exact prod_sum B

theorem refines_zero_right {x : Multiset ℕ} (h : Refines x 0) : x = 0 := by
  obtain ⟨B, rfl, hB⟩ := h
  rw [Multiset.map_eq_zero] at hB
  rw [hB, Multiset.sum_zero]

private theorem refines_split_right {x y1 y2 : Multiset ℕ} (h : Refines x (y1 + y2)) :
    ∃ x1 x2, x = x1 + x2 ∧ Refines x1 y1 ∧ Refines x2 y2 := by
  obtain ⟨B, rfl, hB⟩ := h
  obtain ⟨B1, B2, rfl, h1, h2⟩ := map_split Multiset.prod B y1 y2 hB
  exact ⟨B1.sum, B2.sum, Multiset.sum_add B1 B2, ⟨B1, rfl, h1⟩, ⟨B2, rfl, h2⟩⟩

theorem mem_intervalL_iff : ∀ (vL uL : List ℕ) (z : Multiset ℕ), (∀ x ∈ uL, 2 ≤ x) → 1 ∉ z →
    ((Refines (uL : Multiset ℕ) z ∧ Refines z (vL : Multiset ℕ)) ↔
      ∃ g ∈ intervalL uL vL, (g : Multiset ℕ) = z)
  | [], uL, z, _, _ => by
    simp only [intervalL]
    constructor
    · rintro ⟨hu, hz⟩
      have hz0 : z = 0 := refines_zero_right hz
      subst hz0
      have hu0 : (uL : Multiset ℕ) = 0 := refines_zero_right hu
      have : uL = [] := by simpa using congrArg Multiset.card hu0
      subst this
      exact ⟨[], by simp, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      by_cases hu : uL = []
      · subst hu
        simp only [if_true, List.mem_singleton] at hg
        subst hg
        exact ⟨refines_refl _, refines_refl _⟩
      · simp [hu] at hg
  | v :: vs, uL, z, hu2, hz1 => by
    constructor
    · rintro ⟨hu, hz⟩
      rw [← Multiset.cons_coe, ← Multiset.singleton_add] at hz
      obtain ⟨z1, z2, rfl, h1, h2⟩ := refines_split_right hz
      obtain ⟨u1, u2, hu12, hu1, hu2'⟩ := refines_split_right hu
      obtain ⟨p, hp, hp1, hp2⟩ := splitsL_complete uL u1 u2 hu12
      have hsound := splitsL_sound uL p hp
      have hp1_2 : ∀ x ∈ p.1, 2 ≤ x := fun x hx => hu2 x (by
        rw [← Multiset.mem_coe, hsound]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
      have hp2_2 : ∀ x ∈ p.2, 2 ≤ x := fun x hx => hu2 x (by
        rw [← Multiset.mem_coe, hsound]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))
      have hprod : p.1.prod = v := by
        have e1 := refines_prod hu1
        have e2 := refines_prod h1
        rw [← hp1] at e1
        rw [Multiset.prod_coe] at e1
        rw [e1, e2, Multiset.prod_singleton]
      obtain ⟨c, hc, hcz⟩ := exists_coarseL_of_refines p.1 hp1_2 z1 (hp1 ▸ hu1)
        (fun h => hz1 (Multiset.mem_add.mpr (Or.inl h)))
      obtain ⟨g', hg', hgz⟩ := (mem_intervalL_iff vs p.2 z2 hp2_2
        (fun h => hz1 (Multiset.mem_add.mpr (Or.inr h)))).mp ⟨hp2 ▸ hu2', h2⟩
      refine ⟨c ++ g', ?_, by rw [← Multiset.coe_add, hcz, hgz]⟩
      simp only [intervalL, List.mem_flatMap]
      refine ⟨p, List.mem_dedup.mpr hp, ?_⟩
      rw [if_pos hprod]
      exact List.mem_flatMap.mpr ⟨c, List.mem_dedup.mpr hc, List.mem_map.mpr ⟨g', hg', rfl⟩⟩
    · rintro ⟨g, hg, rfl⟩
      simp only [intervalL, List.mem_flatMap] at hg
      obtain ⟨p, hp, hg⟩ := hg
      replace hp := List.mem_dedup.mp hp
      by_cases hprod : p.1.prod = v
      · rw [if_pos hprod] at hg
        obtain ⟨c, hc, hg⟩ := List.mem_flatMap.mp hg
        replace hc := List.mem_dedup.mp hc
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        have hsound := splitsL_sound uL p hp
        have hp2_2 : ∀ x ∈ p.2, 2 ≤ x := fun x hx => hu2 x (by
          rw [← Multiset.mem_coe, hsound]
          exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))
        have hg1 : 1 ∉ (g' : Multiset ℕ) := fun h => hz1 (by
          rw [← Multiset.coe_add]; exact Multiset.mem_add.mpr (Or.inr h))
        obtain ⟨r1, r2⟩ := (mem_intervalL_iff vs p.2 g' hp2_2 hg1).mpr ⟨g', hg', rfl⟩
        have hc1 := refines_of_mem_coarseL p.1 c hc
        have hcv : Refines (c : Multiset ℕ) {v} := by
          have := refines_singleton (c : Multiset ℕ)
          rwa [← refines_prod hc1, Multiset.prod_coe, hprod] at this
        refine ⟨?_, ?_⟩
        · rw [hsound, ← Multiset.coe_add]
          exact refines_add hc1 r1
        · rw [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
          exact refines_add hcv r2
      · rw [if_neg hprod] at hg
        simp at hg

/-- The closed interval `[u, v]` in the factorization poset of `N`. -/
noncomputable def closedInterval (N : ℕ) (u v : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N).filter fun z => Refines u z ∧ Refines z v

/-- A closed interval equals the set of a list `E` of sorted representatives, when every
enumerated element, once sorted, lies in `E`, and every member of `E` is enumerated. -/
theorem closedInterval_eq (N : ℕ) (uL vL : List ℕ) (E : List (List ℕ))
    (hu2 : ∀ x ∈ uL, 2 ≤ x) (hprod : uL.prod = N)
    (hE : ∀ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) ∈ E)
    (hE' : ∀ e ∈ E, (∀ x ∈ e, 2 ≤ x) ∧ ∃ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) = e) :
    closedInterval N (uL : Multiset ℕ) (vL : Multiset ℕ) =
      (E.map fun e : List ℕ => (e : Multiset ℕ)).toFinset := by
  classical
  ext z
  simp only [closedInterval, Finset.mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hz, hr⟩
    rw [mem_factorizations_iff] at hz
    have hz1 : 1 ∉ z := fun h => by have := hz.2 1 h; omega
    obtain ⟨g, hg, rfl⟩ := (mem_intervalL_iff vL uL z hu2 hz1).mp hr
    exact ⟨_, hE g hg, Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ g)⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨he2, g, hg, hge⟩ := hE' e he
    have hge' : (g : Multiset ℕ) = (e : Multiset ℕ) := by
      rw [← hge]
      exact (Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ g)).symm
    have he1 : 1 ∉ (e : Multiset ℕ) := fun h => by
      have := he2 1 (Multiset.mem_coe.mp h)
      omega
    have hr := (mem_intervalL_iff vL uL e hu2 he1).mpr ⟨g, hg, hge'⟩
    refine ⟨?_, hr⟩
    rw [mem_factorizations_iff]
    refine ⟨?_, fun t ht => he2 t (Multiset.mem_coe.mp ht)⟩
    rw [← refines_prod hr.1, Multiset.prod_coe, hprod]

/-- Counting a closed interval from a duplicate-free list of representatives. -/
theorem closedInterval_card (N : ℕ) (uL vL : List ℕ) (E : List (List ℕ))
    (hu2 : ∀ x ∈ uL, 2 ≤ x) (hprod : uL.prod = N)
    (hE : ∀ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) ∈ E)
    (hE' : ∀ e ∈ E, (∀ x ∈ e, 2 ≤ x) ∧ ∃ g ∈ intervalL uL vL, g.insertionSort (· ≤ ·) = e)
    (hnd : (E.map fun e : List ℕ => (e : Multiset ℕ)).Nodup) :
    (closedInterval N (uL : Multiset ℕ) (vL : Multiset ℕ)).card = E.length := by
  rw [closedInterval_eq N uL vL E hu2 hprod hE hE', List.toFinset_card_of_nodup hnd,
    List.length_map]

/-! ### Proposition 4.5: the closed sizes of the five integral obstruction intervals -/


set_option maxRecDepth 100000 in
/-- Shape `(4,4)`, `N = 2^4 3^4`: the interval `[0̂, a^2b^2 | a^2b^2]` of Proposition 4.5 has 43 elements (closed size). -/
theorem card_interval_44 :
    (closedInterval (2 ^ 4 * 3 ^ 4) ([2, 2, 2, 2, 3, 3, 3, 3] : List ℕ) ([36, 36] : List ℕ)).card = 43 := by
  rw [closedInterval_card (2 ^ 4 * 3 ^ 4) _ _
    [[2,2,2,2,3,3,3,3],[2,2,2,2,3,3,9],[2,2,2,2,9,9],[2,2,2,3,3,3,6],[2,2,2,3,3,18],[2,2,2,3,6,9],[2,2,2,9,18],[2,2,3,3,3,3,4],[2,2,3,3,3,12],[2,2,3,3,4,9],[2,2,3,3,6,6],[2,2,3,3,36],[2,2,3,6,18],[2,2,3,9,12],[2,2,4,9,9],[2,2,6,6,9],[2,2,9,36],[2,2,18,18],[2,3,3,3,4,6],[2,3,3,4,18],[2,3,3,6,12],[2,3,4,6,9],[2,3,6,6,6],[2,3,6,36],[2,3,12,18],[2,4,9,18],[2,6,6,18],[2,18,36],[3,3,3,3,4,4],[3,3,3,4,12],[3,3,4,4,9],[3,3,4,6,6],[3,3,4,36],[3,3,12,12],[3,4,9,12],[3,6,6,12],[3,12,36],[4,4,9,9],[4,6,6,9],[4,9,36],[6,6,6,6],[6,6,36],[36,36]]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 100000 in
/-- Shape `(4,2,2)`, `N = 2^4 3^2 5^2`: the interval `[0̂, a^2bc | a^2bc]` of Proposition 4.5 has 64 elements. -/
theorem card_interval_422 :
    (closedInterval (2 ^ 4 * 3 ^ 2 * 5 ^ 2) ([2, 2, 2, 2, 3, 3, 5, 5] : List ℕ) ([60, 60] : List ℕ)).card = 64 := by
  rw [closedInterval_card (2 ^ 4 * 3 ^ 2 * 5 ^ 2) _ _
    [[2,2,2,2,3,3,5,5],[2,2,2,2,3,5,15],[2,2,2,2,15,15],[2,2,2,3,3,5,10],[2,2,2,3,5,5,6],[2,2,2,3,5,30],[2,2,2,3,10,15],[2,2,2,5,6,15],[2,2,2,15,30],[2,2,3,3,4,5,5],[2,2,3,3,5,20],[2,2,3,3,10,10],[2,2,3,4,5,15],[2,2,3,5,5,12],[2,2,3,5,6,10],[2,2,3,5,60],[2,2,3,10,30],[2,2,3,15,20],[2,2,4,15,15],[2,2,5,5,6,6],[2,2,5,6,30],[2,2,5,12,15],[2,2,6,10,15],[2,2,15,60],[2,2,30,30],[2,3,3,4,5,10],[2,3,3,10,20],[2,3,4,5,5,6],[2,3,4,5,30],[2,3,4,10,15],[2,3,5,6,20],[2,3,5,10,12],[2,3,6,10,10],[2,3,10,60],[2,3,20,30],[2,4,5,6,15],[2,4,15,30],[2,5,5,6,12],[2,5,6,6,10],[2,5,6,60],[2,5,12,30],[2,6,10,30],[2,30,60],[3,3,4,4,5,5],[3,3,4,5,20],[3,3,20,20],[3,4,4,5,15],[3,4,5,5,12],[3,4,5,6,10],[3,4,5,60],[3,4,15,20],[3,5,12,20],[3,6,10,20],[3,20,60],[4,4,15,15],[4,5,12,15],[4,6,10,15],[4,15,60],[5,5,12,12],[5,6,10,12],[5,12,60],[6,6,10,10],[6,10,60],[60,60]]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 100000 in
/-- Shape `(2,2,2,2)`, `N = 2^2 3^2 5^2 7^2`: the interval `[0̂, abcd | abcd]` of Proposition 4.5 has 117 elements. -/
theorem card_interval_2222 :
    (closedInterval (2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2) ([2, 2, 3, 3, 5, 5, 7, 7] : List ℕ) ([210, 210] : List ℕ)).card = 117 := by
  rw [closedInterval_card (2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2) _ _
    [[2,2,3,3,5,5,7,7],[2,2,3,3,5,7,35],[2,2,3,3,35,35],[2,2,3,5,5,7,21],[2,2,3,5,7,7,15],[2,2,3,5,7,105],[2,2,3,5,21,35],[2,2,3,7,15,35],[2,2,3,35,105],[2,2,5,5,21,21],[2,2,5,7,15,21],[2,2,5,21,105],[2,2,7,7,15,15],[2,2,7,15,105],[2,2,105,105],[2,3,3,5,5,7,14],[2,3,3,5,7,7,10],[2,3,3,5,7,70],[2,3,3,5,14,35],[2,3,3,7,10,35],[2,3,3,35,70],[2,3,5,5,6,7,7],[2,3,5,5,7,42],[2,3,5,5,14,21],[2,3,5,6,7,35],[2,3,5,7,7,30],[2,3,5,7,10,21],[2,3,5,7,14,15],[2,3,5,7,210],[2,3,5,14,105],[2,3,5,21,70],[2,3,5,35,42],[2,3,6,35,35],[2,3,7,7,10,15],[2,3,7,10,105],[2,3,7,15,70],[2,3,7,30,35],[2,3,10,21,35],[2,3,14,15,35],[2,3,35,210],[2,3,70,105],[2,5,5,6,7,21],[2,5,5,21,42],[2,5,6,7,7,15],[2,5,6,7,105],[2,5,6,21,35],[2,5,7,15,42],[2,5,7,21,30],[2,5,10,21,21],[2,5,14,15,21],[2,5,21,210],[2,5,42,105],[2,6,7,15,35],[2,6,35,105],[2,7,7,15,30],[2,7,10,15,21],[2,7,14,15,15],[2,7,15,210],[2,7,30,105],[2,10,21,105],[2,14,15,105],[2,105,210],[3,3,5,5,14,14],[3,3,5,7,10,14],[3,3,5,14,70],[3,3,7,7,10,10],[3,3,7,10,70],[3,3,70,70],[3,5,5,6,7,14],[3,5,5,14,42],[3,5,6,7,7,10],[3,5,6,7,70],[3,5,6,14,35],[3,5,7,10,42],[3,5,7,14,30],[3,5,10,14,21],[3,5,14,14,15],[3,5,14,210],[3,5,42,70],[3,6,7,10,35],[3,6,35,70],[3,7,7,10,30],[3,7,10,10,21],[3,7,10,14,15],[3,7,10,210],[3,7,30,70],[3,10,21,70],[3,14,15,70],[3,70,210],[5,5,6,6,7,7],[5,5,6,7,42],[5,5,42,42],[5,6,6,7,35],[5,6,7,7,30],[5,6,7,10,21],[5,6,7,14,15],[5,6,7,210],[5,6,35,42],[5,7,30,42],[5,10,21,42],[5,14,15,42],[5,42,210],[6,6,35,35],[6,7,30,35],[6,10,21,35],[6,14,15,35],[6,35,210],[7,7,30,30],[7,10,21,30],[7,14,15,30],[7,30,210],[10,10,21,21],[10,14,15,21],[10,21,210],[14,14,15,15],[14,15,210],[210,210]]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 100000 in
/-- Shape `(8,2)`, `N = 2^8 3^2`: the interval `[a|a|a|a|a^2|a^2|b|b, a^4b | a^4b]` of Proposition 4.5 has 57 elements. -/
theorem card_interval_82 :
    (closedInterval (2 ^ 8 * 3 ^ 2) ([2, 2, 2, 2, 4, 4, 3, 3] : List ℕ) ([48, 48] : List ℕ)).card = 57 := by
  rw [closedInterval_card (2 ^ 8 * 3 ^ 2) _ _
    [[2,2,2,2,3,3,4,4],[2,2,2,2,3,3,16],[2,2,2,2,3,4,12],[2,2,2,2,3,48],[2,2,2,2,12,12],[2,2,2,3,3,4,8],[2,2,2,3,4,4,6],[2,2,2,3,4,24],[2,2,2,3,6,16],[2,2,2,3,8,12],[2,2,2,4,6,12],[2,2,2,6,48],[2,2,2,12,24],[2,2,3,3,4,4,4],[2,2,3,3,4,16],[2,2,3,3,8,8],[2,2,3,4,4,12],[2,2,3,4,6,8],[2,2,3,4,48],[2,2,3,8,24],[2,2,3,12,16],[2,2,4,4,6,6],[2,2,4,6,24],[2,2,4,12,12],[2,2,6,8,12],[2,2,12,48],[2,2,24,24],[2,3,3,4,4,8],[2,3,3,8,16],[2,3,4,4,4,6],[2,3,4,4,24],[2,3,4,6,16],[2,3,4,8,12],[2,3,6,8,8],[2,3,8,48],[2,3,16,24],[2,4,4,6,12],[2,4,6,6,8],[2,4,6,48],[2,4,12,24],[2,6,8,24],[2,24,48],[3,3,4,4,4,4],[3,3,4,4,16],[3,3,16,16],[3,4,4,4,12],[3,4,4,6,8],[3,4,4,48],[3,4,12,16],[3,6,8,16],[3,16,48],[4,4,12,12],[4,6,8,12],[4,12,48],[6,6,8,8],[6,8,48],[48,48]]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 100000 in
/-- Shape `(15)`, `N = 2^15` (a block of size `k` is the factor `2^k`): the interval `[1|1|1|2|2|2|3|3, 7|8]` of Proposition 4.5 has 77 elements. -/
theorem card_interval_15 :
    (closedInterval (2 ^ 15) ([2, 2, 2, 4, 4, 4, 8, 8] : List ℕ) ([128, 256] : List ℕ)).card = 77 := by
  rw [closedInterval_card (2 ^ 15) _ _
    [[2,2,2,4,4,4,8,8],[2,2,2,4,4,4,64],[2,2,2,4,4,8,32],[2,2,2,4,4,256],[2,2,2,4,8,8,16],[2,2,2,4,8,128],[2,2,2,4,16,64],[2,2,2,4,32,32],[2,2,2,8,8,64],[2,2,2,8,16,32],[2,2,2,16,256],[2,2,2,32,128],[2,2,2,64,64],[2,2,4,4,4,8,16],[2,2,4,4,4,128],[2,2,4,4,8,8,8],[2,2,4,4,8,64],[2,2,4,4,16,32],[2,2,4,8,8,32],[2,2,4,8,16,16],[2,2,4,8,256],[2,2,4,16,128],[2,2,4,32,64],[2,2,8,8,8,16],[2,2,8,8,128],[2,2,8,16,64],[2,2,8,32,32],[2,2,16,16,32],[2,2,32,256],[2,2,64,128],[2,4,4,4,4,8,8],[2,4,4,4,4,64],[2,4,4,4,8,32],[2,4,4,4,16,16],[2,4,4,4,256],[2,4,4,8,8,16],[2,4,4,8,128],[2,4,4,16,64],[2,4,4,32,32],[2,4,8,8,8,8],[2,4,8,8,64],[2,4,8,16,32],[2,4,16,16,16],[2,4,16,256],[2,4,32,128],[2,4,64,64],[2,8,8,8,32],[2,8,8,16,16],[2,8,8,256],[2,8,16,128],[2,8,32,64],[2,16,16,64],[2,64,256],[2,128,128],[4,4,4,4,8,16],[4,4,4,4,128],[4,4,4,8,8,8],[4,4,4,8,64],[4,4,4,16,32],[4,4,8,8,32],[4,4,8,16,16],[4,4,8,256],[4,4,16,128],[4,4,32,64],[4,8,8,8,16],[4,8,8,128],[4,8,16,64],[4,8,32,32],[4,16,16,32],[4,32,256],[4,64,128],[8,8,16,32],[8,16,16,16],[8,16,256],[8,32,128],[16,16,128],[128,256]]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

end OMA.S_oeis_a369713

/-! ## Proposition 3.1: the two false replacements for (8)

In `V_(n)` (one colour) we use `N = 2^n`, a block of size `k` being the factor `2^k`; in
`V_(2,2,1)` the colours are `a = 2`, `b = 3`, `x = 5`, so `N = 2^2 3^2 5 = 180`. -/

namespace OMA.S_oeis_a369713

/-- The lower interval below `v` in the factorization poset of `N`. -/
noncomputable def lowerInterval (N : ℕ) (v : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N).filter fun z => Refines z v

/-- The upper interval above `u` in the factorization poset of `N`. -/
noncomputable def upperInterval (N : ℕ) (u : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations N).filter fun z => Refines u z

/-- Below `v`, the lower interval is the closed interval from the bottom (all prime factors). -/
theorem lowerInterval_eq_closedInterval (N : ℕ) (uL : List ℕ) (v : Multiset ℕ)
    (hu : (uL : Multiset ℕ) = (N.primeFactorsList : Multiset ℕ)) :
    lowerInterval N v = closedInterval N (uL : Multiset ℕ) v := by
  classical
  ext z
  simp only [lowerInterval, closedInterval, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hr⟩
    refine ⟨hz, ?_, hr⟩
    have h := primeFactorsList_refines (factorization_factors hz)
    rwa [factorization_prod hz, ← hu] at h
  · rintro ⟨hz, -, hr⟩
    exact ⟨hz, hr⟩

/-- Above `u`, the upper interval is the closed interval up to the top `{N}`. -/
theorem upperInterval_eq_closedInterval (N : ℕ) (u : Multiset ℕ) :
    upperInterval N u = closedInterval N u {N} := by
  classical
  ext z
  simp only [upperInterval, closedInterval, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hr⟩
    refine ⟨hz, hr, ?_⟩
    have h := refines_singleton z
    rwa [factorization_prod hz] at h
  · rintro ⟨hz, hr, -⟩
    exact ⟨hz, hr⟩

/-- In `V_(4)` (`N = 2^4`), the elements below `2|2` are exactly `1|1|1|1`, `2|1|1` and
`2|2`. Together with `card_V2_prod_V2` this is the paper's counterexample to
"lower intervals are products of the partition posets of their upper blocks". -/
theorem lowerInterval_below_2_2 :
    lowerInterval (2 ^ 4) ({4, 4} : Multiset ℕ) =
      {({2, 2, 2, 2} : Multiset ℕ), ({4, 2, 2} : Multiset ℕ), ({4, 4} : Multiset ℕ)} := by
  have h1 := lowerInterval_eq_closedInterval (2 ^ 4) [2, 2, 2, 2] ({4, 4} : Multiset ℕ)
    (by rw [Nat.prime_two.primeFactorsList_pow]; rfl)
  rw [show ({4, 4} : Multiset ℕ) = (([4, 4] : List ℕ) : Multiset ℕ) from rfl] at h1 ⊢
  rw [h1, closedInterval_eq (2 ^ 4) _ _ [[2,2,2,2],[2,2,4],[4,4]] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)]
  decide

/-- `V_(2)` has two elements (`1|1` and `2`), so the proposed product `V_(2) × V_(2)` has four
elements, while the lower interval below `2|2` in `V_(4)` has three. -/
theorem card_V2_prod_V2 :
    (factorizations (2 ^ 2) ×ˢ factorizations (2 ^ 2)).card = 4 ∧
      (lowerInterval (2 ^ 4) ({4, 4} : Multiset ℕ)).card = 3 := by
  refine ⟨?_, by rw [lowerInterval_below_2_2]; decide⟩
  rw [Finset.card_product]
  have : factorizations (2 ^ 2) = {({2, 2} : Multiset ℕ), ({4} : Multiset ℕ)} := by
    decide +kernel
  rw [this]
  decide

/-- The upper interval above `a|b|ab|x` in `V_(2,2,1)` (`N = 180`) has fourteen elements:
the paper's counterexample to "an upper interval depends only on multiplicities of its block
types" (four independent types would give `Π_4`, with fifteen; see `card_upper_squarefree`). -/
theorem card_upper_ab_ab_x :
    (upperInterval (2 ^ 2 * 3 ^ 2 * 5) ({2, 3, 6, 5} : Multiset ℕ)).card = 14 := by
  rw [upperInterval_eq_closedInterval,
    show ({2, 3, 6, 5} : Multiset ℕ) = (([2, 3, 6, 5] : List ℕ) : Multiset ℕ) from rfl,
    show ({2 ^ 2 * 3 ^ 2 * 5} : Multiset ℕ) = (([180] : List ℕ) : Multiset ℕ) from rfl, closedInterval_card _ _ _ [[2,3,5,6],[2,3,30],[2,5,18],[2,6,15],[2,90],[3,5,12],[3,6,10],[3,60],[5,6,6],[5,36],[6,30],[10,18],[12,15],[180]] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

/-- Four independent block types: the upper interval above `a|b|c|d` in `V_(1,1,1,1)`
(`N = 2·3·5·7`), i.e. `Π_4`, has fifteen elements. -/
theorem card_upper_squarefree :
    (upperInterval (2 * 3 * 5 * 7) ({2, 3, 5, 7} : Multiset ℕ)).card = 15 := by
  rw [upperInterval_eq_closedInterval,
    show ({2, 3, 5, 7} : Multiset ℕ) = (([2, 3, 5, 7] : List ℕ) : Multiset ℕ) from rfl,
    show ({2 * 3 * 5 * 7} : Multiset ℕ) = (([210] : List ℕ) : Multiset ℕ) from rfl, closedInterval_card _ _ _ [[2,3,5,7],[2,3,35],[2,5,21],[2,7,15],[2,105],[3,5,14],[3,7,10],[3,70],[5,6,7],[5,42],[6,35],[7,30],[10,21],[14,15],[210]] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

/-- The fifteen groupings of the four labelled initial blocks `a, b, ab, x` (`coarseL` lists
one coarsening for each set partition of the positions) give fourteen distinct vector multisets:
exactly the two groupings `{a,b}|{ab,x}` and `{a,b,x}|{ab}` give the same multiset `ab|abx`
(`= 6|30`), and every other value is produced once. -/
theorem groupings_ab_ab_x :
    (coarseL [2, 3, 6, 5]).length = 15 ∧
      ([2 * 3, 6 * 5] : Multiset ℕ) = ([2 * 3 * 5, 6] : Multiset ℕ) ∧
      ∀ c ∈ coarseL [2, 3, 6, 5],
        ((coarseL [2, 3, 6, 5]).filter fun d => decide ((d : Multiset ℕ) = c)).length =
          if (c : Multiset ℕ) = {6, 30} then 2 else 1 := by
  decide +kernel

/-- The interval (30) for `(9,2)`, closed: twelve hexagon elements and the two endpoints. -/
theorem card_closedInterval92 :
    (closedInterval N92 (u92L : Multiset ℕ) (v92L : Multiset ℕ)).card = 14 := by
  rw [closedInterval_card N92 _ _ [[2,3,4,4,6,8],[2,3,4,8,24],[2,3,6,8,16],[2,4,4,6,24],[2,4,6,8,12],[2,6,16,24],[2,8,12,24],[3,4,4,6,16],[3,4,4,8,12],[3,4,16,24],[3,8,12,16],[4,4,12,24],[4,6,12,16],[12,16,24]] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

/-! ## The remark after Corollary 7.1: `2|1^{n-2}` is the minimum of the proper part of `V_(n)` -/

private theorem eq_two_pow_of_dvd {a n : ℕ} (h : a ∣ 2 ^ n) : ∃ k ≤ n, a = 2 ^ k :=
  (Nat.dvd_prime_pow Nat.prime_two).mp h

/-- For `n ≥ 3`, in `V_(n)` (`N = 2^n`), the element `2|1^{n-2}` (`= 4 · 2^{n-2}`) refines every
element other than the bottom `1^n`; it is itself neither the bottom nor the top. -/
theorem cone_apex (n : ℕ) (hn : 3 ≤ n) :
    (4 ::ₘ Multiset.replicate (n - 2) 2) ∈ factorizations (2 ^ n) ∧
      (4 ::ₘ Multiset.replicate (n - 2) 2) ≠ Multiset.replicate n 2 ∧
      (4 ::ₘ Multiset.replicate (n - 2) 2) ≠ {2 ^ n} ∧
      ∀ z ∈ factorizations (2 ^ n), z ≠ Multiset.replicate n 2 →
        Refines (4 ::ₘ Multiset.replicate (n - 2) 2) z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_factorizations_iff]
    refine ⟨?_, fun t ht => ?_⟩
    · rw [Multiset.prod_cons, Multiset.prod_replicate]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    · rcases Multiset.mem_cons.mp ht with rfl | ht
      · norm_num
      · rw [Multiset.eq_of_mem_replicate ht]
  · intro h
    have : (4 : ℕ) ∈ Multiset.replicate n 2 := by rw [← h]; exact Multiset.mem_cons_self _ _
    have := Multiset.eq_of_mem_replicate this
    omega
  · intro h
    have := congrArg Multiset.card h
    simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton] at this
    omega
  · intro z hz hne
    have hprod := factorization_prod hz
    have h2 := factorization_factors hz
    -- some factor is not 2
    have hex : ∃ a ∈ z, a ≠ 2 := by
      by_contra hall
      push Not at hall
      have hrep : z = Multiset.replicate (Multiset.card z) 2 := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      apply hne
      rw [hrep] at hprod ⊢
      rw [Multiset.prod_replicate] at hprod
      rw [Nat.pow_right_injective le_rfl hprod]
    obtain ⟨a, ha, ha2⟩ := hex
    obtain ⟨z', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.prod_cons] at hprod
    obtain ⟨k, hk, rfl⟩ := eq_two_pow_of_dvd (Dvd.intro _ hprod)
    obtain ⟨j, hj, hj'⟩ := eq_two_pow_of_dvd (Dvd.intro_left _ hprod)
    have hk2 : 2 ≤ k := by
      have := h2 (2 ^ k) (Multiset.mem_cons_self _ _)
      rcases k with _ | _ | k
      · simp at this
      · simp at ha2
      · omega
    rw [hj', ← pow_add] at hprod
    have hkj : k + j = n := Nat.pow_right_injective le_rfl hprod
    have hz' : ∀ b ∈ z', 2 ≤ b := fun b hb => h2 b (Multiset.mem_cons_of_mem hb)
    have r2 : Refines (Multiset.replicate j 2) z' := by
      have h := primeFactorsList_refines hz'
      rwa [hj', Nat.prime_two.primeFactorsList_pow, Multiset.coe_replicate] at h
    have r1 : Refines (4 ::ₘ Multiset.replicate (k - 2) 2) {2 ^ k} := by
      have h := refines_singleton (4 ::ₘ Multiset.replicate (k - 2) 2)
      rwa [Multiset.prod_cons, Multiset.prod_replicate,
        show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega] at h
    have h := refines_add r1 r2
    rwa [Multiset.cons_add, ← Multiset.replicate_add, show k - 2 + j = n - 2 by omega,
      ← Multiset.singleton_add] at h

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

/-! ## Shape conditions of Theorems A, B, C (combinatorics of shapes only)

A shape is a finite decreasing list of positive integers. The statements in this section are
only about the *combinatorial conditions on shapes* that appear in Theorems A, B and C of the
paper; the Cohen–Macaulay, homotopy-CM, shellability and CL-shellability properties themselves
are not defined here, and nothing here proves anything about them. -/

/-- A shape: a decreasing (non-increasing) list of positive integers. -/
def IsShape (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

instance (l : List ℕ) : Decidable (IsShape l) := by
  unfold IsShape
  infer_instance

/-- The core `c(λ)`: delete all parts equal to one. -/
def core (l : List ℕ) : List ℕ := l.filter (· ≠ 1)

/-- Containment `μ ≼ λ`: coordinatewise `≤` after padding with zeros. (Shapes are already
sorted, so "after sorting" is automatic for shapes.) Not dominance order. -/
def Contained : List ℕ → List ℕ → Prop
  | [], _ => True
  | a :: m, [] => a = 0 ∧ Contained m []
  | a :: m, b :: l => a ≤ b ∧ Contained m l

instance decContained : ∀ m l : List ℕ, Decidable (Contained m l)
  | [], _ => isTrue trivial
  | a :: m, [] =>
    have := decContained m []
    inferInstanceAs (Decidable (a = 0 ∧ Contained m []))
  | a :: m, b :: l =>
    have := decContained m l
    inferInstanceAs (Decidable (a ≤ b ∧ Contained m l))

theorem contained_iff_getD : ∀ (m l : List ℕ),
    Contained m l ↔ ∀ i, m.getD i 0 ≤ l.getD i 0
  | [], l => by simp [Contained]
  | a :: m, [] => by
    rw [Contained, contained_iff_getD m []]
    constructor
    · rintro ⟨rfl, h⟩ i
      cases i with
      | zero => simp
      | succ i => simpa using h i
    · intro h
      refine ⟨by simpa using h 0, fun i => by simpa using h (i + 1)⟩
  | a :: m, b :: l => by
    rw [Contained, contained_iff_getD m l]
    constructor
    · rintro ⟨h0, h⟩ i
      cases i with
      | zero => simpa using h0
      | succ i => simpa using h i
    · intro h
      exact ⟨by simpa using h 0, fun i => by simpa using h (i + 1)⟩

theorem contained_refl (l : List ℕ) : Contained l l :=
  (contained_iff_getD l l).mpr fun _ => le_rfl

theorem contained_trans {a b c : List ℕ} (h1 : Contained a b) (h2 : Contained b c) :
    Contained a c := by
  rw [contained_iff_getD] at *
  exact fun i => (h1 i).trans (h2 i)

theorem getD_eq_of_contained_antisymm {a b : List ℕ} (h1 : Contained a b) (h2 : Contained b a)
    (i : ℕ) : a.getD i 0 = b.getD i 0 := by
  rw [contained_iff_getD] at *
  exact le_antisymm (h1 i) (h2 i)

/-- On shapes (positive parts), containment is antisymmetric. -/
theorem contained_antisymm : ∀ {a b : List ℕ}, (∀ x ∈ a, 0 < x) → (∀ x ∈ b, 0 < x) →
    Contained a b → Contained b a → a = b
  | [], [], _, _, _, _ => rfl
  | [], y :: b, _, hb, _, h2 => by
    have := h2.1
    have := hb y (by simp)
    omega
  | x :: a, [], ha, _, h1, _ => by
    have := h1.1
    have := ha x (by simp)
    omega
  | x :: a, y :: b, ha, hb, h1, h2 => by
    have e := contained_antisymm (fun z hz => ha z (by simp [hz]))
      (fun z hz => hb z (by simp [hz])) h1.2 h2.2
    rw [le_antisymm h1.1 h2.1, e]

theorem core_isShape {l : List ℕ} (h : IsShape l) : IsShape (core l) ∧ ∀ x ∈ core l, 2 ≤ x := by
  refine ⟨⟨h.1.filter _, fun x hx => h.2 x (List.mem_filter.mp hx).1⟩, fun x hx => ?_⟩
  have h1 := List.mem_filter.mp hx
  have := h.2 x h1.1
  have : x ≠ 1 := by simpa using h1.2
  omega

/-- For a shape `λ` and a list `μ` with all parts at least two, `μ ≼ λ` iff `μ ≼ c(λ)`. -/
theorem contained_core_iff : ∀ (l m : List ℕ), IsShape l → (∀ x ∈ m, 2 ≤ x) →
    (Contained m l ↔ Contained m (core l))
  | [], m, _, _ => by simp [core]
  | a :: t, m, hl, hm => by
    have ht : IsShape t := ⟨(List.pairwise_cons.mp hl.1).2, fun x hx => hl.2 x (by simp [hx])⟩
    by_cases ha : a = 1
    · subst ha
      have hct : core t = [] := by
        rw [core, List.filter_eq_nil_iff]
        intro x hx
        have h1 := (List.pairwise_cons.mp hl.1).1 x hx
        have h2 := hl.2 x (by simp [hx])
        simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, Decidable.not_not]
        omega
      have hc : core (1 :: t) = [] := by simpa [core] using hct
      rw [hc]
      cases m with
      | nil => simp [Contained]
      | cons b m =>
        have := hm b (by simp)
        simp only [Contained]
        omega
    · have hc : core (a :: t) = a :: core t := by simp [core, ha]
      rw [hc]
      cases m with
      | nil => simp [Contained]
      | cons b m =>
        simp only [Contained]
        rw [contained_core_iff t m ht (fun x hx => hm x (by simp [hx]))]

/-! ### Theorem A: the shape conditions (4) and (5) -/

/-- The five obstructions (1) of Theorem A. -/
def obstructionsA : List (List ℕ) := [[15], [8, 2], [4, 4], [4, 2, 2], [2, 2, 2, 2]]

/-- The three positive maxima (14), (7,3), (3,3,3) of Theorem A (4). -/
def maximaA : List (List ℕ) := [[14], [7, 3], [3, 3, 3]]

/-- Condition (4) of Theorem A, as a condition on shapes: the core is contained in one of
(14), (7,3), (3,3,3) (the empty core is contained in each). -/
def ShapeCondA4 (l : List ℕ) : Prop := ∃ m ∈ maximaA, Contained (core l) m

/-- Condition (5) of Theorem A, as a condition on shapes: the shape contains none of (1). -/
def ShapeCondA5 (l : List ℕ) : Prop := ∀ m ∈ obstructionsA, ¬ Contained m l

instance (l : List ℕ) : Decidable (ShapeCondA4 l) := by unfold ShapeCondA4; infer_instance
instance (l : List ℕ) : Decidable (ShapeCondA5 l) := by unfold ShapeCondA5; infer_instance

/-- The case analysis behind the shape conditions: a descending list with all parts at least
two, split by its length (0, 1, 2, 3, at least 4). -/
private theorem core_cases {c : List ℕ} (hc : IsShape c) (h2 : ∀ x ∈ c, 2 ≤ x) :
    c = [] ∨ (∃ x0, c = [x0] ∧ 2 ≤ x0) ∨ (∃ x0 x1, c = [x0, x1] ∧ 2 ≤ x1 ∧ x1 ≤ x0) ∨
      (∃ x0 x1 x2, c = [x0, x1, x2] ∧ 2 ≤ x2 ∧ x2 ≤ x1 ∧ x1 ≤ x0) ∨
      (∃ x0 x1 x2 x3 r, c = x0 :: x1 :: x2 :: x3 :: r ∧ 2 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧
        x1 ≤ x0 ∧ ∀ y ∈ r, 2 ≤ y ∧ y ≤ x0) := by
  rcases c with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, r⟩⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨x0, rfl, h2 x0 (by simp)⟩)
  · have := hc.1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at this
    exact Or.inr (Or.inr (Or.inl ⟨x0, x1, rfl, h2 x1 (by simp), this.1 x1 (by simp)⟩))
  · have := hc.1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at this
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x0, x1, x2, rfl, h2 x2 (by simp),
      this.2.1 x2 (by simp), this.1 x1 (by simp)⟩)))
  · have := hc.1
    simp only [List.pairwise_cons, List.mem_cons] at this
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨x0, x1, x2, x3, r, rfl, h2 x3 (by simp),
      this.2.2.1 x3 (by simp), this.2.1 x2 (by simp), this.1 x1 (by simp), fun y hy =>
        ⟨h2 y (by simp [hy]), this.1 y (by simp [hy])⟩⟩)))

/-- Theorem A, (4) ⇔ (5), as a statement about shapes only (the case analysis of §4.5):
the core of a shape is contained in one of (14), (7,3), (3,3,3) iff the shape contains none of
(15), (8,2), (4,4), (4,2,2), (2,2,2,2). This is not the topological classification itself. -/
theorem shapeCondA4_iff_shapeCondA5 (l : List ℕ) (hl : IsShape l) :
    ShapeCondA4 l ↔ ShapeCondA5 l := by
  have e : ShapeCondA5 l ↔ ∀ m ∈ obstructionsA, ¬ Contained m (core l) := by
    unfold ShapeCondA5
    refine forall₂_congr fun m hm => not_congr (contained_core_iff l m hl ?_)
    simp only [obstructionsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [e]
  obtain ⟨hc, h2⟩ := core_isShape hl
  unfold ShapeCondA4
  simp only [maximaA, obstructionsA, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq]
  rcases core_cases hc h2 with h | ⟨x0, h, _⟩ | ⟨x0, x1, h, _⟩ | ⟨x0, x1, x2, h, _⟩ |
      ⟨x0, x1, x2, x3, r, h, _⟩ <;>
    rw [h] <;> simp only [Contained, and_true] <;> constructor <;> intro hh <;> first | omega | simp

/-! ### Theorem B: the shape conditions (2) and (3) -/

/-- The six obstructions (2) of Theorem B. -/
def obstructionsB : List (List ℕ) :=
  [[15], [9, 2], [5, 4], [5, 2, 2], [4, 3, 2], [3, 2, 2, 2]]

/-- The five finite positive maxima (3) of Theorem B. -/
def maximaB : List (List ℕ) := [[14], [8, 3], [3, 3, 3], [4, 4], [4, 2, 2]]

/-- Condition (2) of Theorem B, as a condition on shapes: the shape contains none of (2). -/
def ShapeCondB2 (l : List ℕ) : Prop := ∀ m ∈ obstructionsB, ¬ Contained m l

/-- Condition (3) of Theorem B, as a condition on shapes: the core is contained in one of
(14), (8,3), (3,3,3), (4,4), (4,2,2), or is an all-twos shape `(2^m)` (the empty core
included). -/
def ShapeCondB3 (l : List ℕ) : Prop :=
  (∃ m ∈ maximaB, Contained (core l) m) ∨ ∀ x ∈ core l, x = 2

instance (l : List ℕ) : Decidable (ShapeCondB2 l) := by unfold ShapeCondB2; infer_instance
instance (l : List ℕ) : Decidable (ShapeCondB3 l) := by unfold ShapeCondB3; infer_instance

/-- The same case split, with the parts written as offsets so that all parts are visibly at
least two and decreasing. -/
private theorem core_cases' {c : List ℕ} (hc : IsShape c) (h2 : ∀ x ∈ c, 2 ≤ x) :
    c = [] ∨ (∃ a, c = [a + 2]) ∨ (∃ a b, c = [a + b + 2, b + 2]) ∨
      (∃ a b d, c = [a + b + d + 2, b + d + 2, d + 2]) ∨
      (∃ a b d e r, c = (a + b + d + e + 2) :: (b + d + e + 2) :: (d + e + 2) :: (e + 2) :: r ∧
        ∀ y ∈ r, 2 ≤ y ∧ y ≤ a + b + d + e + 2) := by
  rcases core_cases hc h2 with h | ⟨x0, h, h0⟩ | ⟨x0, x1, h, h1, h0⟩ |
      ⟨x0, x1, x2, h, h2', h1, h0⟩ | ⟨x0, x1, x2, x3, r, h, h3, h2', h1, h0, hr⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨x0 - 2, by rw [h]; congr 2; omega⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨x0 - x1, x1 - 2, ?_⟩))
    rw [h]
    simp only [List.cons.injEq, and_true]
    omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x0 - x1, x1 - x2, x2 - 2, ?_⟩)))
    rw [h]
    simp only [List.cons.injEq, and_true]
    omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨x0 - x1, x1 - x2, x2 - x3, x3 - 2, r, ?_, ?_⟩)))
    · rw [h]
      simp only [List.cons.injEq, and_true]
      omega
    · intro y hy
      have := hr y hy
      omega

/-- Theorem B, (2) ⇔ (3) ("Equivalently, its core is contained in one of (3) or is an
arbitrary all-twos shape"), as a statement about shapes only (the case analysis of §5.6).
This is not the topological classification itself. -/
theorem shapeCondB2_iff_shapeCondB3 (l : List ℕ) (hl : IsShape l) :
    ShapeCondB2 l ↔ ShapeCondB3 l := by
  have e : ShapeCondB2 l ↔ ∀ m ∈ obstructionsB, ¬ Contained m (core l) := by
    unfold ShapeCondB2
    refine forall₂_congr fun m hm => not_congr (contained_core_iff l m hl ?_)
    simp only [obstructionsB, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [e]
  obtain ⟨hc, h2⟩ := core_isShape hl
  unfold ShapeCondB3
  simp only [maximaB, obstructionsB, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq]
  rcases core_cases' hc h2 with h | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, b, d, h⟩ | ⟨a, b, d, e, r, h, hr⟩
  · rw [h]; simp [Contained]
  · rw [h]; simp [Contained]; omega
  · rw [h]; simp [Contained]; omega
  · rw [h]; simp [Contained]; omega
  · have key : (∀ y ∈ (a + b + d + e + 2) :: (b + d + e + 2) :: (d + e + 2) :: (e + 2) :: r,
        y = 2) ↔ a + b + d + e = 0 := by
      constructor
      · intro hy
        have := hy (a + b + d + e + 2) (by simp)
        omega
      · intro h0 y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | rfl | rfl | hy
        · omega
        · omega
        · omega
        · omega
        · have := hr y hy
          omega
    rw [h, key]
    simp [Contained]
    omega

/-! ### Theorem C: the CL condition (4) -/

/-- The three maxima (14), (7,3), (3,3,2) of the CL condition (4) in Theorem C. -/
def maximaCL : List (List ℕ) := [[14], [7, 3], [3, 3, 2]]

/-- Condition (4) of Theorem C, as a condition on shapes: `c(λ) ≼ (14), (7,3)` or `(3,3,2)`. -/
def ShapeCondCL (l : List ℕ) : Prop := ∃ m ∈ maximaCL, Contained (core l) m

instance (l : List ℕ) : Decidable (ShapeCondCL l) := by unfold ShapeCondCL; infer_instance

/-- "Thus precisely the shapes `(3,3,3,1^k)` are shellable but not CL-shellable among the
integral CM shapes", as a statement about the shape conditions only: a shape satisfies the
condition of Theorem A but not the CL condition (4) iff its core is `(3,3,3)`. -/
theorem shapeCondA4_and_not_CL_iff (l : List ℕ) (hl : IsShape l) :
    ShapeCondA4 l ∧ ¬ ShapeCondCL l ↔ core l = [3, 3, 3] := by
  obtain ⟨hc, h2⟩ := core_isShape hl
  unfold ShapeCondA4 ShapeCondCL
  simp only [maximaA, maximaCL, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  rcases core_cases hc h2 with h | ⟨x0, h, _⟩ | ⟨x0, x1, h, _⟩ | ⟨x0, x1, x2, h, _⟩ |
      ⟨x0, x1, x2, x3, r, h, _⟩ <;>
    rw [h] <;> simp only [Contained, and_true, List.cons.injEq, and_false,
      List.nil_eq, List.cons_ne_nil] <;> constructor <;> intro hh <;>
      first | omega | simp_all

/-! ### Containment-minimality of the obstructions -/

private theorem antichainA : ∀ a ∈ obstructionsA, ∀ b ∈ obstructionsA, Contained a b → a = b := by
  decide

private theorem antichainB : ∀ a ∈ obstructionsB, ∀ b ∈ obstructionsB, Contained a b → a = b := by
  decide

/-- "The five obstructions are containment-minimal": each fails (5), and every shape properly
contained in one of them satisfies (5). -/
theorem obstructionsA_minimal : ∀ m ∈ obstructionsA, ¬ ShapeCondA5 m ∧
    ∀ l, IsShape l → Contained l m → l ≠ m → ShapeCondA5 l := by
  intro m hm
  have hpos : ∀ x ∈ m, 0 < x := by
    simp only [obstructionsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun h => h m hm (contained_refl m), fun l hl hlm hne r hr hrl => hne ?_⟩
  have := antichainA r hr m hm (contained_trans hrl hlm)
  subst this
  exact contained_antisymm hl.2 hpos hlm hrl

/-- The six obstructions of Theorem B are containment-minimal in the same sense. -/
theorem obstructionsB_minimal : ∀ m ∈ obstructionsB, ¬ ShapeCondB2 m ∧
    ∀ l, IsShape l → Contained l m → l ≠ m → ShapeCondB2 l := by
  intro m hm
  have hpos : ∀ x ∈ m, 0 < x := by
    simp only [obstructionsB, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun h => h m hm (contained_refl m), fun l hl hlm hne r hr hrl => hne ?_⟩
  have := antichainB r hr m hm (contained_trans hrl hlm)
  subst this
  exact contained_antisymm hl.2 hpos hlm hrl

/-! ### All shapes of a given mass, and the table of §7 -/

/-- `shapesAux f m b`: the shapes of mass `m` with all parts at most `b` (fuel `f ≥ m`). -/
def shapesAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, m, _ => if m = 0 then [[]] else []
  | f + 1, m, b => if m = 0 then [[]] else
      (List.range (min b m)).flatMap fun j =>
        (shapesAux f (m - (j + 1)) (j + 1)).map fun t => (j + 1) :: t

/-- All shapes of mass `m`. -/
def shapesOfMass (m : ℕ) : List (List ℕ) := shapesAux m m m

private theorem nil_iff_sum_zero {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) : l.sum = 0 ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons a t =>
      have := hl a (by simp)
      simp at h
      omega
  · rintro rfl
    rfl

theorem mem_shapesAux : ∀ (f m b : ℕ) (l : List ℕ), m ≤ f →
    (l ∈ shapesAux f m b ↔ IsShape l ∧ (∀ x ∈ l, x ≤ b) ∧ l.sum = m)
  | 0, m, b, l, hm => by
    have : m = 0 := by omega
    subst this
    simp only [shapesAux, if_true, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp, rfl⟩
    · rintro ⟨hs, -, h0⟩
      exact (nil_iff_sum_zero hs.2).mp h0
  | f + 1, m, b, l, hm => by
    by_cases h0 : m = 0
    · subst h0
      simp only [shapesAux, if_true, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp, rfl⟩
      · rintro ⟨hs, -, h0⟩
        exact (nil_iff_sum_zero hs.2).mp h0
    · simp only [shapesAux, h0, if_false, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨j, hj, t, ht, rfl⟩
        obtain ⟨⟨hp, hpos⟩, hle, hsum⟩ := (mem_shapesAux f (m - (j + 1)) (j + 1) t (by omega)).mp ht
        refine ⟨⟨List.pairwise_cons.mpr ⟨fun x hx => hle x hx, hp⟩, ?_⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact hpos x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := hle x hx
            omega
        · simp only [List.sum_cons, hsum]
          omega
      · rintro ⟨⟨hp, hpos⟩, hle, hsum⟩
        cases l with
        | nil => exact absurd hsum.symm h0
        | cons k t =>
          have hk := hpos k (by simp)
          have hkb := hle k (by simp)
          have hsum' : k + t.sum = m := by simpa using hsum
          refine ⟨k - 1, by omega, t, ?_, by congr 1; omega⟩
          rw [mem_shapesAux f (m - (k - 1 + 1)) (k - 1 + 1) t (by omega)]
          refine ⟨⟨(List.pairwise_cons.mp hp).2, fun x hx => hpos x (by simp [hx])⟩, ?_, ?_⟩
          · intro x hx
            have := (List.pairwise_cons.mp hp).1 x hx
            omega
          · omega

/-- `shapesOfMass m` consists exactly of the shapes of mass `m`. -/
theorem mem_shapesOfMass (m : ℕ) (l : List ℕ) :
    l ∈ shapesOfMass m ↔ IsShape l ∧ l.sum = m := by
  rw [shapesOfMass, mem_shapesAux m m m l le_rfl]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun x hx => ?_, h3⟩
    rw [← h3]
    exact List.le_sum_of_mem hx

/-- The five columns of the table of §7 for mass `m`: the numbers of shapes of mass `m`, and of
those satisfying the condition of Theorem A, of Theorem B (3), of Theorem A again (Theorem C:
shellable iff Theorem A), and the CL condition (4). -/
def tableRow (m : ℕ) : List ℕ :=
  let L := shapesOfMass m
  [L.length, (L.filter fun l => decide (ShapeCondA4 l)).length,
    (L.filter fun l => decide (ShapeCondB3 l)).length,
    (L.filter fun l => decide (ShapeCondA4 l)).length,
    (L.filter fun l => decide (ShapeCondCL l)).length]

theorem shapesOfMass_nodup : ∀ m < 11, (shapesOfMass m).Nodup := by
  decide +kernel

/-- The table of §7 (masses 1 to 10), evaluated with the shape conditions above. -/
theorem table_section7 : (List.range 10).map (fun i => tableRow (i + 1)) =
    [[1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 3, 3], [5, 5, 5, 5, 5], [7, 7, 7, 7, 7],
      [11, 11, 11, 11, 11], [15, 15, 15, 15, 15], [22, 19, 22, 19, 19], [30, 23, 26, 23, 22],
      [42, 25, 30, 25, 24]] := by
  decide +kernel

/-- The totals row of the table of §7: 138 / 111 / 122 / 111 / 109. -/
theorem table_section7_total :
    ((List.range 10).map fun i => tableRow (i + 1)).foldr (List.zipWith (· + ·))
      [0, 0, 0, 0, 0] = [138, 111, 122, 111, 109] := by
  decide +kernel

/-! ### Corollary 7.1, the shape conditions for one-part shapes `(n)` -/

/-- The dual CL condition of §6.4 for cores with no simple colours: `c(λ) ≼ (13), (7,3)` or
`(3,3,2)`. -/
def ShapeCondDualCL (l : List ℕ) : Prop := ∃ m ∈ [[13], [7, 3], [3, 3, 2]], Contained (core l) m

instance (l : List ℕ) : Decidable (ShapeCondDualCL l) := by unfold ShapeCondDualCL; infer_instance

/-- Corollary 7.1 at the level of shape conditions: for `n ≥ 1` the one-part shape `(n)`
satisfies the conditions of Theorems A, B and the CL condition (4) iff `n ≤ 14`, and the dual CL
condition iff `n ≤ 13`. (The topological content of Corollary 7.1 is not formalized.) -/
theorem corollary71_shapeConds (n : ℕ) (hn : 1 ≤ n) :
    (ShapeCondA4 [n] ↔ n ≤ 14) ∧ (ShapeCondA5 [n] ↔ n ≤ 14) ∧ (ShapeCondB2 [n] ↔ n ≤ 14) ∧
      (ShapeCondB3 [n] ↔ n ≤ 14) ∧ (ShapeCondCL [n] ↔ n ≤ 14) ∧
      (ShapeCondDualCL [n] ↔ n ≤ 13) := by
  by_cases h1 : n = 1
  · subst h1
    decide
  · have hc : core [n] = [n] := by simp [core, h1]
    simp only [ShapeCondA4, ShapeCondA5, ShapeCondB2, ShapeCondB3, ShapeCondCL, ShapeCondDualCL,
      hc, maximaA, maximaB, maximaCL, obstructionsA, obstructionsB, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq,
      Contained, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro hh <;> omega

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.splitsL_sound
#print axioms OMA.S_oeis_a369713.splitsL_complete
#print axioms OMA.S_oeis_a369713.refines_prod
#print axioms OMA.S_oeis_a369713.refines_zero_right
#print axioms OMA.S_oeis_a369713.mem_intervalL_iff
#print axioms OMA.S_oeis_a369713.closedInterval_eq
#print axioms OMA.S_oeis_a369713.closedInterval_card
#print axioms OMA.S_oeis_a369713.card_interval_44
#print axioms OMA.S_oeis_a369713.card_interval_422
#print axioms OMA.S_oeis_a369713.card_interval_2222
#print axioms OMA.S_oeis_a369713.card_interval_82
#print axioms OMA.S_oeis_a369713.card_interval_15
#print axioms OMA.S_oeis_a369713.lowerInterval_eq_closedInterval
#print axioms OMA.S_oeis_a369713.upperInterval_eq_closedInterval
#print axioms OMA.S_oeis_a369713.lowerInterval_below_2_2
#print axioms OMA.S_oeis_a369713.card_V2_prod_V2
#print axioms OMA.S_oeis_a369713.card_upper_ab_ab_x
#print axioms OMA.S_oeis_a369713.card_upper_squarefree
#print axioms OMA.S_oeis_a369713.groupings_ab_ab_x
#print axioms OMA.S_oeis_a369713.card_closedInterval92
#print axioms OMA.S_oeis_a369713.cone_apex
#print axioms OMA.S_oeis_a369713.contained_iff_getD
#print axioms OMA.S_oeis_a369713.contained_refl
#print axioms OMA.S_oeis_a369713.contained_trans
#print axioms OMA.S_oeis_a369713.getD_eq_of_contained_antisymm
#print axioms OMA.S_oeis_a369713.contained_antisymm
#print axioms OMA.S_oeis_a369713.core_isShape
#print axioms OMA.S_oeis_a369713.contained_core_iff
#print axioms OMA.S_oeis_a369713.shapeCondA4_iff_shapeCondA5
#print axioms OMA.S_oeis_a369713.shapeCondB2_iff_shapeCondB3
#print axioms OMA.S_oeis_a369713.shapeCondA4_and_not_CL_iff
#print axioms OMA.S_oeis_a369713.obstructionsA_minimal
#print axioms OMA.S_oeis_a369713.obstructionsB_minimal
#print axioms OMA.S_oeis_a369713.mem_shapesAux
#print axioms OMA.S_oeis_a369713.mem_shapesOfMass
#print axioms OMA.S_oeis_a369713.shapesOfMass_nodup
#print axioms OMA.S_oeis_a369713.table_section7
#print axioms OMA.S_oeis_a369713.table_section7_total
#print axioms OMA.S_oeis_a369713.corollary71_shapeConds

-- Declarations below, up to the section "Proposition 4.4 (Möbius form)", are copied verbatim from FactorizationOrder5.lean.

namespace OMA.S_oeis_a369713

open Classical in
def FollowsMoebius (n : ℕ) (mu : Multiset ℕ → ℤ) : Prop :=
  let top : Multiset ℕ := if n = 1 then 0 else {n}
  mu top = 1 ∧ ∀ x ∈ factorizations n, x ≠ top →
    mu x = -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), mu y

theorem refines_card_lt {n : ℕ} {x y : Multiset ℕ}
    (hy : y ∈ factorizations n) (hne : x ≠ y) (h : Refines x y) : y.card < x.card := by
  obtain ⟨hle, he⟩ := refines_card hy h
  exact lt_of_le_of_ne hle (fun h => hne (he h))

private theorem good_prod_one {x : Multiset ℕ} (hx : ∀ t ∈ x, 2 ≤ t)
    (hp : x.prod = 1) : x = 0 := by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro t ht
  have hd : t ∣ 1 := by simpa [hp] using Multiset.dvd_prod ht
  have ht1 := Nat.dvd_one.mp hd
  have ht2 := hx t ht
  omega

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

open Classical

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

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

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

open Classical in
/-- Detachment, extended outside the upper set of `u` by the value `u`. -/
noncomputable def intervalDetachment {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    (u z : Factorization (q * N)) : Factorization (q * N) :=
  if h : u ≤ z then
    detachMarked hq (factorization_factors u.property _ (qFactor_mem_dvd hq u).1) z
      (qFactor_dvd_of_le hq hqn h)
  else u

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

end OMA.S_oeis_a369713

/-! ## Proposition 4.4 (Möbius form) and Lemma 4.2 (the detachment map)

A simple colour is a prime `q` with `q ∤ N`, so that `q * N` has the shape `(λ, 1)`. -/

namespace OMA.S_oeis_a369713

/-- Counting the rearrangements of a list by their first letter: the number of distinct
permutations of `l`, times the product of the factorials of the multiplicities, is
`(length l)!` (the multinomial coefficient). -/
theorem card_permutations_mul_prod_factorial : ∀ (n : ℕ) (l : List ℕ), l.length = n →
    ∀ S : Finset ℕ, l.toFinset ⊆ S →
      l.permutations.toFinset.card * ∏ b ∈ S, (l.count b).factorial = n.factorial := by
  intro n
  induction n with
  | zero =>
    intro l hl S _
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp
  | succ n ih =>
    intro l hl S hS
    have hdec : l.permutations.toFinset = l.toFinset.biUnion
        (fun a => ((l.erase a).permutations.toFinset).image (List.cons a)) := by
      ext w
      simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro hw
        cases w with
        | nil =>
          have := hw.length_eq
          simp only [List.length_nil] at this
          omega
        | cons a w' =>
          have ha : a ∈ l := hw.subset (List.mem_cons_self)
          refine ⟨a, ha, w', ?_, rfl⟩
          exact (List.perm_cons a).mp (hw.trans (List.perm_cons_erase ha))
      · rintro ⟨a, ha, w', hw', rfl⟩
        exact ((List.perm_cons a).mpr hw').trans (List.perm_cons_erase ha).symm
    have hdisj : Set.PairwiseDisjoint (↑l.toFinset : Set ℕ)
        (fun a => ((l.erase a).permutations.toFinset).image (List.cons a)) := by
      intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwa hwb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hwa
      obtain ⟨y, -, he⟩ := Finset.mem_image.mp hwb
      exact hab (List.cons.inj he).1.symm
    have key : ∀ a ∈ l.toFinset, (l.erase a).permutations.toFinset.card *
        ∏ b ∈ S, (l.count b).factorial = l.count a * n.factorial := by
      intro a ha
      have ha' := List.mem_toFinset.mp ha
      have haS := hS ha
      have hlen : (l.erase a).length = n := by rw [List.length_erase_of_mem ha', hl]; rfl
      have hIH := ih (l.erase a) hlen S (fun x hx => hS (List.mem_toFinset.mpr
        (List.mem_of_mem_erase (List.mem_toFinset.mp hx))))
      have hc : 0 < l.count a := List.count_pos_iff.mpr ha'
      rw [← Finset.mul_prod_erase S _ haS] at hIH ⊢
      have hrest : ∏ b ∈ S.erase a, ((l.erase a).count b).factorial =
          ∏ b ∈ S.erase a, (l.count b).factorial := by
        refine Finset.prod_congr rfl fun b hb => ?_
        rw [List.count_erase_of_ne (Finset.ne_of_mem_erase hb)]
      rw [hrest, List.count_erase_self] at hIH
      rw [← Nat.mul_factorial_pred hc.ne', ← hIH]
      ring_nf
    calc l.permutations.toFinset.card * ∏ b ∈ S, (l.count b).factorial
        = ∑ a ∈ l.toFinset, (((l.erase a).permutations.toFinset).image (List.cons a)).card *
            ∏ b ∈ S, (l.count b).factorial := by
          rw [hdec, Finset.card_biUnion hdisj, Finset.sum_mul]
      _ = ∑ a ∈ l.toFinset, l.count a * n.factorial := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.card_image_of_injective _ List.cons_injective]
          exact key a ha
      _ = (n + 1).factorial := by
          rw [← Finset.sum_mul, Nat.factorial_succ]
          congr 1
          have h := Multiset.toFinset_sum_count_eq (l : Multiset ℕ)
          simp only [Multiset.coe_card, Multiset.coe_count] at h
          exact h.trans hl

/-- Words for the bottom element: a divisor word `w` of `N` gives the bottom factorization
`q | p_1 | ⋯` of `q * N` exactly when `w` is a rearrangement of the prime factors of `N`. -/
theorem divisorWords_bottom {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N) :
    (divisorWords N).filter (fun w => multiplicativeFactor q N w =
      q ::ₘ (N.primeFactorsList : Multiset ℕ)) = N.primeFactorsList.permutations.toFinset := by
  ext w
  rw [Finset.mem_filter, mem_divisorWords hN, List.mem_toFinset, List.mem_permutations,
    multiplicativeFactor]
  constructor
  · rintro ⟨⟨hd, hp⟩, he⟩
    have hq' : q * (N / w.prod) ∈ q ::ₘ (N.primeFactorsList : Multiset ℕ) := by
      rw [← he]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hq' with h | h
    · rw [h] at he
      exact Quotient.exact ((Multiset.cons_inj_right q).mp he)
    · have hpr := Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp h)
      have hdvd : q ∣ q * (N / w.prod) := dvd_mul_right _ _
      have hqp : q = q * (N / w.prod) :=
        (Nat.prime_dvd_prime_iff_eq hq hpr).mp hdvd
      rw [← hqp] at h
      exact absurd (Nat.dvd_of_mem_primeFactorsList (Multiset.mem_coe.mp h)) hqn
  · intro hw
    have hprod : w.prod = N := by rw [hw.prod_eq, Nat.prod_primeFactorsList hN.ne']
    refine ⟨⟨by rw [hprod], fun t ht =>
      (Nat.prime_of_mem_primeFactorsList (hw.subset ht)).two_le⟩, ?_⟩
    rw [hprod, Nat.div_self hN, mul_one]
    exact congrArg (q ::ₘ ·) (Quotient.sound hw)

/-- **Proposition 4.4, Möbius form.** For a simple colour `q` (`q` prime, `q ∤ N`), the
Möbius value `μ(0̂, 1̂)` of the factorization poset of `q * N` is `(-1)^(n-1)` times the number of
rearrangements of the prime factors of `N`, where `n - 1 = Ω(N)`. -/
theorem intervalMoebius_bot_top_simple {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N)
    [Fact (0 < q * N)] :
    intervalMoebius (⊥ : Factorization (q * N)) ⊤ =
      (-1 : ℤ) ^ N.primeFactorsList.length * (N.primeFactorsList.permutations.toFinset.card : ℤ) := by
  rw [← followsMoebius_eq_intervalMoebius (multiplicativeMu_follows hq hN hqn),
    multiplicativeMu_eq_signed_card]
  have hbot : (⊥ : Factorization (q * N)).val = q ::ₘ (N.primeFactorsList : Multiset ℕ) := by
    change ((q * N).primeFactorsList : Multiset ℕ) = _
    rw [Multiset.cons_coe]
    have h := Nat.perm_primeFactorsList_mul hq.ne_zero hN.ne'
    rw [Nat.primeFactorsList_prime hq] at h
    exact Multiset.coe_eq_coe.mpr (by simpa using h)
  rw [hbot, divisorWords_bottom hq hN hqn, Multiset.card_cons, Multiset.coe_card,
    Nat.add_sub_cancel]

/-- **Proposition 4.4 ("in particular"), Möbius form.** For a shape of mass `n ≥ 3` with a part
`λ_j = 1` (a simple colour `q`, the other parts being the exponents of `N`):
`|μ(0̂, 1̂)| · ∏_{i ≠ j} λ_i! = (n - 1)!`, i.e. `|μ(0̂, 1̂)| = (n-1)!/∏_{i≠j} λ_i!`, the number of
spheres in (13); the sign is `(-1)^(n-1)`, as for a wedge of `(n-3)`-spheres. -/
theorem prop44_moebius {q N : ℕ} (hq : q.Prime) (hN : 0 < N) (hqn : ¬ q ∣ N)
    [Fact (0 < q * N)] (hmass : 2 ≤ N.primeFactorsList.length) :
    (intervalMoebius (⊥ : Factorization (q * N)) ⊤).natAbs *
        ∏ p ∈ N.primeFactors, (N.factorization p).factorial =
      N.primeFactorsList.length.factorial ∧
    0 < (-1 : ℤ) ^ N.primeFactorsList.length * intervalMoebius (⊥ : Factorization (q * N)) ⊤ := by
  have _ := hmass
  rw [intervalMoebius_bot_top_simple hq hN hqn]
  have hc := card_permutations_mul_prod_factorial _ N.primeFactorsList rfl N.primeFactors
    (by rw [Nat.toFinset_factors])
  simp only [Nat.primeFactorsList_count_eq] at hc
  have hpos : 0 < N.primeFactorsList.permutations.toFinset.card := by
    rw [Finset.card_pos]
    exact ⟨N.primeFactorsList, List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩
  refine ⟨?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast, hc]
  · rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact_mod_cast hpos

/-- **Lemma 4.2, the detachment map `d` (11).** For `u ≤ z` in the factorization poset of `q * N`
(`q` a simple colour), `d(z)` replaces the marked block `B_z` of `z` by `w = B_u` and
`B_z - w` (the factor `B_z / w`, omitted when it is `1`): this is the explicit formula. Then
`u ≤ d(z) ≤ z`, the marked block of `d(z)` is `w`, `d(d(z)) = d(z)`, and `d` is monotone. -/
theorem detachment_lemma42 {q N : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ N)
    {u z : Factorization (q * N)} (huz : u ≤ z) :
    (intervalDetachment hq hqn u z).val =
        qFactor q u ::ₘ (top (qFactor q z / qFactor q u) + z.val.erase (qFactor q z)) ∧
      u ≤ intervalDetachment hq hqn u z ∧ intervalDetachment hq hqn u z ≤ z ∧
      qFactor q (intervalDetachment hq hqn u z) = qFactor q u ∧
      intervalDetachment hq hqn u (intervalDetachment hq hqn u z) =
        intervalDetachment hq hqn u z ∧
      ∀ x, u ≤ x → x ≤ z → intervalDetachment hq hqn u x ≤ intervalDetachment hq hqn u z := by
  have hs := intervalDetachment_spec hq hqn huz
  refine ⟨?_, hs.1, hs.2.1, hs.2.2, intervalDetachment_fixed hq hqn hs.1 hs.2.2,
    fun x hux hxz => intervalDetachment_mono hq hqn hux hxz⟩
  rw [intervalDetachment, dif_pos huz]
  rfl

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.card_permutations_mul_prod_factorial
#print axioms OMA.S_oeis_a369713.divisorWords_bottom
#print axioms OMA.S_oeis_a369713.intervalMoebius_bot_top_simple
#print axioms OMA.S_oeis_a369713.prop44_moebius
#print axioms OMA.S_oeis_a369713.detachment_lemma42
