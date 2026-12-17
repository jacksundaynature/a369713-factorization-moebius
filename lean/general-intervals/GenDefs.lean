import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Cover
import Mathlib.Tactic

/-!
# General intervals: definitions

Values form an additive commutative monoid `α` (in the paper, nonzero vectors of `ℕ^c`; for
the factorization posets, `α = Multiset β` and `VRefines` is `PRefines` of the companion
modules). `VRefines X Y` says that `Y` is obtained from `X` by summing the classes of a
partition `P` of `X`. The interval `[W, y]` is `GInt W y`, ordered by `VRefines`.
-/

namespace OMA.S_oeis_a369713.Gen

/-! ### Multisets -/

theorem sum_sum_eq {γ : Type*} [AddCommMonoid γ] (B : Multiset (Multiset γ)) :
    B.sum.sum = (B.map Multiset.sum).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih => simp [ih]

theorem map_eq_add_lift {β γ : Type*} {f : β → γ} {P : Multiset β} {Y₁ Y₂ : Multiset γ}
    (h : P.map f = Y₁ + Y₂) : ∃ P₁ P₂, P = P₁ + P₂ ∧ P₁.map f = Y₁ ∧ P₂.map f = Y₂ := by
  induction P using Multiset.induction_on generalizing Y₁ Y₂ with
  | empty =>
    simp only [Multiset.map_zero] at h
    have h' := (add_eq_zero.mp h.symm)
    exact ⟨0, 0, by simp, by simp [h'.1], by simp [h'.2]⟩
  | cons b P ih =>
    rw [Multiset.map_cons] at h
    have hm : f b ∈ Y₁ + Y₂ := by rw [← h]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hm with h1 | h1
    · obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem h1
      rw [Multiset.cons_add] at h
      obtain ⟨P₁, P₂, rfl, h1, h2⟩ := ih (Multiset.cons_inj_right _ |>.mp h)
      exact ⟨b ::ₘ P₁, P₂, by simp, by simp [h1], h2⟩
    · obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem h1
      rw [Multiset.add_cons] at h
      obtain ⟨P₁, P₂, rfl, h1, h2⟩ := ih (Multiset.cons_inj_right _ |>.mp h)
      exact ⟨P₁, b ::ₘ P₂, by simp, h1, by simp [h2]⟩

theorem lift_nested {β γ : Type*} [AddCommMonoid γ] {f : β → γ} {P : Multiset β}
    {Q : Multiset (Multiset γ)} (h : Q.sum = P.map f) :
    ∃ PP : Multiset (Multiset β), PP.sum = P ∧ PP.map (Multiset.map f) = Q := by
  induction Q using Multiset.induction_on generalizing P with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    simp only [Multiset.sum_zero] at h
    simpa using (Multiset.map_eq_zero.mp h.symm).symm
  | cons q Q ih =>
    rw [Multiset.sum_cons] at h
    obtain ⟨P₁, P₂, rfl, h1, h2⟩ := map_eq_add_lift h.symm
    obtain ⟨PP, h3, h4⟩ := ih h2.symm
    exact ⟨P₁ ::ₘ PP, by simp [h3], by simp [h1, h4]⟩

variable {α : Type*} [AddCommMonoid α]

/-! ### Merging -/

/-- `Y` is obtained from `X` by merging: the sums of the classes of a partition of `X`. -/
def VRefines (X Y : Multiset α) : Prop :=
  ∃ P : Multiset (Multiset α), P.sum = X ∧ P.map Multiset.sum = Y

theorem vrefines_refl (X : Multiset α) : VRefines X X :=
  ⟨X.map ({·}), Multiset.sum_map_singleton X, by simp [Multiset.map_map]⟩

theorem vrefines_trans {X Y Z : Multiset α} (h1 : VRefines X Y) (h2 : VRefines Y Z) :
    VRefines X Z := by
  obtain ⟨P, rfl, rfl⟩ := h1
  obtain ⟨Q, hQ, rfl⟩ := h2
  obtain ⟨PP, rfl, rfl⟩ := lift_nested hQ
  refine ⟨PP.map Multiset.sum, (sum_sum_eq PP).symm, ?_⟩
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl (fun B _ => by simp [sum_sum_eq])

theorem card_le_of_blocks {P : Multiset (Multiset α)} (hP : ∀ B ∈ P, B ≠ 0) :
    P.card ≤ P.sum.card ∧ (P.card = P.sum.card → P.map Multiset.sum = P.sum) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    obtain ⟨h1, h2⟩ := ih (fun C hC => hP C (Multiset.mem_cons_of_mem hC))
    have hB : 1 ≤ B.card := Multiset.card_pos.mpr (hP B (Multiset.mem_cons_self _ _))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add, Multiset.map_cons]
    refine ⟨by omega, fun h => ?_⟩
    have hB1 : B.card = 1 := by omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hB1
    rw [h2 (by omega)]
    simp

theorem vrefines_card {X Y : Multiset α} (h : VRefines X Y) (hY : 0 ∉ Y) :
    Y.card ≤ X.card ∧ (Y.card = X.card → X = Y) := by
  obtain ⟨P, rfl, rfl⟩ := h
  have hP : ∀ B ∈ P, B ≠ 0 := by
    rintro B hB rfl
    exact hY (Multiset.mem_map.mpr ⟨0, hB, Multiset.sum_zero⟩)
  obtain ⟨h1, h2⟩ := card_le_of_blocks hP
  rw [Multiset.card_map]
  exact ⟨h1, fun h => (h2 h).symm⟩

/-- The interval `[W, y]`. -/
def GInt (W y : Multiset α) := {Z : Multiset α // 0 ∉ Z ∧ VRefines W Z ∧ VRefines Z y}

instance (W y : Multiset α) : PartialOrder (GInt W y) where
  le Z Z' := VRefines Z.val Z'.val
  le_refl Z := vrefines_refl Z.val
  le_trans _ _ _ := vrefines_trans
  le_antisymm Z Z' h1 h2 := by
    have a := vrefines_card h1 Z'.2.1
    have b := vrefines_card h2 Z.2.1
    exact Subtype.ext (a.2 (by omega))

theorem le_def {W y : Multiset α} {Z Z' : GInt W y} : Z ≤ Z' ↔ VRefines Z.val Z'.val := Iff.rfl

/-- A realization of `y` by `W`: a partition of `W` into nonempty classes whose sums are `y`. -/
def IsReal (W y : Multiset α) (R : Multiset (Multiset α)) : Prop :=
  (∀ B ∈ R, B ≠ 0) ∧ R.sum = W ∧ R.map Multiset.sum = y

/-- `M(W, y)`: the groups (at least two elements) contained in a class of a realization. -/
def MSet (W y : Multiset α) : Set (Multiset α) :=
  {g | 2 ≤ g.card ∧ ∃ R, IsReal W y R ∧ ∃ B ∈ R, g ≤ B}

/-- Sum-free: no group of `M(W, y)` has a sum in `W`. -/
def SumFree (W y : Multiset α) : Prop := ∀ g ∈ MSet W y, g.sum ∉ W

/-- At least two merged entries (entries not in `W`), counted with multiplicity. -/
def NonSimple [DecidableEq α] {W y : Multiset α} (Z : GInt W y) : Prop :=
  2 ≤ (Z.val.filter (· ∉ W)).card

/-- The lower covers. -/
def LC {W y : Multiset α} (Z : GInt W y) : Set (GInt W y) := {K | K ⋖ Z}

end OMA.S_oeis_a369713.Gen
