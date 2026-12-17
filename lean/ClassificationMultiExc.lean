import ClassificationMulti3

/-!
# Upper intervals with at least three different blocks, exceptions included

`upper_iso_iff_multi3` describes the isomorphisms of upper intervals above `x` with at least three
different blocks, outside the exceptions `Exc`.  Here the exceptions are added.  They have four
blocks and fall into four classes:
`C = {u+v, u+v, u, v}`, `PA = {u, v, v, u+v}`, `PB = {w, v, v, 2v}` and `D = {v, v, 2v, 3v}`.
Two partitions of the same class are related by a renaming of the blocks; `PA` and `PB` have
isomorphic upper intervals (`upper_iso_example`) without such a renaming; all other pairs of
classes have non-isomorphic upper intervals.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

local macro "xperm" : tactic =>
  `(tactic| first | done | rfl | (simp only [← Multiset.singleton_add]; abel))

section multiExc

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The relation condition of `upper_iso_iff_multi3`. -/
def RelP (W : Multiset (Multiset α)) (π : Multiset α → Multiset β) : Prop :=
  ∀ S T : Multiset (Multiset α), S + T ≤ W → S ≠ 0 → T ≠ 0 → S + T ≠ W →
    (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)

/-- With four blocks the relation condition is about `{a} = {b}` and `a = b + c`. -/
theorem relP_four {W : Multiset (Multiset α)} {π : Multiset α → Multiset β} (hW : W.card = 4)
    (hinj : ∀ a ∈ W, ∀ b ∈ W, π a = π b → a = b)
    (h3 : ∀ a b c R, W = a ::ₘ b ::ₘ c ::ₘ R → (a = b + c ↔ π a = π b + π c)) : RelP W π := by
  intro S T hST hS hT hne
  have hlt : (S + T).card < W.card := Multiset.card_lt_card (lt_of_le_of_ne hST hne)
  rw [Multiset.card_add, hW] at hlt
  have cS := Multiset.card_pos.mpr hS
  have cT := Multiset.card_pos.mpr hT
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hST
  by_cases h1 : S.card = 1
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
    by_cases h2 : T.card = 1
    · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp h2
      have ha : a ∈ W := by rw [hR]; simp
      have hb : b ∈ W := by rw [hR]; simp
      simp only [Multiset.sum_singleton, Multiset.map_singleton]
      exact ⟨fun h => by rw [h], hinj a ha b hb⟩
    · obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp (show T.card = 2 by omega)
      have := h3 a b c R (by rw [hR]; simp [Multiset.cons_swap])
      simpa using this
  · obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (show T.card = 1 by simp at hlt; omega)
    have := h3 a b c R (by rw [hR]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.map_cons, Multiset.map_singleton]
    constructor
    · intro h; exact (this.mp h.symm).symm
    · intro h; exact (this.mpr h.symm).symm

/-- The renaming of three labelled values. -/
def lab (A1 A2 : Multiset α) (B1 B2 B3 : Multiset β) (w : Multiset α) : Multiset β :=
  if w = A1 then B1 else if w = A2 then B2 else B3

theorem lab1 (A1 A2 : Multiset α) (B1 B2 B3 : Multiset β) : lab A1 A2 B1 B2 B3 A1 = B1 := by
  simp [lab]

theorem lab2 {A1 A2 : Multiset α} (B1 B2 B3 : Multiset β) (h : A2 ≠ A1) :
    lab A1 A2 B1 B2 B3 A2 = B2 := by simp [lab, h]

theorem lab3 {A1 A2 A3 : Multiset α} (B1 B2 B3 : Multiset β) (h1 : A3 ≠ A1) (h2 : A3 ≠ A2) :
    lab A1 A2 B1 B2 B3 A3 = B3 := by simp [lab, h1, h2]

/-- Injectivity of a labelled renaming on three values. -/
theorem lab_inj {W : Multiset (Multiset α)} {A1 A2 A3 : Multiset α} {B1 B2 B3 : Multiset β}
    (hW : ∀ z ∈ W, z = A1 ∨ z = A2 ∨ z = A3) (d12 : A2 ≠ A1) (d13 : A3 ≠ A1) (d23 : A3 ≠ A2)
    (e12 : B1 ≠ B2) (e13 : B1 ≠ B3) (e23 : B2 ≠ B3) :
    ∀ a ∈ W, ∀ b ∈ W, lab A1 A2 B1 B2 B3 a = lab A1 A2 B1 B2 B3 b → a = b := by
  intro a ha b hb h
  rcases hW a ha with rfl | rfl | rfl <;> rcases hW b hb with rfl | rfl | rfl <;>
    simp only [lab1, lab2 _ _ _ d12, lab3 _ _ _ d13 d23] at h <;>
    first
      | rfl
      | exact absurd h e12
      | exact absurd h e13
      | exact absurd h e23
      | exact absurd h.symm e12
      | exact absurd h.symm e13
      | exact absurd h.symm e23

theorem card_ne {γ : Type*} {a b : Multiset γ} (h : Multiset.card a ≠ Multiset.card b) : a ≠ b :=
  fun e => h (congrArg _ e)

/-- **Class `C = {u+v, u+v, u, v}`.** -/
theorem relC {u v : Multiset α} {u' v' : Multiset β} (huv : u ≠ v) (hu'v' : u' ≠ v')
    (hu : u ≠ 0) (hv : v ≠ 0) (hu' : u' ≠ 0) (hv' : v' ≠ 0) :
    ∃ π : Multiset α → Multiset β,
      (∀ a ∈ (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0, ∀ b ∈ (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0,
        π a = π b → a = b) ∧
      ((u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0).map π = (u' + v') ::ₘ (u' + v') ::ₘ u' ::ₘ v' ::ₘ 0 ∧
      RelP ((u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0) π := by
  have cu := Multiset.card_pos.mpr hu
  have cv := Multiset.card_pos.mpr hv
  have cu' := Multiset.card_pos.mpr hu'
  have cv' := Multiset.card_pos.mpr hv'
  have f1 : u ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : v ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have g1 : u' ≠ u' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have g2 : v' ≠ u' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have mem : ∀ z ∈ (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0, z = u + v ∨ z = u ∨ z = v := by
    intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto
  refine ⟨lab (u + v) u (u' + v') u' v', lab_inj mem f1 f2 huv.symm g1.symm g2.symm hu'v', ?_,
    relP_four (by simp) (lab_inj mem f1 f2 huv.symm g1.symm g2.symm hu'v') ?_⟩
  · simp only [Multiset.map_cons, Multiset.map_zero, lab1, lab2 _ _ _ f1, lab3 _ _ _ f2 huv.symm]
  intro a b c R hW
  have ha : a ∈ (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0 := by rw [hW]; simp
  have hb : b ∈ (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0 := by rw [hW]; simp
  have hc : c ∈ (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0 := by rw [hW]; simp
  rcases mem a ha with h1 | h1 | h1 <;> subst a <;> rcases mem b hb with h2 | h2 | h2 <;> subst b <;>
    rcases mem c hc with h3 | h3 | h3 <;> subst c <;>
    simp only [lab1, lab2 _ _ _ f1, lab3 _ _ _ f2 huv.symm] <;>
    first
      | (exfalso; have h := congrArg (Multiset.count u) hW
         simp [Multiset.count_cons, f1, f1.symm, huv, huv.symm, f2, f2.symm] at h <;> omega)
      | (exfalso; have h := congrArg (Multiset.count v) hW
         simp [Multiset.count_cons, f1, f1.symm, huv, huv.symm, f2, f2.symm] at h <;> omega)
      | (constructor <;> intro h <;>
          first
            | rfl
            | (exfalso; have h' := congrArg Multiset.card h
               simp only [Multiset.card_add] at h'; omega)
            | abel1)

/-- **Class `PA = {u, v, v, u+v}`** (`u ≠ 2v`). -/
theorem relPA {u v : Multiset α} {u' v' : Multiset β} (huv : u ≠ v) (hu'v' : u' ≠ v')
    (hu2 : u ≠ v + v) (hu2' : u' ≠ v' + v')
    (hu : u ≠ 0) (hv : v ≠ 0) (hu' : u' ≠ 0) (hv' : v' ≠ 0) :
    ∃ π : Multiset α → Multiset β,
      (∀ a ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0, ∀ b ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0,
        π a = π b → a = b) ∧
      (u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0).map π = u' ::ₘ v' ::ₘ v' ::ₘ (u' + v') ::ₘ 0 ∧
      RelP (u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0) π := by
  have cu := Multiset.card_pos.mpr hu
  have cv := Multiset.card_pos.mpr hv
  have cu' := Multiset.card_pos.mpr hu'
  have cv' := Multiset.card_pos.mpr hv'
  have f1 : u ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : v ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have g1 : u' ≠ u' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have g2 : v' ≠ u' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have mem : ∀ z ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0, z = u + v ∨ z = u ∨ z = v := by
    intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto
  refine ⟨lab (u + v) u (u' + v') u' v', lab_inj mem f1 f2 huv.symm g1.symm g2.symm hu'v', ?_,
    relP_four (by simp) (lab_inj mem f1 f2 huv.symm g1.symm g2.symm hu'v') ?_⟩
  · simp only [Multiset.map_cons, Multiset.map_zero, lab1, lab2 _ _ _ f1, lab3 _ _ _ f2 huv.symm]
  intro a b c R hW
  have ha : a ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0 := by rw [hW]; simp
  have hb : b ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0 := by rw [hW]; simp
  have hc : c ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0 := by rw [hW]; simp
  rcases mem a ha with h1 | h1 | h1 <;> subst a <;> rcases mem b hb with h2 | h2 | h2 <;> subst b <;>
    rcases mem c hc with h3 | h3 | h3 <;> subst c <;>
    simp only [lab1, lab2 _ _ _ f1, lab3 _ _ _ f2 huv.symm] <;>
    first
      | (exfalso; have h := congrArg (Multiset.count u) hW
         simp [f1, f1.symm, huv, huv.symm, f2, f2.symm] at h <;> omega)
      | (exfalso; have h := congrArg (Multiset.count (u + v)) hW
         simp [f1, f1.symm, huv, huv.symm, f2, f2.symm] at h <;> omega)
      | (constructor <;> intro h <;>
          first
            | rfl
            | (exfalso; have h' := congrArg Multiset.card h
               simp only [Multiset.card_add] at h'; omega)
            | exact absurd h hu2
            | exact absurd h hu2'
            | exact absurd (add_right_cancel h) huv
            | exact absurd (add_right_cancel h) hu'v'
            | abel1)

/-- **Class `PB = {w, v, v, 2v}`** (`w ≠ v, 2v, 3v`). -/
theorem relPB {v w : Multiset α} {v' w' : Multiset β} (hw1 : w ≠ v) (hw2 : w ≠ v + v)
    (hw3 : w ≠ v + v + v) (hw1' : w' ≠ v') (hw2' : w' ≠ v' + v') (hw3' : w' ≠ v' + v' + v')
    (hv : v ≠ 0) (hw : w ≠ 0) (hv' : v' ≠ 0) (hw' : w' ≠ 0) :
    ∃ π : Multiset α → Multiset β,
      (∀ a ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0, ∀ b ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0,
        π a = π b → a = b) ∧
      (w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0).map π = w' ::ₘ v' ::ₘ v' ::ₘ (v' + v') ::ₘ 0 ∧
      RelP (w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0) π := by
  have cv := Multiset.card_pos.mpr hv
  have cw := Multiset.card_pos.mpr hw
  have cv' := Multiset.card_pos.mpr hv'
  have cw' := Multiset.card_pos.mpr hw'
  have f1 : v ≠ v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have g1 : v' ≠ v' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have hw3a : w ≠ v + (v + v) := by rw [← add_assoc]; exact hw3
  have hw3a' : w' ≠ v' + (v' + v') := by rw [← add_assoc]; exact hw3'
  have mem : ∀ z ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0, z = v + v ∨ z = w ∨ z = v := by
    intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto
  refine ⟨lab (v + v) w (v' + v') w' v', lab_inj mem hw2 f1 hw1.symm hw2'.symm g1.symm hw1', ?_,
    relP_four (by simp) (lab_inj mem hw2 f1 hw1.symm hw2'.symm g1.symm hw1') ?_⟩
  · simp only [Multiset.map_cons, Multiset.map_zero, lab1, lab2 _ _ _ hw2, lab3 _ _ _ f1 hw1.symm]
  intro a b c R hW
  have ha : a ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0 := by rw [hW]; simp
  have hb : b ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0 := by rw [hW]; simp
  have hc : c ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0 := by rw [hW]; simp
  rcases mem a ha with h1 | h1 | h1 <;> subst a <;> rcases mem b hb with h2 | h2 | h2 <;> subst b <;>
    rcases mem c hc with h3 | h3 | h3 <;> subst c <;>
    simp only [lab1, lab2 _ _ _ hw2, lab3 _ _ _ f1 hw1.symm] <;>
    first
      | (exfalso; have h := congrArg (Multiset.count w) hW
         simp [hw1, hw1.symm, hw2, hw2.symm, f1, f1.symm] at h <;> omega)
      | (exfalso; have h := congrArg (Multiset.count (v + v)) hW
         simp [hw1, hw1.symm, hw2, hw2.symm, f1, f1.symm] at h <;> omega)
      | (constructor <;> intro h <;>
          first
            | rfl
            | (exfalso; have h' := congrArg Multiset.card h
               simp only [Multiset.card_add] at h'; omega)
            | exact absurd h hw2
            | exact absurd h hw2'
            | exact absurd h hw3
            | exact absurd h hw3'
            | exact absurd h hw3a
            | exact absurd h hw3a'
            | exact absurd (add_right_cancel h).symm hw1
            | exact absurd (add_right_cancel h).symm hw1'
            | exact absurd (add_left_cancel h).symm hw1
            | exact absurd (add_left_cancel h).symm hw1'
            | abel1)

/-- **Class `D = {v, v, 2v, 3v}`.** -/
theorem relD4 {v : Multiset α} {v' : Multiset β} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    ∃ π : Multiset α → Multiset β,
      (∀ a ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0,
        ∀ b ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0, π a = π b → a = b) ∧
      (v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0).map π =
        v' ::ₘ v' ::ₘ (v' + v') ::ₘ (v' + v' + v') ::ₘ 0 ∧
      RelP (v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0) π := by
  have cv := Multiset.card_pos.mpr hv
  have cv' := Multiset.card_pos.mpr hv'
  have f1 : v + v ≠ v + v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : v ≠ v + v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f3 : v ≠ v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have g1 : v' + v' ≠ v' + v' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have g2 : v' ≠ v' + v' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have g3 : v' ≠ v' + v' := card_ne (by simp only [Multiset.card_add]; omega)
  have mem : ∀ z ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0,
      z = v + v + v ∨ z = v + v ∨ z = v := by
    intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto
  refine ⟨lab (v + v + v) (v + v) (v' + v' + v') (v' + v') v',
    lab_inj mem f1 f2 f3 g1.symm g2.symm g3.symm, ?_,
    relP_four (by simp) (lab_inj mem f1 f2 f3 g1.symm g2.symm g3.symm) ?_⟩
  · simp only [Multiset.map_cons, Multiset.map_zero, lab1, lab2 _ _ _ f1, lab3 _ _ _ f2 f3]
  intro a b c R hW
  have ha : a ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0 := by rw [hW]; simp
  have hb : b ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0 := by rw [hW]; simp
  have hc : c ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0 := by rw [hW]; simp
  rcases mem a ha with h1 | h1 | h1 <;> subst a <;> rcases mem b hb with h2 | h2 | h2 <;> subst b <;>
    rcases mem c hc with h3 | h3 | h3 <;> subst c <;>
    simp only [lab1, lab2 _ _ _ f1, lab3 _ _ _ f2 f3] <;>
    first
      | (exfalso; have h := congrArg (Multiset.count (v + v + v)) hW
         simp [f1, f1.symm, f2, f2.symm, f3, f3.symm] at h <;> omega)
      | (exfalso; have h := congrArg (Multiset.count (v + v)) hW
         simp [f1, f1.symm, f2, f2.symm, f3, f3.symm] at h <;> omega)
      | (constructor <;> intro h <;>
          first
            | rfl
            | (exfalso; have h' := congrArg Multiset.card h
               simp only [Multiset.card_add] at h'; omega)
            | abel1)

/-! ### Invariants: atoms with one or three upper covers -/

theorem bot_map (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y) :
    Φ ⟨x, (Set.mem_Ici.mpr le_rfl)⟩ = ⟨y, (Set.mem_Ici.mpr le_rfl)⟩ := by
  apply le_antisymm _ (Φ ⟨x, (Set.mem_Ici.mpr le_rfl)⟩).2
  have h : (⟨x, (Set.mem_Ici.mpr le_rfl)⟩ : Set.Ici x) ≤ Φ.symm ⟨y, (Set.mem_Ici.mpr le_rfl)⟩ := (Φ.symm ⟨y, (Set.mem_Ici.mpr le_rfl)⟩).2
  have := Φ.monotone h
  rwa [Φ.apply_symm_apply] at this

theorem atom_map (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {e : Set.Ici x} (h : x ⋖ e.1) : y ⋖ (Φ e).1 := by
  have h1 : (⟨x, (Set.mem_Ici.mpr le_rfl)⟩ : Set.Ici x) ⋖ e := (covBy_ici_iff x _ e).mpr h
  have h2 := (apply_covBy_apply_iff Φ).mpr h1
  rw [bot_map] at h2
  exact (covBy_ici_iff y _ _).mp h2

/-- Some atom has exactly one upper cover. -/
def I1 (x : MultisetPartition s) : Prop := ∃ e : Set.Ici x, x ⋖ e.1 ∧ npairs e.1.blocks = 1

/-- Two different atoms have exactly three upper covers. -/
def I2 (x : MultisetPartition s) : Prop :=
  ∃ e1 e2 : Set.Ici x, e1 ≠ e2 ∧ x ⋖ e1.1 ∧ x ⋖ e2.1 ∧ npairs e1.1.blocks = 3 ∧
    npairs e2.1.blocks = 3

theorem I1_iso (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (h : I1 x) : I1 y := by
  obtain ⟨e, he, hn⟩ := h
  exact ⟨Φ e, atom_map x y Φ he, by rw [← npairs_iso Φ e]; exact hn⟩

theorem I2_iso (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (h : I2 x) : I2 y := by
  obtain ⟨e1, e2, hne, h1, h2, n1, n2⟩ := h
  exact ⟨Φ e1, Φ e2, fun e => hne (Φ.injective e), atom_map x y Φ h1, atom_map x y Φ h2,
    by rw [← npairs_iso Φ e1]; exact n1, by rw [← npairs_iso Φ e2]; exact n2⟩

theorem atom_of (x : MultisetPartition s) {a b : Multiset α} {X : Multiset (Multiset α)}
    (h : x.blocks = a ::ₘ b ::ₘ X) : ∃ e : Set.Ici x, x ⋖ e.1 ∧ e.1.blocks = (a + b) ::ₘ X := by
  obtain ⟨e, he, heb⟩ := isAt_exists x h
  exact ⟨⟨e, he.cov.le⟩, he.cov, heb⟩

theorem atom_blocks (x : MultisetPartition s) (hx : x.blocks.card = 4) {e : Set.Ici x}
    (h : x ⋖ e.1) : ∃ a b p q, x.blocks = a ::ₘ b ::ₘ p ::ₘ q ::ₘ 0 ∧
      e.1.blocks = (a + b) ::ₘ p ::ₘ q ::ₘ 0 := by
  obtain ⟨a, b, X, h1, h2⟩ := isAt_of_cov h
  have : X.card = 2 := by rw [h1] at hx; simp at hx; omega
  obtain ⟨p, q, rfl⟩ := Multiset.card_eq_two.mp this
  exact ⟨a, b, p, q, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem npairs_ppp {γ : Type*} [DecidableEq γ] (p : γ) : npairs (p ::ₘ p ::ₘ p ::ₘ 0) = 1 := by
  unfold npairs; simp [Multiset.powersetCard_cons, Multiset.powersetCard_one]

theorem np3' {γ : Type*} [DecidableEq γ] {p q r : γ} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    npairs (p ::ₘ q ::ₘ r ::ₘ 0) = 3 := np3 pq pr qr

theorem np2' {γ : Type*} [DecidableEq γ] {p q : γ} (pq : p ≠ q) :
    npairs (p ::ₘ p ::ₘ q ::ₘ 0) = 2 := np2 pq

/-- `npairs` of three values. -/
theorem np_three {γ : Type*} [DecidableEq γ] (p q r : γ) :
    (npairs (p ::ₘ q ::ₘ r ::ₘ 0) = 1 ↔ p = q ∧ q = r) ∧
      (npairs (p ::ₘ q ::ₘ r ::ₘ 0) = 3 ↔ p ≠ q ∧ p ≠ r ∧ q ≠ r) := by
  by_cases pq : p = q <;> by_cases pr : p = r <;> by_cases qr : q = r
  · subst pq pr; rw [npairs_ppp]; simp
  · exact absurd (pq.symm.trans pr) qr
  · exact absurd (pq.trans qr) pr
  · subst pq; rw [np2' qr]; simp [qr]
  · exact absurd (pr.trans qr.symm) pq
  · subst pr
    rw [show p ::ₘ q ::ₘ p ::ₘ 0 = p ::ₘ p ::ₘ q ::ₘ 0 by rw [Multiset.cons_swap q p], np2' pq]
    simp [pq]
  · subst qr
    rw [show p ::ₘ q ::ₘ q ::ₘ 0 = q ::ₘ q ::ₘ p ::ₘ 0 by
      rw [Multiset.cons_swap p q, Multiset.cons_swap p q], np2' (Ne.symm pq)]
    simp [pq]
  · rw [np3' pq pr qr]; simp [pq, pr, qr]

/-- `I1` fails when no value occurring twice is the sum of the two other blocks. -/
theorem not_I1 (x : MultisetPartition s) (hx : x.blocks.card = 4)
    (hW : ∀ a b p, x.blocks = a ::ₘ b ::ₘ p ::ₘ p ::ₘ 0 → p = a + b → False) : ¬ I1 x := by
  rintro ⟨e, he, hn⟩
  obtain ⟨a, b, p, q, h1, h2⟩ := atom_blocks x hx he
  rw [h2] at hn
  obtain ⟨e1, e2⟩ := (np_three _ _ _).1.mp hn
  subst q
  exact hW a b p h1 e1.symm

theorem two_le_count {γ : Type*} [DecidableEq γ] (a b p : γ) :
    2 ≤ (a ::ₘ b ::ₘ p ::ₘ p ::ₘ 0).count p := by
  have : (p ::ₘ p ::ₘ 0 : Multiset γ) ≤ a ::ₘ b ::ₘ p ::ₘ p ::ₘ 0 :=
    (Multiset.le_cons_self _ b).trans (Multiset.le_cons_self _ a)
  have := Multiset.count_le_of_le p this
  simpa using this

theorem card_sum4 {γ : Type*} {W : Multiset (Multiset γ)} {a b p : Multiset γ}
    (h : W = a ::ₘ b ::ₘ p ::ₘ p ::ₘ 0) (hp : p = a + b) :
    Multiset.card W.sum = 3 * Multiset.card p := by
  have hc := congrArg Multiset.card hp
  rw [h]; simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_add,
    Multiset.card_zero] at hc ⊢
  omega

theorem notI1_PA (x : MultisetPartition s) {u v : Multiset α} (huv : u ≠ v)
    (hx : x.blocks = u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0) : ¬ I1 x := by
  have hu : u ≠ 0 := x.blocks_ne_zero u (by rw [hx]; simp)
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have cu := Multiset.card_pos.mpr hu
  have cv := Multiset.card_pos.mpr hv
  have f1 : u ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : v ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  refine not_I1 x (by rw [hx]; rfl) fun a b p h hp => ?_
  have hc := two_le_count a b p
  rw [← h, hx] at hc
  have hs := card_sum4 h hp
  rw [hx] at hs
  have hpW : p ∈ u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0 := by rw [← hx, h]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hpW
  simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_add, Multiset.card_zero] at hs
  clear hp
  rcases hpW with e | e | e | e <;> subst p
  · simp [huv, f1] at hc
  · omega
  · omega
  · simp [f1.symm, f2.symm] at hc

theorem notI1_PB (x : MultisetPartition s) {v w : Multiset α} (hw1 : w ≠ v) (hw2 : w ≠ v + v)
    (hx : x.blocks = w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0) : ¬ I1 x := by
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have hw : w ≠ 0 := x.blocks_ne_zero w (by rw [hx]; simp)
  have cv := Multiset.card_pos.mpr hv
  have cw := Multiset.card_pos.mpr hw
  have f1 : v ≠ v + v := card_ne (by simp only [Multiset.card_add]; omega)
  refine not_I1 x (by rw [hx]; rfl) fun a b p h hp => ?_
  have hc := two_le_count a b p
  rw [← h, hx] at hc
  have hs := card_sum4 h hp
  rw [hx] at hs
  have hpW : p ∈ w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0 := by rw [← hx, h]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hpW
  simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_add, Multiset.card_zero] at hs
  clear hp
  rcases hpW with e | e | e | e <;> subst p
  · simp [hw1, hw2] at hc
  · omega
  · omega
  · simp [hw2.symm, f1.symm] at hc

theorem notI1_D (x : MultisetPartition s) {v : Multiset α}
    (hx : x.blocks = v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0) : ¬ I1 x := by
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have cv := Multiset.card_pos.mpr hv
  have f1 : v + v ≠ v + v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : v ≠ v + v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f3 : v ≠ v + v := card_ne (by simp only [Multiset.card_add]; omega)
  refine not_I1 x (by rw [hx]; rfl) fun a b p h hp => ?_
  have hc := two_le_count a b p
  rw [← h, hx] at hc
  have hs := card_sum4 h hp
  rw [hx] at hs
  have hpW : p ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0 := by rw [← hx, h]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hpW
  simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_add, Multiset.card_zero] at hs
  clear hp
  rcases hpW with e | e | e | e <;> subst p
  · omega
  · omega
  · simp [f3.symm, f1] at hc
  · simp [f2.symm, f1.symm] at hc

theorem I1_C (x : MultisetPartition s) {u v : Multiset α}
    (hx : x.blocks = (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0) : I1 x := by
  obtain ⟨e, he, heb⟩ := atom_of x (show x.blocks = u ::ₘ v ::ₘ (u + v) ::ₘ (u + v) ::ₘ 0 by
    rw [hx]; xperm)
  exact ⟨e, he, by rw [heb, npairs_ppp]⟩

theorem I2_of (x : MultisetPartition s) {a b c d a' b' c' d' : Multiset α}
    (h1 : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) (h2 : x.blocks = a' ::ₘ b' ::ₘ c' ::ₘ d' ::ₘ 0)
    (n1 : npairs ((a + b) ::ₘ c ::ₘ d ::ₘ 0) = 3) (n2 : npairs ((a' + b') ::ₘ c' ::ₘ d' ::ₘ 0) = 3)
    (hne : (a + b) ::ₘ c ::ₘ d ::ₘ 0 ≠ (a' + b') ::ₘ c' ::ₘ d' ::ₘ 0) : I2 x := by
  obtain ⟨e1, he1, hb1⟩ := atom_of x h1
  obtain ⟨e2, he2, hb2⟩ := atom_of x h2
  refine ⟨e1, e2, fun e => hne ?_, he1, he2, by rw [hb1]; exact n1, by rw [hb2]; exact n2⟩
  rw [← hb1, ← hb2, e]

theorem I2_C (x : MultisetPartition s) {u v : Multiset α} (huv : u ≠ v)
    (hx : x.blocks = (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0) : I2 x := by
  have hu : u ≠ 0 := x.blocks_ne_zero u (by rw [hx]; simp)
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have cu := Multiset.card_pos.mpr hu
  have cv := Multiset.card_pos.mpr hv
  have f1 : u + v + u ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : u + v + u ≠ v := card_ne (by simp only [Multiset.card_add]; omega)
  have f3 : u + v ≠ v := card_ne (by simp only [Multiset.card_add]; omega)
  have f4 : u + v + v ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f5 : u + v + v ≠ u := card_ne (by simp only [Multiset.card_add]; omega)
  have f6 : u + v ≠ u := card_ne (by simp only [Multiset.card_add]; omega)
  refine I2_of x (a := u + v) (b := u) (c := u + v) (d := v) (a' := u + v) (b' := v) (c' := u + v)
    (d' := u) (by rw [hx]; xperm) (by rw [hx]; xperm) (np3' f1 f2 f3) (np3' f4 f5 f6) ?_
  intro h
  have k1 : u ≠ u + v + u := card_ne (by simp only [Multiset.card_add]; omega)
  have := congrArg (Multiset.count u) h
  simp [k1, f6.symm, huv, f5.symm] at this

theorem I2_PA (x : MultisetPartition s) {u v : Multiset α} (huv : u ≠ v) (hu2 : u ≠ v + v)
    (hx : x.blocks = u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0) : I2 x := by
  have hu : u ≠ 0 := x.blocks_ne_zero u (by rw [hx]; simp)
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have cu := Multiset.card_pos.mpr hu
  have cv := Multiset.card_pos.mpr hv
  have f1 : v + v ≠ u := hu2.symm
  have f2 : v + v ≠ u + v := fun e => huv (add_right_cancel e).symm
  have f3 : u ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f4 : v + (u + v) ≠ u := card_ne (by simp only [Multiset.card_add]; omega)
  have f5 : v + (u + v) ≠ v := card_ne (by simp only [Multiset.card_add]; omega)
  have f6 : v ≠ v + v := card_ne (by simp only [Multiset.card_add]; omega)
  refine I2_of x (a := v) (b := v) (c := u) (d := u + v) (a' := v) (b' := u + v) (c' := u)
    (d' := v) (by rw [hx]; xperm) (by rw [hx]; xperm) (np3' f1 f2 f3) (np3' f4 f5 huv) ?_
  intro h
  have := congrArg (Multiset.count v) h
  have k1 : v ≠ u + v := card_ne (by simp only [Multiset.card_add]; omega)
  simp [f6, huv, huv.symm, f3.symm, f5, f5.symm, f2.symm, f1.symm, k1] at this

theorem I2_PB (x : MultisetPartition s) {v w : Multiset α} (hw1 : w ≠ v) (hw2 : w ≠ v + v)
    (hw3 : w ≠ v + v + v) (hx : x.blocks = w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0) : I2 x := by
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have hw : w ≠ 0 := x.blocks_ne_zero w (by rw [hx]; simp)
  have cv := Multiset.card_pos.mpr hv
  have cw := Multiset.card_pos.mpr hw
  have f1 : w + v ≠ v := card_ne (by simp only [Multiset.card_add]; omega)
  have f2 : w + v ≠ v + v := fun e => hw1 (add_right_cancel e)
  have f3 : v ≠ v + v := card_ne (by simp only [Multiset.card_add]; omega)
  have f4 : v + (v + v) ≠ w := by rw [← add_assoc]; exact hw3.symm
  have f5 : v + (v + v) ≠ v := card_ne (by simp only [Multiset.card_add]; omega)
  refine I2_of x (a := w) (b := v) (c := v) (d := v + v) (a' := v) (b' := v + v) (c' := w)
    (d' := v) (by rw [hx]) (by rw [hx]; xperm) (np3' f1 f2 f3) (np3' f4 f5 hw1) ?_
  intro h
  have k1 : w ≠ w + v := card_ne (by simp only [Multiset.card_add]; omega)
  have := congrArg (Multiset.count w) h
  simp [hw1, hw2, k1, f4.symm] at this

theorem notI2_D (x : MultisetPartition s) {v : Multiset α}
    (hx : x.blocks = v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0) : ¬ I2 x := by
  have hv : v ≠ 0 := x.blocks_ne_zero v (by rw [hx]; simp)
  have cv := Multiset.card_pos.mpr hv
  have key : ∀ e : Set.Ici x, x ⋖ e.1 → npairs e.1.blocks = 3 →
      e.1.blocks = (v + (v + v + v)) ::ₘ v ::ₘ (v + v) ::ₘ 0 ∨
        e.1.blocks = (v + (v + v + v)) ::ₘ (v + v) ::ₘ v ::ₘ 0 := by
    intro e he hn
    obtain ⟨a, b, p, q, h1, h2⟩ := atom_blocks x (by rw [hx]; rfl) he
    rw [h2] at hn ⊢
    obtain ⟨d1, d2, d3⟩ := (np_three _ _ _).2.mp hn
    have hsum := congrArg Multiset.sum h1
    rw [hx] at hsum
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
    have hp : p ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0 := by rw [← hx, h1]; simp
    have hq : q ∈ v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0 := by rw [← hx, h1]; simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hp hq
    have ab : a + b + (p + q) = v + (v + (v + v + (v + v + v))) := by
      rw [add_assoc, hsum]
    have cards := congrArg Multiset.card ab
    simp only [Multiset.card_add] at cards
    rcases hp with e | e | e | e <;> rcases hq with e' | e' | e' | e' <;> subst p <;> subst q <;>
      first
        | exact absurd rfl d3
        | (left; congr 1; apply add_right_cancel (b := v + (v + v)); rw [ab]; abel)
        | (right; congr 1; apply add_right_cancel (b := v + v + v); rw [ab]; abel)
        | (exfalso; apply d2; apply add_right_cancel (b := v + (v + v + v)); rw [ab]; abel)
        | (exfalso; apply d1; apply add_right_cancel (b := v + v + v + v); rw [ab]; abel)
        | (exfalso; apply d1; apply add_right_cancel (b := v + v + (v + v + v)); rw [ab]; abel)
        | (exfalso; apply d2; apply add_right_cancel (b := v + v + v + (v + v)); rw [ab]; abel)
  rintro ⟨e1, e2, hne, h1, h2, n1, n2⟩
  have sw : (v + (v + v + v)) ::ₘ v ::ₘ (v + v) ::ₘ 0 = (v + (v + v + v)) ::ₘ (v + v) ::ₘ v ::ₘ 0 := by
    rw [Multiset.cons_swap v (v + v)]
  apply hne
  apply Subtype.ext
  apply MultisetPartition.ext
  rcases key e1 h1 n1 with k1 | k1 <;> rcases key e2 h2 n2 with k2 | k2 <;> rw [k1, k2]
  · exact sw
  · exact sw.symm

/-! ### The four classes -/

/-- The class `PA = {u, v, v, u+v}` (`u ≠ v`, `u ≠ 2v`). -/
def ExcPA (W : Multiset (Multiset α)) : Prop :=
  ∃ u v, u ≠ v ∧ u ≠ v + v ∧ W = {u, v, v, u + v}

/-- The class `PB = {w, v, v, 2v}` (`w ≠ v, 2v, 3v`). -/
def ExcPB (W : Multiset (Multiset α)) : Prop :=
  ∃ v w, w ≠ v ∧ w ≠ v + v ∧ w ≠ v + v + v ∧ W = {w, v, v, v + v}

theorem exc_cls {W : Multiset (Multiset α)} (h : Exc W) :
    (∃ u v, u ≠ v ∧ W = (u + v) ::ₘ (u + v) ::ₘ u ::ₘ v ::ₘ 0) ∨
    (∃ u v, u ≠ v ∧ u ≠ v + v ∧ W = u ::ₘ v ::ₘ v ::ₘ (u + v) ::ₘ 0) ∨
    (∃ v w, w ≠ v ∧ w ≠ v + v ∧ w ≠ v + v + v ∧ W = w ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0) ∨
    (∃ v, W = v ::ₘ v ::ₘ (v + v) ::ₘ (v + v + v) ::ₘ 0) := by
  rcases h with ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨v, w, h1, h2, rfl⟩
  · exact Or.inl ⟨u, v, huv, rfl⟩
  · by_cases hu : u = v + v
    · subst hu
      refine Or.inr (Or.inr (Or.inr ⟨v, ?_⟩))
      show (v + v) ::ₘ v ::ₘ v ::ₘ (v + v + v) ::ₘ 0 = _
      xperm
    · exact Or.inr (Or.inl ⟨u, v, huv, hu, rfl⟩)
  · by_cases hw : w = v + v + v
    · subst hw
      refine Or.inr (Or.inr (Or.inr ⟨v, ?_⟩))
      show (v + v + v) ::ₘ v ::ₘ v ::ₘ (v + v) ::ₘ 0 = _
      xperm
    · exact Or.inr (Or.inr (Or.inl ⟨v, w, h1, h2, hw, rfl⟩))

/-! ### Inverting a renaming -/

theorem rel_inv (x : MultisetPartition s) (y : MultisetPartition t) (π' : Multiset β → Multiset α)
    (hinj : ∀ a ∈ y.blocks, ∀ b ∈ y.blocks, π' a = π' b → a = b) (hmap : y.blocks.map π' = x.blocks)
    (hrel : RelP y.blocks π') :
    ∃ π : Multiset α → Multiset β, (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      x.blocks.map π = y.blocks ∧ RelP x.blocks π := by
  classical
  let π : Multiset α → Multiset β := fun a =>
    if h : ∃ b ∈ y.blocks, π' b = a then h.choose else 0
  have back : ∀ b ∈ y.blocks, π (π' b) = b := by
    intro b hb
    have h : ∃ c ∈ y.blocks, π' c = π' b := ⟨b, hb, rfl⟩
    simp only [π, dif_pos h]
    exact hinj _ h.choose_spec.1 _ hb h.choose_spec.2
  have fwd : ∀ a ∈ x.blocks, π' (π a) = a := by
    intro a ha
    rw [← hmap] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    rw [back b hb]
  have mapS : ∀ S ≤ x.blocks, (S.map π).map π' = S := by
    intro S hS
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id S]
    exact Multiset.map_congr rfl fun a ha => fwd a (Multiset.mem_of_le hS ha)
  have hxy : x.blocks.map π = y.blocks := by
    rw [← hmap, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id y.blocks]
    exact Multiset.map_congr rfl fun b hb => back b hb
  refine ⟨π, fun a ha b hb h => by rw [← fwd a ha, ← fwd b hb, h], hxy, ?_⟩
  intro S T hST hS hT hne
  have hS' : S ≤ x.blocks := le_trans (Multiset.le_add_right S T) hST
  have hT' : T ≤ x.blocks := le_trans (Multiset.le_add_left T S) hST
  have le' : S.map π + T.map π ≤ y.blocks := by
    rw [← Multiset.map_add, ← hxy]; exact Multiset.map_le_map hST
  have ne' : S.map π + T.map π ≠ y.blocks := by
    intro h
    apply hne
    rw [← mapS S hS', ← mapS T hT', ← Multiset.map_add, h, hmap]
  have := hrel (S.map π) (T.map π) le' (by simpa using hS) (by simpa using hT) ne'
  rw [mapS S hS', mapS T hT'] at this
  exact this.symm

/-! ### The main theorem -/

theorem types_of_exc (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (h3 : 3 ≤ x.blocks.toFinset.card) (h4 : x.blocks.card = 4) :
    3 ≤ y.blocks.toFinset.card := by
  have hnp : npairs x.blocks = npairs y.blocks := by
    have := npairs_iso Φ ⟨x, Set.mem_Ici.mpr le_rfl⟩
    rw [bot_map] at this
    exact this
  have hx : 4 ≤ npairs x.blocks := by
    rw [np_formula]
    by_cases h : x.blocks.toFinset.card = 3
    · have : nrep x.blocks ≠ 0 := fun h0 => by
        have hn := nodup_of_nrep h0
        rw [Multiset.toFinset_card_of_nodup hn] at h; omega
      rw [h]
      have : Nat.choose 3 2 = 3 := by decide
      omega
    · have h4' : 4 ≤ x.blocks.toFinset.card := by omega
      have := Nat.choose_le_choose 2 h4'
      have : Nat.choose 4 2 = 6 := by decide
      omega
  by_contra hy
  have hle := nrep_le y.blocks
  rw [hnp, np_formula] at hx
  have hc : y.blocks.toFinset.card.choose 2 ≤ 1 := by
    interval_cases h : y.blocks.toFinset.card <;> decide
  omega

/-- **Upper intervals, at least three different blocks, exceptions included.**  The upper intervals
above `x` and `y` are isomorphic if and only if some bijection of the blocks carries the relations
`ΣS = ΣT` to each other, or one of `x`, `y` is of the form `{u, v, v, u+v}` and the other of the
form `{w, v, v, 2v}`. -/
theorem upper_iso_iff_multi3_exc (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      (∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) ∨
      (ExcPA x.blocks ∧ ExcPB y.blocks) ∨ (ExcPB x.blocks ∧ ExcPA y.blocks) := by
  constructor
  · rintro ⟨Φ⟩
    by_cases hE : Exc x.blocks
    swap
    · exact Or.inl ((upper_iso_iff_multi3 x y h3 hE).mp ⟨Φ⟩)
    have h4 := exc_card hE
    have hy3 := types_of_exc x y Φ h3 h4
    by_cases hEy : Exc y.blocks
    swap
    · obtain ⟨π', hinj, hmap, hrel⟩ := (upper_iso_iff_multi3 y x hy3 hEy).mp ⟨Φ.symm⟩
      exact Or.inl (rel_inv x y π' hinj hmap hrel)
    have nzx := x.blocks_ne_zero
    have nzy := y.blocks_ne_zero
    rcases exc_cls hE with ⟨u, v, huv, hx⟩ | ⟨u, v, huv, hu2, hx⟩ | ⟨v, w, hw1, hw2, hw3, hx⟩ |
        ⟨v, hx⟩ <;>
      rcases exc_cls hEy with ⟨u', v', huv', hy⟩ | ⟨u', v', huv', hu2', hy⟩ |
        ⟨v', w', hw1', hw2', hw3', hy⟩ | ⟨v', hy⟩
    -- x in C
    · obtain ⟨π, hi, hm, hr⟩ := relC huv huv' (nzx u (by rw [hx]; simp)) (nzx v (by rw [hx]; simp))
        (nzy u' (by rw [hy]; simp)) (nzy v' (by rw [hy]; simp))
      left; rw [hx, hy]; exact ⟨π, hi, hm, hr⟩
    · exact absurd (I1_iso x y Φ (I1_C x hx)) (notI1_PA y huv' hy)
    · exact absurd (I1_iso x y Φ (I1_C x hx)) (notI1_PB y hw1' hw2' hy)
    · exact absurd (I1_iso x y Φ (I1_C x hx)) (notI1_D y hy)
    -- x in PA
    · exact absurd (I1_iso y x Φ.symm (I1_C y hy)) (notI1_PA x huv hx)
    · obtain ⟨π, hi, hm, hr⟩ := relPA huv huv' hu2 hu2' (nzx u (by rw [hx]; simp))
        (nzx v (by rw [hx]; simp)) (nzy u' (by rw [hy]; simp)) (nzy v' (by rw [hy]; simp))
      left; rw [hx, hy]; exact ⟨π, hi, hm, hr⟩
    · exact Or.inr (Or.inl ⟨⟨u, v, huv, hu2, hx⟩, ⟨v', w', hw1', hw2', hw3', hy⟩⟩)
    · exact absurd (I2_iso x y Φ (I2_PA x huv hu2 hx)) (notI2_D y hy)
    -- x in PB
    · exact absurd (I1_iso y x Φ.symm (I1_C y hy)) (notI1_PB x hw1 hw2 hx)
    · exact Or.inr (Or.inr ⟨⟨v, w, hw1, hw2, hw3, hx⟩, ⟨u', v', huv', hu2', hy⟩⟩)
    · obtain ⟨π, hi, hm, hr⟩ := relPB hw1 hw2 hw3 hw1' hw2' hw3' (nzx v (by rw [hx]; simp))
        (nzx w (by rw [hx]; simp)) (nzy v' (by rw [hy]; simp)) (nzy w' (by rw [hy]; simp))
      left; rw [hx, hy]; exact ⟨π, hi, hm, hr⟩
    · exact absurd (I2_iso x y Φ (I2_PB x hw1 hw2 hw3 hx)) (notI2_D y hy)
    -- x in D
    · exact absurd (I1_iso y x Φ.symm (I1_C y hy)) (notI1_D x hx)
    · exact absurd (I2_iso y x Φ.symm (I2_PA y huv' hu2' hy)) (notI2_D x hx)
    · exact absurd (I2_iso y x Φ.symm (I2_PB y hw1' hw2' hw3' hy)) (notI2_D x hx)
    · obtain ⟨π, hi, hm, hr⟩ := relD4 (nzx v (by rw [hx]; simp)) (nzy v' (by rw [hy]; simp))
      left; rw [hx, hy]; exact ⟨π, hi, hm, hr⟩
  · rintro (⟨π, hinj, hπ, hrel⟩ | ⟨⟨u, v, huv, hu2, hx⟩, ⟨v', w', hw1', hw2', hw3', hy⟩⟩ |
        ⟨⟨v, w, hw1, hw2, hw3, hx⟩, ⟨u', v', huv', hu2', hy⟩⟩)
    · exact ici_iso_of_rel x y π hinj hπ hrel
    · -- `x ≅ xE2 ≅ xE1 ≅ y`
      have hE2 : xE2.blocks = ({0} : Multiset (Fin 2)) ::ₘ {1} ::ₘ {1} ::ₘ ({0} + {1}) ::ₘ 0 := by
        decide
      have hE1 : xE1.blocks = ({0} : Multiset (Fin 2)) ::ₘ {1} ::ₘ {1} ::ₘ ({1} + {1}) ::ₘ 0 := by
        decide
      obtain ⟨π1, i1, m1, r1⟩ := relPA (u' := ({0} : Multiset (Fin 2))) (v' := {1}) huv
        (by decide) hu2 (by decide) (x.blocks_ne_zero u (by rw [hx]; simp))
        (x.blocks_ne_zero v (by rw [hx]; simp)) (by decide) (by decide)
      obtain ⟨π2, i2, m2, r2⟩ := relPB (v := ({1} : Multiset (Fin 2))) (w := {0}) (v' := v')
        (w' := w') (by decide) (by decide) (by decide) hw1' hw2' hw3' (by decide) (by decide)
        (y.blocks_ne_zero v' (by rw [hy]; simp)) (y.blocks_ne_zero w' (by rw [hy]; simp))
      obtain ⟨A⟩ := ici_iso_of_rel x xE2 π1 (by rw [hx]; exact i1) (by rw [hx, hE2]; exact m1)
        (by rw [hx]; exact r1)
      obtain ⟨B⟩ := ici_iso_of_rel xE1 y π2 (by rw [hE1]; exact i2) (by rw [hE1, hy]; exact m2)
        (by rw [hE1]; exact r2)
      obtain ⟨E⟩ := upper_iso_example
      exact ⟨(A.trans E.symm).trans B⟩
    · -- `x ≅ xE1 ≅ xE2 ≅ y`
      have hE2 : xE2.blocks = ({0} : Multiset (Fin 2)) ::ₘ {1} ::ₘ {1} ::ₘ ({0} + {1}) ::ₘ 0 := by
        decide
      have hE1 : xE1.blocks = ({0} : Multiset (Fin 2)) ::ₘ {1} ::ₘ {1} ::ₘ ({1} + {1}) ::ₘ 0 := by
        decide
      obtain ⟨π1, i1, m1, r1⟩ := relPB (v' := ({1} : Multiset (Fin 2))) (w' := {0}) hw1 hw2 hw3
        (by decide) (by decide) (by decide) (x.blocks_ne_zero v (by rw [hx]; simp))
        (x.blocks_ne_zero w (by rw [hx]; simp)) (by decide) (by decide)
      obtain ⟨π2, i2, m2, r2⟩ := relPA (u := ({0} : Multiset (Fin 2))) (v := {1}) (u' := u')
        (v' := v') (by decide) huv' (by decide) hu2' (by decide) (by decide)
        (y.blocks_ne_zero u' (by rw [hy]; simp)) (y.blocks_ne_zero v' (by rw [hy]; simp))
      obtain ⟨A⟩ := ici_iso_of_rel x xE1 π1 (by rw [hx]; exact i1) (by rw [hx, hE1]; exact m1)
        (by rw [hx]; exact r1)
      obtain ⟨B⟩ := ici_iso_of_rel xE2 y π2 (by rw [hE2]; exact i2) (by rw [hE2, hy]; exact m2)
        (by rw [hE2]; exact r2)
      obtain ⟨E⟩ := upper_iso_example
      exact ⟨(A.trans E).trans B⟩

end multiExc

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.upper_iso_iff_multi3_exc
