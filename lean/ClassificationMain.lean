import ClassificationK

/-!
# The main theorem (Theorem 1.1)

`main_backward` ("⇐") is unconditional. `main_forward` and `main_iff` ("⇒") assume
`TheoremB` (Theorem 6.10 in the form stated here), which is proved separately.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section mainThm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Theorem B** (Theorem 6.10, in the form used here; proved separately): for normal `x`, `y`,
every bad element of an isomorphism `Φ` lies in a crossed twin pair whose two members pack into a
split-off component of one of the nine kinds. The first half is `theoremA`. -/
def TheoremB (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t),
    IsNormal (nonunit x.blocks) → IsNormal (nonunit y.blocks) →
    ∀ (Φ : Set.Iic x ≃o Set.Iic y) (e : Set.Iic x), IsBad Φ e →
      ∃ (p q : Set.Iic x) (k : ℕ), (e = p ∨ e = q) ∧
        TwinOf k (nonunit p.1.blocks) (nonunit q.1.blocks) ∧
        TwinOf k (nonunit (Φ q).1.blocks) (nonunit (Φ p).1.blocks) ∧
        ∃ K, NineKind K ∧ SplitOff (nonunit x.blocks) K ∧ Pack (nonunit p.1.blocks) K ∧
          Pack (nonunit q.1.blocks) K

/-- **Conditional on Theorem B.** Between normal forms, an isomorphism exists only if a good
one does (the repair of Theorem 1.2: compose with automorphisms of the small components). -/
theorem good_exists (hB : TheoremB α β) {s : Multiset α} {t : Multiset β}
    {x : MultisetPartition s} {y : MultisetPartition t} (hxN : IsNormal (nonunit x.blocks))
    (hyN : IsNormal (nonunit y.blocks)) (Φ : Set.Iic x ≃o Set.Iic y) :
    ∃ Ψ : Set.Iic x ≃o Set.Iic y, Good Ψ := by
  suffices H : ∀ (m : ℕ) (Φ : Set.Iic x ≃o Set.Iic y), {e | IsBad Φ e}.ncard = m →
      ∃ Ψ : Set.Iic x ≃o Set.Iic y, Good Ψ from H _ Φ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Φ hm
    by_cases h0 : ∀ e, ¬ IsBad Φ e
    · exact ⟨Φ, (good_iff_noBad Φ).mpr h0⟩
    · simp only [not_forall, not_not] at h0
      obtain ⟨e, he⟩ := h0
      obtain ⟨p, q, k, hepq, -, -, K, hNK, hSK, hpK, hqK⟩ := hB x y hxN hyN Φ e he
      have heK : Pack (nonunit e.1.blocks) K := by
        rcases hepq with rfl | rfl
        · exact hpK
        · exact hqK
      obtain ⟨A, hA⟩ := step_kind hxN hyN Φ hNK hSK e he heK
      exact ih _ (hm ▸ hA) (A.trans Φ) rfl

/-- The partition realising the normal form of `x̄`, and `[0̂, x] ≅ [0̂, x']`. -/
theorem exists_normal_partition {s : Multiset α} (x : MultisetPartition s) :
    ∃ (s' : Multiset α) (x' : MultisetPartition s'),
      nonunit x'.blocks = normalForm (nonunit x.blocks) ∧ Nonempty (Set.Iic x ≃o Set.Iic x') := by
  have h2 := rtg_two_le (normalForm_spec (nonunit x.blocks)).1 (two_le_of_nonunit x)
  refine ⟨_, ofBlocks _ (ne_zero_of_two_le_all h2), nonunit_ofBlocks h2, ?_⟩
  exact iic_iso_normalForm x _ (nonunit_ofBlocks h2)

/-- **Main theorem, "⇐"** (unconditional): a gluing between the normal forms gives
`[0̂, x] ≅ [0̂, y]`. -/
theorem main_backward {s : Multiset α} {t : Multiset β} (x : MultisetPartition s)
    (y : MultisetPartition t) {ψ : Multiset α → Multiset β} {φ : Multiset β → Multiset α}
    (h : Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ) :
    Nonempty (Set.Iic x ≃o Set.Iic y) := by
  obtain ⟨s', x', hx', ⟨e1⟩⟩ := exists_normal_partition x
  obtain ⟨t', y', hy', ⟨e2⟩⟩ := exists_normal_partition y
  obtain ⟨Θ, -⟩ := iso_of_gluing (x := x') (y := y') (by rw [hx', hy']; exact h)
  exact ⟨(e1.trans Θ).trans e2.symm⟩

/-- **Main theorem, "⇒"**, conditional on Theorem B. -/
theorem main_forward (hB : TheoremB α β) {s : Multiset α} {t : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Iic x ≃o Set.Iic y) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ := by
  obtain ⟨s', x', hx', ⟨e1⟩⟩ := exists_normal_partition x
  obtain ⟨t', y', hy', ⟨e2⟩⟩ := exists_normal_partition y
  have hxN : IsNormal (nonunit x'.blocks) := by rw [hx']; exact isNormal_normalForm _
  have hyN : IsNormal (nonunit y'.blocks) := by rw [hy']; exact isNormal_normalForm _
  obtain ⟨Ψ, hΨ⟩ := good_exists hB hxN hyN (e1.symm.trans (Φ.trans e2))
  obtain ⟨ψ, φ, hgl, -⟩ := lemmaS Ψ hΨ
  rw [hx', hy'] at hgl
  exact ⟨ψ, φ, hgl⟩

/-- **Theorem 1.1** (main theorem), conditional on Theorem B: `[0̂, x] ≅ [0̂, y]` if and only if
there is a gluing from `N(x̄)` to `N(ȳ)`. -/
theorem main_iff (hB : TheoremB α β) {s : Multiset α} {t : Multiset β}
    (x : MultisetPartition s) (y : MultisetPartition t) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ := by
  constructor
  · rintro ⟨Φ⟩; exact main_forward hB x y Φ
  · rintro ⟨ψ, φ, h⟩; exact main_backward x y h

end mainThm

end OMA.S_oeis_a369713
