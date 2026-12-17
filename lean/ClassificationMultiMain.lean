import ClassificationMultiA

/-!
# Upper intervals with repeated blocks: the frame of the final statement

* `rel_of_induced`: if `Φ` is induced by a map of blocks `π`, the proper relations `Σ S = Σ T`
  transfer (no `Nodup`; `S` and `T` may share block values).
* `iso_iff_rel_of`: with at least eleven block values, and given the second half (B) as the
  hypothesis `hB` (an isomorphism that follows `π` on the atoms is induced by `π`), the upper intervals
  are isomorphic iff there is an injective `π` with `x.blocks.map π = y.blocks` that keeps the proper
  relations. The converse direction is `ici_iso_of_rel`, which does not use `Nodup`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiMain

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- **The relations transfer** under an induced isomorphism (blocks may repeat). -/
theorem rel_of_induced (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (π : Multiset α → Multiset β)
    (hmapπ : x.blocks.map π = y.blocks)
    (main : ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hmapπ A)) :
    ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  intro S T0 hST hS hT0 hne
  have hRm : x.blocks - (S + T0) ≠ 0 := by
    intro h
    exact hne (le_antisymm hST (tsub_eq_zero_iff_le.mp h))
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hRm
  obtain ⟨Q, hQ⟩ := Multiset.exists_cons_of_mem hr
  have hWd : x.blocks = S + T0 + r ::ₘ Q := by rw [← hQ, add_tsub_cancel_of_le hST]
  have mr : r ∈ x.blocks := by rw [hWd]; simp
  have hr0 : r ≠ 0 := h0 r mr
  have hpr0 : π r ≠ 0 :=
    y.blocks_ne_zero _ (by rw [← hmapπ]; exact Multiset.mem_map_of_mem _ mr)
  obtain ⟨A1, hA1⟩ : ∃ A1 : MultisetPartition x.blocks,
      A1.blocks = S ::ₘ (r ::ₘ T0) ::ₘ singletons Q := by
    refine ⟨⟨S ::ₘ (r ::ₘ T0) ::ₘ singletons Q, ?_, ?_⟩, rfl⟩
    · rw [Multiset.sum_cons, Multiset.sum_cons, sum_singletons, hWd]
      simp only [← Multiset.singleton_add]; abel
    · intro G hG
      simp only [Multiset.mem_cons] at hG
      rcases hG with rfl | rfl | hG
      · exact hS
      · exact Multiset.cons_ne_zero
      · exact singletons_ne_zero Q G hG
  obtain ⟨A2, hA2⟩ : ∃ A2 : MultisetPartition x.blocks,
      A2.blocks = (r ::ₘ S) ::ₘ T0 ::ₘ singletons Q := by
    refine ⟨⟨(r ::ₘ S) ::ₘ T0 ::ₘ singletons Q, ?_, ?_⟩, rfl⟩
    · rw [Multiset.sum_cons, Multiset.sum_cons, sum_singletons, hWd]
      simp only [← Multiset.singleton_add]; abel
    · intro G hG
      simp only [Multiset.mem_cons] at hG
      rcases hG with rfl | rfl | hG
      · exact Multiset.cons_ne_zero
      · exact hT0
      · exact singletons_ne_zero Q G hG
  have up1 : (upMap x A1).1.blocks = S.sum ::ₘ (r + T0.sum) ::ₘ Q := by
    rw [upMap_blocks, hA1]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have up2 : (upMap x A2).1.blocks = (r + S.sum) ::ₘ T0.sum ::ₘ Q := by
    rw [upMap_blocks, hA2]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have uy1 : (upMap y (ren π hmapπ A1)).1.blocks =
      (S.map π).sum ::ₘ (π r + (T0.map π).sum) ::ₘ Q.map π := by
    show ((A1.blocks.map (Multiset.map π)).map Multiset.sum) = _
    rw [hA1]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have uy2 : (upMap y (ren π hmapπ A2)).1.blocks =
      (π r + (S.map π).sum) ::ₘ (T0.map π).sum ::ₘ Q.map π := by
    show ((A2.blocks.map (Multiset.map π)).map Multiset.sum) = _
    rw [hA2]
    simp [singletons, Multiset.map_map, Function.comp_def]
  have ex : upMap x A1 = upMap x A2 ↔ S.sum = T0.sum := by
    rw [← rel_iff (Q := Q) hr0, ← up1, ← up2]
    constructor
    · intro h; rw [h]
    · intro h; exact Subtype.ext (MultisetPartition.ext h)
  have ey : upMap y (ren π hmapπ A1) = upMap y (ren π hmapπ A2) ↔
      (S.map π).sum = (T0.map π).sum := by
    rw [← rel_iff (Q := Q.map π) hpr0, ← uy1, ← uy2]
    constructor
    · intro h; rw [h]
    · intro h; exact Subtype.ext (MultisetPartition.ext h)
  rw [← ex, ← ey, ← main A1, ← main A2]
  exact Φ.injective.eq_iff.symm

/-- The second half (B) for a fixed `x`: an isomorphism that follows an injective `π` on the atoms
is induced by `π`. -/
def HalfB (x : MultisetPartition s) (t : Multiset β) : Prop :=
  ∀ (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y) (π : Multiset α → Multiset β)
    (hπ : x.blocks.map π = y.blocks),
    (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) →
    (∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)) →
    ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hπ A)

/-- **Final statement, with (B) as a hypothesis.** With at least six block values (the first half
needs six; the hypothesis `hB` carries whatever (B) needs), the upper intervals above `x` and `y`
are isomorphic iff some injective `π` carries the blocks of `x` to those of `y` and keeps the proper
relations. -/
theorem iso_iff_rel_of (x : MultisetPartition s) (y : MultisetPartition t)
    (h6 : 6 ≤ x.blocks.toFinset.card) (hB : HalfB x t) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β, (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨π, hπ, hinj, hat⟩ := multiA x y h6 Φ
    exact ⟨π, hinj, hπ, rel_of_induced x y Φ π hπ (hB y Φ π hπ hinj hat)⟩
  · rintro ⟨π, hinj, hπ, hrel⟩
    exact ici_iso_of_rel x y π hinj hπ hrel

/-- The same with the bound `11 ≤` of the final theorem. -/
theorem iso_iff_rel_of11 (x : MultisetPartition s) (y : MultisetPartition t)
    (h11 : 11 ≤ x.blocks.toFinset.card) (hB : HalfB x t) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β, (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=
  iso_iff_rel_of x y (by omega) hB

end multiMain

end OMA.S_oeis_a369713
