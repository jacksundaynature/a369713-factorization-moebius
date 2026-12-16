import ClassificationUpperD

/-!
# Upper intervals with pairwise distinct blocks

`upper_iso_iff_distinct`: if the blocks of `x` are pairwise distinct and there are at least three of them,
then an isomorphism between the upper intervals above `x` and `y` gives a bijection of the blocks
that carries the relations between sums of blocks to each other, and conversely (`ici_iso_of_rel`). `iso_induced` says that every
isomorphism is induced by a bijection of the blocks when there are at least four blocks.
-/

namespace OMA.S_oeis_a369713

open Multiset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- Every isomorphism is induced by a map of the blocks. -/
theorem iso_induced (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : x.blocks.Nodup) (h4 : 4 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ (π : Multiset α → Multiset β) (hπ : x.blocks.map π = y.blocks),
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hπ A) := by
  have hy : y.blocks.Nodup := nodup_of_ici_iso x y Φ hx (by omega)
  obtain ⟨π, hπ, hat⟩ := thm_distinct x y hx h4 Φ
  exact ⟨π, hπ, transfer x y hx hy Φ π hπ hat⟩

omit [DecidableEq β] in
/-- Three blocks: any bijection of the blocks will do. -/
theorem rigid_three (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : x.blocks.Nodup) (hy : y.blocks.Nodup) (h3 : x.blocks.card = 3)
    (h3' : y.blocks.card = 3) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  obtain ⟨a, b, c, hW⟩ := Multiset.card_eq_three.mp h3
  obtain ⟨a', b', c', hW'⟩ := Multiset.card_eq_three.mp h3'
  have hab : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rw [hW] at hx
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, not_or] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1⟩
  let π : Multiset α → Multiset β := fun z => if z = a then a' else if z = b then b' else c'
  have hmap : x.blocks.map π = y.blocks := by
    rw [hW, hW']
    simp [π, hab.1.symm, hab.2.1.symm, hab.2.2.symm]
  refine ⟨π, hmap, fun S T hle hS hT hne => ?_⟩
  have hlt : (S + T).card < 3 := h3 ▸ Multiset.card_lt_card (lt_of_le_of_ne hle hne)
  rw [Multiset.card_add] at hlt
  have h1 := Multiset.card_pos.mpr hS
  have h2 := Multiset.card_pos.mpr hT
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.mp (by omega : S.card = 1)
  obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp (by omega : T.card = 1)
  have hp : p ∈ x.blocks := Multiset.mem_of_le hle (by simp)
  have hq : q ∈ x.blocks := Multiset.mem_of_le hle (by simp)
  simp only [Multiset.sum_singleton, Multiset.map_singleton]
  exact ⟨fun h => h ▸ rfl, fun h => Multiset.inj_on_of_nodup_map (hmap ▸ hy) p hp q hq h⟩

/-- Pairwise distinct blocks, at least three: the upper interval above `x` is isomorphic to the
upper interval above `y` if and only if some bijection of the blocks carries the relations
`ΣS = ΣT` (`S + T` a proper sub-multiset of the blocks) to each other. -/
theorem upper_iso_iff_distinct (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : x.blocks.Nodup) (h3 : 3 ≤ x.blocks.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  constructor
  · rintro ⟨Φ⟩
    have hy : y.blocks.Nodup := nodup_of_ici_iso x y Φ hx h3
    have key : ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
      rcases Nat.eq_or_lt_of_le h3 with h | h
      · exact rigid_three x y hx hy h.symm ((card_le_of_ici_iso x y Φ (by omega)).2 ▸ h.symm)
      · obtain ⟨π, hπ, hat⟩ := thm_distinct x y hx h Φ
        exact ⟨π, hπ, transfer_rel x y hx hy Φ π hπ hat⟩
    obtain ⟨π, hπ, hrel⟩ := key
    exact ⟨π, Multiset.inj_on_of_nodup_map (hπ ▸ hy), hπ, hrel⟩
  · rintro ⟨π, hinj, hπ, hrel⟩
    exact ici_iso_of_rel x y π hinj hπ hrel

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.thm_distinct
#print axioms OMA.S_oeis_a369713.iso_induced
#print axioms OMA.S_oeis_a369713.upper_iso_iff_distinct
