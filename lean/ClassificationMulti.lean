import ClassificationMultiMain
import ClassificationMultiA5
import ClassificationMultiB

/-!
# Upper intervals above partitions with repeated blocks

`ClassificationDistinct` treats a partition `x` with pairwise different blocks.  Here the blocks
of `x` may repeat; instead `x` has at least five different blocks.  Then every isomorphism
`[x, ⊤] ≃ [y, ⊤]` is induced by a map of the blocks (`iso_induced_multi`), and the two intervals
are isomorphic if and only if some multiplicity-preserving bijection of the blocks carries the
relations `ΣS = ΣT` to each other (`upper_iso_iff_multi`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multi

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The hypothesis `HA` of `multiB` is the theorem `multiA5`. -/
theorem HA_holds : HA α β := fun _ _ x' y' Φ' h5 => by
  obtain ⟨π, hπ, hinj, hat⟩ := multiA5 x' y' h5 Φ'
  exact ⟨⟨π, hπ, hinj, hat⟩⟩

/-- Every isomorphism is induced by a map of the blocks. -/
theorem iso_induced_multi (x : MultisetPartition s) (y : MultisetPartition t)
    (h5 : 5 ≤ x.blocks.toFinset.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ (π : Multiset α → Multiset β) (hπ : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hπ A) :=
  multiB HA_holds x y Φ h5

/-- **Upper intervals, repeated blocks allowed.**  Let `x` have at least five different blocks.
The upper interval above `x` is isomorphic to the upper interval above `y` if and only if some
bijection of the blocks, preserving multiplicities, carries the relations `ΣS = ΣT` (`S + T` a
proper sub-multiset of the blocks) to each other. -/
theorem upper_iso_iff_multi (x : MultisetPartition s) (y : MultisetPartition t)
    (h5 : 5 ≤ x.blocks.toFinset.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨π, hπ, hinj, main⟩ := iso_induced_multi x y h5 Φ
    exact ⟨π, hinj, hπ, rel_of_induced x y Φ π hπ main⟩
  · rintro ⟨π, hinj, hπ, hrel⟩
    exact ici_iso_of_rel x y π hinj hπ hrel

end multi

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.multiA5
#print axioms OMA.S_oeis_a369713.multiB
#print axioms OMA.S_oeis_a369713.iso_induced_multi
#print axioms OMA.S_oeis_a369713.upper_iso_iff_multi
