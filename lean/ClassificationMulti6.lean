import ClassificationMulti3
import ClassificationMultiTwoA

/-!
# Upper intervals above partitions with at least six blocks

For a partition `x` with at least six blocks there is no condition on the number of different
blocks and no exception: every isomorphism `[x, ⊤] ≃ [y, ⊤]` is induced by a map of the blocks
(`iso_induced_six`), and the two intervals are isomorphic if and only if some
multiplicity-preserving bijection of the blocks carries the relations `ΣS = ΣT` to each other
(`upper_iso_iff_six`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multi6

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- Every isomorphism is induced by a map of the blocks, at least six blocks. -/
theorem iso_induced_six (x : MultisetPartition s) (y : MultisetPartition t)
    (hk : 6 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ (π : Multiset α → Multiset β) (hπ : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hπ A) :=
  multiB6 HA3_holds x y Φ hk

/-- **Upper intervals, at least six blocks.**  Let `x` have at least six blocks.  The upper
interval above `x` is isomorphic to the upper interval above `y` if and only if some bijection of
the blocks, preserving multiplicities, carries the relations `ΣS = ΣT` (`S + T` a proper
sub-multiset of the blocks) to each other. -/
theorem upper_iso_iff_six (x : MultisetPartition s) (y : MultisetPartition t)
    (hk : 6 ≤ x.blocks.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨π, hπ, hinj, main⟩ := iso_induced_six x y hk Φ
    exact ⟨π, hinj, hπ, rel_of_induced x y Φ π hπ main⟩
  · rintro ⟨π, hinj, hπ, hrel⟩
    exact ici_iso_of_rel x y π hinj hπ hrel

end multi6

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.multiB6
#print axioms OMA.S_oeis_a369713.iso_induced_six
#print axioms OMA.S_oeis_a369713.upper_iso_iff_six
