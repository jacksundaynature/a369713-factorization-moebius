import ClassificationMulti
import ClassificationMultiT3e
import ClassificationUpperR

/-!
# Upper intervals above partitions with at least three different blocks

`ClassificationMulti` treats partitions with at least four different blocks.  Here three different
blocks are enough, apart from three families `Exc` of block multisets, all with four blocks:
`{u+v, u+v, u, v}`, `{u, v, v, u+v}` and `{w, v, v, 2v}`.  In particular there is no exception with
five or more blocks (`upper_iso_iff_multi3_card`).  The two partitions of `upper_iso_example`,
which show that the statement fails without such a hypothesis, lie in `Exc`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multi3

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The hypothesis `HA3` of `multiB3` is the theorem `multiA3T`. -/
theorem HA3_holds : HA3 α β := fun _ _ x' y' Φ' h3 hE => by
  obtain ⟨π, hπ, hinj, hat⟩ := multiA3T x' y' h3 hE Φ'
  exact ⟨⟨π, hπ, hinj, hat⟩⟩

/-- Every isomorphism is induced by a map of the blocks. -/
theorem iso_induced_multi3 (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ (π : Multiset α → Multiset β) (hπ : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hπ A) :=
  multiB3 HA3_holds x y Φ h3 hE

/-- **Upper intervals, at least three different blocks.**  Let `x` have at least three different
blocks and let its blocks not be one of the exceptions `Exc`.  The upper interval above `x` is
isomorphic to the upper interval above `y` if and only if some bijection of the blocks, preserving
multiplicities, carries the relations `ΣS = ΣT` (`S + T` a proper sub-multiset of the blocks) to
each other. -/
theorem upper_iso_iff_multi3 (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨π, hπ, hinj, main⟩ := iso_induced_multi3 x y h3 hE Φ
    exact ⟨π, hinj, hπ, rel_of_induced x y Φ π hπ main⟩
  · rintro ⟨π, hinj, hπ, hrel⟩
    exact ici_iso_of_rel x y π hinj hπ hrel

/-- With at least three different blocks and at least five blocks there is no exception. -/
theorem upper_iso_iff_multi3_card (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hk : 5 ≤ x.blocks.card) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      ∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) :=
  upper_iso_iff_multi3 x y h3 fun h => by have := exc_card h; omega

/-- The two partitions of `upper_iso_example` are exceptions. -/
theorem exc_xE1 : Exc xE1.blocks := Or.inr (Or.inr ⟨{1}, {0}, by decide, by decide, by decide⟩)

theorem exc_xE2 : Exc xE2.blocks := Or.inr (Or.inl ⟨{0}, {1}, by decide, by decide⟩)

end multi3

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.multiA3T
#print axioms OMA.S_oeis_a369713.multiB3
#print axioms OMA.S_oeis_a369713.iso_induced_multi3
#print axioms OMA.S_oeis_a369713.upper_iso_iff_multi3
#print axioms OMA.S_oeis_a369713.upper_iso_iff_multi3_card
#print axioms OMA.S_oeis_a369713.exc_xE1
#print axioms OMA.S_oeis_a369713.exc_xE2
