import ClassificationMulti6
import ClassificationUpperAut

/-!
# Automorphisms of upper intervals above partitions with at least six blocks

For at least six blocks every automorphism of `[x, ⊤]` is induced by a permutation of the
different blocks of `x` that preserves the multiplicities and the relations `ΣS = ΣT`, and the
automorphism group is the group `relGroup x` of these permutations.
-/

namespace OMA.S_oeis_a369713

section aut6

variable {α : Type*} [DecidableEq α] {s : Multiset α}

theorem indAll_six (x : MultisetPartition s) (hk : 6 ≤ x.blocks.card) : IndAll x :=
  fun Φ => iso_induced_six x x hk Φ

/-- **The automorphism group of an upper interval, at least six blocks.** -/
noncomputable def upperAutEquiv_six (x : MultisetPartition s) (hk : 6 ≤ x.blocks.card) :
    (Set.Ici x ≃o Set.Ici x) ≃* relGroup x :=
  upperAutEquiv x (by omega) (indAll_six x hk)

end aut6

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.upperAutEquiv
#print axioms OMA.S_oeis_a369713.upperAutEquiv_multi3
#print axioms OMA.S_oeis_a369713.upperAutEquiv_six
