import ClassificationThmB
import ClassificationMain

/-!
# Classification of isomorphic lower intervals (Theorem 1.1, unconditional)

`ClassificationMain.lean` proves the main theorem from the hypothesis `TheoremB`;
`ClassificationThmB.lean` proves `theoremB`. This file combines them.
-/

namespace OMA.S_oeis_a369713

/-- The hypothesis `TheoremB` of `ClassificationMain.lean` holds. -/
theorem theoremB_holds (α β : Type*) [DecidableEq α] [DecidableEq β] : TheoremB α β :=
  fun _ _ hxN hyN Φ e hbad => theoremB hxN hyN Φ e hbad

/-- **Theorem 1.1.** For partitions `x` of a multiset `s` and `y` of a multiset `t` (any colour
types), the lower intervals `[0̂, x]` and `[0̂, y]` of the refinement orders are isomorphic if and
only if there is a gluing between the normal forms of `x̄` and `ȳ`. -/
theorem lower_intervals_iso_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ :=
  main_iff (theoremB_holds α β) x y

/-- The same statement with the "simultaneous splitting" normal form of the paper. -/
theorem lower_intervals_iso_iff_paperN {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Multiset α} {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (paperN (nonunit x.blocks)) (paperN (nonunit y.blocks)) ψ φ := by
  rw [← normalForm_eq_paperN, ← normalForm_eq_paperN]
  exact lower_intervals_iso_iff x y

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.theoremB_holds
#print axioms OMA.S_oeis_a369713.lower_intervals_iso_iff
#print axioms OMA.S_oeis_a369713.lower_intervals_iso_iff_paperN
#print axioms OMA.S_oeis_a369713.step_kind
#print axioms OMA.S_oeis_a369713.main_backward
