import ClassificationMulti6
import ClassificationMultiExc
import ClassificationMultiLow

/-!
# The classification of upper intervals

For arbitrary partitions `x`, `y` of nonempty multisets, the upper intervals `[x, ⊤]` and `[y, ⊤]`
are isomorphic if and only if some multiplicity-preserving bijection of the blocks carries the
relations `ΣS = ΣT` to each other, or `x` and `y` have two blocks each, or the blocks of one of
them are `{u, v, v, u + v}` (`u ≠ v, 2v`) and those of the other `{w, v', v', 2v'}`
(`w ≠ v', 2v', 3v'`) (`upper_iso_iff_all`).  There is no hypothesis on `x` and `y`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section upperall

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

omit [DecidableEq α] in
theorem free_of_card_two {W : Multiset (Multiset α)} (h : W.card = 2) : Free W := by
  intro S T hS hT hd hS0 hT0 _
  have hle : S + T ≤ W := add_le_of_disjoint hS hT hd
  have h1 := Multiset.card_pos.mpr hS0
  have h2 := Multiset.card_pos.mpr hT0
  refine Multiset.eq_of_le_of_card_le hle ?_
  rw [Multiset.card_add]; omega

theorem three_types {W : Multiset (Multiset α)} {p q r : Multiset α} (hp : p ∈ W) (hq : q ∈ W)
    (hr : r ∈ W) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : 3 ≤ W.toFinset.card := by
  have h : ({p, q, r} : Finset (Multiset α)) ⊆ W.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have hc : ({p, q, r} : Finset (Multiset α)).card = 3 := by
    rw [Finset.card_eq_three]; exact ⟨p, q, r, pq, pr, qr, rfl⟩
  exact hc ▸ Finset.card_le_card h

theorem excPA_types {x : MultisetPartition s} (h : ExcPA x.blocks) :
    3 ≤ x.blocks.toFinset.card := by
  obtain ⟨u, v, huv, -, hW⟩ := h
  have hu : u ∈ x.blocks := by rw [hW]; simp
  have hv : v ∈ x.blocks := by rw [hW]; simp
  have hw : u + v ∈ x.blocks := by rw [hW]; simp
  have hu0 := x.blocks_ne_zero u hu
  have hv0 := x.blocks_ne_zero v hv
  exact three_types hu hv hw huv (fun h => hv0 (by simpa using h)) (fun h => hu0 (by simpa using h))

theorem excPB_types {x : MultisetPartition s} (h : ExcPB x.blocks) :
    3 ≤ x.blocks.toFinset.card := by
  obtain ⟨v, w, h1, h2, -, hW⟩ := h
  have hv : v ∈ x.blocks := by rw [hW]; simp
  have hw : w ∈ x.blocks := by rw [hW]; simp
  have hd : v + v ∈ x.blocks := by rw [hW]; simp
  have hv0 := x.blocks_ne_zero v hv
  exact three_types hw hv hd h1 h2 (fun h => hv0 (by simpa using h))

/-- Two partitions with two blocks each have isomorphic upper intervals. -/
theorem ici_iso_of_card_two (x : MultisetPartition s) (y : MultisetPartition t)
    (hx : x.blocks.card = 2) (hy : y.blocks.card = 2) : Nonempty (Set.Ici x ≃o Set.Ici y) := by
  have hs : s ≠ 0 := by
    rintro rfl; have := card_blocks_le x; rw [hx, Multiset.card_zero] at this; omega
  have ht : t ≠ 0 := by
    rintro rfl; have := card_blocks_le y; rw [hy, Multiset.card_zero] at this; omega
  have hfx : Free x.blocks := free_of_card_two hx
  have hfy : Free y.blocks := free_of_card_two hy
  refine (cor25 x y hs ht hfx hfy).mpr ?_
  rcases shape_card_two hx with h1 | h1 <;> rcases shape_card_two hy with h2 | h2 <;> simp [h1, h2]

/-- **The classification of upper intervals.** -/
theorem upper_iso_iff_all (x : MultisetPartition s) (y : MultisetPartition t)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    Nonempty (Set.Ici x ≃o Set.Ici y) ↔
      (∃ π : Multiset α → Multiset β,
        (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
        x.blocks.map π = y.blocks ∧
        ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
          (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) ∨
      (x.blocks.card = 2 ∧ y.blocks.card = 2) ∨
      (ExcPA x.blocks ∧ ExcPB y.blocks) ∨ (ExcPB x.blocks ∧ ExcPA y.blocks) := by
  have hx0 : x.blocks.card ≠ 0 := by
    intro h; apply hs; rw [← x.sum_blocks, Multiset.card_eq_zero.mp h, Multiset.sum_zero]
  have hy0 : y.blocks.card ≠ 0 := by
    intro h; apply ht; rw [← y.sum_blocks, Multiset.card_eq_zero.mp h, Multiset.sum_zero]
  constructor
  · rintro ⟨Φ⟩
    by_cases hx3 : 3 ≤ x.blocks.toFinset.card
    · rcases (upper_iso_iff_multi3_exc x y hx3).mp ⟨Φ⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    by_cases hy3 : 3 ≤ y.blocks.toFinset.card
    · rcases (upper_iso_iff_multi3_exc y x hy3).mp ⟨Φ.symm⟩ with ⟨π, h1, h2, h3⟩ | h | h
      · exact Or.inl (rel_inv x y π h1 h2 h3)
      · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    by_cases hk : 6 ≤ x.blocks.card
    · exact Or.inl ((upper_iso_iff_six x y hk).mp ⟨Φ⟩)
    rcases low_all x y (by omega) (by omega) (by omega) Φ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
  · rintro (⟨π, hinj, hπ, hrel⟩ | h | h | h)
    · exact ici_iso_of_rel x y π hinj hπ hrel
    · exact ici_iso_of_card_two x y h.1 h.2
    · exact (upper_iso_iff_multi3_exc x y (excPA_types h.1)).mpr (Or.inr (Or.inl h))
    · exact (upper_iso_iff_multi3_exc x y (excPB_types h.1)).mpr (Or.inr (Or.inr h))

end upperall

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.ici_iso_of_card_two
#print axioms OMA.S_oeis_a369713.upper_iso_iff_all
