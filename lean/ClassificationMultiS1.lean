import ClassificationMultiA

/-!
# The atoms when all blocks are equal

`multiA_one`: if all blocks of `x` are equal and there are at least three of them, then for every
isomorphism `Φ : [x, 1̂] ≃o [y, 1̂]` all blocks of `y` are equal too, and the constant map of blocks
has the properties of `multiA`. With two blocks this fails (`{u, u}` and `{p, q}`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiS1

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- Above `x`, all atoms are equal when all blocks are equal. -/
theorem atom_unique_of_const (x : MultisetPartition s) {u : Multiset α}
    (hu : ∀ w ∈ x.blocks, w = u) {E F : Set.Ici x} (hE : x ⋖ E.1) (hF : x ⋖ F.1) : E = F := by
  obtain ⟨a, b, ha⟩ := isAt_of_cov hE
  obtain ⟨c, d, hc⟩ := isAt_of_cov hF
  rw [hu a ha.mem_l, hu b ha.mem_r] at ha
  rw [hu c hc.mem_l, hu d hc.mem_r] at hc
  exact Subtype.ext (ha.eq hc)

/-- If all atoms above `y` are equal and there are at least three blocks, all blocks are equal. -/
theorem const_of_atom_unique (y : MultisetPartition t) (hk : 3 ≤ y.blocks.card)
    (hat : ∀ E F : Set.Ici y, y ⋖ E.1 → y ⋖ F.1 → E = F) {p : Multiset β} (hp : p ∈ y.blocks) :
    ∀ q ∈ y.blocks, q = p := by
  intro q hq
  by_contra hqp
  obtain ⟨Y, hY⟩ := decomp2 hp hq (Ne.symm hqp)
  have hY0 : Y ≠ 0 := by
    intro h; rw [hY, h] at hk; simp at hk
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hY0
  obtain ⟨Y', hY'⟩ := Multiset.exists_cons_of_mem hr
  have h1 : y.blocks = p ::ₘ q ::ₘ (r ::ₘ Y') := by rw [hY, hY']
  have h2 : y.blocks = p ::ₘ r ::ₘ (q ::ₘ Y') := by rw [h1, Multiset.cons_swap q r]
  have h3 : y.blocks = q ::ₘ r ::ₘ (p ::ₘ Y') := by
    rw [h1, Multiset.cons_swap q r, Multiset.cons_swap p r, Multiset.cons_swap p q,
      Multiset.cons_swap r q]
  obtain ⟨e1, i1, -⟩ := isAt_exists y h1
  obtain ⟨e2, i2, -⟩ := isAt_exists y h2
  obtain ⟨e3, i3, -⟩ := isAt_exists y h3
  have q12 := hat ⟨e1, i1.cov.le⟩ ⟨e2, i2.cov.le⟩ i1.cov i2.cov
  have q13 := hat ⟨e1, i1.cov.le⟩ ⟨e3, i3.cov.le⟩ i1.cov i3.cov
  have j2 : IsAt y e1 p r := by
    have := congrArg Subtype.val q12; simp only at this; rw [this]; exact i2
  have j3 : IsAt y e1 q r := by
    have := congrArg Subtype.val q13; simp only at this; rw [this]; exact i3
  rcases i1.pair j2 with ⟨-, e⟩ | ⟨-, e⟩
  · rw [← e] at j3
    rcases i1.pair j3 with ⟨e', -⟩ | ⟨e', -⟩
    · exact hqp e'.symm
    · exact hqp e'.symm
  · exact hqp e

/-- **All blocks equal, at least three.** -/
theorem multiA_one (x : MultisetPartition s) (y : MultisetPartition t)
    (hk : 3 ≤ x.blocks.card) {u : Multiset α} (hu : ∀ w ∈ x.blocks, w = u)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by omega)
  have hky : 3 ≤ y.blocks.card := by omega
  have hatY : ∀ E F : Set.Ici y, y ⋖ E.1 → y ⋖ F.1 → E = F := by
    intro E F hE hF
    have h1 := pull_atom x y Φ E hE
    have h2 := pull_atom x y Φ F hF
    have := atom_unique_of_const x hu h1 h2
    simpa using congrArg Φ this
  obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < y.blocks.card by omega)
  have hv := const_of_atom_unique y hky hatY hp
  refine ⟨fun _ => p, ?_, ?_, ?_⟩
  · rw [Multiset.eq_replicate.mpr ⟨rfl, hv⟩, Multiset.map_const', hcard]
  · intro a ha b hb _
    rw [hu a ha, hu b hb]
  · intro e a b h
    obtain ⟨c, d, hcd⟩ := isAt_of_cov (push_atom x y Φ e h.cov)
    rwa [hv c hcd.mem_l, hv d hcd.mem_r] at hcd

end multiS1

end OMA.S_oeis_a369713
