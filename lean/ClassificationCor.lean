import ClassificationCconv

/-!
# Corollary 6.12 (Theorem W) and Corollary 4.3

* `theoremW`: if no maximal block of `x` and no maximal block of `y` has shape in `X` (`x`, `y`
  arbitrary, not necessarily in normal form), every isomorphism `↓x ≅ ↓y` is good and induced by a gluing
  (Lemma 6.2 for `Φ` and `Φ⁻¹`, then Lemma 6.11); `theoremW_iff`: under this hypothesis,
  `↓x ≅ ↓y` iff there is a gluing `x̄ → ȳ`.
* `theoremW_one_side`: the hypothesis is needed on both sides (`⟨a², a²⟩` and `⟨a³⟩`).
* `cor43`: `↓⟨a², B⟩ ≅ V(B + a)` iff `B ∈ {a², a³, av, a²v, a³v, v²}` (`v ≠ a`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section Cor

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### Corollary 6.12 (Theorem W) -/

omit [DecidableEq β] in
/-- Every block lies below a maximal block (finiteness). -/
theorem exists_maxBlock_ge {s : Multiset α} (x : MultisetPartition s) {F : Multiset α}
    (hF : F ∈ x.blocks) : ∃ B, IsMaxBlock x B ∧ F ≤ B := by
  obtain ⟨B, hB, hmax⟩ := Multiset.exists_max_image Multiset.card
    (s := x.blocks.filter (fun C => F ≤ C))
    (fun h0 => by have := Multiset.mem_filter.mpr ⟨hF, (le_rfl : F ≤ F)⟩; rw [h0] at this; simp at this)
  obtain ⟨hBx, hFB⟩ := Multiset.mem_filter.mp hB
  refine ⟨B, ⟨hBx, fun C hC hBC => ?_⟩, hFB⟩
  exact (Multiset.eq_of_le_of_card_le hBC
    (hmax C (Multiset.mem_filter.mpr ⟨hC, hFB.trans hBC⟩))).symm

/-- The hypothesis of Theorem W on one side: no maximal block of degree `≥ 2` has shape in `X`. -/
def NoMaxXA {s : Multiset α} (x : MultisetPartition s) : Prop :=
  ∀ B, IsMaxBlock x B → 2 ≤ B.card → shape B ∉ XA

omit [DecidableEq β] in
theorem noMaxXA_of_members {s : Multiset α} {x : MultisetPartition s}
    (hx : ∀ B ∈ nonunit x.blocks, shape B ∉ XA) : NoMaxXA x :=
  fun B hB h2 => hx B (Multiset.mem_filter.mpr ⟨hB.1, h2⟩)

omit [DecidableEq β] in
theorem simple_image_of_noXA {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} [DecidableEq β] (hx : NoMaxXA x)
    (Φ : Set.Iic x ≃o Set.Iic y) (z : Set.Iic x) (hz : IsSimple z.1) : IsSimple (Φ z).1 := by
  obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hz
  obtain ⟨F, hF, hDF⟩ := block_le_of_le z.2 (show D ∈ nonunit z.1.blocks by rw [hD]; simp)
  obtain ⟨B, hB, hFB⟩ := exists_maxBlock_ge x (Multiset.mem_of_mem_filter hF)
  have hB2 : 2 ≤ B.card := (two_le_of_nonunit x F hF).trans (Multiset.card_le_card hFB)
  exact lemmaP Φ ⟨hB2, B, hB.1, le_rfl⟩ (hx B hB hB2) z hD (hDF.trans hFB)

/-- **Corollary 6.12 (Theorem W).** If no maximal block of `x` and no maximal block of `y` (of
degree `≥ 2`) has shape in `X` (`x`, `y` arbitrary, not necessarily in normal form), every
isomorphism `Φ : ↓x ≅ ↓y` is good and is induced by a gluing. -/
theorem theoremW {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hx : NoMaxXA x) (hy : NoMaxXA y) (Φ : Set.Iic x ≃o Set.Iic y) :
    Good Φ ∧ ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
        ∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ := by
  have hg : Good Φ := by
    intro z
    refine ⟨simple_image_of_noXA hx Φ z, fun h => ?_⟩
    have := simple_image_of_noXA hy Φ.symm (Φ z) h
    rwa [OrderIso.symm_apply_apply] at this
  exact ⟨hg, lemmaS Φ hg⟩

/-- **Corollary 6.12, as an equivalence.** Under the hypothesis of Theorem W, `↓x ≅ ↓y` iff
there is a gluing from `x̄` to `ȳ`. -/
theorem theoremW_iff {s : Multiset α} {t : Multiset β} (x : MultisetPartition s)
    (y : MultisetPartition t) (hx : NoMaxXA x) (hy : NoMaxXA y) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨-, ψ, φ, hgl, -⟩ := theoremW hx hy Φ
    exact ⟨ψ, φ, hgl⟩
  · rintro ⟨ψ, φ, hgl⟩
    obtain ⟨Θ, -⟩ := iso_of_gluing hgl
    exact ⟨Θ⟩

/-- Theorem W with the stronger hypothesis on all members of `x̄`, `ȳ`. -/
theorem theoremW_members {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (hx : ∀ B ∈ nonunit x.blocks, shape B ∉ XA)
    (hy : ∀ B ∈ nonunit y.blocks, shape B ∉ XA) (Φ : Set.Iic x ≃o Set.Iic y) :
    Good Φ ∧ ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
        ∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ :=
  theoremW (noMaxXA_of_members hx) (noMaxXA_of_members hy) Φ

/-- **The hypothesis of Theorem W is needed on both sides.** `x̄ = ⟨a², a²⟩` has no maximal
block of shape in `X`, `ȳ = ⟨a³⟩` has one; `↓x ≅ ↓y`, but there is no gluing from `x̄` to `ȳ`
(nor back). -/
theorem theoremW_one_side (a : α) :
    ∃ (s t : Multiset α) (x : MultisetPartition s) (y : MultisetPartition t),
      nonunit x.blocks = {{a, a}, {a, a}} ∧ nonunit y.blocks = {{a, a, a}} ∧
      NoMaxXA x ∧ (∃ B, IsMaxBlock y B ∧ 2 ≤ B.card ∧ shape B ∈ XA) ∧
      Nonempty (Set.Iic x ≃o Set.Iic y) ∧
      (¬ ∃ (ψ : Multiset α → Multiset α) (φ : Multiset α → Multiset α),
        Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ) ∧
      (¬ ∃ (ψ : Multiset α → Multiset α) (φ : Multiset α → Multiset α),
        Gluing (nonunit y.blocks) (nonunit x.blocks) ψ φ) := by
  have hW : ∀ D ∈ ({{a, a}, {a, a}} : Multiset (Multiset α)), 2 ≤ D.card := by simp
  have hV : ∀ D ∈ ({{a, a, a}} : Multiset (Multiset α)), 2 ≤ D.card := by simp
  have sh2 : shape ({a, a} : Multiset α) = {2} := shape_replicate' a (n := 2) (by norm_num)
  have sh3 : shape ({a, a, a} : Multiset α) = {3} := shape_replicate' a (n := 3) (by norm_num)
  refine ⟨_, _, mkY _ hW, mkY _ hV, nonunit_mkY _ hW, nonunit_mkY _ hV, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB _
    have hB1 : B ∈ ({{a, a}, {a, a}} : Multiset (Multiset α)) := hB.1
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      or_self] at hB1
    subst hB1
    show shape ({a, a} : Multiset α) ∉ XA
    rw [sh2]; decide
  · refine ⟨{a, a, a}, ⟨(by simp [mkY, ofBlocks] : ({a, a, a} : Multiset α) ∈ (mkY _ hV).blocks),
      fun C hC _ => ?_⟩, by simp, by rw [sh3]; decide⟩
    have hC1 : C ∈ ({{a, a, a}} : Multiset (Multiset α)) := hC
    simpa using hC1
  · obtain ⟨e1⟩ := conv_three a (mkY _ hW) (E := {a, a}) (by simp) (nonunit_mkY _ hW)
    obtain ⟨e2⟩ := iic_simple_iso (mkY _ hV) (G := {a, a, a}) (by simp) (nonunit_mkY _ hV)
    exact ⟨e1.trans e2.symm⟩
  · rintro ⟨ψ, φ, hgl⟩
    have := congrArg Multiset.card hgl.2.2.2.2.2
    rw [nonunit_mkY, nonunit_mkY, Multiset.card_map] at this
    simp at this
  · rintro ⟨ψ, φ, hgl⟩
    have := congrArg Multiset.card hgl.2.2.2.2.2
    rw [nonunit_mkY, nonunit_mkY, Multiset.card_map] at this
    simp at this

/-! ### Corollary 4.3 -/

/-- Equality of small explicit multisets up to order. -/
macro "meq" : tactic =>
  `(tactic| (simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; simp only [Multiset.cons_swap]))

/-- The list of Corollary 4.3: `B ∈ {a², a³, av, a²v, a³v, v²}` with `v ≠ a`. -/
def Cor43List (a : α) (B : Multiset α) : Prop :=
  B = {a, a} ∨ B = {a, a, a} ∨
    ∃ v, v ≠ a ∧ (B = {a, v} ∨ B = {a, a, v} ∨ B = {a, a, a, v} ∨ B = {v, v})

omit [DecidableEq β] in
theorem ne_pair_of_count {a v : α} (hva : v ≠ a) {E : Multiset α} (hE : E.count v ≠ 0) :
    ({a, a} : Multiset α) ≠ E := by
  intro h
  rw [← h] at hE
  simp [hva] at hE

omit [DecidableEq β] in
theorem pure_ne {g p q : α} (hpq : p ≠ q) {E : Multiset α} (hE : ∀ c ∈ E, c = g) (hp : p ∈ E)
    (hq : q ∈ E) : False :=
  hpq ((hE p hp).trans (hE q hq).symm)

/-- **Corollary 4.3 (family 1).** For a monomial `B` and a colour `a`, with `x̄ = ⟨a², B⟩`:
`↓x ≅ V(B + a)` iff `B ∈ {a², a³, av, a²v, a³v, v²}` (`v ≠ a`). -/
theorem cor43 (a : α) {B : Multiset α} {s : Multiset α} (x : MultisetPartition s)
    (hx : nonunit x.blocks = {{a, a}, B}) :
    Nonempty (Set.Iic x ≃o MultisetPartition (a ::ₘ B)) ↔ Cor43List a B := by
  constructor
  · rintro ⟨Φ⟩
    have hM : IsMulti x := by unfold IsMulti; rw [hx]; simp
    have hsh : shape (a ::ₘ B) ∈ XS := by
      by_contra h
      exact theoremC (a ::ₘ B) h s x hM Φ
    have haM : a ∈ a ::ₘ B := Multiset.mem_cons_self a B
    have hBx : B ∈ nonunit x.blocks := by rw [hx]; simp
    simp only [XS, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsh
    rcases hsh with h | h | h | h | h
    · -- (2,1)
      obtain ⟨g, hg, hB⟩ := explicit_two_gen h
      have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
      have hB' : a ::ₘ B = {g 0, g 0, g 1} := by rw [hB]; rfl
      rw [hB'] at haM
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at haM
      rcases haM with rfl | rfl | rfl
      · have := (Multiset.cons_inj_right (g 0)).mp (hB'.trans rfl : _ = g 0 ::ₘ {g 0, g 1})
        exact Or.inr (Or.inr ⟨g 1, hne.symm, Or.inl this⟩)
      · have := (Multiset.cons_inj_right (g 0)).mp (hB'.trans rfl : _ = g 0 ::ₘ {g 0, g 1})
        exact Or.inr (Or.inr ⟨g 1, hne.symm, Or.inl this⟩)
      · have := (Multiset.cons_inj_right (g 1)).mp
          (hB'.trans (by meq) : _ = g 1 ::ₘ {g 0, g 0})
        exact Or.inr (Or.inr ⟨g 0, hne, Or.inr (Or.inr (Or.inr this))⟩)
    · -- (3)
      obtain ⟨g, hB⟩ := eq_replicate_of_shape () (m := 3) (by norm_num) (by rw [h]; decide)
      have hB' : a ::ₘ B = {g, g, g} := hB
      rw [hB'] at haM
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] at haM
      subst haM
      exact Or.inl ((Multiset.cons_inj_right a).mp hB')
    · -- (4)
      obtain ⟨g, hB⟩ := eq_replicate_of_shape () (m := 4) (by norm_num) (by rw [h]; decide)
      have hB' : a ::ₘ B = {g, g, g, g} := hB
      rw [hB'] at haM
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] at haM
      subst haM
      exact Or.inr (Or.inl ((Multiset.cons_inj_right a).mp hB'))
    · -- (3,1)
      obtain ⟨g, hg, hB⟩ := explicit_two_gen h
      have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
      have hB' : a ::ₘ B = {g 0, g 0, g 0, g 1} := by rw [hB]; rfl
      have hM' : a ::ₘ B = (({0, 1, 1, 1} : Multiset (Fin 2)).map ![g 1, g 0]) := by
        rw [hB, ← tb31_eq]; rfl
      rw [hB'] at haM
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at haM
      rcases haM with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨g 1, hne.symm, Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB'))⟩)
      · exact Or.inr (Or.inr ⟨g 1, hne.symm, Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB'))⟩)
      · exact Or.inr (Or.inr ⟨g 1, hne.symm, Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB'))⟩)
      · -- `B = v³`: excluded by `partner_31`
        exfalso
        have hBe : B = {g 0, g 0, g 0} := (Multiset.cons_inj_right (g 1)).mp
          (hB'.trans (by meq) : _ = g 1 ::ₘ {g 0, g 0, g 0})
        obtain ⟨p, q, hpq, hx' | hx'⟩ := partner_31 hne.symm x hM (hM' ▸ Φ)
        all_goals
          rw [hBe, hx'] at hBx
          rcases mem_pair2 hBx with h' | h'
          · have := congrArg Multiset.card h'; simp at this
          · exact pure_ne (g := g 0) (E := {g 0, g 0, g 0}) hpq (by simp) (by rw [h']; simp)
              (by rw [h']; simp)
    · -- (4,1)
      obtain ⟨g, hg, hB⟩ := explicit_two_gen h
      have hne : g 0 ≠ g 1 := fun h' => absurd (hg h') (by decide)
      have hB' : a ::ₘ B = {g 0, g 0, g 0, g 0, g 1} := by rw [hB]; rfl
      have hM' : a ::ₘ B = (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![g 1, g 0]) := by
        rw [hB, ← tb41_eq]; rfl
      rw [hB'] at haM
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at haM
      rcases haM with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨g 1, hne.symm,
          Or.inr (Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB')))⟩)
      · exact Or.inr (Or.inr ⟨g 1, hne.symm,
          Or.inr (Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB')))⟩)
      · exact Or.inr (Or.inr ⟨g 1, hne.symm,
          Or.inr (Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB')))⟩)
      · exact Or.inr (Or.inr ⟨g 1, hne.symm,
          Or.inr (Or.inr (Or.inl ((Multiset.cons_inj_right _).mp hB')))⟩)
      · -- `B = v⁴`: excluded by `partner_41`
        exfalso
        have hBe : B = {g 0, g 0, g 0, g 0} := (Multiset.cons_inj_right (g 1)).mp
          (hB'.trans (by meq) : _ = g 1 ::ₘ {g 0, g 0, g 0, g 0})
        obtain ⟨p, q, hpq, hx'⟩ := partner_41 hne.symm x hM (hM' ▸ Φ)
        rw [hBe, hx'] at hBx
        rcases mem_pair2 hBx with h' | h'
        · have := congrArg Multiset.card h'; simp at this
        · exact pure_ne (g := g 0) (E := {g 0, g 0, g 0, g 0}) hpq (by simp) (by rw [h']; simp)
            (by rw [h']; simp)
  · rintro (rfl | rfl | ⟨v, hva, rfl | rfl | rfl | rfl⟩)
    · exact conv_three a x (E := {a, a}) (by simp) hx
    · exact conv_four a x (g := a) hx
    · exact conv_two_one hva.symm x (by simp) (by simp) (ne_pair_of_count hva (by simp)) hx
    · -- `B = a²v`, `B + a = a³v`
      have e : a ::ₘ ({a, a, v} : Multiset α) =
          (({0, 1, 1, 1} : Multiset (Fin 2)).map ![v, a]) := by
        show ({a, a, a, v} : Multiset α) = {v, a, a, a}
        meq
      rw [e]
      exact conv_31a hva x hva (by rw [hx]; congr 1; meq)
    · -- `B = a³v`, `B + a = a⁴v`
      have e : a ::ₘ ({a, a, a, v} : Multiset α) =
          (({0, 1, 1, 1, 1} : Multiset (Fin 2)).map ![v, a]) := by
        show ({a, a, a, a, v} : Multiset α) = {v, a, a, a, a}
        meq
      rw [e]
      exact conv_41 hva x hva (by rw [hx]; congr 1; meq)
    · -- `B = v²`, `B + a = av²`
      have e : a ::ₘ ({v, v} : Multiset α) = {v, v, a} := by meq
      rw [e]
      exact conv_two_one hva x (by simp) (by simp) (ne_pair_of_count hva (by simp)) hx

end Cor

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.theoremW
#print axioms OMA.S_oeis_a369713.theoremW_iff
#print axioms OMA.S_oeis_a369713.theoremW_members
#print axioms OMA.S_oeis_a369713.theoremW_one_side
#print axioms OMA.S_oeis_a369713.cor43
