import ClassificationUpper

/-!
# Proposition 2.8 of paper 5: upper intervals from the relations `R(W)`

**Paper, Proposition 2.8.** Let `R(W)` be the set of pairs `(a, b)` of nonzero sub-multisets of
`W` with disjoint supports, `a + b ≤ W`, `a + b ≠ W` and `σ(a) = σ(b)`. If a bijection of the
distinct blocks that preserves multiplicities carries `R(W)` to `R(W')`, then the two upper
intervals are isomorphic.

**Here.** `upper_iso_of_rel`: `x ∈ V_s`, `y ∈ V_t`, a map `π` on blocks with
`x.blocks.map π = y.blocks`, such that for all `S, T ≤ x.blocks` without a common element,
nonzero, with `S + T ≤ x.blocks` and `S + T ≠ x.blocks`,
`S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum`. Then `[x, 1̂] ≅ [y, 1̂]`, and the isomorphism
is induced by `π` through `upMap`. Injectivity of `π` is not needed (the hypothesis already
says that `π` carries `R(W)` onto `R(W')`). The complementary pairs (`S + T = x.blocks`) are not
in the hypothesis; they are handled by adding up the other pairs, as in the paper.

**The example after the proposition.** `upper_iso_example`: the upper intervals of
`x | y² | y | y` and `x | xy | y | y` are isomorphic (`card_upper_example`: ten elements each),
while `not_rel_example`: no `π` satisfies the hypothesis of Proposition 2.8 for them. The
groupings of a block list are enumerated by `partsL` (complete: `mem_partsL`) and the finite
checks are done by `decide`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-! ### The combinatorial core -/

section core

variable {γ M₁ M₂ : Type*} [DecidableEq γ] [AddCancelCommMonoid M₁] [AddCancelCommMonoid M₂]

/-- The relation condition: `σ₁` and `σ₂` agree on which disjoint, nonzero, non-complementary
pairs below `W` have equal values. -/
def RelOK (σ₁ : Multiset γ →+ M₁) (σ₂ : Multiset γ →+ M₂) (W : Multiset γ) : Prop :=
  ∀ S T : Multiset γ, S ≤ W → T ≤ W → (∀ B ∈ S, B ∉ T) → S ≠ 0 → T ≠ 0 → S + T ≤ W →
    S + T ≠ W → (σ₁ S = σ₁ T ↔ σ₂ S = σ₂ T)

/-- `σ` vanishes below `W` only at `0`. -/
def ZeroOK {M : Type*} [AddCancelCommMonoid M] (σ : Multiset γ →+ M) (W : Multiset γ) : Prop :=
  ∀ S ≤ W, σ S = 0 → S = 0

theorem RelOK.symm {σ₁ : Multiset γ →+ M₁} {σ₂ : Multiset γ →+ M₂} {W : Multiset γ}
    (H : RelOK σ₁ σ₂ W) : RelOK σ₂ σ₁ W :=
  fun S T h1 h2 h3 h4 h5 h6 h7 => (H S T h1 h2 h3 h4 h5 h6 h7).symm

theorem hom_sum {M : Type*} [AddCancelCommMonoid M] (σ : Multiset γ →+ M)
    (s : Multiset (Multiset γ)) : σ s.sum = (s.map σ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- One matched pair `(g, h)` with equal `σ₁`-values that is not complementary has equal
`σ₂`-values: subtract the common part and use `R(W)`. -/
theorem pair_good {σ₁ : Multiset γ →+ M₁} {σ₂ : Multiset γ →+ M₂} {W : Multiset γ}
    (H : RelOK σ₁ σ₂ W) (Z₁ : ZeroOK σ₁ W) {g h : Multiset γ} (hg : g ≤ W) (hh : h ≤ W)
    (hne : g + h ≠ W) (e : σ₁ g = σ₁ h) : σ₂ g = σ₂ h := by
  set c := g ∩ h with hc
  have hgc : g = (g - c) + c := (tsub_add_cancel_of_le Multiset.inter_le_left).symm
  have hhc : h = (h - c) + c := (tsub_add_cancel_of_le Multiset.inter_le_right).symm
  have e' : σ₁ (g - c) = σ₁ (h - c) := by
    rw [hgc, hhc, map_add, map_add] at e
    exact add_right_cancel e
  have hsum : (g - c) + (h - c) + c ≤ W := by
    rw [Multiset.le_iff_count] at hg hh ⊢
    intro B
    have := hg B; have := hh B
    simp only [Multiset.count_add, Multiset.count_sub, hc, Multiset.count_inter]
    omega
  have hdisj : ∀ B ∈ g - c, B ∉ h - c := by
    intro B h1 h2
    rw [← Multiset.count_pos] at h1 h2
    simp only [Multiset.count_sub, hc, Multiset.count_inter] at h1 h2
    omega
  have hle : g - c ≤ W := le_trans (Multiset.le_add_right _ _) (le_trans (Multiset.le_add_right _ _) hsum)
  have hle' : h - c ≤ W := le_trans (Multiset.le_add_left _ _) (le_trans (Multiset.le_add_right _ _) hsum)
  have key : σ₂ (g - c) = σ₂ (h - c) := by
    by_cases hW : (g - c) + (h - c) = W
    · exfalso
      have hc0 : c = 0 := by
        rw [hW, Multiset.le_iff_count] at hsum
        ext B
        have := hsum B
        simp only [Multiset.count_add] at this
        simp only [Multiset.count_zero]
        omega
      apply hne
      rw [hgc, hhc]
      rw [hc0] at hW ⊢
      simpa using hW
    · by_cases hg0 : g - c = 0
      · have : h - c = 0 := Z₁ _ hle' (by rw [← e', hg0, map_zero])
        rw [hg0, this]
      · by_cases hh0 : h - c = 0
        · have : g - c = 0 := Z₁ _ hle (by rw [e', hh0, map_zero])
          exact absurd this hg0
        · exact (H _ _ hle hle' hdisj hg0 hh0 (le_trans (Multiset.le_add_right _ _) hsum) hW).mp e'
  rw [hgc, hhc, map_add, map_add, key]

/-- Equal images under `f` can be matched pairwise. -/
theorem exists_matching {δ N : Type*} [DecidableEq δ] (f : δ → N) :
    ∀ (P Q : Multiset δ), P.map f = Q.map f →
      ∃ M : Multiset (δ × δ), M.map Prod.fst = P ∧ M.map Prod.snd = Q ∧
        ∀ p ∈ M, f p.1 = f p.2 := by
  intro P
  induction P using Multiset.induction_on with
  | empty =>
    intro Q h
    refine ⟨0, rfl, ?_, by simp⟩
    simp only [Multiset.map_zero] at h ⊢
    exact (Multiset.map_eq_zero.mp h.symm).symm
  | cons a P ih =>
    intro Q h
    have ha : f a ∈ Q.map f := by rw [← h]; simp
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp ha
    have hQ : Q = b ::ₘ Q.erase b := (Multiset.cons_erase hb).symm
    have h' : P.map f = (Q.erase b).map f := by
      rw [hQ, Multiset.map_cons, Multiset.map_cons, hfb] at h
      exact (Multiset.cons_inj_right _).mp h
    obtain ⟨M, h1, h2, h3⟩ := ih _ h'
    refine ⟨(a, b) ::ₘ M, by simp [h1], by rw [hQ]; simp [h2], ?_⟩
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact hfb.symm
    · exact h3 p hp

/-- **The core of Proposition 2.8.** Two groupings `P, Q` of `W` (nonzero groups) with the same
`σ₁`-values have the same `σ₂`-values. -/
theorem map_eq_of_rel {σ₁ : Multiset γ →+ M₁} {σ₂ : Multiset γ →+ M₂} {W : Multiset γ}
    (H : RelOK σ₁ σ₂ W) (Z₁ : ZeroOK σ₁ W) {P Q : Multiset (Multiset γ)}
    (hP : P.sum = W) (hQ : Q.sum = W) (hP0 : ∀ g ∈ P, g ≠ 0)
    (e : P.map σ₁ = Q.map σ₁) : P.map σ₂ = Q.map σ₂ := by
  obtain ⟨M, hM1, hM2, hMf⟩ := exists_matching σ₁ P Q e
  have hle1 : ∀ p ∈ M, p.1 ≤ W := fun p hp => by
    rw [← hP]; exact Multiset.le_sum_of_mem (by rw [← hM1]; exact Multiset.mem_map_of_mem _ hp)
  have hle2 : ∀ p ∈ M, p.2 ≤ W := fun p hp => by
    rw [← hQ]; exact Multiset.le_sum_of_mem (by rw [← hM2]; exact Multiset.mem_map_of_mem _ hp)
  have allgood : (∀ p ∈ M, σ₂ p.1 = σ₂ p.2) → P.map σ₂ = Q.map σ₂ := by
    intro hall
    rw [← hM1, ← hM2, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl (fun p hp => hall p hp)
  by_cases hc : ∃ p ∈ M, p.1 + p.2 = W
  · obtain ⟨⟨g, h⟩, hp, hgh⟩ := hc
    simp only at hgh
    set M' := M.erase (g, h) with hM'
    have hMM : M = (g, h) ::ₘ M' := (Multiset.cons_erase hp).symm
    have hP' : (M'.map Prod.fst).sum = h := by
      have := hP
      rw [← hM1, hMM, Multiset.map_cons, Multiset.sum_cons, ← hgh] at this
      exact add_left_cancel this
    have hQ' : (M'.map Prod.snd).sum = g := by
      have := hQ
      rw [← hM2, hMM, Multiset.map_cons, Multiset.sum_cons, ← hgh, add_comm g h] at this
      exact add_left_cancel this
    have memM : ∀ q ∈ M', q ∈ M := fun q hq => by rw [hMM]; exact Multiset.mem_cons_of_mem hq
    by_cases hc2 : ∃ q ∈ M', q.1 + q.2 = W
    · obtain ⟨⟨g2, h2⟩, hq, hq2⟩ := hc2
      simp only at hq2
      have hg2 : g2 ≤ h := by
        rw [← hP']; exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hq)
      have hh2 : h2 ≤ g := by
        rw [← hQ']; exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd hq)
      have eqs : g2 = h ∧ h2 = g := by
        rw [← hgh] at hq2
        rw [Multiset.le_iff_count] at hg2 hh2
        have hc' := fun B => congrArg (Multiset.count B) hq2
        simp only [Multiset.count_add] at hc'
        constructor
        · ext B; have := hg2 B; have := hh2 B; have := hc' B; omega
        · ext B; have := hg2 B; have := hh2 B; have := hc' B; omega
      obtain ⟨rfl, rfl⟩ := eqs
      set M'' := M'.erase (g2, h2)
      have hMM' : M' = (g2, h2) ::ₘ M'' := (Multiset.cons_erase hq).symm
      have hM''0 : M'' = 0 := by
        by_contra hne
        obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
        have hsum0 : (M''.map Prod.fst).sum = 0 := by
          have := hP'
          rw [hMM', Multiset.map_cons, Multiset.sum_cons] at this
          simpa using this
        have hr0 : r.1 = 0 := Multiset.le_zero.mp
          (hsum0 ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hr))
        apply hP0 r.1 _ hr0
        rw [← hM1]
        apply Multiset.mem_map_of_mem
        rw [hMM, hMM']
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)
      rw [← hM1, ← hM2, hMM, hMM', hM''0]
      simp only [Multiset.map_cons, Multiset.map_zero]
      exact Multiset.cons_swap _ _ _
    · push Not at hc2
      have good' : ∀ q ∈ M', σ₂ q.1 = σ₂ q.2 := fun q hq =>
        pair_good H Z₁ (hle1 q (memM q hq)) (hle2 q (memM q hq)) (hc2 q hq) (hMf q (memM q hq))
      have hgood : σ₂ g = σ₂ h := by
        rw [← hP', ← hQ', hom_sum, hom_sum, Multiset.map_map, Multiset.map_map]
        exact (congrArg Multiset.sum (Multiset.map_congr rfl
          (fun q hq => (good' q hq).symm)))
      apply allgood
      intro p hp
      rw [hMM] at hp
      rcases Multiset.mem_cons.mp hp with rfl | hp
      · exact hgood
      · exact good' p hp
  · push Not at hc
    exact allgood (fun p hp => pair_good H Z₁ (hle1 p hp) (hle2 p hp) (hc p hp) (hMf p hp))

end core

/-! ### The upper intervals -/

section upper

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- `S ↦ S.sum` as an additive map. -/
def sumHom (α : Type*) : Multiset (Multiset α) →+ Multiset α where
  toFun S := S.sum
  map_zero' := by simp
  map_add' := by simp

/-- `S ↦ (S.map π).sum` as an additive map. -/
def sumMapHom (π : Multiset α → Multiset β) : Multiset (Multiset α) →+ Multiset β where
  toFun S := (S.map π).sum
  map_zero' := by simp
  map_add' := by simp

/-- A grouping of the blocks of `x`, carried by `π` to a grouping of the blocks of `y`. -/
def mapP (x : MultisetPartition s) (y : MultisetPartition t) (π : Multiset α → Multiset β)
    (hmap : x.blocks.map π = y.blocks) (P : MultisetPartition x.blocks) :
    MultisetPartition y.blocks :=
  ⟨P.blocks.map (Multiset.map π), by rw [psum_map_map, P.sum_blocks, hmap], by
    intro D hD h0
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    exact P.blocks_ne_zero E hE (Multiset.map_eq_zero.mp h0)⟩

theorem upMap_mapP_blocks (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hmap : x.blocks.map π = y.blocks)
    (P : MultisetPartition x.blocks) :
    (upMap y (mapP x y π hmap P)).1.blocks = P.blocks.map (sumMapHom π) := by
  rw [upMap_blocks]
  show (P.blocks.map (Multiset.map π)).map Multiset.sum = _
  rw [Multiset.map_map]
  rfl

theorem upMap_blocks' (x : MultisetPartition s) (P : MultisetPartition x.blocks) :
    (upMap x P).1.blocks = P.blocks.map (sumHom α) := upMap_blocks x P

theorem mapP_mono (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hmap : x.blocks.map π = y.blocks)
    {P Q : MultisetPartition x.blocks} (h : P ≤ Q) : mapP x y π hmap P ≤ mapP x y π hmap Q := by
  obtain ⟨b, hb, hb'⟩ := h
  refine ⟨b.map (Multiset.map (Multiset.map π)), ?_, ?_⟩
  · rw [psum_map_map, hb]; rfl
  · show _ = Q.blocks.map (Multiset.map π)
    rw [← hb', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl (fun D _ => psum_map_map π D)

/-- The step in the proof of `upMap_le_of_injective`: below a value, a coarser grouping with the
same value. -/
theorem exists_le_of_upMap_le (x : MultisetPartition s) {P Q : MultisetPartition x.blocks}
    (h : upMap x P ≤ upMap x Q) : ∃ P' : MultisetPartition x.blocks, P ≤ P' ∧ upMap x P' = upMap x Q := by
  have h' : PRefines (P.blocks.map Multiset.sum) (Q.blocks.map Multiset.sum) := h
  obtain ⟨c, hc, hc'⟩ := h'
  obtain ⟨d, hd, hd'⟩ := lift_grouping Multiset.sum c P.blocks hc.symm
  have hne : ∀ D ∈ d.map Multiset.sum, D ≠ 0 := by
    intro D hD h0
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
    apply (upMap x Q).1.blocks_ne_zero (E.map Multiset.sum).sum
    · rw [upMap_blocks, ← hc', ← hd']
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hE)
    · rw [← sum_sum_gen, h0]
      simp
  refine ⟨⟨d.map Multiset.sum, by rw [← sum_sum_gen, hd, P.sum_blocks], hne⟩, ⟨d, hd, rfl⟩, ?_⟩
  apply Subtype.ext
  apply MultisetPartition.ext
  rw [upMap_blocks, upMap_blocks, ← hc', ← hd', Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro D _
  exact sum_sum_gen D

/-- **Proposition 2.8.** If `π` carries the relations `R(x.blocks)` (disjoint nonzero
non-complementary pairs of sub-multisets with equal sums) onto `R(y.blocks)`, then
`[x, 1̂] ≅ [y, 1̂]`, by the isomorphism induced by `π`. -/
theorem upper_iso_of_rel (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hmap : x.blocks.map π = y.blocks)
    (hrel : ∀ S T : Multiset (Multiset α), S ≤ x.blocks → T ≤ x.blocks → (∀ B ∈ S, B ∉ T) →
      S ≠ 0 → T ≠ 0 → S + T ≤ x.blocks → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) :
    ∃ e : Set.Ici x ≃o Set.Ici y, ∀ P, e (upMap x P) = upMap y (mapP x y π hmap P) := by
  classical
  have H : RelOK (sumHom α) (sumMapHom π) x.blocks := hrel
  have Z₁ : ZeroOK (sumHom α) x.blocks := by
    intro S hS h0
    by_contra hne
    obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hne
    have hB0 : B = 0 := Multiset.le_zero.mp (by
      have := Multiset.le_sum_of_mem hB; exact (show S.sum = 0 from h0) ▸ this)
    exact x.blocks_ne_zero B (Multiset.mem_of_le hS hB) hB0
  have Z₂ : ZeroOK (sumMapHom π) x.blocks := by
    intro S hS h0
    by_contra hne
    obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hne
    have hB0 : π B = 0 := Multiset.le_zero.mp (by
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem π hB)
      exact (show (S.map π).sum = 0 from h0) ▸ this)
    apply y.blocks_ne_zero (π B) _ hB0
    rw [← hmap]; exact Multiset.mem_map_of_mem _ (Multiset.mem_of_le hS hB)
  -- the values agree on one side iff on the other
  have hP0 : ∀ P : MultisetPartition x.blocks, ∀ g ∈ P.blocks, g ≠ 0 := fun P => P.blocks_ne_zero
  have keq : ∀ P Q : MultisetPartition x.blocks,
      upMap x P = upMap x Q ↔ upMap y (mapP x y π hmap P) = upMap y (mapP x y π hmap Q) := by
    intro P Q
    constructor
    · intro h
      apply Subtype.ext; apply MultisetPartition.ext
      rw [upMap_mapP_blocks, upMap_mapP_blocks]
      have h1 := congrArg (fun z : Set.Ici x => z.1.blocks) h
      simp only [upMap_blocks'] at h1
      exact map_eq_of_rel H Z₁ P.sum_blocks Q.sum_blocks (hP0 P) h1
    · intro h
      apply Subtype.ext; apply MultisetPartition.ext
      rw [upMap_blocks', upMap_blocks']
      have h1 := congrArg (fun z : Set.Ici y => z.1.blocks) h
      simp only [upMap_mapP_blocks] at h1
      exact map_eq_of_rel H.symm Z₂ P.sum_blocks Q.sum_blocks (hP0 P) h1
  let R := Function.surjInv (upMap_surjective x)
  have hR : ∀ z, upMap x (R z) = z := Function.surjInv_eq (upMap_surjective x)
  let F : Set.Ici x → Set.Ici y := fun z => upMap y (mapP x y π hmap (R z))
  have hF : ∀ P, F (upMap x P) = upMap y (mapP x y π hmap P) := fun P =>
    (keq _ _).mp (hR (upMap x P))
  have hFinj : Function.Injective F := by
    intro z z' h
    rw [← hR z, ← hR z']
    exact (keq _ _).mpr h
  have hFsurj : Function.Surjective F := by
    intro w
    obtain ⟨Q, rfl⟩ := upMap_surjective y w
    obtain ⟨d, hd, hd'⟩ := lift_grouping π Q.blocks x.blocks (by rw [hmap, Q.sum_blocks])
    let P : MultisetPartition x.blocks := ⟨d, hd, by
      intro D hD h0
      apply Q.blocks_ne_zero (D.map π)
      · rw [← hd']; exact Multiset.mem_map_of_mem _ hD
      · rw [h0]; rfl⟩
    refine ⟨upMap x P, ?_⟩
    rw [hF]
    congr 1
    exact MultisetPartition.ext hd'
  have hFle : ∀ z z', F z ≤ F z' ↔ z ≤ z' := by
    intro z z'
    constructor
    · intro h
      rw [← hR z'] at h ⊢
      rw [← hR z] at h ⊢
      set P := R z
      rw [hF, hF] at h
      obtain ⟨Q', hle, hQ'⟩ := exists_le_of_upMap_le y h
      obtain ⟨b, hb, hb'⟩ := hle
      obtain ⟨d, hd, hd'⟩ := lift_grouping (Multiset.map π) b P.blocks hb.symm
      have hne : ∀ D ∈ d.map Multiset.sum, D ≠ 0 := by
        intro D hD h0
        obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hD
        apply Q'.blocks_ne_zero (E.map (Multiset.map π)).sum
        · rw [← hb', ← hd', Multiset.map_map]
          exact Multiset.mem_map_of_mem _ hE
        · rw [psum_map_map, h0]; rfl
      let P' : MultisetPartition x.blocks :=
        ⟨d.map Multiset.sum, by rw [← sum_sum_gen, hd, P.sum_blocks], hne⟩
      have hPP' : P ≤ P' := ⟨d, hd, rfl⟩
      have hmP' : mapP x y π hmap P' = Q' := by
        apply MultisetPartition.ext
        show (d.map Multiset.sum).map (Multiset.map π) = Q'.blocks
        rw [← hb', ← hd', Multiset.map_map, Multiset.map_map]
        exact Multiset.map_congr rfl (fun D _ => (psum_map_map π D).symm)
      have : upMap x P' = upMap x (R z') := by
        apply hFinj
        rw [hF, hF, hmP', hQ']
      rw [← this]
      exact (upMap x).monotone hPP'
    · intro h
      rw [← hR z, ← hR z'] at h ⊢
      obtain ⟨P', hle, hP'⟩ := exists_le_of_upMap_le x h
      rw [hF, ← hP', hF]
      exact (upMap y).monotone (mapP_mono x y π hmap hle)
  let e : Set.Ici x ≃o Set.Ici y :=
    { Equiv.ofBijective F ⟨hFinj, hFsurj⟩ with map_rel_iff' := fun {z z'} => hFle z z' }
  exact ⟨e, hF⟩

/-- The form of the proposition with `Nonempty`. -/
theorem upper_iso_of_rel' (x : MultisetPartition s) (y : MultisetPartition t)
    (π : Multiset α → Multiset β) (hmap : x.blocks.map π = y.blocks)
    (hrel : ∀ S T : Multiset (Multiset α), S ≤ x.blocks → T ≤ x.blocks → (∀ B ∈ S, B ∉ T) →
      S ≠ 0 → T ≠ 0 → S + T ≤ x.blocks → S + T ≠ x.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) :
    Nonempty (Set.Ici x ≃o Set.Ici y) :=
  let ⟨e, _⟩ := upper_iso_of_rel x y π hmap hrel
  ⟨e⟩

end upper

/-! ### The example after Proposition 2.8 -/

section example28

/-- All groupings of a list into nonempty groups (as multisets). -/
def partsL {γ : Type*} [DecidableEq γ] : List γ → Multiset (Multiset (Multiset γ))
  | [] => {0}
  | a :: l => (partsL l).bind (fun p => ({a} ::ₘ p) ::ₘ p.map (fun B => (a ::ₘ B) ::ₘ p.erase B))

theorem mem_partsL {γ : Type*} [DecidableEq γ] : ∀ (l : List γ) (b : Multiset (Multiset γ)),
    (∀ B ∈ b, B ≠ 0) → b.sum = (l : Multiset γ) → b ∈ partsL l
  | [], b, h0, hs => by
    have : b = 0 := by
      by_contra hne
      obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hne
      exact h0 B hB (Multiset.le_zero.mp (by have := Multiset.le_sum_of_mem hB; rwa [hs] at this))
    subst this; simp [partsL]
  | a :: l, b, h0, hs => by
    have ha : a ∈ Multiset.join b := by
      show a ∈ b.sum
      rw [hs]; simp
    obtain ⟨B, hB, haB⟩ := Multiset.mem_join.mp ha
    have hbB : b = B ::ₘ b.erase B := (Multiset.cons_erase hB).symm
    have hBa : B = a ::ₘ B.erase a := (Multiset.cons_erase haB).symm
    have hsum : B.erase a + (b.erase B).sum = (l : Multiset γ) := by
      have := hs
      rw [hbB, Multiset.sum_cons] at this
      nth_rewrite 1 [hBa] at this
      rw [Multiset.cons_add, ← Multiset.cons_coe] at this
      exact (Multiset.cons_inj_right a).mp this
    have h0' : ∀ C ∈ b.erase B, C ≠ 0 := fun C hC => h0 C (Multiset.mem_of_mem_erase hC)
    simp only [partsL, Multiset.mem_bind]
    by_cases hB' : B.erase a = 0
    · refine ⟨b.erase B, mem_partsL l _ h0' (by simpa [hB'] using hsum), ?_⟩
      apply Multiset.mem_cons.mpr; left
      rw [hbB, hBa, hB']; simp
    · refine ⟨B.erase a ::ₘ b.erase B, mem_partsL l _ ?_ (by rw [Multiset.sum_cons]; exact hsum), ?_⟩
      · intro C hC
        rcases Multiset.mem_cons.mp hC with rfl | hC
        · exact hB'
        · exact h0' C hC
      · apply Multiset.mem_cons_of_mem
        apply Multiset.mem_map.mpr
        refine ⟨B.erase a, Multiset.mem_cons_self _ _, ?_⟩
        rw [Multiset.erase_cons_head, ← hBa, ← hbB]

/-- `PRefines` decided through `partsL`. -/
theorem prefines_iff_partsL {γ : Type*} [DecidableEq γ] (l : List (Multiset γ))
    (v : Multiset (Multiset γ)) (hv : ∀ D ∈ v, D ≠ 0) :
    PRefines (l : Multiset (Multiset γ)) v ↔ ∃ b ∈ partsL l, b.sum = (l : Multiset _) ∧ b.map Multiset.sum = v := by
  constructor
  · rintro ⟨b, hb, hb'⟩
    refine ⟨b, mem_partsL l b ?_ hb, hb, hb'⟩
    intro B hB h0
    apply hv B.sum (by rw [← hb']; exact Multiset.mem_map_of_mem _ hB)
    rw [h0]; rfl
  · rintro ⟨b, -, hb, hb'⟩
    exact ⟨b, hb, hb'⟩

/-! ### The example `W₁ = {x, y², y, y}`, `W₂ = {x, xy, y, y}` (`x = 0`, `y = 1`) -/

/-- The colours: `x = 0`, `y = 1`. The element `x | y² | y | y` of `V_(1,4)`. -/
def sE1 : Multiset (Fin 2) := {0, 1, 1, 1, 1}
def WE1 : List (Multiset (Fin 2)) := [{0}, {1, 1}, {1}, {1}]
def xE1 : MultisetPartition sE1 := ⟨(WE1 : Multiset _), by decide, by decide⟩

/-- The element `x | xy | y | y` of `V_(2,3)`. -/
def sE2 : Multiset (Fin 2) := {0, 0, 1, 1, 1}
def WE2 : List (Multiset (Fin 2)) := [{0}, {0, 1}, {1}, {1}]
def xE2 : MultisetPartition sE2 := ⟨(WE2 : Multiset _), by decide, by decide⟩

/-- The ten values above `xE1`, listed so that the `i`-th corresponds to the `i`-th of `VE2`. -/
def VE1 : List (List (Multiset (Fin 2))) :=
  [[{0}, {1}, {1}, {1, 1}],
    [{0}, {1}, {1, 1, 1}],
    [{0}, {1, 1}, {1, 1}],
    [{0, 1}, {1}, {1, 1}],
    [{0, 1, 1}, {1}, {1}],
    [{0}, {1, 1, 1, 1}],
    [{0, 1}, {1, 1, 1}],
    [{0, 1, 1}, {1, 1}],
    [{0, 1, 1, 1}, {1}],
    [{0, 1, 1, 1, 1}]]

def VE2 : List (List (Multiset (Fin 2))) :=
  [[{0}, {0, 1}, {1}, {1}],
    [{0}, {0, 1}, {1, 1}],
    [{0, 0, 1}, {1}, {1}],
    [{0}, {0, 1, 1}, {1}],
    [{0, 1}, {0, 1}, {1}],
    [{0, 0, 1}, {1, 1}],
    [{0}, {0, 1, 1, 1}],
    [{0, 0, 1, 1}, {1}],
    [{0, 1}, {0, 1, 1}],
    [{0, 0, 1, 1, 1}]]

theorem VE1_length : VE1.length = 10 := rfl
theorem VE2_length : VE2.length = 10 := rfl

/-- The `i`-th value, as a multiset of blocks. -/
def lE1 (i : Fin 10) : List (Multiset (Fin 2)) := VE1.get (i.cast VE1_length.symm)
def lE2 (i : Fin 10) : List (Multiset (Fin 2)) := VE2.get (i.cast VE2_length.symm)
def vE1 (i : Fin 10) : Multiset (Multiset (Fin 2)) := (lE1 i : Multiset _)
def vE2 (i : Fin 10) : Multiset (Multiset (Fin 2)) := (lE2 i : Multiset _)

theorem vE1_sum : ∀ i, (vE1 i).sum = sE1 := by decide
theorem vE2_sum : ∀ i, (vE2 i).sum = sE2 := by decide
theorem vE1_ne : ∀ i, ∀ D ∈ vE1 i, D ≠ 0 := by decide
theorem vE2_ne : ∀ i, ∀ D ∈ vE2 i, D ≠ 0 := by decide
theorem vE1_inj : ∀ i j, vE1 i = vE1 j → i = j := by decide
theorem vE2_inj : ∀ i j, vE2 i = vE2 j → i = j := by decide

instance decExParts {γ : Type*} [DecidableEq γ] (l : List γ) (p : Multiset (Multiset γ) → Prop)
    [DecidablePred p] : Decidable (∃ b ∈ partsL l, p b) :=
  @Multiset.decidableExistsMultiset _ (partsL l) p (fun _ => inferInstance)

theorem vE1_above : ∀ i, ∃ b ∈ partsL WE1, b.sum = (WE1 : Multiset _) ∧ b.map Multiset.sum = vE1 i := by
  decide
theorem vE2_above : ∀ i, ∃ b ∈ partsL WE2, b.sum = (WE2 : Multiset _) ∧ b.map Multiset.sum = vE2 i := by
  decide
theorem vE1_cover : ∀ b ∈ partsL WE1, ∃ i, b.map Multiset.sum = vE1 i := by decide
theorem vE2_cover : ∀ b ∈ partsL WE2, ∃ i, b.map Multiset.sum = vE2 i := by decide

/-- The two orders agree (100 pairs, decided through `partsL`). -/
theorem vE_order : ∀ i j : Fin 10,
    (∃ b ∈ partsL (lE1 i), b.sum = vE1 i ∧ b.map Multiset.sum = vE1 j) ↔
    (∃ b ∈ partsL (lE2 i), b.sum = vE2 i ∧ b.map Multiset.sum = vE2 j) := by
  decide

def pE1 (i : Fin 10) : MultisetPartition sE1 := ⟨vE1 i, vE1_sum i, vE1_ne i⟩
def pE2 (i : Fin 10) : MultisetPartition sE2 := ⟨vE2 i, vE2_sum i, vE2_ne i⟩

theorem xE1_le (i : Fin 10) : xE1 ≤ pE1 i := by
  obtain ⟨b, -, hb⟩ := vE1_above i
  exact ⟨b, hb.1, hb.2⟩
theorem xE2_le (i : Fin 10) : xE2 ≤ pE2 i := by
  obtain ⟨b, -, hb⟩ := vE2_above i
  exact ⟨b, hb.1, hb.2⟩

def eE1 (i : Fin 10) : Set.Ici xE1 := ⟨pE1 i, xE1_le i⟩
def eE2 (i : Fin 10) : Set.Ici xE2 := ⟨pE2 i, xE2_le i⟩

theorem eE1_bij : Function.Bijective eE1 := by
  constructor
  · intro i j h
    exact vE1_inj i j (congrArg (fun z : Set.Ici xE1 => z.1.blocks) h)
  · intro z
    have hz : PRefines (WE1 : Multiset _) z.1.blocks := z.2
    obtain ⟨b, hb, -, hb'⟩ := (prefines_iff_partsL WE1 z.1.blocks z.1.blocks_ne_zero).mp hz
    obtain ⟨i, hi⟩ := vE1_cover b hb
    exact ⟨i, Subtype.ext (MultisetPartition.ext (hi.symm.trans hb'))⟩

theorem eE2_bij : Function.Bijective eE2 := by
  constructor
  · intro i j h
    exact vE2_inj i j (congrArg (fun z : Set.Ici xE2 => z.1.blocks) h)
  · intro z
    have hz : PRefines (WE2 : Multiset _) z.1.blocks := z.2
    obtain ⟨b, hb, -, hb'⟩ := (prefines_iff_partsL WE2 z.1.blocks z.1.blocks_ne_zero).mp hz
    obtain ⟨i, hi⟩ := vE2_cover b hb
    exact ⟨i, Subtype.ext (MultisetPartition.ext (hi.symm.trans hb'))⟩

theorem eE_le_iff (i j : Fin 10) : eE2 i ≤ eE2 j ↔ eE1 i ≤ eE1 j := by
  show PRefines (lE2 i : Multiset _) (vE2 j) ↔ PRefines (lE1 i : Multiset _) (vE1 j)
  rw [prefines_iff_partsL _ _ (vE2_ne j), prefines_iff_partsL _ _ (vE1_ne j)]
  exact (vE_order i j).symm

/-- **The example after Proposition 2.8.** The upper intervals of `x | y² | y | y` and of
`x | xy | y | y` are isomorphic (ten elements each), although no bijection of the blocks carries
the relations `R(W₁)` to `R(W₂)`. -/
theorem upper_iso_example : Nonempty (Set.Ici xE1 ≃o Set.Ici xE2) := by
  let E1 := Equiv.ofBijective eE1 eE1_bij
  let E2 := Equiv.ofBijective eE2 eE2_bij
  refine ⟨{ toEquiv := E1.symm.trans E2, map_rel_iff' := ?_ }⟩
  intro z z'
  obtain ⟨i, rfl⟩ := E1.surjective z
  obtain ⟨j, rfl⟩ := E1.surjective z'
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact eE_le_iff i j

theorem card_upper_example : Nat.card (Set.Ici xE1) = 10 ∧ Nat.card (Set.Ici xE2) = 10 := by
  rw [← Nat.card_congr (Equiv.ofBijective eE1 eE1_bij), ← Nat.card_congr (Equiv.ofBijective eE2 eE2_bij)]
  simp

/-- The example is not covered by Proposition 2.8: no `π` with `W₁.map π = W₂` carries the
relations (the pair `{y²}, {y, y}` would need `π(y²) = π(y) + π(y)`). -/
theorem not_rel_example (π : Multiset (Fin 2) → Multiset (Fin 2))
    (hmap : xE1.blocks.map π = xE2.blocks) :
    ¬ ∀ S T : Multiset (Multiset (Fin 2)), S ≤ xE1.blocks → T ≤ xE1.blocks →
      (∀ B ∈ S, B ∉ T) → S ≠ 0 → T ≠ 0 → S + T ≤ xE1.blocks → S + T ≠ xE1.blocks →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  intro h
  have e : π {1, 1} = π {1} + π {1} := by
    have := (h {{1, 1}} {{1}, {1}} (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).mp (by decide)
    simpa using this
  have h2 : ({π {1}, π {1}} : Multiset _) ≤ (WE2 : Multiset _) := by
    have : (({{1}, {1}} : Multiset (Multiset (Fin 2)))).map π ≤ xE1.blocks.map π :=
      Multiset.map_le_map (by decide)
    rw [hmap] at this
    simpa [xE2] using this
  have hmem : π {1} ∈ (WE2 : Multiset _) := Multiset.mem_of_le h2 (by simp)
  have key : ∀ v ∈ (WE2 : Multiset (Multiset (Fin 2))), ({v, v} : Multiset _) ≤ (WE2 : Multiset _) →
      v = {1} := by decide
  have h1 := key _ hmem h2
  have h11 : π {1, 1} ∈ (WE2 : Multiset _) := by
    show π {1, 1} ∈ xE2.blocks
    rw [← hmap]; exact Multiset.mem_map_of_mem _ (by decide)
  rw [e, h1] at h11
  exact absurd h11 (by decide)

end example28

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.map_eq_of_rel
#print axioms OMA.S_oeis_a369713.upper_iso_of_rel
#print axioms OMA.S_oeis_a369713.upper_iso_of_rel'
#print axioms OMA.S_oeis_a369713.upper_iso_example
#print axioms OMA.S_oeis_a369713.card_upper_example
#print axioms OMA.S_oeis_a369713.not_rel_example
