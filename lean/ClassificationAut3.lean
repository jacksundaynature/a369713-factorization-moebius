import ClassificationAut2
import ClassificationDecomp

/-!
# The order of the automorphism group of a lower interval (paper 5, open problem 5, continued)

* `card_aut_eq`: for `x` in normal form, `|Aut ↓x| = |C| · |G|`, where `C` is the set of
  automorphisms fixing every atom and `G` the set of good automorphisms (those induced by a
  gluing); from the unique decomposition `Φ = Ψ ∘ γ`.
* `aut_permutes_components`, `aut_of_components` (Theorem A, permutation part): given the
  decomposition `x̄ = Σ Kᵢ` into connected components and `Θ : ↓x ≅ ∏ ↓Kᵢ` of
  `component_decomp`, the automorphisms of `↓x` are exactly the maps `(zᵢ) ↦ (Φᵢ zᵢ)` placed at
  `π i`, for a permutation `π` and isomorphisms `Φᵢ : ↓Kᵢ ≅ ↓K_{π i}`.
* `card_aut_components`: `|Aut ↓x| = Σ_π ∏ᵢ |Iso(↓Kᵢ, ↓K_{π i})|`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section order

variable {α : Type*} [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}

/-- **The order formula.** For `x` in normal form, the automorphisms of `↓x` correspond to the
pairs (atom-fixing `γ`, good `Ψ`), by `(γ, Ψ) ↦ Ψ ∘ γ`. -/
theorem card_aut_eq (hxN : IsNormal (nonunit x.blocks)) :
    Nat.card (Set.Iic x ≃o Set.Iic x) =
      Nat.card (AtomFix x) * Nat.card {Ψ : Set.Iic x ≃o Set.Iic x // Good Ψ} := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p => p.1.1.trans p.2.1) ⟨?_, ?_⟩)
  · rintro ⟨γ, Ψ⟩ ⟨γ', Ψ'⟩ h
    obtain ⟨h1, h2⟩ := aut_decomp_unique Ψ.1 Ψ'.1 γ.1 γ'.1 Ψ.2 Ψ'.2 γ.2 γ'.2 h
    have e1 : Ψ = Ψ' := Subtype.ext h1
    have e2 : γ = γ' := Subtype.ext h2
    rw [e1, e2]
  · intro Φ
    obtain ⟨Ψ, γ, ψ, -, -, hΨ, hγ, hΦ⟩ := aut_decomp_exists hxN Φ
    exact ⟨(⟨γ, hγ⟩, ⟨Ψ, good_of_map Ψ ψ hΨ⟩), hΦ.symm⟩

end order


/-! ### Automorphisms of a product that permute the factor tops -/

section piperm

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, PartialOrder (A i)]
  (b t : ∀ i, A i) (hb : ∀ i (a : A i), b i ≤ a) (ht : ∀ i (a : A i), a ≤ t i)

/-- The element `a` in the factor `i`, the bottom elsewhere. -/
def axisE (i : ι) (a : A i) : ∀ j, A j := Function.update b i a

include hb ht in
theorem le_axis_iff {i : ι} {g : ∀ j, A j} : g ≤ axisE b i (t i) ↔ g = axisE b i (g i) := by
  constructor
  · intro h
    funext j
    by_cases hj : j = i
    · subst hj; simp [axisE]
    · have := h j
      simp only [axisE, Function.update_of_ne hj] at this ⊢
      exact le_antisymm this (hb j _)
  · intro h
    rw [h]
    intro j
    by_cases hj : j = i
    · subst hj; simp [axisE, ht]
    · simp [axisE, Function.update_of_ne hj]

theorem axis_le_axis {i : ι} {a a' : A i} : axisE b i a ≤ axisE b i a' ↔ a ≤ a' := by
  constructor
  · intro h; simpa [axisE] using h i
  · intro h j
    by_cases hj : j = i
    · subst hj; simpa [axisE] using h
    · simp [axisE, Function.update_of_ne hj]

include hb ht in
/-- An automorphism of a product of bounded posets sending the factor tops to factor tops along a
permutation `π` acts factorwise: `F f (π i) = Φ_i (f i)`. -/
theorem pi_perm [Finite ι] (F : (∀ i, A i) ≃o (∀ i, A i)) (π : Equiv.Perm ι)
    (hF : ∀ i, F (axisE b i (t i)) = axisE b (π i) (t (π i))) :
    ∃ Φi : ∀ i, A i ≃o A (π i), ∀ f i, F f (π i) = Φi i (f i) := by
  have hFs : ∀ i, F.symm (axisE b (π i) (t (π i))) = axisE b i (t i) := by
    intro i; rw [← hF i, OrderIso.symm_apply_apply]
  -- `F` maps the axis `i` to the axis `π i`
  have hax : ∀ i (a : A i), F (axisE b i a) = axisE b (π i) (F (axisE b i a) (π i)) := by
    intro i a
    apply (le_axis_iff b t hb ht).mp
    rw [← hF i]
    exact F.le_iff_le.mpr ((axis_le_axis b).mpr (ht i a))
  have haxs : ∀ i (c : A (π i)), F.symm (axisE b (π i) c) = axisE b i (F.symm (axisE b (π i) c) i) := by
    intro i c
    apply (le_axis_iff b t hb ht).mp
    rw [← hFs i]
    exact F.symm.le_iff_le.mpr ((axis_le_axis b).mpr (ht (π i) c))
  let Φi : ∀ i, A i ≃o A (π i) := fun i =>
    { toFun := fun a => F (axisE b i a) (π i)
      invFun := fun c => F.symm (axisE b (π i) c) i
      left_inv := fun a => by
        simp only
        rw [← hax i a, OrderIso.symm_apply_apply]; simp [axisE]
      right_inv := fun c => by
        simp only
        rw [← haxs i c, OrderIso.apply_symm_apply]; simp [axisE]
      map_rel_iff' := by
        intro a a'
        simp only [Equiv.coe_fn_mk]
        rw [← axis_le_axis b, ← hax i a, ← hax i a', F.le_iff_le, axis_le_axis] }
  refine ⟨Φi, fun f i => ?_⟩
  have hFi : ∀ k, F (axisE b k (f k)) = axisE b (π k) (Φi k (f k)) := fun k => hax k (f k)
  have hle_f : ∀ k, axisE b k (f k) ≤ f := by
    intro k j
    by_cases hj : j = k
    · subst hj; simp [axisE]
    · simp only [axisE, Function.update_of_ne hj]; exact hb j _
  apply le_antisymm
  · -- an upper bound of the images, with value `Φi i (f i)` at `π i`
    let g := Function.update (F f) (π i) (Φi i (f i))
    have hub : ∀ k, axisE b (π k) (Φi k (f k)) ≤ g := by
      intro k j
      by_cases hj : j = π i
      · subst hj
        by_cases hk : k = i
        · subst hk; simp [g, axisE]
        · have hne : π i ≠ π k := fun e => hk (π.injective e).symm
          simp only [axisE, Function.update_of_ne hne]; exact hb _ _
      · simp only [g, Function.update_of_ne hj]
        rw [← hFi k]
        exact (F.le_iff_le.mpr (hle_f k)) j
    have hfg : f ≤ F.symm g := by
      intro k
      have : axisE b k (f k) ≤ F.symm g := by
        rw [← F.le_iff_le, OrderIso.apply_symm_apply, hFi k]; exact hub k
      simpa [axisE] using this k
    have := (F.le_iff_le.mpr hfg) (π i)
    rw [OrderIso.apply_symm_apply] at this
    simpa [g] using this
  · have := (F.le_iff_le.mpr (hle_f i)) (π i)
    rw [hFi i] at this
    simpa [axisE] using this

/-- Conversely, factorwise isomorphisms along a permutation give an automorphism. -/
noncomputable def piPermIso (π : Equiv.Perm ι) (Φi : ∀ i, A i ≃o A (π i)) :
    (∀ i, A i) ≃o (∀ i, A i) where
  toEquiv := (Equiv.piCongrRight (fun i => (Φi i).toEquiv)).trans (Equiv.piCongrLeft A π)
  map_rel_iff' := by
    intro f g
    have key : ∀ (h : ∀ i, A i) i,
        ((Equiv.piCongrRight (fun i => (Φi i).toEquiv)).trans (Equiv.piCongrLeft A π)) h (π i) =
          Φi i (h i) := by
      intro h i
      simp only [Equiv.trans_apply]
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    constructor
    · intro hle i
      have := hle (π i)
      rw [key, key] at this
      exact (Φi i).le_iff_le.mp this
    · intro hle j
      obtain ⟨i, rfl⟩ := π.surjective j
      rw [key, key]
      exact (Φi i).le_iff_le.mpr (hle i)

theorem piPermIso_apply (π : Equiv.Perm ι) (Φi : ∀ i, A i ≃o A (π i)) (f : ∀ i, A i) (i : ι) :
    piPermIso π Φi f (π i) = Φi i (f i) := by
  show ((Equiv.piCongrRight (fun i => (Φi i).toEquiv)).trans (Equiv.piCongrLeft A π)) f (π i) = _
  simp only [Equiv.trans_apply]
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem piPermIso_axis (π : Equiv.Perm ι) (Φi : ∀ i, A i ≃o A (π i))
    (hΦb : ∀ i, Φi i (b i) = b (π i)) (i : ι) (a : A i) :
    piPermIso π Φi (axisE b i a) = axisE b (π i) (Φi i a) := by
  funext j
  obtain ⟨k, rfl⟩ := π.surjective j
  rw [piPermIso_apply]
  by_cases hk : k = i
  · subst hk; simp [axisE]
  · have hne : π k ≠ π i := fun e => hk (π.injective e)
    simp only [axisE, Function.update_of_ne hk, Function.update_of_ne hne]
    exact hΦb k

theorem finite_orderIso {P Q : Type*} [Preorder P] [Preorder Q] [Finite P] [Finite Q] :
    Finite (P ≃o Q) :=
  Finite.of_injective (fun e : P ≃o Q => e.toEquiv)
    (fun e e' h => DFunLike.ext _ _ (fun z => congrArg (fun f : P ≃ Q => f z) h))

end piperm


/-! ### The components are permuted -/

section comps

variable {α : Type*} [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}

theorem exists_sub_card_two {S : Multiset α} (h : 2 ≤ S.card) : ∃ E ≤ S, E.card = 2 := by
  have hpos : 0 < (Multiset.powersetCard 2 S).card := by
    rw [Multiset.card_powersetCard]; exact Nat.choose_pos h
  obtain ⟨E, hE⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨E, (Multiset.mem_powersetCard.mp hE).1, (Multiset.mem_powersetCard.mp hE).2⟩

theorem conn_of_nineKind {K : Multiset (Multiset α)} (hK : NineKind K) : Conn K := by
  refine ⟨?_, fun X Y hXY hcr => ?_⟩
  · rcases hK with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩ |
      ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, w, huv, huw, hvw, rfl⟩ | ⟨u, v, huv, rfl⟩ <;>
      simp
  · by_contra h
    push Not at h
    obtain ⟨hX, hY⟩ := h
    obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hX
    obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hY
    have h1 := nineKind_conn hK A (by rw [hXY]; exact Multiset.mem_add.mpr (Or.inl hA)) B
      (by rw [hXY]; exact Multiset.mem_add.mpr (Or.inr hB))
    have h2 := hcr A hA B hB
    omega

variable {m : ℕ} {K : Fin m → Multiset (Multiset α)} (hK2 : ∀ i, ∀ D ∈ K i, 2 ≤ D.card)
  (hx : nonunit x.blocks = ∑ i, K i)
  (hcross : ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1)

include hx in
theorem mem_comp {B : Multiset α} (hB : B ∈ nonunit x.blocks) : ∃ j, B ∈ K j := by
  rw [hx] at hB
  obtain ⟨j, -, h⟩ := Multiset.mem_sum.mp hB
  exact ⟨j, h⟩

include hK2 hcross in
theorem not_mem_other {i j : Fin m} {B : Multiset α} (hB : B ∈ K i) (hji : j ≠ i) : B ∉ K j := by
  intro hB'
  have h1 := hcross j i hji B hB' B hB
  have h2 := Multiset.card_le_card (Multiset.le_inter (le_refl B) (le_refl B))
  have := hK2 i B hB
  omega

include hx hcross in
theorem splitOff_comp (i : Fin m) : SplitOff (nonunit x.blocks) (K i) := by
  refine ⟨∑ j ∈ Finset.univ.erase i, K j, ?_, fun A hA B hB => ?_⟩
  · rw [hx, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · obtain ⟨j, hj, hAj⟩ := Multiset.mem_sum.mp hA
    exact hcross j i (Finset.ne_of_mem_erase hj) A hAj B hB

include hK2 hx hcross in
/-- A connected part that splits off is one of the components. -/
theorem conn_splitOff_eq (hc : ∀ i, Conn (K i)) {K' : Multiset (Multiset α)} (hK' : Conn K')
    (hS : SplitOff (nonunit x.blocks) K') : ∃ j, K' = K j := by
  classical
  obtain ⟨R, hZ, hKR⟩ := hS
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hK'.1
  have hmemZ : ∀ C ∈ K', C ∈ nonunit x.blocks := fun C hC => by
    rw [hZ]; exact Multiset.mem_add.mpr (Or.inl hC)
  obtain ⟨j, hBj⟩ := mem_comp hx (hmemZ B hB)
  have hall : ∀ C ∈ K', C ∈ K j := by
    have hsplit := hK'.2 (K'.filter (· ∈ K j)) (K'.filter (· ∉ K j))
      (Multiset.filter_add_not _ _).symm (fun A hA C hC => by
        obtain ⟨-, hA2⟩ := Multiset.mem_filter.mp hA
        obtain ⟨hC1, hC2⟩ := Multiset.mem_filter.mp hC
        obtain ⟨l, hl⟩ := mem_comp hx (hmemZ C hC1)
        have hlj : l ≠ j := fun e => hC2 (e ▸ hl)
        rw [Multiset.inter_comm]
        exact hcross l j hlj C hl A hA2)
    rcases hsplit with h | h
    · exfalso
      have : B ∈ K'.filter (· ∈ K j) := Multiset.mem_filter.mpr ⟨hB, hBj⟩
      rw [h] at this
      simp at this
    · intro C hC
      by_contra hn
      have : C ∈ K'.filter (· ∉ K j) := Multiset.mem_filter.mpr ⟨hC, hn⟩
      rw [h] at this
      simp at this
  have hle : K' ≤ K j := by
    rw [Multiset.le_iff_count]
    intro C
    by_cases hC : C ∈ K'
    · have h1 : Multiset.count C K' ≤ Multiset.count C (nonunit x.blocks) := by
        rw [hZ, Multiset.count_add]; omega
      have h2 : Multiset.count C (nonunit x.blocks) = Multiset.count C (K j) := by
        rw [hx, Multiset.count_sum']
        rw [Finset.sum_eq_single j]
        · intro l _ hlj
          exact Multiset.count_eq_zero.mpr (not_mem_other hK2 hcross (hall C hC) hlj)
        · simp
      omega
    · rw [Multiset.count_eq_zero.mpr hC]; omega
  have hKjx : K j ≤ nonunit x.blocks := by
    rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    exact Multiset.le_add_right _ _
  have hRx : nonunit x.blocks - K' = R := by rw [hZ, add_tsub_cancel_left]
  have hcr : ∀ A ∈ K', ∀ C ∈ K j - K', (A ∩ C).card ≤ 1 := by
    intro A hA C hC
    have hCR : C ∈ R := by
      rw [← hRx]; exact Multiset.mem_of_le (tsub_le_tsub_right hKjx _) hC
    rw [Multiset.inter_comm]
    exact hKR C hCR A hA
  rcases (hc j).2 K' (K j - K') (add_tsub_cancel_of_le hle).symm hcr with h | h
  · exact absurd h hK'.1
  · exact ⟨j, le_antisymm hle (tsub_eq_zero_iff_le.mp h)⟩

theorem compL_fix_one {P : Type*} [PartialOrder P] (l : List (P ≃o P)) (T : P)
    (h : ∀ a ∈ l, a T = T) : compL l T = T := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show compL l (a T) = T
    rw [h a List.mem_cons_self]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

include hK2 hx hcross in
/-- An automorphism fixing the atoms fixes the top of each component. -/
theorem atomFix_fix_top (hxN : IsNormal (nonunit x.blocks)) (hc : ∀ i, Conn (K i))
    (γ : AtomFix x) (i : Fin m) (T : Set.Iic x) (hT : nonunit T.1.blocks = K i) : γ.1 T = T := by
  obtain ⟨l, hl, hfac⟩ := atomFix_generated hxN γ.1 γ.2
  rw [hl]
  apply compL_fix_one
  intro a ha
  obtain ⟨⟨K', hNK, hS', hact⟩, hinv, -⟩ := hfac a ha
  have hmod : ModelK (K i) (nonunit T.1.blocks) :=
    ⟨two_le_of_nonunit _, by rw [hT]; exact pack_refl _⟩
  obtain ⟨j, rfl⟩ := conn_splitOff_eq hK2 hx hcross hc (conn_of_nineKind hNK) hS'
  by_cases hji : j = i
  · subst hji
    have hm := acts_pres hact T hmod
    have h1 : a T ≤ T := by
      show (a T).1 ≤ T.1
      rw [le_iff_pack, hT]; exact hm.2
    have h2 : T ≤ a T := by
      have := (a.le_iff_le).mpr h1
      rwa [hinv] at this
    exact le_antisymm h1 h2
  · exact fix_of_disjoint hS' (splitOff_comp hx hcross i)
      (fun B hB => not_mem_other hK2 hcross hB hji) hact T hmod

include hK2 hx hcross in
/-- A gluing of `x̄` with itself maps each component onto a component. -/
theorem gluing_maps_comp (hc : ∀ i, Conn (K i)) {ψ φ : Multiset α → Multiset α}
    (hgl : Gluing (nonunit x.blocks) (nonunit x.blocks) ψ φ) (i : Fin m) :
    ∃ j, (K i).map ψ = K j := by
  have hgl' := hgl
  obtain ⟨h1, h2, h3, h4, ha, hb⟩ := hgl'
  obtain ⟨lx, -⟩ := (gluing_iff_localIso (x := x) (y := x) h1 h2 h3 h4 hb).mp hgl
  have inZ : ∀ B ∈ nonunit x.blocks, InZ (nonunit x.blocks) B :=
    fun B hB => ⟨two_le_of_nonunit _ B hB, B, hB, le_rfl⟩
  have cardψ : ∀ D, InZ (nonunit x.blocks) D → (ψ D).card = D.card := by
    intro D hD
    obtain ⟨B, hBmax, hDB⟩ := exists_maxBlock x ((inM_iff x D).mpr hD)
    exact localIso_card ψ (lx B hBmax (hD.1.trans (Multiset.card_le_card hDB))) D hD.1 hDB
  have monoψ : ∀ D T, InZ (nonunit x.blocks) D → InZ (nonunit x.blocks) T → D ≤ T →
      ψ D ≤ ψ T := by
    intro D T hD hT hDT
    have := ha T hT {D} (by simpa using hD)
    simp only [Multiset.sum_singleton, Multiset.map_singleton] at this
    exact this.mp hDT
  have cardφ : ∀ E, InZ (nonunit x.blocks) E → (φ E).card = E.card := by
    intro E hE
    rw [← cardψ (φ E) (h2 E hE), h4 E hE]
  have monoφ : ∀ E T, InZ (nonunit x.blocks) E → InZ (nonunit x.blocks) T → E ≤ T →
      φ E ≤ φ T := by
    intro E T hE hT hET
    have := ha (φ T) (h2 T hT) {φ E} (by simpa using h2 E hE)
    simp only [Multiset.sum_singleton, Multiset.map_singleton] at this
    rw [this, h4 E hE, h4 T hT]
    exact hET
  have inZle : ∀ E C, 2 ≤ E.card → InZ (nonunit x.blocks) C → E ≤ C → InZ (nonunit x.blocks) E := by
    rintro E C hE2 ⟨-, B, hB, hCB⟩ hEC
    exact ⟨hE2, B, hB, hEC.trans hCB⟩
  have Pψ : ∀ A ∈ nonunit x.blocks, ∀ B ∈ nonunit x.blocks, 2 ≤ (ψ A ∩ ψ B).card →
      2 ≤ (A ∩ B).card := by
    intro A hA B hB h
    obtain ⟨E, hE, hE2⟩ := exists_sub_card_two h
    have hEA : E ≤ ψ A := hE.trans Multiset.inter_le_left
    have hEB : E ≤ ψ B := hE.trans Multiset.inter_le_right
    have hEz := inZle E (ψ A) (by omega) (h1 A (inZ A hA)) hEA
    have k1 : φ E ≤ A := by
      rw [← h3 A (inZ A hA)]; exact monoφ E _ hEz (h1 A (inZ A hA)) hEA
    have k2 : φ E ≤ B := by
      rw [← h3 B (inZ B hB)]; exact monoφ E _ hEz (h1 B (inZ B hB)) hEB
    have := Multiset.card_le_card (Multiset.le_inter k1 k2)
    rw [cardφ E hEz] at this
    omega
  have Pφ : ∀ A ∈ nonunit x.blocks, ∀ B ∈ nonunit x.blocks, 2 ≤ (φ A ∩ φ B).card →
      2 ≤ (A ∩ B).card := by
    intro A hA B hB h
    obtain ⟨E, hE, hE2⟩ := exists_sub_card_two h
    have hEA : E ≤ φ A := hE.trans Multiset.inter_le_left
    have hEB : E ≤ φ B := hE.trans Multiset.inter_le_right
    have hEz := inZle E (φ A) (by omega) (h2 A (inZ A hA)) hEA
    have k1 : ψ E ≤ A := by
      rw [← h4 A (inZ A hA)]; exact monoψ E _ hEz (h2 A (inZ A hA)) hEA
    have k2 : ψ E ≤ B := by
      rw [← h4 B (inZ B hB)]; exact monoψ E _ hEz (h2 B (inZ B hB)) hEB
    have := Multiset.card_le_card (Multiset.le_inter k1 k2)
    rw [cardψ E hEz] at this
    omega
  have memx : ∀ i, ∀ D ∈ K i, D ∈ nonunit x.blocks := fun i D hD => by
    rw [hx]; exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, hD⟩
  have memψ : ∀ D ∈ nonunit x.blocks, ψ D ∈ nonunit x.blocks := fun D hD => by
    rw [← hb]; exact Multiset.mem_map_of_mem _ hD
  apply conn_splitOff_eq hK2 hx hcross hc
  · refine ⟨by simpa using (hc i).1, fun X Y hXY hcr => ?_⟩
    have hmemXY : ∀ A, A ∈ X ∨ A ∈ Y → ∃ D ∈ K i, ψ D = A := by
      intro A hA
      have : A ∈ (K i).map ψ := by
        rw [hXY]; exact Multiset.mem_add.mpr hA
      exact Multiset.mem_map.mp this
    have hKi : K i = X.map φ + Y.map φ := by
      rw [← Multiset.map_add, ← hXY, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (K i)]
      exact Multiset.map_congr rfl (fun D hD => (h3 D (inZ D (memx i D hD))).symm)
    have hcrφ : ∀ A ∈ X.map φ, ∀ C ∈ Y.map φ, (A ∩ C).card ≤ 1 := by
      intro A hA C hC
      obtain ⟨A0, hA0, rfl⟩ := Multiset.mem_map.mp hA
      obtain ⟨C0, hC0, rfl⟩ := Multiset.mem_map.mp hC
      obtain ⟨DA, hDA, rfl⟩ := hmemXY A0 (Or.inl hA0)
      obtain ⟨DC, hDC, rfl⟩ := hmemXY C0 (Or.inr hC0)
      have := hcr _ hA0 _ hC0
      by_contra hn
      have := Pφ _ (memψ _ (memx i _ hDA)) _ (memψ _ (memx i _ hDC)) (by omega)
      omega
    rcases (hc i).2 _ _ hKi hcrφ with h | h
    · left; simpa using h
    · right; simpa using h
  · refine ⟨(∑ j ∈ Finset.univ.erase i, K j).map ψ, ?_, fun A hA B hB => ?_⟩
    · calc nonunit x.blocks = (nonunit x.blocks).map ψ := hb.symm
        _ = (K i + ∑ j ∈ Finset.univ.erase i, K j).map ψ := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hx]
        _ = _ := Multiset.map_add _ _ _
    · obtain ⟨A0, hA0, rfl⟩ := Multiset.mem_map.mp hA
      obtain ⟨B0, hB0, rfl⟩ := Multiset.mem_map.mp hB
      obtain ⟨l, hl, hA0l⟩ := Multiset.mem_sum.mp hA0
      have := hcross l i (Finset.ne_of_mem_erase hl) A0 hA0l B0 hB0
      by_contra hn
      have := Pψ A0 (memx l A0 hA0l) B0 (memx i B0 hB0) (by omega)
      omega

end comps

/-! ### Theorem A, the permutation part -/

section thmA

variable {α : Type*} [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}
  {m : ℕ} {K : Fin m → Multiset (Multiset α)} (hK2 : ∀ i, ∀ D ∈ K i, 2 ≤ D.card)

/-- **Theorem A (permutation of the components).** Let `x` be in normal form, with
`x̄ = Σ Kᵢ` the decomposition into connected components (members of different components share
at most one element) and `Θ : ↓x ≅ ∏ ↓Kᵢ` as in `component_decomp`. Every automorphism `Φ` of
`↓x` permutes the components: for a permutation `π` and isomorphisms `Φᵢ : ↓Kᵢ ≅ ↓K_{π i}`,
`Φ` is `(zᵢ) ↦ (Φᵢ zᵢ)` placed at `π i`. -/
theorem aut_permutes_components (hxN : IsNormal (nonunit x.blocks))
    (hx : nonunit x.blocks = ∑ i, K i) (hc : ∀ i, Conn (K i))
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1)
    (Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK2 i)))
    (hΘ : ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks)
    (Φ : Set.Iic x ≃o Set.Iic x) :
    ∃ (π : Equiv.Perm (Fin m))
      (Φi : ∀ i, Set.Iic (mkY (K i) (hK2 i)) ≃o Set.Iic (mkY (K (π i)) (hK2 (π i)))),
      ∀ f i, Θ (Φ (Θ.symm f)) (π i) = Φi i (f i) := by
  have hNM : ∀ i, NM (mkY (K i) (hK2 i)) 0 := fun i => ⟨by simp, pack_zero_left _⟩
  let b : ∀ i, Set.Iic (mkY (K i) (hK2 i)) := fun i => zOf (x := mkY (K i) (hK2 i)) 0 (hNM i)
  let t : ∀ i, Set.Iic (mkY (K i) (hK2 i)) := fun i => ⟨mkY (K i) (hK2 i), Set.mem_Iic.mpr le_rfl⟩
  have hb : ∀ i (a : Set.Iic (mkY (K i) (hK2 i))), b i ≤ a := by
    intro i a
    show (zOf (x := mkY (K i) (hK2 i)) 0 (hNM i)).1 ≤ a.1
    rw [le_iff_pack, nonunit_zOf]; exact pack_zero_left _
  have ht : ∀ i (a : Set.Iic (mkY (K i) (hK2 i))), a ≤ t i := fun i a => a.2
  let T : Fin m → Set.Iic x := fun i => Θ.symm (axisE b i (t i))
  have hT : ∀ i, nonunit (T i).1.blocks = K i := by
    intro i
    show nonunit (Θ.symm (axisE b i (t i))).1.blocks = K i
    rw [hΘ, Finset.sum_eq_single i]
    · simp [axisE, t, nonunit_mkY]
    · intro j _ hji
      simp only [axisE, Function.update_of_ne hji, b]
      exact nonunit_zOf _ _
    · simp
  obtain ⟨Ψ, γ, ψ, φ, hgl, hΨ, hγ, hΦ⟩ := aut_decomp_exists hxN Φ
  have hΦz : ∀ z, Φ z = Ψ (γ z) := fun z => by rw [hΦ]; rfl
  have hΦT : ∀ i, ∃ j, Φ (T i) = T j := by
    intro i
    obtain ⟨j, hj⟩ := gluing_maps_comp hK2 hx hcross hc hgl i
    refine ⟨j, iic_eq_of_nonunit ?_⟩
    rw [hΦz, atomFix_fix_top hK2 hx hcross hxN hc ⟨γ, hγ⟩ i (T i) (hT i), hΨ, hT i, hj, hT j]
  choose σ hσ using hΦT
  have hKinj : Function.Injective K := by
    intro i j hij
    by_contra hne
    obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero (hc i).1
    exact not_mem_other hK2 hcross hB (Ne.symm hne) (hij ▸ hB)
  have hσinj : Function.Injective σ := by
    intro i j hij
    have e : Φ (T i) = Φ (T j) := by rw [hσ i, hσ j, hij]
    have e2 := congrArg (fun z : Set.Iic x => nonunit z.1.blocks) (Φ.injective e)
    simp only [hT] at e2
    exact hKinj e2
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj)
  let F := Θ.symm.trans (Φ.trans Θ)
  have hF : ∀ i, F (axisE b i (t i)) = axisE b (π i) (t (π i)) := by
    intro i
    show Θ (Φ (T i)) = _
    rw [hσ i]
    show Θ (Θ.symm (axisE b (σ i) (t (σ i)))) = _
    rw [OrderIso.apply_symm_apply]
    rfl
  obtain ⟨Φi, hΦi⟩ := pi_perm b t hb ht F π hF
  exact ⟨π, Φi, fun f i => hΦi f i⟩

/-- **Theorem A, converse.** Any permutation `π` with isomorphisms `Φᵢ : ↓Kᵢ ≅ ↓K_{π i}` gives
an automorphism of `↓x`. -/
theorem aut_of_components (Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK2 i)))
    (π : Equiv.Perm (Fin m))
    (Φi : ∀ i, Set.Iic (mkY (K i) (hK2 i)) ≃o Set.Iic (mkY (K (π i)) (hK2 (π i)))) :
    ∃ Φ : Set.Iic x ≃o Set.Iic x, ∀ f i, Θ (Φ (Θ.symm f)) (π i) = Φi i (f i) := by
  refine ⟨Θ.trans ((piPermIso π Φi).trans Θ.symm), fun f i => ?_⟩
  simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply]
  exact piPermIso_apply π Φi f i

/-- **The order of `Aut ↓x` from the components (Theorem A).** With the hypotheses of
`aut_permutes_components`, `|Aut ↓x| = Σ_π ∏ᵢ |Iso(↓Kᵢ, ↓K_{π i})|` (a term is `0` when some
`↓Kᵢ`, `↓K_{π i}` are not isomorphic). -/
theorem card_aut_components (hxN : IsNormal (nonunit x.blocks))
    (hx : nonunit x.blocks = ∑ i, K i) (hc : ∀ i, Conn (K i))
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1)
    (Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK2 i)))
    (hΘ : ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks) :
    Nat.card (Set.Iic x ≃o Set.Iic x) =
      ∑ π : Equiv.Perm (Fin m), ∏ i,
        Nat.card (Set.Iic (mkY (K i) (hK2 i)) ≃o Set.Iic (mkY (K (π i)) (hK2 (π i)))) := by
  classical
  let A : Fin m → Type _ := fun i => Set.Iic (mkY (K i) (hK2 i))
  haveI : ∀ i j, Finite (A i ≃o A j) := fun i j => finite_orderIso
  have hNM : ∀ i, NM (mkY (K i) (hK2 i)) 0 := fun i => ⟨by simp, pack_zero_left _⟩
  let b : ∀ i, A i := fun i => zOf (x := mkY (K i) (hK2 i)) 0 (hNM i)
  let t : ∀ i, A i := fun i => ⟨mkY (K i) (hK2 i), Set.mem_Iic.mpr le_rfl⟩
  have hb : ∀ i (a : A i), b i ≤ a := by
    intro i a
    show (zOf (x := mkY (K i) (hK2 i)) 0 (hNM i)).1 ≤ a.1
    rw [le_iff_pack, nonunit_zOf]; exact pack_zero_left _
  have ht : ∀ i (a : A i), a ≤ t i := fun i a => a.2
  have hbt : ∀ i, b i ≠ t i := by
    intro i h
    have := congrArg (fun z : A i => nonunit z.1.blocks) h
    simp only [b, t, nonunit_zOf, nonunit_mkY] at this
    exact (hc i).1 this.symm
  -- isomorphisms send the bottom to the bottom
  have hΦb : ∀ (π : Equiv.Perm (Fin m)) (Φi : ∀ i, A i ≃o A (π i)) i, Φi i (b i) = b (π i) := by
    intro π Φi i
    apply le_antisymm _ (hb _ _)
    have := (Φi i).le_iff_le.mpr (hb i ((Φi i).symm (b (π i))))
    rwa [OrderIso.apply_symm_apply] at this
  let G : (Σ π : Equiv.Perm (Fin m), ∀ i, A i ≃o A (π i)) → (Set.Iic x ≃o Set.Iic x) :=
    fun p => Θ.trans ((piPermIso p.1 p.2).trans Θ.symm)
  have hG : ∀ p f i, Θ (G p (Θ.symm f)) (p.1 i) = p.2 i (f i) := by
    intro p f i
    simp only [G, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    exact piPermIso_apply p.1 p.2 f i
  have hGbij : Function.Bijective G := by
    constructor
    · rintro ⟨π, Φi⟩ ⟨π', Φi'⟩ h
      have hP : piPermIso π Φi = piPermIso π' Φi' := by
        have h' : ∀ f, piPermIso π Φi f = piPermIso π' Φi' f := by
          intro f
          have := congrArg (fun F : Set.Iic x ≃o Set.Iic x => Θ (F (Θ.symm f))) h
          simpa [G] using this
        exact DFunLike.ext _ _ h'
      have hax : ∀ i, axisE b (π i) (Φi i (t i)) = axisE b (π' i) (Φi' i (t i)) := by
        intro i
        rw [← piPermIso_axis b π Φi (hΦb π Φi) i, ← piPermIso_axis b π' Φi' (hΦb π' Φi') i, hP]
      have hππ : π = π' := by
        ext i
        by_contra hne
        have hne' : (π i) ≠ (π' i) := fun e => hne (congrArg Fin.val e)
        have := congrFun (hax i) (π i)
        simp only [axisE, Function.update_self, Function.update_of_ne hne'] at this
        have htop : Φi i (t i) = t (π i) := le_antisymm (ht _ _) (by
          have := (Φi i).le_iff_le.mpr (ht i ((Φi i).symm (t (π i))))
          rwa [OrderIso.apply_symm_apply] at this)
        exact hbt _ (this.symm.trans htop)
      subst hππ
      have hΦ : Φi = Φi' := by
        funext i
        apply DFunLike.ext _ _ (fun a => ?_)
        have h1 : piPermIso π Φi (axisE b i a) = piPermIso π Φi' (axisE b i a) := by rw [hP]
        have := congrFun h1 (π i)
        rw [piPermIso_apply, piPermIso_apply] at this
        simpa [axisE] using this
      subst hΦ
      rfl
    · intro Φ
      obtain ⟨π, Φi, hΦi⟩ := aut_permutes_components hK2 hxN hx hc hcross Θ hΘ Φ
      refine ⟨⟨π, Φi⟩, DFunLike.ext _ _ (fun z => ?_)⟩
      apply Θ.injective
      funext j
      obtain ⟨i, rfl⟩ := π.surjective j
      have h1 := hG ⟨π, Φi⟩ (Θ z) i
      have h2 := hΦi (Θ z) i
      rw [OrderIso.symm_apply_apply] at h1 h2
      exact h1.trans h2.symm
  rw [← Nat.card_congr (Equiv.ofBijective G hGbij), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun π _ => Nat.card_pi)

end thmA

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.card_aut_eq
#print axioms OMA.S_oeis_a369713.aut_permutes_components
#print axioms OMA.S_oeis_a369713.aut_of_components
#print axioms OMA.S_oeis_a369713.card_aut_components
