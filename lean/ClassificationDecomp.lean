import ClassificationCor

/-!
# Theorem 2.2 (component decomposition), in full

`prod_decomp`: if `x̄ = Σᵢ ȳᵢ` (a finite family, `i : Fin m`) and members of different `ȳᵢ`, `ȳⱼ`
share at most one element (with multiplicity), then `↓x ≅ ∏ᵢ ↓yᵢ`, and the inverse isomorphism
is `(zᵢ) ↦ Σᵢ zᵢ` on non-unit blocks. Connectedness of the parts is not needed; the components of
`x̄` (classes of the relation "share at least two elements") are one such family. Iterates
`splitIso` (one splitting step).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section decomp

variable {α : Type*} [DecidableEq α]

/-- Product of two order isomorphisms. -/
def prodOIso {A B C D : Type*} [LE A] [LE B] [LE C] [LE D] (e1 : A ≃o B) (e2 : C ≃o D) :
    A × C ≃o B × D where
  toEquiv := Equiv.prodCongr e1.toEquiv e2.toEquiv
  map_rel_iff' := by
    intro a b
    simp [Prod.le_def]

theorem pack_zero_right {N : Multiset (Multiset α)} (h : Pack N 0) : N = 0 := by
  obtain ⟨c, hc, hrel⟩ := h
  rw [Multiset.rel_zero_right.mp hrel] at hc
  rw [← hc]
  simp

theorem nonunit_symm_of {s s' : Multiset α} {x : MultisetPartition s}
    {x' : MultisetPartition s'} (e : Set.Iic x ≃o Set.Iic x')
    (he : ∀ z, nonunit (e z).1.blocks = nonunit z.1.blocks) (w : Set.Iic x') :
    nonunit (e.symm w).1.blocks = nonunit w.1.blocks := by
  have := he (e.symm w)
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

/-- **Theorem 2.2 (component decomposition).** If `x̄ = Σᵢ ȳᵢ` and members of `ȳᵢ`, `ȳⱼ`
(`i ≠ j`) share at most one element, then `↓x ≅ ∏ᵢ ↓yᵢ`, the inverse being `(zᵢ) ↦ Σᵢ zᵢ` on
non-unit blocks. -/
theorem prod_decomp : ∀ (m : ℕ) {s : Multiset α} (x : MultisetPartition s)
    (t : Fin m → Multiset α) (y : ∀ i, MultisetPartition (t i)),
    nonunit x.blocks = ∑ i, nonunit (y i).blocks →
    (∀ i j, i ≠ j → ∀ A ∈ nonunit (y i).blocks, ∀ B ∈ nonunit (y j).blocks,
      (A ∩ B).card ≤ 1) →
    ∃ Θ : Set.Iic x ≃o ∀ i, Set.Iic (y i),
      ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks := by
  intro m
  induction m with
  | zero =>
    intro s x t y hx _
    have hx0 : nonunit x.blocks = 0 := by rw [hx]; simp
    have hsub : ∀ a b : Set.Iic x, a = b := by
      have h0 : ∀ a : Set.Iic x, nonunit a.1.blocks = 0 := by
        intro a
        have := (le_iff_pack a.1 x).mp a.2
        rw [hx0] at this
        exact pack_zero_right this
      intro a b
      exact iic_eq_of_nonunit (by rw [h0 a, h0 b])
    refine ⟨{ toFun := fun _ i => i.elim0
              invFun := fun _ => ⟨x, Set.mem_Iic.mpr le_rfl⟩
              left_inv := fun a => hsub _ _
              right_inv := fun f => funext fun i => i.elim0
              map_rel_iff' := fun {a b} => ⟨fun _ => (hsub a b) ▸ le_rfl, fun _ i => i.elim0⟩ },
      fun f => ?_⟩
    show nonunit x.blocks = _
    rw [hx0]; simp
  | succ m ih =>
    intro s x t y hx hcross
    have h0 : ∀ D ∈ nonunit (y 0).blocks, 2 ≤ D.card := two_le_of_nonunit (y 0)
    have hR : ∀ D ∈ ∑ i : Fin m, nonunit (y i.succ).blocks, 2 ≤ D.card := by
      intro D hD
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hD
      exact two_le_of_nonunit (y i.succ) D hi
    have h2 : ∀ D ∈ nonunit (y 0).blocks + ∑ i : Fin m, nonunit (y i.succ).blocks,
        2 ≤ D.card := by
      intro D hD
      rcases Multiset.mem_add.mp hD with h | h
      · exact h0 D h
      · exact hR D h
    let x' := mkY _ h2
    let xX := mkY _ h0
    let xY := mkY _ hR
    obtain ⟨e1, he1⟩ := iic_iso_of_nonunit_eq x x'
      (by rw [hx, Fin.sum_univ_succ, nonunit_mkY])
    have hXY : ∀ A ∈ xX.blocks, ∀ B ∈ xY.blocks, (A ∩ B).card ≤ 1 := by
      intro A hA B hB
      have hB' : B ∈ ∑ i : Fin m, nonunit (y i.succ).blocks := hB
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hB'
      exact hcross 0 i.succ (Fin.succ_ne_zero i).symm A hA B hi
    let e2 := splitIso x' xX xY rfl hXY
    obtain ⟨e3, he3⟩ := iic_iso_of_nonunit_eq xX (y 0) (by rw [nonunit_mkY])
    obtain ⟨e4, he4⟩ := ih xY (fun i => t i.succ) (fun i => y i.succ) (nonunit_mkY _ hR)
      (fun i j hij => hcross i.succ j.succ (fun h => hij (Fin.succ_injective _ h)))
    let e5 := Fin.consOrderIso (fun i => Set.Iic (y i))
    refine ⟨e1.trans (e2.symm.trans ((prodOIso e3 e4).trans e5)), fun f => ?_⟩
    have hf : (e1.trans (e2.symm.trans ((prodOIso e3 e4).trans e5))).symm f =
        e1.symm (e2 (e3.symm (f 0), e4.symm (fun i => f i.succ))) := rfl
    rw [hf, nonunit_symm_of e1 he1]
    show nonunit ((e3.symm (f 0)).1.blocks + (e4.symm (fun i => f i.succ)).1.blocks) = _
    rw [nonunit, Multiset.filter_add, ← nonunit, ← nonunit, nonunit_symm_of e3 he3, he4,
      Fin.sum_univ_succ]

/-- **Theorem 2.2, family form.** For a family `K : Fin m → Multiset (Multiset α)` of
non-unit monomials with `x̄ = Σᵢ Kᵢ` and members of different `Kᵢ` sharing at most one element,
`↓x ≅ ∏ᵢ ↓Kᵢ`. -/
theorem prod_decomp_family {m : ℕ} {s : Multiset α} (x : MultisetPartition s)
    (K : Fin m → Multiset (Multiset α)) (hK : ∀ i, ∀ D ∈ K i, 2 ≤ D.card)
    (hx : nonunit x.blocks = ∑ i, K i)
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1) :
    ∃ Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK i)),
      ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks := by
  refine prod_decomp m x (fun i => (K i).sum) (fun i => mkY (K i) (hK i)) ?_ ?_
  · simp only [nonunit_mkY]; exact hx
  · intro i j hij A hA B hB
    rw [nonunit_mkY] at hA hB
    exact hcross i j hij A hA B hB

/-! ### Components -/

/-- `K` is *connected*: nonempty, and not the sum of two nonempty parts whose members share at
most one element across the parts (the members are connected under "share at least two
elements"). -/
def Conn (K : Multiset (Multiset α)) : Prop :=
  K ≠ 0 ∧ ∀ X Y : Multiset (Multiset α), K = X + Y →
    (∀ A ∈ X, ∀ B ∈ Y, (A ∩ B).card ≤ 1) → X = 0 ∨ Y = 0

/-- Every `Z` is a finite sum of connected parts, members of different parts sharing at most
one element (the decomposition into components). -/
theorem exists_components : ∀ (n : ℕ) (Z : Multiset (Multiset α)), Z.card = n →
    ∃ (m : ℕ) (K : Fin m → Multiset (Multiset α)), Z = ∑ i, K i ∧ (∀ i, Conn (K i)) ∧
      ∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hZn
  by_cases hZ0 : Z = 0
  · exact ⟨0, Fin.elim0, by simp [hZ0], fun i => i.elim0, fun i => i.elim0⟩
  by_cases hc : Conn Z
  · refine ⟨1, fun _ => Z, by simp, fun _ => hc, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  · have : ∃ X Y : Multiset (Multiset α), Z = X + Y ∧
        (∀ A ∈ X, ∀ B ∈ Y, (A ∩ B).card ≤ 1) ∧ X ≠ 0 ∧ Y ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc ⟨hZ0, fun X Y hZ hXY => by
        by_contra h'
        push_neg at h'
        exact h'.2 (h X Y hZ hXY h'.1)⟩
    obtain ⟨X, Y, hZ, hXY, hX0, hY0⟩ := this
    have hXc : X.card < n := by
      rw [← hZn, hZ, Multiset.card_add]
      have := Multiset.card_pos.mpr hY0; omega
    have hYc : Y.card < n := by
      rw [← hZn, hZ, Multiset.card_add]
      have := Multiset.card_pos.mpr hX0; omega
    obtain ⟨a, KX, hX, cX, xX⟩ := ih _ hXc X rfl
    obtain ⟨b, KY, hY, cY, xY⟩ := ih _ hYc Y rfl
    refine ⟨a + b, Fin.append KX KY, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_add, hZ, hX, hY]
      simp
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using cX i
      · simpa using cY i
    · have memX : ∀ i, ∀ A ∈ KX i, A ∈ X := fun i A hA => by
        rw [hX]; exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, hA⟩
      have memY : ∀ i, ∀ A ∈ KY i, A ∈ Y := fun i A hA => by
        rw [hY]; exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, hA⟩
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij A hA B hB <;>
        simp only [Fin.append_left, Fin.append_right] at hA hB
      · exact xX i j (fun h => hij (by rw [h])) A hA B hB
      · exact hXY A (memX i A hA) B (memY j B hB)
      · rw [Multiset.inter_comm]; exact hXY B (memX j B hB) A (memY i A hA)
      · exact xY i j (fun h => hij (by rw [h])) A hA B hB

/-- **Theorem 2.2 (component decomposition).** `x̄` is a sum of connected parts `Kᵢ` (members of
different parts share at most one element), and `↓x ≅ ∏ᵢ ↓Kᵢ`, the inverse acting by
`(zᵢ) ↦ Σᵢ zᵢ` on non-unit blocks. -/
theorem component_decomp {s : Multiset α} (x : MultisetPartition s) :
    ∃ (m : ℕ) (K : Fin m → Multiset (Multiset α)) (hK : ∀ i, ∀ D ∈ K i, 2 ≤ D.card),
      nonunit x.blocks = ∑ i, K i ∧ (∀ i, Conn (K i)) ∧
      (∀ i j, i ≠ j → ∀ A ∈ K i, ∀ B ∈ K j, (A ∩ B).card ≤ 1) ∧
      ∃ Θ : Set.Iic x ≃o ∀ i, Set.Iic (mkY (K i) (hK i)),
        ∀ f, nonunit (Θ.symm f).1.blocks = ∑ i, nonunit (f i).1.blocks := by
  obtain ⟨m, K, hx, hc, hcross⟩ := exists_components _ (nonunit x.blocks) rfl
  have hK : ∀ i, ∀ D ∈ K i, 2 ≤ D.card := fun i D hD =>
    two_le_of_nonunit x D (by rw [hx]; exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, hD⟩)
  exact ⟨m, K, hK, hx, hc, hcross, prod_decomp_family x K hK hx hcross⟩

end decomp

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.prod_decomp
#print axioms OMA.S_oeis_a369713.prod_decomp_family
#print axioms OMA.S_oeis_a369713.exists_components
#print axioms OMA.S_oeis_a369713.component_decomp
