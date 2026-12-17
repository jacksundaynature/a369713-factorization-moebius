import ClassificationUpper3

/-!
# The number of upper covers of a multiset partition

For a partition `z` of a multiset, the upper covers of `z` are the merges of two blocks, one for each
different pair of blocks (`ncard_cov`). So the number `npairs z.blocks` of different pairs of blocks
is kept by an isomorphism of upper intervals (`npairs_iso`). Counting lemmas for `npairs`
(`npairs_map`, `npairs_cons_out`, `npairs_cons_le`, `npairs_cons_two`, `npairs_core`) and for the
number of different entries (`types_map`, `two_types`, `types3`, `exists_oth3`, `types_le2`).
The exceptions `Exc` of `(A)` with at most three different blocks are defined here, to be shared.

This file depends only on `ClassificationUpper3` (no `ClassificationMultiA*`, no `ClassificationMultiB`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section cov

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem pair_swapC {γ : Type*} (u a : γ) : (u ::ₘ {a} : Multiset γ) = a ::ₘ {u} := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_comm]

/-! ### The number of upper covers -/

/-- The number of different pairs of entries. -/
def npairs {γ : Type*} [DecidableEq γ] (W : Multiset γ) : ℕ := ((W.powersetCard 2).toFinset).card

theorem mem_pairs {γ : Type*} [DecidableEq γ] {W P : Multiset γ} :
    P ∈ (W.powersetCard 2).toFinset ↔ P ≤ W ∧ P.card = 2 := by
  rw [Multiset.mem_toFinset, Multiset.mem_powersetCard]

theorem pair_eqG {γ : Type*} {a b u v : γ} (h : a ::ₘ ({b} : Multiset γ) = u ::ₘ {v}) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  rcases Multiset.cons_eq_cons.mp h with ⟨h3, h4⟩ | ⟨-, cs, h3, h4⟩
  · exact Or.inl ⟨h3, Multiset.singleton_inj.mp h4⟩
  · obtain ⟨h5, h6⟩ := (Multiset.singleton_eq_cons_iff _).mp h3
    rw [h6, Multiset.cons_zero, Multiset.singleton_inj] at h4
    exact Or.inr ⟨h4.symm, h5⟩

/-- The merge of a pair of blocks. -/
def mergeP (z : MultisetPartition s) (P : Multiset (Multiset α)) (hP : P ≤ z.blocks)
    (h2 : P.card = 2) : MultisetPartition s :=
  ⟨P.sum ::ₘ (z.blocks - P), by
    rw [Multiset.sum_cons, ← Multiset.sum_add, add_tsub_cancel_of_le hP, z.sum_blocks], by
    intro G hG
    rw [Multiset.mem_cons] at hG
    rcases hG with rfl | hG
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2
      have ha : a ∈ z.blocks := Multiset.mem_of_le hP (by simp)
      have na := z.blocks_ne_zero a ha
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      intro e
      exact na (by first | exact (add_eq_zero.mp e).1 | exact (Multiset.add_eq_zero_iff.mp e).1)
    · exact z.blocks_ne_zero G (Multiset.mem_of_le (Multiset.sub_le_self _ _) hG)⟩

/-- **The upper covers of a partition are its different pairs of blocks.** -/
theorem ncard_cov (z : MultisetPartition s) :
    {w : MultisetPartition s | z ⋖ w}.ncard = npairs z.blocks := by
  rw [npairs, ← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun P hP => mergeP z P (mem_pairs.mp hP).1 (mem_pairs.mp hP).2)
  · intro P hP
    have hP' := mem_pairs.mp hP
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hP'.2
    have e : z.blocks = a ::ₘ b ::ₘ (z.blocks - {a, b}) := by
      conv_lhs => rw [← add_tsub_cancel_of_le hP'.1]
      simp
    exact (covBy_iff_split z _).mpr ⟨a, b, z.blocks - {a, b},
      z.blocks_ne_zero a (by rw [e]; simp), z.blocks_ne_zero b (by rw [e]; simp), e, by
        show _ ::ₘ _ = _; simp⟩
  · intro P P' hP hP' he
    have hP1 := mem_pairs.mp hP
    have hP2 := mem_pairs.mp hP'
    have := congrArg MultisetPartition.blocks he
    exact pair_eq_of_merge_eq z hP1.2 hP2.2 hP1.1 hP2.1 this
  · intro w hw
    obtain ⟨P, Q, R, -, -, hz, hwb⟩ := (covBy_iff_split z w).mp hw
    have hle : ({P, Q} : Multiset (Multiset α)) ≤ z.blocks := by
      rw [hz, Multiset.insert_eq_cons]
      exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr (by simp))
    have hc : ({P, Q} : Multiset (Multiset α)).card = 2 := by simp
    refine ⟨{P, Q}, Finset.mem_coe.mpr (mem_pairs.mpr ⟨hle, hc⟩), ?_⟩
    apply MultisetPartition.ext
    show _ ::ₘ _ = _
    have e : z.blocks - {P, Q} = R := by
      rw [hz, Multiset.insert_eq_cons, show P ::ₘ Q ::ₘ R = (P ::ₘ {Q}) + R by simp,
        add_tsub_cancel_left]
    rw [e, hwb]; simp

theorem ncard_cov_ici (x : MultisetPartition s) (e : Set.Ici x) :
    {w : Set.Ici x | e ⋖ w}.ncard = npairs e.1.blocks := by
  rw [← ncard_cov e.1, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w', hw', rfl⟩; exact (covBy_ici_iff x e w').mp hw'
  · intro hw
    exact ⟨⟨w, le_trans e.2 hw.le⟩, (covBy_ici_iff x e _).mpr hw, rfl⟩

/-- **The number of upper covers is kept by an isomorphism.** -/
theorem npairs_iso {x : MultisetPartition s} {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y)
    (e : Set.Ici x) : npairs e.1.blocks = npairs (Φ e).1.blocks := by
  rw [← ncard_cov_ici x e, ← ncard_cov_ici y (Φ e)]
  have h : {w : Set.Ici y | Φ e ⋖ w} = Φ '' {w : Set.Ici x | e ⋖ w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hw
      refine ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩
      rw [← apply_covBy_apply_iff Φ, Φ.apply_symm_apply]; exact hw
    · rintro ⟨w', hw', rfl⟩; exact (apply_covBy_apply_iff Φ).mpr hw'
  rw [h, Set.ncard_image_of_injective _ Φ.injective]

/-! ### Counting pairs -/

theorem npairs_map {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] {X : Multiset γ} {f : γ → δ}
    (hf : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b) : npairs (X.map f) = npairs X := by
  unfold npairs
  rw [Multiset.powersetCard_map, Multiset.toFinset_map]
  apply Finset.card_image_of_injOn
  intro P hP P' hP' he
  simp only [Finset.mem_coe, mem_pairs] at hP hP'
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hP.2
  obtain ⟨a', b', rfl⟩ := Multiset.card_eq_two.mp hP'.2
  have ma : a ∈ X := Multiset.mem_of_le hP.1 (by simp)
  have mb : b ∈ X := Multiset.mem_of_le hP.1 (by simp)
  have ma' : a' ∈ X := Multiset.mem_of_le hP'.1 (by simp)
  have mb' : b' ∈ X := Multiset.mem_of_le hP'.1 (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at he
  simp only [Multiset.insert_eq_cons]
  rcases pair_eqG he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [hf a ma a' ma' e1, hf b mb b' mb' e2]
  · rw [hf a ma b' mb' e1, hf b mb a' ma' e2, pair_swapC]

theorem types_map {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] {X : Multiset γ} {f : γ → δ}
    (hf : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b) : (X.map f).toFinset.card = X.toFinset.card := by
  rw [Multiset.toFinset_map]
  apply Finset.card_image_of_injOn
  intro a ha b hb e
  exact hf a (Multiset.mem_toFinset.mp ha) b (Multiset.mem_toFinset.mp hb) e

theorem pairs_cons {γ : Type*} [DecidableEq γ] (z : γ) (X : Multiset γ) :
    ((z ::ₘ X).powersetCard 2).toFinset =
      (X.powersetCard 2).toFinset ∪ X.toFinset.image (fun w => z ::ₘ {w}) := by
  rw [Multiset.powersetCard_cons, Multiset.powersetCard_one, Multiset.toFinset_add,
    Multiset.map_map, Multiset.toFinset_map]
  rfl

theorem pair_le {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z w : γ} (hz : z ∈ X) (hw : w ∈ X)
    (hne : w ≠ z) : z ::ₘ {w} ≤ X := by
  obtain ⟨X1, rfl⟩ := Multiset.exists_cons_of_mem hz
  have : w ∈ X1 := by simpa [hne] using hw
  exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr this)

theorem npairs_cons_out {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ} (hz : z ∉ X) :
    npairs (z ::ₘ X) = npairs X + X.toFinset.card := by
  unfold npairs
  rw [pairs_cons, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · intro a b e
    exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right z).mp e)
  · rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hP'
    exact hz (Multiset.mem_of_le (mem_pairs.mp hP).1 (by simp))

theorem npairs_cons_le {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ} (hz : z ∈ X) :
    npairs (z ::ₘ X) ≤ npairs X + 1 := by
  unfold npairs
  rw [pairs_cons]
  have sub : (X.powersetCard 2).toFinset ∪ X.toFinset.image (fun w => z ::ₘ {w}) ⊆
      insert (z ::ₘ {z}) (X.powersetCard 2).toFinset := by
    intro P hP
    rw [Finset.mem_union] at hP
    rw [Finset.mem_insert]
    rcases hP with hP | hP
    · exact Or.inr hP
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
      by_cases e : w = z
      · left; rw [e]
      · right; exact mem_pairs.mpr ⟨pair_le hz (Multiset.mem_toFinset.mp hw) e, by simp⟩
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem npairs_cons_two {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ}
    (hz : 2 ≤ X.count z) : npairs (z ::ₘ X) = npairs X := by
  have mz : z ∈ X := Multiset.count_pos.mp (by omega)
  unfold npairs
  rw [pairs_cons, Finset.union_eq_left.mpr]
  intro P hP
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
  by_cases e : w = z
  · rw [e]
    refine mem_pairs.mpr ⟨?_, by simp⟩
    rw [Multiset.le_iff_count]
    intro a
    by_cases h : a = z
    · subst h; simp; omega
    · simp [h]
  · exact mem_pairs.mpr ⟨pair_le mz (Multiset.mem_toFinset.mp hw) e, by simp⟩

theorem two_types {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ} (hz : z ∈ X)
    (h1 : X.count z ≤ 1) (hk : 2 ≤ X.card) : 2 ≤ X.toFinset.card := by
  by_contra hc
  have hall : ∀ w ∈ X, w = z := by
    intro w hw
    by_contra hne
    have : ({w, z} : Finset γ) ⊆ X.toFinset := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simpa
    have := Finset.card_le_card this
    rw [Finset.card_pair hne] at this
    omega
  have := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  rw [this, Multiset.count_replicate_self] at h1
  omega

/-- **The core of the count**: an entry already present adds at most one pair, a new entry adds
one pair for each different entry. -/
theorem npairs_core {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] {X : Multiset γ}
    {X' : Multiset δ} {z : γ} {z' : δ} (hz : z ∈ X) (hz' : z' ∉ X') (hn : npairs X = npairs X')
    (ht : X.toFinset.card = X'.toFinset.card) (hk : 2 ≤ X.card)
    (he : npairs (z ::ₘ X) = npairs (z' ::ₘ X')) : False := by
  have e2 := npairs_cons_out hz'
  have e1 := npairs_cons_le hz
  by_cases h2 : 2 ≤ X.count z
  · have := npairs_cons_two h2
    have : 0 < X.toFinset.card := Finset.card_pos.mpr ⟨z, Multiset.mem_toFinset.mpr hz⟩
    omega
  · have := two_types hz (by omega) hk
    omega

/-- Three different entries fill a multiset with three different entries. -/
theorem types3 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : W.toFinset.card = 3)
    {p q c : γ} (mp : p ∈ W) (mq : q ∈ W) (mc : c ∈ W) (pq : p ≠ q) (pc : p ≠ c) (qc : q ≠ c) :
    ∀ w ∈ W, w = p ∨ w = q ∨ w = c := by
  have sub : ({p, q, c} : Finset γ) ⊆ W.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have hc3 : ({p, q, c} : Finset γ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [pq, pc]), Finset.card_pair qc]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  intro w hw
  have : w ∈ ({p, q, c} : Finset γ) := by rw [eq]; simpa
  simpa using this

theorem exists_oth3 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : 3 ≤ W.toFinset.card)
    (a b : γ) : ∃ d ∈ W, d ≠ a ∧ d ≠ b := by
  by_contra hc
  push Not at hc
  have hsub : W.toFinset ⊆ {a, b} := by
    intro d hd
    have hd' := Multiset.mem_toFinset.mp hd
    by_cases e1 : d = a
    · simp [e1]
    simp [hc d hd' e1]
  have := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset γ).card ≤ 2 := Finset.card_le_two
  omega

theorem types_le2 {γ : Type*} [DecidableEq γ] {W : Multiset γ} {a b : γ}
    (h : ∀ w ∈ W, w = a ∨ w = b) : W.toFinset.card ≤ 2 := by
  have : W.toFinset ⊆ {a, b} := by
    intro w hw
    rcases h w (Multiset.mem_toFinset.mp hw) with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem npairs_one {γ : Type*} [DecidableEq γ] (r : γ) : npairs ({r} : Multiset γ) = 0 := by
  unfold npairs; simp

theorem np3 {γ : Type*} [DecidableEq γ] {p q r : γ} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    npairs (p ::ₘ q ::ₘ ({r} : Multiset γ)) = 3 := by
  rw [npairs_cons_out (by simp [pq, pr]), npairs_cons_out (by simp [qr]), npairs_one]
  simp [Multiset.toFinset_cons, Finset.card_insert_of_notMem, qr]

theorem npairs_pp {γ : Type*} [DecidableEq γ] (p : γ) : npairs (p ::ₘ ({p} : Multiset γ)) = 1 := by
  unfold npairs; simp [Multiset.powersetCard_cons, Multiset.powersetCard_one]

theorem np2 {γ : Type*} [DecidableEq γ] {p q : γ} (pq : p ≠ q) :
    npairs (p ::ₘ p ::ₘ ({q} : Multiset γ)) = 2 := by
  rw [show p ::ₘ p ::ₘ ({q} : Multiset γ) = q ::ₘ p ::ₘ {p} by
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add,
      ← Multiset.singleton_add]; abel]
  rw [npairs_cons_out (by simp [Ne.symm pq]), npairs_pp]
  simp

/-- The exceptions of `(A)` with at most three different blocks. -/
def Exc (W : Multiset (Multiset α)) : Prop :=
  (∃ u v, u ≠ v ∧ W = {u + v, u + v, u, v}) ∨ (∃ u v, u ≠ v ∧ W = {u, v, v, u + v}) ∨
    (∃ v w, w ≠ v ∧ w ≠ v + v ∧ W = {w, v, v, v + v})

end cov

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.ncard_cov
#print axioms OMA.S_oeis_a369713.npairs_iso
#print axioms OMA.S_oeis_a369713.npairs_core
