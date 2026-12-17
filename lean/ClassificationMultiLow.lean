import ClassificationMultiTwoA

/-!
# At most two different blocks and at most five blocks

For `x` and `y` with at most two different blocks and `k ≤ 5` blocks, an isomorphism
`[x, 1̂] ≃o [y, 1̂]` forces a bijection of blocks that keeps all relations between sums of
blocks (outside `k ≤ 2`). The proof uses invariants only: `k`, `npairs` at the bottom, the number
of atoms with a given number of upper covers (`ncnt npairs v`), and one level higher
(`ncnt (ncnt npairs v₁) v`). These are computed by `decide` after writing the blocks as the image
of a multiset of numbers (one relation `b = j • a` or `a = j • b`) or of pairs of numbers (no
relation).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-- The number of merges of two entries of `W` with `f`-value `v`. -/
def ncnt {γ : Type*} [DecidableEq γ] [AddCommMonoid γ] (f : Multiset γ → ℕ) (v : ℕ)
    (W : Multiset γ) : ℕ :=
  ((W.powersetCard 2).toFinset.filter (fun P => f (P.sum ::ₘ (W - P)) = v)).card

section low

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-! ### Invariance -/

theorem ncnt_ncard (z : MultisetPartition s) (f : Multiset (Multiset α) → ℕ) (v : ℕ) :
    {w : MultisetPartition s | z ⋖ w ∧ f w.blocks = v}.ncard = ncnt f v z.blocks := by
  rw [ncnt, ← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun P hP => mergeP z P
    (mem_pairs.mp (Finset.mem_filter.mp hP).1).1 (mem_pairs.mp (Finset.mem_filter.mp hP).1).2)
  · intro P hP
    have hP0 := Finset.mem_filter.mp hP
    have hP' := mem_pairs.mp hP0.1
    refine ⟨?_, hP0.2⟩
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hP'.2
    have e : z.blocks = a ::ₘ b ::ₘ (z.blocks - {a, b}) := by
      conv_lhs => rw [← add_tsub_cancel_of_le hP'.1]
      simp
    exact (covBy_iff_split z _).mpr ⟨a, b, z.blocks - {a, b},
      z.blocks_ne_zero a (by rw [e]; simp), z.blocks_ne_zero b (by rw [e]; simp), e, by
        show _ ::ₘ _ = _; simp⟩
  · intro P P' hP hP' he
    have hP1 := mem_pairs.mp (Finset.mem_filter.mp hP).1
    have hP2 := mem_pairs.mp (Finset.mem_filter.mp hP').1
    have := congrArg MultisetPartition.blocks he
    exact pair_eq_of_merge_eq z hP1.2 hP2.2 hP1.1 hP2.1 this
  · intro w hw
    obtain ⟨hw, hv⟩ := hw
    obtain ⟨P, Q, R, -, -, hz, hwb⟩ := (covBy_iff_split z w).mp hw
    have hle : ({P, Q} : Multiset (Multiset α)) ≤ z.blocks := by
      rw [hz, Multiset.insert_eq_cons]
      exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr (by simp))
    have hc : ({P, Q} : Multiset (Multiset α)).card = 2 := by simp
    have e : z.blocks - {P, Q} = R := by
      rw [hz, Multiset.insert_eq_cons, show P ::ₘ Q ::ₘ R = (P ::ₘ {Q}) + R by simp,
        add_tsub_cancel_left]
    have hwb' : w.blocks = ({P, Q} : Multiset (Multiset α)).sum ::ₘ
        (z.blocks - {P, Q}) := by rw [e, hwb]; simp
    refine ⟨{P, Q}, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_pairs.mpr ⟨hle, hc⟩, by rw [← hwb']; exact hv⟩), ?_⟩
    apply MultisetPartition.ext
    exact hwb'.symm

theorem ncnt_ici (x : MultisetPartition s) (e : Set.Ici x) (f : Multiset (Multiset α) → ℕ)
    (v : ℕ) : {w : Set.Ici x | e ⋖ w ∧ f w.1.blocks = v}.ncard = ncnt f v e.1.blocks := by
  rw [← ncnt_ncard e.1, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w', ⟨hw', hv⟩, rfl⟩; exact ⟨(covBy_ici_iff x e w').mp hw', hv⟩
  · rintro ⟨hw, hv⟩
    exact ⟨⟨w, le_trans e.2 hw.le⟩, ⟨(covBy_ici_iff x e _).mpr hw, hv⟩, rfl⟩

/-- **Counts of covers by an invariant are invariant.** -/
theorem ncnt_iso {x : MultisetPartition s} {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y)
    (fα : Multiset (Multiset α) → ℕ) (fβ : Multiset (Multiset β) → ℕ)
    (hf : ∀ z : Set.Ici x, fα z.1.blocks = fβ (Φ z).1.blocks) (v : ℕ) (e : Set.Ici x) :
    ncnt fα v e.1.blocks = ncnt fβ v (Φ e).1.blocks := by
  rw [← ncnt_ici x e, ← ncnt_ici y (Φ e)]
  have h : {w : Set.Ici y | Φ e ⋖ w ∧ fβ w.1.blocks = v} =
      Φ '' {w : Set.Ici x | e ⋖ w ∧ fα w.1.blocks = v} := by
    ext w
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hw, hv⟩
      refine ⟨Φ.symm w, ⟨?_, ?_⟩, Φ.apply_symm_apply w⟩
      · rw [← apply_covBy_apply_iff Φ, Φ.apply_symm_apply]; exact hw
      · rw [hf, Φ.apply_symm_apply]; exact hv
    · rintro ⟨w', ⟨hw', hv⟩, rfl⟩
      exact ⟨(apply_covBy_apply_iff Φ).mpr hw', by rw [← hf]; exact hv⟩
  rw [h, Set.ncard_image_of_injective _ Φ.injective]

theorem inv0 {x : MultisetPartition s} {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y)
    (v : ℕ) : ncnt npairs v x.blocks = ncnt npairs v y.blocks := by
  have := ncnt_iso Φ npairs npairs (fun z => npairs_iso Φ z) v ⟨x, le_refl x⟩
  rw [phi_bot] at this
  exact this

theorem inv1 {x : MultisetPartition s} {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y)
    (v1 v : ℕ) : ncnt (ncnt npairs v1) v x.blocks = ncnt (ncnt npairs v1) v y.blocks := by
  have := ncnt_iso Φ (ncnt npairs v1) (ncnt npairs v1)
    (fun z => ncnt_iso Φ npairs npairs (fun z => npairs_iso Φ z) v1 z) v ⟨x, le_refl x⟩
  rw [phi_bot] at this
  exact this

end low

/-! ### Images under additive maps -/

section maps

variable {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] [AddCommMonoid γ] [AddCommMonoid δ]

def InjOnM (g : γ →+ δ) (W : Multiset γ) : Prop := ∀ u ∈ W, ∀ v ∈ W, g u = g v → u = v

theorem merge_map (g : γ →+ δ) {W P : Multiset γ} (hP : P ≤ W) :
    (P.map g).sum ::ₘ (W.map g - P.map g) = (P.sum ::ₘ (W - P)).map g := by
  rw [Multiset.map_cons, map_multiset_sum]
  congr 1
  conv_lhs => rw [← add_tsub_cancel_of_le hP, Multiset.map_add, add_tsub_cancel_left]

theorem pair_map_inj (g : γ →+ δ) {W P P' : Multiset γ} (hW : InjOnM g W) (hP : P ≤ W)
    (hP' : P' ≤ W) (c : P.card = 2) (c' : P'.card = 2) (h : P.map g = P'.map g) : P = P' := by
  obtain ⟨u, v, rfl⟩ := Multiset.card_eq_two.mp c
  obtain ⟨u', v', rfl⟩ := Multiset.card_eq_two.mp c'
  have mu : u ∈ W := Multiset.mem_of_le hP (by simp)
  have mv : v ∈ W := Multiset.mem_of_le hP (by simp)
  have mu' : u' ∈ W := Multiset.mem_of_le hP' (by simp)
  have mv' : v' ∈ W := Multiset.mem_of_le hP' (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h
  rcases pair_eqG h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hW u mu u' mu' h1, hW v mv v' mv' h2]
  · rw [hW u mu v' mv' h1, hW v mv u' mu' h2]
    simp only [Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _

/-- **`ncnt` of an image.** -/
theorem ncnt_map (g : γ →+ δ) {W : Multiset γ} (hW : InjOnM g W) (f : Multiset δ → ℕ)
    (f' : Multiset γ → ℕ) (hf : ∀ P ∈ W.powersetCard 2,
      f ((P.sum ::ₘ (W - P)).map g) = f' (P.sum ::ₘ (W - P))) (v : ℕ) :
    ncnt f v (W.map g) = ncnt f' v W := by
  unfold ncnt
  rw [Multiset.powersetCard_map, Multiset.toFinset_map, Finset.filter_image,
    Finset.card_image_of_injOn]
  · congr 1
    apply Finset.filter_congr
    intro P hP
    have hP' := Multiset.mem_toFinset.mp hP
    have hPW := (Multiset.mem_powersetCard.mp hP').1
    simp only [Function.comp, merge_map g hPW, hf P hP']
  · intro P hP P' hP' h
    have h1 := Multiset.mem_powersetCard.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
    have h2 := Multiset.mem_powersetCard.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP').1)
    exact pair_map_inj g hW h1.1 h2.1 h1.2 h2.2 h

theorem ncnt0_map (g : γ →+ δ) {W : Multiset γ} (hW : InjOnM g W)
    (hM : ∀ P ∈ W.powersetCard 2, InjOnM g (P.sum ::ₘ (W - P))) (v : ℕ) :
    ncnt npairs v (W.map g) = ncnt npairs v W :=
  ncnt_map g hW npairs npairs (fun P hP => npairs_map (hM P hP)) v

theorem ncnt1_map (g : γ →+ δ) {W : Multiset γ} (hW : InjOnM g W)
    (hM : ∀ P ∈ W.powersetCard 2, InjOnM g (P.sum ::ₘ (W - P)))
    (hMM : ∀ P ∈ W.powersetCard 2, ∀ P' ∈ (P.sum ::ₘ (W - P)).powersetCard 2,
      InjOnM g (P'.sum ::ₘ ((P.sum ::ₘ (W - P)) - P'))) (v1 v : ℕ) :
    ncnt (ncnt npairs v1) v (W.map g) = ncnt (ncnt npairs v1) v W :=
  ncnt_map g hW _ _ (fun P hP => ncnt0_map g (hM P hP) (hMM P hP) v1) v

end maps

/-! ### Linear relations between two blocks -/

section lin

variable {α : Type*} [DecidableEq α]

theorem nsmul_eq_zero_iff' {a : Multiset α} (ha : a ≠ 0) {p : ℕ} : p • a = 0 ↔ p = 0 := by
  constructor
  · intro h
    have := congrArg Multiset.card h
    simp only [Multiset.card_nsmul, Multiset.card_zero] at this
    rcases Nat.mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (Multiset.card_eq_zero.mp h) ha
  · rintro rfl; simp

theorem lin_dir {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {i j p q : ℕ}
    (h : (i + p) • a + j • b = i • a + (j + q) • b) :
    (p = 0 ∧ q = 0) ∨ (0 < p ∧ 0 < q ∧ p • a = q • b) := by
  have e : p • a = q • b := by
    apply add_left_cancel (a := i • a + j • b)
    calc i • a + j • b + p • a = (i + p) • a + j • b := by rw [add_nsmul]; abel
      _ = i • a + (j + q) • b := h
      _ = i • a + j • b + q • b := by rw [add_nsmul]; abel
  rcases Nat.eq_zero_or_pos p with hp | hp
  · rw [hp, zero_nsmul, eq_comm, nsmul_eq_zero_iff' hb] at e
    exact Or.inl ⟨hp, e⟩
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · rw [hq, zero_nsmul, nsmul_eq_zero_iff' ha] at e; omega
    · exact Or.inr ⟨hp, hq, e⟩

theorem lin_opp {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {i j p q : ℕ}
    (h : (i + p) • a + (j + q) • b = i • a + j • b) : p = 0 ∧ q = 0 := by
  have e : p • a + q • b = 0 := by
    apply add_left_cancel (a := i • a + j • b)
    calc i • a + j • b + (p • a + q • b) = (i + p) • a + (j + q) • b := by
          rw [add_nsmul, add_nsmul]; abel
      _ = i • a + j • b := h
      _ = i • a + j • b + 0 := by rw [add_zero]
  have e1 := add_eq_zero.mp e
  exact ⟨(nsmul_eq_zero_iff' ha).mp e1.1, (nsmul_eq_zero_iff' hb).mp e1.2⟩

/-- **Two linear combinations of `a` and `b`.** -/
theorem lin_eq {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {i1 j1 i2 j2 : ℕ} :
    i1 • a + j1 • b = i2 • a + j2 • b ↔ (i1 = i2 ∧ j1 = j2) ∨
      (i2 < i1 ∧ j1 < j2 ∧ (i1 - i2) • a = (j2 - j1) • b) ∨
      (i1 < i2 ∧ j2 < j1 ∧ (i2 - i1) • a = (j1 - j2) • b) := by
  constructor
  · intro h
    rcases le_total i2 i1 with h1 | h1 <;> rcases le_total j1 j2 with h2 | h2
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
      rcases lin_dir ha hb h with ⟨rfl, rfl⟩ | ⟨hp, hq, e⟩
      · left; simp
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact e
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨rfl, rfl⟩ := lin_opp ha hb h
      left; simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨rfl, rfl⟩ := lin_opp ha hb h.symm
      left; simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
      rcases lin_dir ha hb h.symm with ⟨rfl, rfl⟩ | ⟨hp, hq, e⟩
      · left; simp
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact e
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩)
    · rfl
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1.le
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2.le
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at e
      rw [add_nsmul, add_nsmul, e]; abel
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1.le
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2.le
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at e
      rw [add_nsmul, add_nsmul, e]; abel

end lin

/-! ### Writing the blocks as an image -/

section rep

variable {α : Type*} [DecidableEq α]

/-- `(i, j) ↦ i • a + j • b`. -/
def gab (a b : Multiset α) : ℕ × ℕ →+ Multiset α :=
  (multiplesHom (Multiset α) a).coprod (multiplesHom (Multiset α) b)

theorem gab_apply (a b : Multiset α) (u : ℕ × ℕ) : gab a b u = u.1 • a + u.2 • b := by
  simp [gab]

/-- No relation `p • a = q • b` that a proper part of `{a^m, b^n}` can see. -/
def NoRel (m n : ℕ) (a b : Multiset α) : Prop :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p ≤ m → q ≤ n → p + q < m + n → p • a ≠ q • b

theorem gab_inj {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ} (hnr : NoRel m n a b)
    {W : Multiset (ℕ × ℕ)} (h0 : ∀ u ∈ W, u ≠ 0) (hs : W.sum = (m, n)) (h3 : 3 ≤ W.card) :
    InjOnM (gab a b) W := by
  intro u hu v hv huv
  by_contra hne
  obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem hu
  have hv1 : v ∈ W1 := (Multiset.mem_cons.mp hv).resolve_left (Ne.symm hne)
  obtain ⟨W2, rfl⟩ := Multiset.exists_cons_of_mem hv1
  have hW2 : W2 ≠ 0 := by intro h; rw [h] at h3; simp at h3
  obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hW2
  obtain ⟨W3, rfl⟩ := Multiset.exists_cons_of_mem hw
  have hw0 := h0 w (by simp)
  simp only [Multiset.sum_cons] at hs
  have s1 := congrArg Prod.fst hs
  have s2 := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at s1 s2
  have hw1 : 1 ≤ w.1 + w.2 := by
    by_contra h
    apply hw0
    exact Prod.ext (by simp; omega) (by simp; omega)
  rw [gab_apply, gab_apply] at huv
  rcases (lin_eq ha hb).mp huv with ⟨e1, e2⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩
  · exact hne (Prod.ext e1 e2)
  · exact hnr _ _ (by omega) (by omega) (by omega) (by omega) (by omega) e
  · exact hnr _ _ (by omega) (by omega) (by omega) (by omega) (by omega) e

theorem merge_good {W P : Multiset (ℕ × ℕ)} (h0 : ∀ u ∈ W, u ≠ 0) (hP : P ∈ W.powersetCard 2) :
    (∀ u ∈ P.sum ::ₘ (W - P), u ≠ 0) ∧ (P.sum ::ₘ (W - P)).sum = W.sum ∧
      (P.sum ::ₘ (W - P)).card + 1 = W.card := by
  obtain ⟨hPW, hc⟩ := Multiset.mem_powersetCard.mp hP
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases Multiset.mem_cons.mp hu with rfl | hu
    · obtain ⟨p, q, rfl⟩ := Multiset.card_eq_two.mp hc
      have hp := h0 p (Multiset.mem_of_le hPW (by simp))
      intro e
      apply hp
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e1 e2
      exact Prod.ext (by simp; omega) (by simp; omega)
    · exact h0 u (Multiset.mem_of_le (Multiset.sub_le_self _ _) hu)
  · rw [Multiset.sum_cons, ← Multiset.sum_add, add_tsub_cancel_of_le hPW]
  · rw [Multiset.card_cons, Multiset.card_sub hPW, hc]
    have := Multiset.card_le_card hPW
    omega

theorem none_np {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ} (hnr : NoRel m n a b)
    {W : Multiset (ℕ × ℕ)} (h0 : ∀ u ∈ W, u ≠ 0) (hs : W.sum = (m, n)) (h3 : 3 ≤ W.card) :
    npairs (W.map (gab a b)) = npairs W :=
  npairs_map (gab_inj ha hb hnr h0 hs h3)

theorem none_red0 {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ} (hnr : NoRel m n a b)
    {W : Multiset (ℕ × ℕ)} (h0 : ∀ u ∈ W, u ≠ 0) (hs : W.sum = (m, n)) (h4 : 4 ≤ W.card)
    (v : ℕ) : ncnt npairs v (W.map (gab a b)) = ncnt npairs v W := by
  apply ncnt0_map _ (gab_inj ha hb hnr h0 hs (by omega))
  intro P hP
  obtain ⟨g0, gs, gc⟩ := merge_good h0 hP
  exact gab_inj ha hb hnr g0 (gs.trans hs) (by omega)

theorem none_red1 {a b : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ} (hnr : NoRel m n a b)
    {W : Multiset (ℕ × ℕ)} (h0 : ∀ u ∈ W, u ≠ 0) (hs : W.sum = (m, n)) (h5 : 5 ≤ W.card)
    (v1 v : ℕ) : ncnt (ncnt npairs v1) v (W.map (gab a b)) = ncnt (ncnt npairs v1) v W := by
  apply ncnt1_map _ (gab_inj ha hb hnr h0 hs (by omega))
  · intro P hP
    obtain ⟨g0, gs, gc⟩ := merge_good h0 hP
    exact gab_inj ha hb hnr g0 (gs.trans hs) (by omega)
  · intro P hP P' hP'
    obtain ⟨g0, gs, gc⟩ := merge_good h0 hP
    obtain ⟨g0', gs', gc'⟩ := merge_good g0 hP'
    exact gab_inj ha hb hnr g0' (gs'.trans (gs.trans hs)) (by omega)

theorem emb_inj' {c : Multiset α} (hc : c ≠ 0) (W : Multiset ℕ) :
    InjOnM (multiplesHom (Multiset α) c) W :=
  fun _ _ _ _ h => nsmul_inj hc (by simpa using h)

theorem emb_np {c : Multiset α} (hc : c ≠ 0) (W : Multiset ℕ) :
    npairs (W.map (multiplesHom (Multiset α) c)) = npairs W := npairs_map (emb_inj' hc W)

theorem emb_red0 {c : Multiset α} (hc : c ≠ 0) (W : Multiset ℕ) (v : ℕ) :
    ncnt npairs v (W.map (multiplesHom (Multiset α) c)) = ncnt npairs v W :=
  ncnt0_map _ (emb_inj' hc W) (fun _ _ => emb_inj' hc _) v

theorem emb_red1 {c : Multiset α} (hc : c ≠ 0) (W : Multiset ℕ) (v1 v : ℕ) :
    ncnt (ncnt npairs v1) v (W.map (multiplesHom (Multiset α) c)) = ncnt (ncnt npairs v1) v W :=
  ncnt1_map _ (emb_inj' hc W) (fun _ _ => emb_inj' hc _) (fun _ _ _ _ => emb_inj' hc _) v1 v

theorem rep_gab (a b : Multiset α) (m n : ℕ) :
    (Multiset.replicate m ((1 : ℕ), (0 : ℕ)) + Multiset.replicate n ((0 : ℕ), (1 : ℕ))).map
      (gab a b) = Multiset.replicate m a + Multiset.replicate n b := by
  simp [Multiset.map_replicate, gab_apply]

theorem rep_emb (c : Multiset α) (m n i j : ℕ) :
    (Multiset.replicate m i + Multiset.replicate n j).map (multiplesHom (Multiset α) c) =
      Multiset.replicate m (i • c) + Multiset.replicate n (j • c) := by
  simp [Multiset.map_replicate]

end rep

/-! ### Relations and the bijection of blocks -/

section relp

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The same relations `p • a = q • b` that a proper part of `{a^m, b^n}` can see. -/
def RelEq (m n : ℕ) (a b : Multiset α) (a' b' : Multiset β) : Prop :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p ≤ m → q ≤ n → p + q < m + n → (p • a = q • b ↔ p • a' = q • b')

theorem vals_of_le {a b : Multiset α} {m n : ℕ} {W S : Multiset (Multiset α)}
    (hW : W = Multiset.replicate m a + Multiset.replicate n b) (hS : S ≤ W) :
    ∀ u ∈ S, u = a ∨ u = b := by
  intro u hu
  have := Multiset.mem_of_le hS hu
  rw [hW] at this
  simp only [Multiset.mem_add, Multiset.mem_replicate] at this
  rcases this with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem sum_two {a b : Multiset α} (hab : a ≠ b) {S : Multiset (Multiset α)}
    (hS : ∀ u ∈ S, u = a ∨ u = b) {π : Multiset α → Multiset β} :
    S.sum = S.count a • a + S.count b • b ∧
      (S.map π).sum = S.count a • π a + S.count b • π b := by
  have e := two_val_eqG hab S hS
  constructor
  · conv_lhs => rw [e]
    simp [Multiset.sum_replicate]
  · conv_lhs => rw [e]
    simp [Multiset.map_replicate, Multiset.sum_replicate]

/-- **The bijection keeps all relations**, two different blocks. -/
theorem rel_pres2 {a b : Multiset α} {a' b' : Multiset β} (hab : a ≠ b) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) {m n : ℕ} {W : Multiset (Multiset α)}
    (hW : W = Multiset.replicate m a + Multiset.replicate n b) (π : Multiset α → Multiset β)
    (hπa : π a = a') (hπb : π b = b') (hrel : RelEq m n a b a' b') :
    ∀ S T : Multiset (Multiset α), S + T ≤ W → S + T ≠ W →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  intro S T hle hne
  have hvS := vals_of_le hW (le_trans le_self_add hle)
  have hvT := vals_of_le hW (le_trans le_add_self hle)
  obtain ⟨eS, eS'⟩ := sum_two hab hvS (π := π)
  obtain ⟨eT, eT'⟩ := sum_two hab hvT (π := π)
  rw [eS, eS', eT, eT', hπa, hπb, lin_eq ha hb, lin_eq ha' hb']
  have ca := Multiset.count_le_of_le a hle
  have cb := Multiset.count_le_of_le b hle
  have ck := Multiset.card_lt_card (lt_of_le_of_ne hle hne)
  have kS := congrArg Multiset.card (two_val_eqG hab S hvS)
  have kT := congrArg Multiset.card (two_val_eqG hab T hvT)
  rw [hW] at ca cb ck
  simp only [Multiset.count_add, Multiset.count_replicate_self, Multiset.card_add,
    Multiset.card_replicate, Multiset.count_replicate, if_neg hab, if_neg (Ne.symm hab)] at ca cb ck kS kT
  constructor
  · rintro (h | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2, (hrel _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega)).mp e⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, (hrel _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega)).mp e⟩)
  · rintro (h | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2, (hrel _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega)).mpr e⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, (hrel _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega)).mpr e⟩)

/-- **The bijection keeps all relations**, one block value. -/
theorem rel_pres1 {a : Multiset α} {a' : Multiset β} (ha : a ≠ 0) (ha' : a' ≠ 0) {m : ℕ}
    {W : Multiset (Multiset α)} (hW : W = Multiset.replicate m a) (π : Multiset α → Multiset β)
    (hπa : π a = a') :
    ∀ S T : Multiset (Multiset α), S + T ≤ W →
      (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  intro S T hle
  have hv : ∀ U ≤ W, U = Multiset.replicate U.card a := fun U hU =>
    Multiset.eq_replicate.mpr ⟨rfl, fun u hu => by
      have := Multiset.mem_of_le hU hu; rw [hW] at this; exact Multiset.eq_of_mem_replicate this⟩
  rw [hv S (le_trans le_self_add hle), hv T (le_trans le_add_self hle)]
  simp only [Multiset.sum_replicate, Multiset.map_replicate, hπa, Multiset.card_replicate]
  constructor
  · intro h; rw [nsmul_inj ha h]
  · intro h; rw [nsmul_inj ha' h]

end relp

/-! ### The possible relations -/

section opts

variable {α : Type*} [DecidableEq α]

theorem nsmul_two_inj {a b : Multiset α} (h : 2 • a = 2 • b) : a = b := by
  ext u
  have := congrArg (Multiset.count u) h
  simp only [Multiset.count_nsmul] at this
  omega

theorem rel_b {a b : Multiset α} (ha : a ≠ 0) {j : ℕ} (hb : b = j • a) (p q : ℕ) :
    p • a = q • b ↔ p = q * j := by
  rw [hb, smul_smul]
  exact ⟨fun h => nsmul_inj ha h, fun h => by rw [h]⟩

theorem rel_a {a b : Multiset α} (hb0 : b ≠ 0) {j : ℕ} (ha : a = j • b) (p q : ℕ) :
    p • a = q • b ↔ p * j = q := by
  rw [ha, smul_smul]
  exact ⟨fun h => nsmul_inj hb0 h, fun h => by rw [h]⟩

theorem opt21 {a b : Multiset α} (hab : a ≠ b) : NoRel 2 1 a b := by
  intro p q hp hq hpm hqn hpq e
  interval_cases p <;> interval_cases q <;> (try simp only [one_nsmul] at e) <;>
    first
    | omega
    | exact hab e

theorem opt31 {a b : Multiset α} (hab : a ≠ b) : NoRel 3 1 a b ∨ b = 2 • a := by
  by_cases h1 : b = 2 • a
  · exact Or.inr h1
  left
  intro p q hp hq hpm hqn hpq e
  interval_cases p <;> interval_cases q <;> (try simp only [one_nsmul] at e) <;>
    first
    | omega
    | exact hab e
    | exact hab (nsmul_two_inj e)
    | exact h1 e
    | exact h1 e.symm
    | exact h2 e
    | exact h2 e.symm
    | exact h3 e
    | exact h3 e.symm

theorem opt41 {a b : Multiset α} (hab : a ≠ b) : NoRel 4 1 a b ∨ b = 2 • a ∨ b = 3 • a := by
  by_cases h1 : b = 2 • a
  · exact Or.inr (Or.inl h1)
  by_cases h2 : b = 3 • a
  · exact Or.inr (Or.inr h2)
  left
  intro p q hp hq hpm hqn hpq e
  interval_cases p <;> interval_cases q <;> (try simp only [one_nsmul] at e) <;>
    first
    | omega
    | exact hab e
    | exact hab (nsmul_two_inj e)
    | exact h1 e
    | exact h1 e.symm
    | exact h2 e
    | exact h2 e.symm
    | exact h3 e
    | exact h3 e.symm

theorem opt22 {a b : Multiset α} (hab : a ≠ b) : NoRel 2 2 a b ∨ b = 2 • a ∨ a = 2 • b := by
  by_cases h1 : b = 2 • a
  · exact Or.inr (Or.inl h1)
  by_cases h2 : a = 2 • b
  · exact Or.inr (Or.inr h2)
  left
  intro p q hp hq hpm hqn hpq e
  interval_cases p <;> interval_cases q <;> (try simp only [one_nsmul] at e) <;>
    first
    | omega
    | exact hab e
    | exact hab (nsmul_two_inj e)
    | exact h1 e
    | exact h1 e.symm
    | exact h2 e
    | exact h2 e.symm
    | exact h3 e
    | exact h3 e.symm

theorem opt32 {a b : Multiset α} (hab : a ≠ b) :
    NoRel 3 2 a b ∨ a = 2 • b ∨ b = 2 • a ∨ b = 3 • a := by
  by_cases h1 : a = 2 • b
  · exact Or.inr (Or.inl h1)
  by_cases h2 : b = 2 • a
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : b = 3 • a
  · exact Or.inr (Or.inr (Or.inr h3))
  left
  intro p q hp hq hpm hqn hpq e
  interval_cases p <;> interval_cases q <;> (try simp only [one_nsmul] at e) <;>
    first
    | omega
    | exact hab e
    | exact hab (nsmul_two_inj e)
    | exact h1 e
    | exact h1 e.symm
    | exact h2 e
    | exact h2 e.symm
    | exact h3 e
    | exact h3 e.symm
end opts

/-! ### The invariants of each case -/

section vals

variable {α : Type*} [DecidableEq α]

theorem val31 {a b : Multiset α} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    {W : Multiset (Multiset α)} (hW : W = Multiset.replicate 3 a + Multiset.replicate 1 b) :
    (NoRel 3 1 a b ∧ ncnt npairs 3 W = 1) ∨ (b = 2 • a ∧ ncnt npairs 3 W = 0) := by
  rcases opt31 hab with h | h
  · refine Or.inl ⟨h, ?_⟩
    have hW2 : W = (Multiset.replicate 3 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 1 ((0 : ℕ), (1 : ℕ))).map (gab a b) := by rw [hW, rep_gab]
    rw [hW2]
    simp only [none_red0 ha hb h (W := (Multiset.replicate 3 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 1 ((0 : ℕ), (1 : ℕ)))) (by decide) (by decide) (by decide)]
    decide
  · refine Or.inr ⟨h, ?_⟩
    have hW2 : W = (Multiset.replicate 3 (1 : ℕ) + Multiset.replicate 1 (2 : ℕ)).map (multiplesHom (Multiset α) a) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 ha]
    decide

theorem val22 {a b : Multiset α} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    {W : Multiset (Multiset α)} (hW : W = Multiset.replicate 2 a + Multiset.replicate 2 b) :
    (NoRel 2 2 a b ∧ ncnt npairs 1 W = 0) ∨ (b = 2 • a ∧ ncnt npairs 1 W = 1) ∨
      (a = 2 • b ∧ ncnt npairs 1 W = 1) := by
  rcases opt22 hab with h | h | h
  · refine Or.inl ⟨h, ?_⟩
    have hW2 : W = (Multiset.replicate 2 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 2 ((0 : ℕ), (1 : ℕ))).map (gab a b) := by rw [hW, rep_gab]
    rw [hW2]
    simp only [none_red0 ha hb h (W := (Multiset.replicate 2 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 2 ((0 : ℕ), (1 : ℕ)))) (by decide) (by decide) (by decide)]
    decide
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    have hW2 : W = (Multiset.replicate 2 (1 : ℕ) + Multiset.replicate 2 (2 : ℕ)).map (multiplesHom (Multiset α) a) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 ha]
    decide
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    have hW2 : W = (Multiset.replicate 2 (2 : ℕ) + Multiset.replicate 2 (1 : ℕ)).map (multiplesHom (Multiset α) b) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 hb]
    decide

theorem val41 {a b : Multiset α} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    {W : Multiset (Multiset α)} (hW : W = Multiset.replicate 4 a + Multiset.replicate 1 b) :
    (NoRel 4 1 a b ∧ ncnt npairs 3 W = 0 ∧ ncnt (ncnt npairs 2) 3 W = 0) ∨
      (b = 2 • a ∧ ncnt npairs 3 W = 1 ∧ ncnt (ncnt npairs 2) 3 W = 0) ∨
      (b = 3 • a ∧ ncnt npairs 3 W = 0 ∧ ncnt (ncnt npairs 2) 3 W = 1) := by
  rcases opt41 hab with h | h | h
  · refine Or.inl ⟨h, ?_⟩
    have hW2 : W = (Multiset.replicate 4 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 1 ((0 : ℕ), (1 : ℕ))).map (gab a b) := by rw [hW, rep_gab]
    rw [hW2]
    simp only [none_red0 ha hb h (W := (Multiset.replicate 4 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 1 ((0 : ℕ), (1 : ℕ)))) (by decide) (by decide) (by decide),
      none_red1 ha hb h (W := (Multiset.replicate 4 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 1 ((0 : ℕ), (1 : ℕ)))) (by decide) (by decide) (by decide)]
    decide
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    have hW2 : W = (Multiset.replicate 4 (1 : ℕ) + Multiset.replicate 1 (2 : ℕ)).map (multiplesHom (Multiset α) a) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 ha, emb_red1 ha]
    decide
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    have hW2 : W = (Multiset.replicate 4 (1 : ℕ) + Multiset.replicate 1 (3 : ℕ)).map (multiplesHom (Multiset α) a) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 ha, emb_red1 ha]
    decide

theorem val32 {a b : Multiset α} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    {W : Multiset (Multiset α)} (hW : W = Multiset.replicate 3 a + Multiset.replicate 2 b) :
    (NoRel 3 2 a b ∧ ncnt npairs 1 W = 0 ∧ ncnt npairs 2 W = 1 ∧
        ncnt (ncnt npairs 1) 0 W = 3) ∨
      (a = 2 • b ∧ ncnt npairs 1 W = 1 ∧ ncnt npairs 2 W = 0 ∧ ncnt (ncnt npairs 1) 0 W = 3) ∨
      (b = 2 • a ∧ ncnt npairs 1 W = 0 ∧ ncnt npairs 2 W = 2 ∧ ncnt (ncnt npairs 1) 0 W = 3) ∨
      (b = 3 • a ∧ ncnt npairs 1 W = 0 ∧ ncnt npairs 2 W = 1 ∧ ncnt (ncnt npairs 1) 0 W = 2) := by
  rcases opt32 hab with h | h | h | h
  · refine Or.inl ⟨h, ?_⟩
    have hW2 : W = (Multiset.replicate 3 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 2 ((0 : ℕ), (1 : ℕ))).map (gab a b) := by rw [hW, rep_gab]
    rw [hW2]
    simp only [none_red0 ha hb h (W := (Multiset.replicate 3 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 2 ((0 : ℕ), (1 : ℕ)))) (by decide) (by decide) (by decide),
      none_red1 ha hb h (W := (Multiset.replicate 3 ((1 : ℕ), (0 : ℕ)) + Multiset.replicate 2 ((0 : ℕ), (1 : ℕ)))) (by decide) (by decide) (by decide)]
    decide
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    have hW2 : W = (Multiset.replicate 3 (2 : ℕ) + Multiset.replicate 2 (1 : ℕ)).map (multiplesHom (Multiset α) b) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 hb, emb_red1 hb]
    decide
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    have hW2 : W = (Multiset.replicate 3 (1 : ℕ) + Multiset.replicate 2 (2 : ℕ)).map (multiplesHom (Multiset α) a) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 ha, emb_red1 ha]
    decide
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
    have hW2 : W = (Multiset.replicate 3 (1 : ℕ) + Multiset.replicate 2 (3 : ℕ)).map (multiplesHom (Multiset α) a) := by
      rw [hW, rep_emb, one_nsmul, h]
    rw [hW2]
    simp only [emb_red0 ha, emb_red1 ha]
    decide

end vals

/-! ### Equal invariants give equal relations -/

section releq

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem relEq21 {a b : Multiset α} {a' b' : Multiset β} (hab : a ≠ b) (hab' : a' ≠ b') : RelEq 2 1 a b a' b' := by
  intro p q h1 h2 h3 h4 h5
  exact ⟨fun e => absurd e (opt21 hab p q h1 h2 h3 h4 h5),
    fun e => absurd e (opt21 hab' p q h1 h2 h3 h4 h5)⟩

theorem relEq31 {a b : Multiset α} {a' b' : Multiset β} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab' : a' ≠ b') (ha' : a' ≠ 0) (hb' : b' ≠ 0) {W : Multiset (Multiset α)}
    {W' : Multiset (Multiset β)}
    (hW : W = Multiset.replicate 3 a + Multiset.replicate 1 b)
    (hW' : W' = Multiset.replicate 3 a' + Multiset.replicate 1 b')
    (i1 : ncnt npairs 3 W = ncnt npairs 3 W') : RelEq 3 1 a b a' b' := by
  rcases val31 hab ha hb hW with ⟨h, v1⟩ | ⟨h, v1⟩ <;>
    rcases val31 hab' ha' hb' hW' with ⟨h', w1⟩ | ⟨h', w1⟩ <;>
    first
    | omega
    | (intro p q h1 h2 h3 h4 h5; exact ⟨fun e => absurd e (h p q h1 h2 h3 h4 h5), fun e => absurd e (h' p q h1 h2 h3 h4 h5)⟩)
    | (intro p q _ _ _ _ _; rw [rel_b ha h, rel_b ha' h'])
    | (intro p q _ _ _ _ _; rw [rel_a hb h, rel_a hb' h'])

theorem relEq41 {a b : Multiset α} {a' b' : Multiset β} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab' : a' ≠ b') (ha' : a' ≠ 0) (hb' : b' ≠ 0) {W : Multiset (Multiset α)}
    {W' : Multiset (Multiset β)}
    (hW : W = Multiset.replicate 4 a + Multiset.replicate 1 b)
    (hW' : W' = Multiset.replicate 4 a' + Multiset.replicate 1 b')
    (i1 : ncnt npairs 3 W = ncnt npairs 3 W')
    (i2 : ncnt (ncnt npairs 2) 3 W = ncnt (ncnt npairs 2) 3 W') : RelEq 4 1 a b a' b' := by
  rcases val41 hab ha hb hW with ⟨h, v1, v2⟩ | ⟨h, v1, v2⟩ | ⟨h, v1, v2⟩ <;>
    rcases val41 hab' ha' hb' hW' with ⟨h', w1, w2⟩ | ⟨h', w1, w2⟩ | ⟨h', w1, w2⟩ <;>
    first
    | omega
    | (intro p q h1 h2 h3 h4 h5; exact ⟨fun e => absurd e (h p q h1 h2 h3 h4 h5), fun e => absurd e (h' p q h1 h2 h3 h4 h5)⟩)
    | (intro p q _ _ _ _ _; rw [rel_b ha h, rel_b ha' h'])
    | (intro p q _ _ _ _ _; rw [rel_a hb h, rel_a hb' h'])

theorem relEq32 {a b : Multiset α} {a' b' : Multiset β} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab' : a' ≠ b') (ha' : a' ≠ 0) (hb' : b' ≠ 0) {W : Multiset (Multiset α)}
    {W' : Multiset (Multiset β)}
    (hW : W = Multiset.replicate 3 a + Multiset.replicate 2 b)
    (hW' : W' = Multiset.replicate 3 a' + Multiset.replicate 2 b')
    (i1 : ncnt npairs 1 W = ncnt npairs 1 W') (i2 : ncnt npairs 2 W = ncnt npairs 2 W')
    (i3 : ncnt (ncnt npairs 1) 0 W = ncnt (ncnt npairs 1) 0 W') : RelEq 3 2 a b a' b' := by
  rcases val32 hab ha hb hW with ⟨h, v1, v2, v3⟩ | ⟨h, v1, v2, v3⟩ | ⟨h, v1, v2, v3⟩ | ⟨h, v1, v2, v3⟩ <;>
    rcases val32 hab' ha' hb' hW' with ⟨h', w1, w2, w3⟩ | ⟨h', w1, w2, w3⟩ | ⟨h', w1, w2, w3⟩ | ⟨h', w1, w2, w3⟩ <;>
    first
    | omega
    | (intro p q h1 h2 h3 h4 h5; exact ⟨fun e => absurd e (h p q h1 h2 h3 h4 h5), fun e => absurd e (h' p q h1 h2 h3 h4 h5)⟩)
    | (intro p q _ _ _ _ _; rw [rel_b ha h, rel_b ha' h'])
    | (intro p q _ _ _ _ _; rw [rel_a hb h, rel_a hb' h'])

theorem relEq22 {a b : Multiset α} {a' b' : Multiset β} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab' : a' ≠ b') (ha' : a' ≠ 0) (hb' : b' ≠ 0) {W : Multiset (Multiset α)}
    {W' : Multiset (Multiset β)}
    (hW : W = Multiset.replicate 2 a + Multiset.replicate 2 b)
    (hW' : W' = Multiset.replicate 2 a' + Multiset.replicate 2 b')
    (i1 : ncnt npairs 1 W = ncnt npairs 1 W') :
    RelEq 2 2 a b a' b' ∨ RelEq 2 2 a b b' a' := by
  rcases val22 hab ha hb hW with ⟨h, v1⟩ | ⟨h, v1⟩ | ⟨h, v1⟩ <;>
    rcases val22 hab' ha' hb' hW' with ⟨h', w1⟩ | ⟨h', w1⟩ | ⟨h', w1⟩ <;>
    first
    | omega
    | (left; (intro p q h1 h2 h3 h4 h5; exact ⟨fun e => absurd e (h p q h1 h2 h3 h4 h5), fun e => absurd e (h' p q h1 h2 h3 h4 h5)⟩))
    | (left; (intro p q _ _ _ _ _; rw [rel_b ha h, rel_b ha' h']))
    | (left; (intro p q _ _ _ _ _; rw [rel_a hb h, rel_a hb' h']))
    | (right; intro p q _ _ _ _ _; rw [rel_b ha h, rel_b hb' h'])
    | (right; intro p q _ _ _ _ _; rw [rel_a hb h, rel_a ha' h'])

end releq

/-! ### Shapes -/

theorem shape2v {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h2 : W.toFinset.card ≤ 2)
    (hk : 3 ≤ W.card) :
    (∃ a, W = Multiset.replicate W.card a ∧ npairs W = 1) ∨
    (∃ a b, a ≠ b ∧ W = Multiset.replicate (W.card - 1) a + Multiset.replicate 1 b ∧
      npairs W = 2) ∨
    (∃ a b n, a ≠ b ∧ 2 ≤ n ∧ n ≤ W.card - n ∧
      W = Multiset.replicate (W.card - n) a + Multiset.replicate n b ∧ npairs W = 3) := by
  by_cases c1 : W.toFinset.card ≤ 1
  · left
    have hne : W ≠ 0 := by intro h; rw [h] at hk; simp at hk
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    have e : W = Multiset.replicate W.card d := Multiset.eq_replicate.mpr ⟨rfl, fun w hw => by
      by_contra hwd
      have : ({w, d} : Finset γ) ⊆ W.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simpa
      have := Finset.card_le_card this
      rw [Finset.card_pair hwd] at this; omega⟩
    refine ⟨d, e, ?_⟩
    rw [e]; exact npairs_rep d _ (by omega)
  right
  obtain ⟨p, q, hpq, hp, hq⟩ := two_distinct (show 2 ≤ W.toFinset.card by omega)
  have hval : ∀ w ∈ W, w = p ∨ w = q := by
    intro w hw
    by_contra hc; push_neg at hc
    have : ({p, q, w} : Finset γ) ⊆ W.toFinset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [hpq, Ne.symm hc.1]),
      Finset.card_pair (Ne.symm hc.2)] at this
    omega
  have e := two_val_eqG hpq W hval
  have cp := Multiset.count_pos.mpr hp
  have cq := Multiset.count_pos.mpr hq
  have ck : W.card = W.count p + W.count q := by
    conv_lhs => rw [e]
    simp
  rcases (show W.count p = 1 ∨ W.count q = 1 ∨ (2 ≤ W.count p ∧ 2 ≤ W.count q) by omega) with
    h | h | ⟨h1, h2'⟩
  · left
    refine ⟨q, p, Ne.symm hpq, ?_, ?_⟩
    · conv_lhs => rw [e]
      rw [h, show W.card - 1 = W.count q by omega, add_comm]
    · rw [e, h, Multiset.replicate_one, Multiset.singleton_add]
      exact npairs_one_rep hpq _ (by omega)
  · left
    refine ⟨p, q, hpq, ?_, ?_⟩
    · conv_lhs => rw [e]
      rw [h, show W.card - 1 = W.count p by omega]
    · rw [e, h, Multiset.replicate_one, add_comm, Multiset.singleton_add]
      exact npairs_one_rep (Ne.symm hpq) _ (by omega)
  · right
    rcases le_total (W.count q) (W.count p) with hl | hl
    · refine ⟨p, q, W.count q, hpq, h2', by omega, ?_, ?_⟩
      · conv_lhs => rw [e]
        rw [show W.card - W.count q = W.count p by omega]
      · rw [e]; exact np_two_rep hpq _ _ h1 h2'
    · refine ⟨q, p, W.count p, Ne.symm hpq, h1, by omega, ?_, ?_⟩
      · conv_lhs => rw [e]
        rw [show W.card - W.count p = W.count q by omega, add_comm]
      · rw [e]; exact np_two_rep hpq _ _ h1 h2'

/-! ### The bijection -/

section build

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem build1 {x : MultisetPartition s} {y : MultisetPartition t} {a : Multiset α}
    {a' : Multiset β} {k : ℕ} (hk : 1 ≤ k) (hx : x.blocks = Multiset.replicate k a)
    (hy : y.blocks = Multiset.replicate k a') :
    ∃ π : Multiset α → Multiset β,
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧ x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have ha : a ≠ 0 := x.blocks_ne_zero a (by rw [hx]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have ha' : a' ≠ 0 :=
    y.blocks_ne_zero a' (by rw [hy]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  refine ⟨fun _ => a', ?_, ?_, ?_⟩
  · intro u hu v hv _
    rw [hx] at hu hv
    rw [Multiset.eq_of_mem_replicate hu, Multiset.eq_of_mem_replicate hv]
  · rw [hx, hy, Multiset.map_replicate]
  · intro S T hle _ _ _
    exact rel_pres1 ha ha' hx _ rfl S T hle

theorem build2 {x : MultisetPartition s} {y : MultisetPartition t} {a b : Multiset α}
    {a' b' : Multiset β} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 3 ≤ m + n) (hab : a ≠ b)
    (hx : x.blocks = Multiset.replicate m a + Multiset.replicate n b)
    (hy : y.blocks = Multiset.replicate m a' + Multiset.replicate n b')
    (hR : RelEq m n a b a' b') :
    ∃ π : Multiset α → Multiset β,
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧ x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have ha : a ≠ 0 := x.blocks_ne_zero a (by
    rw [hx]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  have hb : b ≠ 0 := x.blocks_ne_zero b (by
    rw [hx]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  have ha' : a' ≠ 0 := y.blocks_ne_zero a' (by
    rw [hy]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  have hb' : b' ≠ 0 := y.blocks_ne_zero b' (by
    rw [hy]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  have hab' : a' ≠ b' := by
    intro e
    have := (hR 1 1 le_rfl le_rfl hm hn (by omega)).mpr (by rw [one_nsmul, one_nsmul, e])
    exact hab (by simpa using this)
  refine ⟨fun u => if u = a then a' else b', ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have hvu := vals_of_le hx (le_refl _) u hu
    have hvv := vals_of_le hx (le_refl _) v hv
    rcases hvu with rfl | rfl <;> rcases hvv with rfl | rfl
    · rfl
    · simp [hab, Ne.symm hab] at huv; exact absurd huv hab'
    · simp [hab, Ne.symm hab] at huv; exact absurd huv.symm hab'
    · rfl
  · rw [hx, hy, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate]
    simp only [↓reduceIte, if_neg (Ne.symm hab)]
  · intro S T hle _ _ hne
    exact rel_pres2 hab ha hb ha' hb' hx _ (by simp) (by simp [Ne.symm hab]) hR S T hle hne

end build

/-! ### The classification for at most two different blocks and three to five blocks -/

section main

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- **Isomorphic upper intervals, at most two different blocks, `3 ≤ k ≤ 5`**: the blocks
correspond by an injective map that keeps every relation between sums of proper parts. -/
theorem low_iso (x : MultisetPartition s) (y : MultisetPartition t)
    (hx2 : x.blocks.toFinset.card ≤ 2) (hy2 : y.blocks.toFinset.card ≤ 2)
    (hk3 : 3 ≤ x.blocks.card) (hk5 : x.blocks.card ≤ 5) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β,
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧ x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have hck : x.blocks.card = y.blocks.card := (card_le_of_ici_iso x y Φ (by omega)).2
  have hnp := npairs_bot Φ
  rcases shape2v hx2 hk3 with ⟨a, hx, hnx⟩ | ⟨a, b, hab, hx, hnx⟩ |
      ⟨a, b, n, hab, hn2, hnm, hx, hnx⟩ <;>
    rcases shape2v hy2 (show 3 ≤ y.blocks.card by omega) with ⟨a', hy, hny⟩ |
      ⟨a', b', hab', hy, hny⟩ | ⟨a', b', n', hab', hn2', hnm', hy, hny⟩ <;>
    try omega
  · exact build1 (by omega) hx (by rw [hy, ← hck])
  · rw [← hck] at hy
    rcases (show x.blocks.card = 3 ∨ x.blocks.card = 4 ∨ x.blocks.card = 5 by omega) with
      h | h | h <;> rw [h] at hx hy
    · exact build2 (by omega) le_rfl (by omega) hab hx hy (relEq21 hab hab')
    · have ha : a ≠ 0 := x.blocks_ne_zero a (by rw [hx]; simp)
      have hb : b ≠ 0 := x.blocks_ne_zero b (by rw [hx]; simp)
      have ha' : a' ≠ 0 := y.blocks_ne_zero a' (by rw [hy]; simp)
      have hb' : b' ≠ 0 := y.blocks_ne_zero b' (by rw [hy]; simp)
      exact build2 (by omega) le_rfl (by omega) hab hx hy
        (relEq31 hab ha hb hab' ha' hb' hx hy (inv0 Φ 3))
    · have ha : a ≠ 0 := x.blocks_ne_zero a (by rw [hx]; simp)
      have hb : b ≠ 0 := x.blocks_ne_zero b (by rw [hx]; simp)
      have ha' : a' ≠ 0 := y.blocks_ne_zero a' (by rw [hy]; simp)
      have hb' : b' ≠ 0 := y.blocks_ne_zero b' (by rw [hy]; simp)
      exact build2 (by omega) le_rfl (by omega) hab hx hy
        (relEq41 hab ha hb hab' ha' hb' hx hy (inv0 Φ 3) (inv1 Φ 2 3))
  · rw [← hck] at hy
    have e2 : n = 2 := by omega
    have e2' : n' = 2 := by omega
    subst e2 e2'
    rcases (show x.blocks.card = 4 ∨ x.blocks.card = 5 by omega) with h | h <;>
      rw [h] at hx hy
    · have ha : a ≠ 0 := x.blocks_ne_zero a (by rw [hx]; simp)
      have hb : b ≠ 0 := x.blocks_ne_zero b (by rw [hx]; simp)
      have ha' : a' ≠ 0 := y.blocks_ne_zero a' (by rw [hy]; simp)
      have hb' : b' ≠ 0 := y.blocks_ne_zero b' (by rw [hy]; simp)
      rcases relEq22 hab ha hb hab' ha' hb' hx hy (inv0 Φ 1) with hR | hR
      · exact build2 (m := 4 - 2) (n := 2) (by omega) (by omega) (by omega) hab hx hy hR
      · exact build2 (m := 4 - 2) (n := 2) (by omega) (by omega) (by omega) hab hx
          (by rw [hy, add_comm]) hR
    · have ha : a ≠ 0 := x.blocks_ne_zero a (by rw [hx]; simp)
      have hb : b ≠ 0 := x.blocks_ne_zero b (by rw [hx]; simp)
      have ha' : a' ≠ 0 := y.blocks_ne_zero a' (by rw [hy]; simp)
      have hb' : b' ≠ 0 := y.blocks_ne_zero b' (by rw [hy]; simp)
      exact build2 (m := 5 - 2) (n := 2) (by omega) (by omega) (by omega) hab hx hy
        (relEq32 hab ha hb hab' ha' hb' hx hy (inv0 Φ 1) (inv0 Φ 2) (inv1 Φ 1 0))

end main

/-! ### At most two blocks, and the whole range `k ≤ 5` -/

section small

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem npairs_le1 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : W.card ≤ 1) :
    npairs W = 0 := by
  unfold npairs
  rw [Multiset.powersetCard_eq_empty _ (by omega)]
  rfl

theorem npairs_two {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : W.card = 2) :
    1 ≤ npairs W := by
  unfold npairs
  apply Finset.card_pos.mpr
  exact ⟨W, Multiset.mem_toFinset.mpr (Multiset.mem_powersetCard.mpr ⟨le_rfl, h⟩)⟩

/-- **At most two blocks.** With two blocks on both sides the interval is a chain of two
elements whatever the blocks are (`{u, u}` and `{p, q}`); with one block against no block both
intervals are single points. -/
theorem low_small (x : MultisetPartition s) (y : MultisetPartition t) (hk : x.blocks.card ≤ 2)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    (∃ π : Multiset α → Multiset β,
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧ x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) ∨
    (x.blocks.card = 2 ∧ y.blocks.card = 2) ∨ (x.blocks.card + y.blocks.card = 1) := by
  have hy : y.blocks.card ≤ 2 := by
    by_contra h
    have := (card_le_of_ici_iso y x Φ.symm (by omega)).2
    omega
  have hnp := npairs_bot Φ
  by_cases hx2 : x.blocks.card = 2
  · by_cases hy2 : y.blocks.card = 2
    · exact Or.inr (Or.inl ⟨hx2, hy2⟩)
    · have := npairs_two hx2
      rw [hnp, npairs_le1 (by omega)] at this
      omega
  by_cases hy2 : y.blocks.card = 2
  · have := npairs_two hy2
    rw [← hnp, npairs_le1 (by omega)] at this
    omega
  by_cases hs : x.blocks.card = y.blocks.card
  · left
    have vac : ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → False := by
      intro S T hle hS hT
      have h1 := Multiset.card_le_card hle
      have h2 := Multiset.card_pos.mpr hS
      have h3 := Multiset.card_pos.mpr hT
      rw [Multiset.card_add] at h1
      omega
    rcases (show y.blocks.card = 0 ∨ y.blocks.card = 1 by omega) with h | h
    · refine ⟨fun _ => 0, ?_, ?_, fun S T hle hS hT _ => (vac S T hle hS hT).elim⟩
      · intro u hu
        rw [Multiset.card_eq_zero.mp (by omega : x.blocks.card = 0)] at hu
        simp at hu
      · rw [Multiset.card_eq_zero.mp (by omega : x.blocks.card = 0),
          Multiset.card_eq_zero.mp h, Multiset.map_zero]
    · obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp h
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show x.blocks.card = 1 by omega)
      refine ⟨fun _ => b, ?_, ?_, fun S T hle hS hT _ => (vac S T hle hS hT).elim⟩
      · intro u hu v hv _
        rw [ha, Multiset.mem_singleton] at hu hv
        rw [hu, hv]
      · rw [ha, hb, Multiset.map_singleton]
  · right; right; omega

/-- **The classification for at most two different blocks and at most five blocks.** -/
theorem low_all (x : MultisetPartition s) (y : MultisetPartition t)
    (hx2 : x.blocks.toFinset.card ≤ 2) (hy2 : y.blocks.toFinset.card ≤ 2)
    (hk5 : x.blocks.card ≤ 5) (Φ : Set.Ici x ≃o Set.Ici y) :
    (∃ π : Multiset α → Multiset β,
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧ x.blocks.map π = y.blocks ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum)) ∨
    (x.blocks.card = 2 ∧ y.blocks.card = 2) ∨ (x.blocks.card + y.blocks.card = 1) := by
  by_cases h3 : 3 ≤ x.blocks.card
  · exact Or.inl (low_iso x y hx2 hy2 h3 hk5 Φ)
  · exact low_small x y (by omega) Φ

end small

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.low_iso
#print axioms OMA.S_oeis_a369713.low_small
#print axioms OMA.S_oeis_a369713.low_all
