import GenLC

/-!
# Theorem 3.5: elements with the same lower covers

Same setting as `lc_ne`. Two different elements of rank at least two with the same lower covers
are, up to order, `⟨T⟩` and `Z'` with `(T; Z')` one of `(aaa; [aa, aa])`, `(aab; [aa, ab])`,
`(aaaa; [aaa, aa])` (`same_lc`).
-/

namespace OMA.S_oeis_a369713.Gen

section same

variable {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] {W y : Multiset α}

/-- The number of merged entries (entries outside `W`). -/
def mcnt (W M : Multiset α) : ℕ := (M.filter (· ∉ W)).card

theorem mcnt_cons (a : α) (M : Multiset α) :
    mcnt W (a ::ₘ M) = mcnt W M + if a ∈ W then 0 else 1 := by
  unfold mcnt
  by_cases h : a ∈ W
  · rw [Multiset.filter_cons_of_neg (p := fun v => v ∉ W) _ (by simpa using h)]; simp [h]
  · rw [Multiset.filter_cons_of_pos (p := fun v => v ∉ W) _ h]; simp [h]

theorem mcnt_zero_of {M : Multiset α} (h : ∀ v ∈ M, v ∈ W) : mcnt W M = 0 := by
  unfold mcnt
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro v hv; simpa using h v hv

theorem wpart_cons_mem {a : α} (M : Multiset α) (h : a ∈ W) :
    (a ::ₘ M).filter (· ∈ W) = a ::ₘ M.filter (· ∈ W) := Multiset.filter_cons_of_pos _ h

theorem wpart_cons_not {a : α} (M : Multiset α) (h : a ∉ W) :
    (a ::ₘ M).filter (· ∈ W) = M.filter (· ∈ W) := Multiset.filter_cons_of_neg _ h

theorem wpart_all {M : Multiset α} (h : ∀ v ∈ M, v ∈ W) : M.filter (· ∈ W) = M :=
  Multiset.filter_eq_self.mpr h

theorem singles {P : Multiset (Multiset α)} (h : ∀ B ∈ P, B.card = 1) :
    P.sum = P.map Multiset.sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (h B (Multiset.mem_cons_self _ _))
    simp [ih (fun C hC => h C (Multiset.mem_cons_of_mem hC))]

theorem union_erase {T : Multiset α} {u v : α} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    T.erase u ∪ T.erase v = T := by
  ext x
  rw [Multiset.count_union]
  by_cases hxu : x = u
  · subst hxu
    rw [Multiset.count_erase_self, Multiset.count_erase_of_ne huv]
    omega
  · rw [Multiset.count_erase_of_ne hxu]
    by_cases hxv : x = v
    · subst hxv; rw [Multiset.count_erase_self]; omega
    · rw [Multiset.count_erase_of_ne hxv]; omega

variable (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) (hW : 0 ∉ W) (hy : 0 ∉ y)
  (hsf : SumFree W y)

include hW hy hsf in
/-- Entries in `W` are singleton blocks of every representation. -/
theorem split_W (Z : GInt W y) {P : Multiset (Multiset α)} (hP : P.sum = W)
    (hPZ : P.map Multiset.sum = Z.val) {X Y : Multiset α} (hZ : Z.val = X + Y)
    (hY : ∀ v ∈ Y, v ∈ W) : ∃ P₁ : Multiset (Multiset α), P₁.map Multiset.sum = X ∧
      W = P₁.sum + Y := by
  rw [hZ] at hPZ
  obtain ⟨P₁, P₂, rfl, h1, h2⟩ := map_eq_add_lift hPZ
  have hc : ∀ B ∈ P₂, B.card = 1 := by
    intro B hB
    have hBY : B.sum ∈ Y := by rw [← h2]; exact Multiset.mem_map_of_mem _ hB
    have hBW := hY _ hBY
    rcases Nat.lt_or_ge B.card 2 with h | h
    · have : B ≠ 0 := by
        rintro rfl; exact hW (by simpa using hBW)
      have := Multiset.card_pos.mpr this; omega
    · exact absurd hBW (big_not_mem hsf hy Z hP (by rw [hZ]; exact hPZ)
        (Multiset.mem_add.mpr (Or.inr hB)) h)
  refine ⟨P₁, h1, ?_⟩
  rw [← hP, Multiset.sum_add, singles hc, h2]

include hW hy hsf in
/-- **Simple elements.** -/
theorem simple_dec (Z : GInt W y) (h : mcnt W Z.val = 1) :
    ∃ x U T, Z.val = x ::ₘ U ∧ x ∉ W ∧ (∀ u ∈ U, u ∈ W) ∧ W = T + U ∧ T.sum = x ∧
      2 ≤ T.card := by
  unfold mcnt at h
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h
  have hsplit := Multiset.filter_add_not (· ∈ W) Z.val
  rw [hx] at hsplit
  set U := Z.val.filter (· ∈ W)
  have hxW : x ∉ W := by
    have : x ∈ Z.val.filter (· ∉ W) := by rw [hx]; exact Multiset.mem_singleton_self x
    exact (Multiset.mem_filter.mp this).2
  have hU : ∀ u ∈ U, u ∈ W := fun u hu => (Multiset.mem_filter.mp hu).2
  have hZ : Z.val = {x} + U := by rw [← hsplit, add_comm]
  obtain ⟨P, hP, hPZ⟩ := Z.2.2.1
  obtain ⟨P₁, h1, h2⟩ := split_W hW hy hsf Z hP hPZ hZ hU
  obtain ⟨T, rfl, hT⟩ := Multiset.map_eq_singleton.mp h1
  refine ⟨x, U, T, by rw [hZ, Multiset.singleton_add], hxW, hU, by rw [h2, Multiset.sum_singleton],
    hT, ?_⟩
  rcases Nat.lt_or_ge T.card 2 with hc | hc
  · exfalso
    interval_cases hk : T.card
    · rw [Multiset.card_eq_zero.mp hk, Multiset.sum_zero] at hT
      exact Z.2.1 (by rw [hZ, ← hT]; simp)
    · obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hk
      rw [Multiset.sum_singleton] at hT
      subst hT
      exact hxW (by rw [h2]; simp)
  · exact hc

include hW hy hsf in
/-- An element without merged entries is `W`. -/
theorem rank_zero (Z : GInt W y) (h : mcnt W Z.val = 0) : Z.val = W := by
  have hY : ∀ v ∈ Z.val, v ∈ W := by
    intro v hv
    by_contra hvW
    unfold mcnt at h
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at h
    exact h v hv hvW
  obtain ⟨P, hP, hPZ⟩ := Z.2.2.1
  obtain ⟨P₁, h1, h2⟩ := split_W hW hy hsf Z hP hPZ (X := 0) (by simp) hY
  rw [Multiset.map_eq_zero.mp h1, Multiset.sum_zero, zero_add] at h2
  exact h2.symm

include ℓ hℓ hsf hy in
/-- Lower covers of a simple element split its merged entry. -/
theorem cov_simple {Z K : GInt W y} {x : α} {U : Multiset α} (hZ : Z.val = x ::ₘ U)
    (hU : ∀ u ∈ U, u ∈ W) (h : K ⋖ Z) : ∃ a b, a + b = x ∧ K.val = a ::ₘ b ::ₘ U := by
  obtain ⟨b₁, b₂, X, hK, hZ'⟩ := covby_cases ℓ hℓ h
  have hb := merge_not_mem hsf hy hK hZ'
  have hmem : b₁ + b₂ ∈ x ::ₘ U := by rw [← hZ, hZ']; exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp hmem with h1 | h1
  · refine ⟨b₁, b₂, h1, ?_⟩
    rw [hK]
    rw [hZ, h1] at hZ'
    rw [(Multiset.cons_inj_right _).mp hZ'.symm]
  · exact absurd (hU _ h1) hb

include hℓ hW hy hsf in
/-- The simple lower covers `⟨T - w⟩` of `⟨T⟩`. -/
theorem cov_T (Z : GInt W y) {x : α} {U T : Multiset α} (hZ : Z.val = x ::ₘ U) (hWT : W = T + U)
    (hT : T.sum = x) (h3 : 3 ≤ T.card) {w : α} (hw : w ∈ T) :
    ∃ K : GInt W y, K.val = (T.erase w).sum ::ₘ w ::ₘ U ∧ K ⋖ Z ∧ (T.erase w).sum ∉ W := by
  have e : (T.erase w) + {w} = T := by
    rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hw]
  have hP : ((T.erase w + {w}) ::ₘ U.map ({·})).sum = W := by
    rw [e, Multiset.sum_cons, Multiset.sum_map_singleton, hWT]
  have hPZ : ((T.erase w + {w}) ::ₘ U.map ({·})).map Multiset.sum = Z.val := by
    rw [e, hZ, Multiset.map_cons, hT, Multiset.map_map]; simp
  have hc : 2 ≤ (T.erase w).card := by
    have := Multiset.card_erase_add_one hw; omega
  obtain ⟨K, hK, hKZ⟩ := split_elem ℓ hℓ hW Z hP hPZ
    (by intro h0; rw [h0] at hc; simp at hc) (Multiset.singleton_ne_zero w)
  refine ⟨K, by rw [hK, Multiset.sum_singleton, Multiset.map_map]; simp, hKZ, ?_⟩
  exact big_not_mem hsf hy K (P := T.erase w ::ₘ {w} ::ₘ U.map ({·}))
    (by rw [← hP]; simp [add_assoc]) (by rw [hK]; simp [Multiset.map_map])
    (Multiset.mem_cons_self _ _) hc

/-! ### Two simple elements -/

theorem erase_eq_of {T T' U U' : Multiset α} {w w' : α} (hWT : T + U = T' + U') (hw : w ∈ T)
    (he : w ::ₘ U = w' ::ₘ U') : w' ∈ T' ∧ T.erase w = T'.erase w' := by
  have h1 : T + U = T.erase w + (w ::ₘ U) := by
    rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hw]
  have hw' : w' ∈ T' := by
    have hle : w' ::ₘ U' ≤ T' + U' := by
      rw [← he, ← hWT, h1]; exact le_add_self
    rw [Multiset.le_iff_count] at hle
    have := hle w'
    rw [Multiset.count_cons_self, Multiset.count_add] at this
    exact Multiset.count_pos.mp (by omega)
  have h2 : T' + U' = T'.erase w' + (w' ::ₘ U') := by
    rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hw']
  refine ⟨hw', ?_⟩
  have := h1.symm.trans (hWT.trans h2)
  rw [he] at this
  exact add_right_cancel this

theorem det_T {T T' : Multiset α} (h3 : 3 ≤ T.card)
    (E1 : ∀ w ∈ T, ∃ w' ∈ T', T.erase w = T'.erase w')
    (E2 : ∀ w' ∈ T', ∃ w ∈ T, T'.erase w' = T.erase w) : T = T' := by
  have key : ∀ {A B : Multiset α}, (∀ w ∈ A, ∃ w' ∈ B, A.erase w = B.erase w') →
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → A = B := by
    intro A B E u hu v hv huv
    obtain ⟨u', hu', e1⟩ := E u hu
    obtain ⟨v', hv', e2⟩ := E v hv
    have hne : A.erase u ≠ A.erase v := by
      intro e
      have := congrArg (Multiset.count u) e
      rw [Multiset.count_erase_self, Multiset.count_erase_of_ne huv] at this
      have := Multiset.count_pos.mpr hu
      omega
    have huv' : u' ≠ v' := by rintro rfl; exact hne (e1.trans e2.symm)
    rw [← union_erase hu hv huv, e1, e2, union_erase hu' hv' huv']
  by_cases hd : ∃ u ∈ T, ∃ v ∈ T, u ≠ v
  · obtain ⟨u, hu, v, hv, huv⟩ := hd
    exact key E1 u hu v hv huv
  push Not at hd
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
  by_cases hd' : ∃ u ∈ T', ∃ v ∈ T', u ≠ v
  · obtain ⟨u, hu, v, hv, huv⟩ := hd'
    exact (key (fun w' hw' => E2 w' hw') u hu v hv huv).symm
  push Not at hd'
  obtain ⟨a', ha', e⟩ := E1 a ha
  have hT : T = Multiset.replicate T.card a :=
    Multiset.eq_replicate_card.mpr (fun b hb => hd b hb a ha)
  have hT' : T' = Multiset.replicate T'.card a' :=
    Multiset.eq_replicate_card.mpr (fun b hb => hd' b hb a' ha')
  have hc := congrArg Multiset.card e
  have hcard : T.card = T'.card := by
    have := Multiset.card_erase_add_one ha
    have := Multiset.card_erase_add_one ha'
    omega
  have haa : a = a' := by
    have hcnt : Multiset.count a T = T.card := by
      conv_lhs => rw [hT]
      exact Multiset.count_replicate_self _ _
    have : a ∈ T.erase a := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
    rw [e] at this
    exact hd' a (Multiset.mem_of_mem_erase this) a' ha'
  rw [hT, hT', hcard, haa]

include ℓ hℓ hW hy hsf in
theorem halfA {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z') {x x' : α}
    {U U' T T' : Multiset α} (hZ : Z.val = x ::ₘ U) (hU : ∀ u ∈ U, u ∈ W) (hWT : W = T + U)
    (hT : T.sum = x) (h3 : 3 ≤ T.card) (hZ' : Z'.val = x' ::ₘ U') (hU' : ∀ u ∈ U', u ∈ W)
    (hWT' : W = T' + U') : ∀ w ∈ T, ∃ w' ∈ T', T.erase w = T'.erase w' := by
  intro w hw
  obtain ⟨K, hK, hKZ, hgW⟩ := cov_T ℓ hℓ hW hy hsf Z hZ hWT hT h3 hw
  obtain ⟨a', b', -, hK'⟩ := cov_simple ℓ hℓ hy hsf hZ' hU' (hLC K hKZ)
  have hwW : w ∈ W := by rw [hWT]; exact Multiset.mem_add.mpr (Or.inl hw)
  have e1 : K.val.filter (· ∈ W) = w ::ₘ U := by
    rw [hK, wpart_cons_not _ hgW, wpart_cons_mem _ hwW, wpart_all hU]
  have m1 : mcnt W K.val = 1 := by
    rw [hK, mcnt_cons, mcnt_cons, mcnt_zero_of hU]; simp [hgW, hwW]
  rw [hK', mcnt_cons, mcnt_cons, mcnt_zero_of hU'] at m1
  have hTT : T + U = T' + U' := hWT.symm.trans hWT'
  by_cases ha : a' ∈ W
  · have hb : b' ∉ W := by intro hb; simp [ha, hb] at m1
    rw [hK', wpart_cons_mem _ ha, wpart_cons_not _ hb, wpart_all hU'] at e1
    obtain ⟨h1, h2⟩ := erase_eq_of hTT hw e1.symm
    exact ⟨a', h1, h2⟩
  · have hb : b' ∈ W := by
      by_contra hb; simp [ha, hb] at m1
    rw [hK', wpart_cons_not _ ha, wpart_cons_mem _ hb, wpart_all hU'] at e1
    obtain ⟨h1, h2⟩ := erase_eq_of hTT hw e1.symm
    exact ⟨b', h1, h2⟩

theorem rank_simple {x : α} {U T : Multiset α} {Z : Multiset α} (hZ : Z = x ::ₘ U)
    (hWT : W = T + U) (hr : 2 ≤ W.card - Z.card) : 3 ≤ T.card := by
  rw [hZ, hWT, Multiset.card_add, Multiset.card_cons] at hr
  omega

include ℓ hℓ hW hy hsf in
/-- **Two simple elements with the same lower covers are equal.** -/
theorem caseA {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z')
    (hLC' : ∀ K : GInt W y, K ⋖ Z' → K ⋖ Z) (h1 : mcnt W Z.val = 1) (h1' : mcnt W Z'.val = 1)
    (hr : 2 ≤ W.card - Z.val.card) (hr' : 2 ≤ W.card - Z'.val.card) : Z = Z' := by
  obtain ⟨x, U, T, hZ, -, hU, hWT, hT, -⟩ := simple_dec hW hy hsf Z h1
  obtain ⟨x', U', T', hZ', -, hU', hWT', hT', -⟩ := simple_dec hW hy hsf Z' h1'
  have h3 := rank_simple hZ hWT hr
  have h3' := rank_simple hZ' hWT' hr'
  have E1 := halfA ℓ hℓ hW hy hsf hLC hZ hU hWT hT h3 hZ' hU' hWT'
  have E2 := halfA ℓ hℓ hW hy hsf hLC' hZ' hU' hWT' hT' h3' hZ hU hWT
  have hTT := det_T h3 E1 E2
  subst hTT
  have hUU : U = U' := add_left_cancel (hWT.symm.trans hWT')
  subst hUU
  apply Subtype.ext
  rw [hZ, hZ', ← hT, ← hT']

/-! ### A simple and a non-simple element -/

include hy hsf in
theorem sub_not_mem (Z : GInt W y) {P : Multiset (Multiset α)} (hP : P.sum = W)
    (hPZ : P.map Multiset.sum = Z.val) {B R : Multiset α} (hB : B ∈ P) (hR : R ≤ B)
    (h2 : 2 ≤ R.card) : R.sum ∉ W := by
  obtain ⟨Rr, hRr, C, hC, hBC⟩ := real_of_rep W y hy Z hP hPZ hB
  exact hsf R ⟨h2, Rr, hRr, C, hC, hR.trans hBC⟩

theorem rep_simple {x : α} {U T : Multiset α} (Z : Multiset α) (hZ : Z = x ::ₘ U)
    (hWT : W = T + U) (hT : T.sum = x) :
    (T ::ₘ U.map ({·})).sum = W ∧ (T ::ₘ U.map ({·})).map Multiset.sum = Z := by
  constructor
  · rw [Multiset.sum_cons, Multiset.sum_map_singleton, hWT]
  · rw [hZ, Multiset.map_cons, hT, Multiset.map_map]; simp

include ℓ hℓ hW hy hsf in
/-- The lower cover `⟨T - w⟩` forces the shape `Z' = [{T - w, π}]`. -/
theorem B1 {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z') (hZ'2 : 2 ≤ mcnt W Z'.val)
    {x : α} {U T : Multiset α} (hZ : Z.val = x ::ₘ U) (hU : ∀ u ∈ U, u ∈ W) (hWT : W = T + U)
    (hT : T.sum = x) (h3 : 3 ≤ T.card) {w : α} (hw : w ∈ T) :
    ∃ c₁ c₂ Y, c₁ ∈ W ∧ c₂ ∈ W ∧ (∀ v ∈ Y, v ∈ W) ∧ c₁ + c₂ ∉ W ∧ (T.erase w).sum ∉ W ∧
      Z'.val = (c₁ + c₂) ::ₘ (T.erase w).sum ::ₘ Y ∧ c₁ ::ₘ c₂ ::ₘ Y = w ::ₘ U := by
  obtain ⟨K, hK, hKZ, hgW⟩ := cov_T ℓ hℓ hW hy hsf Z hZ hWT hT h3 hw
  obtain ⟨b₁, b₂, X, hK', hZ'⟩ := covby_cases ℓ hℓ (hLC K hKZ)
  have hq := merge_not_mem hsf hy hK' hZ'
  have hwW : w ∈ W := by rw [hWT]; exact Multiset.mem_add.mpr (Or.inl hw)
  have m1 : mcnt W K.val = 1 := by
    rw [hK, mcnt_cons, mcnt_cons, mcnt_zero_of hU]; simp [hgW, hwW]
  have m2 : mcnt W Z'.val = mcnt W X + 1 := by
    rw [hZ', mcnt_cons]; simp [hq]
  rw [hK', mcnt_cons, mcnt_cons] at m1
  have hb₁ : b₁ ∈ W := by by_contra h; simp [h] at m1; omega
  have hb₂ : b₂ ∈ W := by by_contra h; simp [h] at m1; omega
  set g := (T.erase w).sum
  have hgX : g ∈ X := by
    have : g ∈ K.val := by rw [hK]; exact Multiset.mem_cons_self _ _
    rw [hK'] at this
    rcases Multiset.mem_cons.mp this with h | h
    · exact absurd (h ▸ hb₁) hgW
    rcases Multiset.mem_cons.mp h with h | h
    · exact absurd (h ▸ hb₂) hgW
    · exact h
  obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem hgX
  have hY : b₁ ::ₘ b₂ ::ₘ Y = w ::ₘ U := by
    have e : g ::ₘ (b₁ ::ₘ b₂ ::ₘ Y) = g ::ₘ (w ::ₘ U) := by
      rw [← hK, hK', Multiset.cons_swap b₂ g, Multiset.cons_swap b₁ g]
    exact (Multiset.cons_inj_right _).mp e
  have hYW : ∀ v ∈ Y, v ∈ W := by
    intro v hv
    have : v ∈ w ::ₘ U := by rw [← hY]; simp [hv]
    rcases Multiset.mem_cons.mp this with h | h
    · exact h ▸ hwW
    · exact hU v h
  exact ⟨b₁, b₂, Y, hb₁, hb₂, hYW, hq, hgW, hZ', hY⟩

theorem erase_sum {T : Multiset α} {w : α} (hw : w ∈ T) : (T.erase w).sum + w = T.sum := by
  conv_rhs => rw [← Multiset.cons_erase hw]
  rw [Multiset.sum_cons, add_comm]

include ℓ hℓ hW hy hsf in
/-- **Lemma 3.2**, in the form used: for `|T| ≥ 4` all elements of `T` are equal. -/
theorem allEq {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z')
    (hZ'2 : 2 ≤ mcnt W Z'.val) {x : α} {U T : Multiset α} (hZ : Z.val = x ::ₘ U)
    (hU : ∀ u ∈ U, u ∈ W) (hWT : W = T + U) (hT : T.sum = x) (h4 : 4 ≤ T.card) :
    ∀ u ∈ T, ∀ v ∈ T, u = v := by
  intro u hu v hv
  by_contra huv
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨c₁, c₂, Y, hc₁, hc₂, hY, hq, hgu, hZ₁, hY₁⟩ :=
    B1 ℓ hℓ hW hy hsf hLC hZ'2 hZ hU hWT hT h3 hu
  obtain ⟨d₁, d₂, Y', -, -, hY', hq', hgv, hZ₂, hY₂⟩ :=
    B1 ℓ hℓ hW hy hsf hLC hZ'2 hZ hU hWT hT h3 hv
  have hYY : Y = Y' := by
    have := congrArg (Multiset.filter (· ∈ W)) (hZ₁.symm.trans hZ₂)
    rwa [wpart_cons_not _ hq, wpart_cons_not _ hgu, wpart_all hY, wpart_cons_not _ hq',
      wpart_cons_not _ hgv, wpart_all hY'] at this
  subst hYY
  have e : ∀ a b : α, a ::ₘ b ::ₘ Y = (a ::ₘ b ::ₘ 0) + Y := by intros; simp
  have hpair : (c₁ + c₂) ::ₘ (T.erase u).sum ::ₘ 0 = (d₁ + d₂) ::ₘ (T.erase v).sum ::ₘ 0 := by
    have := hZ₁.symm.trans hZ₂
    rw [e, e] at this
    exact add_right_cancel this
  have hne : (T.erase u).sum ≠ (T.erase v).sum := by
    intro h
    apply huv
    have e1 := erase_sum hu
    have e2 := erase_sum hv
    rw [h] at e1
    exact add_left_cancel (e1.trans e2.symm)
  rcases pr_eq_pr.mp hpair with ⟨-, h⟩ | ⟨h1, -⟩
  · exact hne h
  have h5 : v ::ₘ c₁ ::ₘ c₂ ::ₘ 0 = u ::ₘ d₁ ::ₘ d₂ ::ₘ 0 := by
    have : (v ::ₘ c₁ ::ₘ c₂ ::ₘ 0) + Y = (u ::ₘ d₁ ::ₘ d₂ ::ₘ 0) + Y := by
      simp only [Multiset.cons_add, Multiset.zero_add]
      rw [hY₁, hY₂, Multiset.cons_swap]
    exact add_right_cancel this
  have huc : u ∈ c₁ ::ₘ c₂ ::ₘ 0 := by
    have : u ∈ v ::ₘ c₁ ::ₘ c₂ ::ₘ 0 := by rw [h5]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp this with h | h
    · exact absurd h huv
    · exact h
  obtain ⟨r, hr, hrs⟩ := pair_of_mem huc
  have hrW : r ∈ W := by
    have : r ∈ c₁ ::ₘ c₂ ::ₘ 0 := by rw [hr]; simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at this
    rcases this with rfl | rfl
    · exact hc₁
    · exact hc₂
  have hvu : v ∈ T.erase u := (Multiset.mem_erase_of_ne (Ne.symm huv)).mpr hv
  have hRc : 2 ≤ ((T.erase u).erase v).card := by
    have := Multiset.card_erase_add_one hvu
    have := Multiset.card_erase_add_one hu
    omega
  set R := (T.erase u).erase v
  have hRs : R.sum + v + u = T.sum := by rw [erase_sum hvu, erase_sum hu]
  have hRr : R.sum = r := by
    have e1 := erase_sum hv
    rw [← h1, hrs] at e1
    have : R.sum + (v + u) = r + (v + u) := by
      rw [← add_assoc, hRs, ← e1]; abel
    exact add_right_cancel this
  have hRT : R ≤ T := (Multiset.erase_le _ _).trans (Multiset.erase_le _ _)
  obtain ⟨hPs, hPm⟩ := rep_simple Z.val hZ hWT hT
  exact sub_not_mem hy hsf Z hPs hPm (Multiset.mem_cons_self _ _) hRT hRc (hRr ▸ hrW)

theorem filter_not_two {q g : α} {Y : Multiset α} (hq : q ∉ W) (hg : g ∉ W)
    (hY : ∀ v ∈ Y, v ∈ W) : (q ::ₘ g ::ₘ Y).filter (· ∉ W) = q ::ₘ g ::ₘ 0 := by
  rw [Multiset.filter_cons_of_pos (p := fun v => v ∉ W) _ hq,
    Multiset.filter_cons_of_pos (p := fun v => v ∉ W) _ hg]
  congr 2
  rw [Multiset.filter_eq_nil]
  intro v hv; simpa using hY v hv

/-- The three forms of Theorem 3.5. -/
def Forms (W Z Z' : Multiset α) : Prop :=
  (∃ a, a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0 ≤ W ∧ Z = W - (a ::ₘ a ::ₘ a ::ₘ 0) + {a + a + a} ∧
      Z' = W - (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + ((a + a) ::ₘ (a + a) ::ₘ 0)) ∨
  (∃ a b, a ≠ b ∧ a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0 ≤ W ∧
      Z = W - (a ::ₘ a ::ₘ b ::ₘ 0) + {a + a + b} ∧
      Z' = W - (a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0) + ((a + a) ::ₘ (a + b) ::ₘ 0)) ∨
  (∃ a, a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0 ≤ W ∧
      Z = W - (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + {a + a + a + a} ∧
      Z' = W - (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + ((a + a + a) ::ₘ (a + a) ::ₘ 0))

theorem mcnt_le_two {e f : α} {U : Multiset α} (hU : ∀ u ∈ U, u ∈ W) :
    mcnt W (e ::ₘ f ::ₘ U) ≤ 2 := by
  rw [mcnt_cons, mcnt_cons, mcnt_zero_of hU]; split_ifs <;> omega

theorem wpart_of_mcnt_two {e f : α} {U : Multiset α} (hU : ∀ u ∈ U, u ∈ W)
    (h : mcnt W (e ::ₘ f ::ₘ U) = 2) : (e ::ₘ f ::ₘ U).filter (· ∈ W) = U := by
  rw [mcnt_cons, mcnt_cons, mcnt_zero_of hU] at h
  have he : e ∉ W := by intro he; simp [he] at h; split_ifs at h <;> omega
  have hf : f ∉ W := by intro hf; simp [hf] at h; split_ifs at h <;> omega
  rw [wpart_cons_not _ he, wpart_cons_not _ hf, wpart_all hU]

theorem cancel_pair {a b c d : α} {Y : Multiset α} (h : a ::ₘ b ::ₘ Y = c ::ₘ d ::ₘ Y) :
    a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0 := by
  have e : ∀ a b : α, a ::ₘ b ::ₘ Y = (a ::ₘ b ::ₘ 0) + Y := by intros; simp
  rw [e, e] at h
  exact add_right_cancel h

include ℓ hℓ hW hy hsf in
/-- **Theorem 3.5, `|T| ≥ 4`.** -/
theorem caseB4 {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z')
    (hLC' : ∀ K : GInt W y, K ⋖ Z' → K ⋖ Z) (hZ'2 : 2 ≤ mcnt W Z'.val) {x : α}
    {U T : Multiset α} (hZ : Z.val = x ::ₘ U) (hU : ∀ u ∈ U, u ∈ W) (hWT : W = T + U)
    (hT : T.sum = x) (h4 : 4 ≤ T.card) : Forms W Z.val Z'.val := by
  have hall := allEq ℓ hℓ hW hy hsf hLC hZ'2 hZ hU hWT hT h4
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
  have hTa : T = Multiset.replicate T.card a :=
    Multiset.eq_replicate_card.mpr (fun b hb => hall b hb a ha)
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 4 := ⟨T.card - 4, by omega⟩
  have hTe : T = a ::ₘ a ::ₘ a ::ₘ a ::ₘ Multiset.replicate m a := by
    rw [hTa, hm]; simp [Multiset.replicate_succ]
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨hPs, hPm⟩ := rep_simple Z.val hZ hWT hT
  have haW : a ∈ W := by rw [hWT]; exact Multiset.mem_add.mpr (Or.inl ha)
  obtain ⟨c₁, c₂, Y, hc₁, hc₂, hY, hq, -, hZ₁, hY₁⟩ :=
    B1 ℓ hℓ hW hy hsf hLC hZ'2 hZ hU hWT hT h3 ha
  set R := Multiset.replicate m a
  have hG : T.erase a = a ::ₘ a ::ₘ a ::ₘ R := by rw [hTe, Multiset.erase_cons_head]
  rw [hG] at hZ₁
  -- a representation of `Z'`
  have hP' : ∀ g₁ g₂ : Multiset α, g₁ + g₂ = a ::ₘ a ::ₘ a ::ₘ R →
      ((g₁ + g₂) ::ₘ (c₁ ::ₘ c₂ ::ₘ 0) ::ₘ Y.map ({·})).sum = W ∧
      ((g₁ + g₂) ::ₘ (c₁ ::ₘ c₂ ::ₘ 0) ::ₘ Y.map ({·})).map Multiset.sum = Z'.val := by
    intro g₁ g₂ hg
    rw [hg]
    constructor
    · have : (c₁ ::ₘ c₂ ::ₘ 0) + Y = a ::ₘ U := by rw [← hY₁]; simp
      rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_singleton, ← add_assoc,
        add_assoc (a ::ₘ a ::ₘ a ::ₘ R), this, hWT, hTe]
      simp
    · rw [hZ₁]; simp [Multiset.map_map, Multiset.cons_swap]
  have subW : ∀ B : Multiset α, B ≤ T → 2 ≤ B.card → B.sum ∉ W := fun B hB h2 =>
    sub_not_mem hy hsf Z hPs hPm (Multiset.mem_cons_self _ _) hB h2
  -- splitting one `a` off `a^{k-1}`
  obtain ⟨K, hK, hKZ'⟩ := split_elem ℓ hℓ hW Z' (g₁ := {a}) (g₂ := a ::ₘ a ::ₘ R)
    (P₀ := (c₁ ::ₘ c₂ ::ₘ 0) ::ₘ Y.map ({·})) (hP' _ _ (by simp)).1 (hP' _ _ (by simp)).2
    (by simp) (by simp)
  have hYs : (Y.map ({·})).map Multiset.sum = Y := by simp [Multiset.map_map]
  have hq' : (c₁ ::ₘ c₂ ::ₘ 0).sum ∉ W := by simpa using hq
  have hK2 : K.val = a ::ₘ (a ::ₘ a ::ₘ R).sum ::ₘ (c₁ ::ₘ c₂ ::ₘ 0).sum ::ₘ Y := by
    rw [hK, Multiset.map_cons, hYs, Multiset.sum_singleton]
  have hs1 : (a ::ₘ a ::ₘ R).sum ∉ W :=
    subW _ (by rw [hTe]; exact (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _))
      (by simp)
  obtain ⟨e, f, -, hKe⟩ := cov_simple ℓ hℓ hy hsf hZ hU (hLC' K hKZ')
  have m2 : mcnt W K.val = 2 := by
    rw [hK2, mcnt_cons, mcnt_cons, mcnt_cons, mcnt_zero_of hY, if_pos haW, if_neg hs1, if_neg hq']
  have hUY : U = a ::ₘ Y := by
    have e1 := wpart_of_mcnt_two hU (hKe ▸ m2)
    rw [← hKe, hK2, wpart_cons_mem _ haW, wpart_cons_not _ hs1, wpart_cons_not _ hq',
      wpart_all hY] at e1
    exact e1.symm
  have hc : c₁ = a ∧ c₂ = a := by
    have := cancel_pair (hY₁.trans (by rw [hUY]))
    rcases pr_eq_pr.mp this with h | ⟨h1, h2⟩
    · exact h
    · exact ⟨h1, h2⟩
  have hc1 := hc.1.symm
  have hc2 := hc.2.symm
  subst hc1
  subst hc2
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · -- `T = a^4`
    have hR : R = 0 := by simp [R, hm0]
    rw [hR] at hTe hZ₁
    right; right
    refine ⟨a, ?_, ?_, ?_⟩
    · have : W = (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + Y := by rw [hWT, hTe, hUY]; simp
      rw [this]; exact Multiset.le_add_right _ _
    · have : W - (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) = a ::ₘ Y := by
        rw [hWT, hTe, hUY, add_tsub_cancel_left]
      rw [this, hZ, hUY, ← hT, hTe, add_comm, Multiset.singleton_add]
      simp [add_assoc]
    · have : W - (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) = Y := by
        have e : W = (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + Y := by rw [hWT, hTe, hUY]; simp
        rw [e, add_tsub_cancel_left]
      rw [this, hZ₁]
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, add_assoc]
      rw [Multiset.cons_swap, add_comm Y, Multiset.cons_add, Multiset.cons_add, zero_add]
  · -- `|T| ≥ 5` is impossible
    exfalso
    obtain ⟨K₂, hK₂, hK₂Z'⟩ := split_elem ℓ hℓ hW Z' (g₁ := a ::ₘ a ::ₘ 0) (g₂ := a ::ₘ R)
      (P₀ := (a ::ₘ a ::ₘ 0) ::ₘ Y.map ({·})) (hP' _ _ (by simp)).1 (hP' _ _ (by simp)).2
      (by simp) (by simp)
    have hs3 : (a ::ₘ R).sum ∉ W :=
      subW _ (by
        rw [hTe]
        exact (Multiset.le_cons_self _ _).trans ((Multiset.le_cons_self _ _).trans
          (Multiset.le_cons_self _ _)))
        (by
          have hc : (a ::ₘ R).card = m + 1 := by simp [R]
          omega)
    have m3 : mcnt W K₂.val = 3 := by
      rw [hK₂, Multiset.map_cons, hYs, mcnt_cons, mcnt_cons, mcnt_cons, mcnt_zero_of hY,
        if_neg hq', if_neg hs3]
    obtain ⟨e, f, -, hKe⟩ := cov_simple ℓ hℓ hy hsf hZ hU (hLC' K₂ hK₂Z')
    have := mcnt_le_two (e := e) (f := f) hU
    rw [← hKe, m3] at this
    omega

theorem erase_sum_of {T : Multiset α} {w s' : α} (hw : w ∈ T) (h : T.sum = s' + w) :
    (T.erase w).sum = s' :=
  add_right_cancel ((erase_sum hw).trans h)

theorem nfilter_all {U : Multiset α} (hU : ∀ u ∈ U, u ∈ W) : U.filter (· ∉ W) = 0 := by
  rw [Multiset.filter_eq_nil]; intro v hv; simpa using hU v hv

theorem nfilter_cons_mem {a : α} (M : Multiset α) (h : a ∈ W) :
    (a ::ₘ M).filter (· ∉ W) = M.filter (· ∉ W) :=
  Multiset.filter_cons_of_neg (p := fun v => v ∉ W) _ (by simpa using h)

theorem nfilter_cons_not {a : α} (M : Multiset α) (h : a ∉ W) :
    (a ::ₘ M).filter (· ∉ W) = a ::ₘ M.filter (· ∉ W) :=
  Multiset.filter_cons_of_pos (p := fun v => v ∉ W) _ h

include ℓ hℓ hW hy hsf in
/-- **Theorem 3.5, `|T| = 3`.** -/
theorem caseB3 {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z')
    (hLC' : ∀ K : GInt W y, K ⋖ Z' → K ⋖ Z) (hZ'2 : 2 ≤ mcnt W Z'.val) {x : α}
    {U T : Multiset α} (hZ : Z.val = x ::ₘ U) (hU : ∀ u ∈ U, u ∈ W) (hWT : W = T + U)
    (hT : T.sum = x) (h3 : T.card = 3) : Forms W Z.val Z'.val := by
  have h3' : 3 ≤ T.card := by omega
  have Sform : ∀ w ∈ T, ∃ q, Z'.val.filter (· ∉ W) = q ::ₘ (T.erase w).sum ::ₘ 0 := by
    intro w hw
    obtain ⟨c₁, c₂, Y, -, -, hY, hq, hg, hZ₁, -⟩ :=
      B1 ℓ hℓ hW hy hsf hLC hZ'2 hZ hU hWT hT h3' hw
    exact ⟨c₁ + c₂, by rw [hZ₁]; exact filter_not_two hq hg hY⟩
  -- two elements of `T` are equal
  obtain ⟨a, b, hTab⟩ : ∃ a b, T = a ::ₘ a ::ₘ b ::ₘ 0 := by
    obtain ⟨t₁, h1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
    obtain ⟨T₁, rfl⟩ := Multiset.exists_cons_of_mem h1
    obtain ⟨t₂, h2⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by rw [Multiset.card_cons] at h3; omega : 0 < T₁.card)
    obtain ⟨T₂, rfl⟩ := Multiset.exists_cons_of_mem h2
    obtain ⟨t₃, h3'⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by rw [Multiset.card_cons, Multiset.card_cons] at h3; omega : 0 < T₂.card)
    obtain ⟨T₃, rfl⟩ := Multiset.exists_cons_of_mem h3'
    have hT₃ : T₃ = 0 := by
      rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons] at h3
      exact Multiset.card_eq_zero.mp (by omega)
    subst hT₃
    by_cases h12 : t₁ = t₂
    · exact ⟨t₁, t₃, by rw [h12]⟩
    by_cases h13 : t₁ = t₃
    · exact ⟨t₁, t₂, by rw [h13, Multiset.cons_swap t₂ t₃]⟩
    by_cases h23 : t₂ = t₃
    · exact ⟨t₂, t₁, by rw [h23, Multiset.cons_swap t₁ t₃, Multiset.cons_swap t₁ t₃]⟩
    exfalso
    set T := t₁ ::ₘ t₂ ::ₘ t₃ ::ₘ 0
    have m1 : t₁ ∈ T := by simp [T]
    have m2 : t₂ ∈ T := by simp [T]
    have m3 : t₃ ∈ T := by simp [T]
    have e1 : (T.erase t₁).sum = t₂ + t₃ := erase_sum_of m1 (by simp [T]; abel)
    have e2 : (T.erase t₂).sum = t₁ + t₃ := erase_sum_of m2 (by simp [T]; abel)
    have e3 : (T.erase t₃).sum = t₁ + t₂ := erase_sum_of m3 (by simp [T]; abel)
    obtain ⟨q₁, hq₁⟩ := Sform t₁ m1
    obtain ⟨q₂, hq₂⟩ := Sform t₂ m2
    obtain ⟨q₃, hq₃⟩ := Sform t₃ m3
    rw [e1] at hq₁
    rw [e2] at hq₂
    rw [e3] at hq₃
    have i2 : t₁ + t₃ ∈ q₁ ::ₘ (t₂ + t₃) ::ₘ 0 := by rw [← hq₁, hq₂]; simp
    have i3 : t₁ + t₂ ∈ q₁ ::ₘ (t₂ + t₃) ::ₘ 0 := by rw [← hq₁, hq₃]; simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at i2 i3
    rcases i2 with i2 | i2
    · rcases i3 with i3 | i3
      · exact h23 (add_left_cancel (i3.trans i2.symm))
      · exact h13 (add_right_cancel (i3.trans (add_comm t₂ t₃)))
    · exact h12 (add_right_cancel i2)
  subst hTab
  have haT : a ∈ a ::ₘ a ::ₘ b ::ₘ 0 := by simp
  have hbT : b ∈ a ::ₘ a ::ₘ b ::ₘ 0 := by simp
  have haW : a ∈ W := by rw [hWT]; exact Multiset.mem_add.mpr (Or.inl haT)
  have hbW : b ∈ W := by rw [hWT]; exact Multiset.mem_add.mpr (Or.inl hbT)
  have eb : ((a ::ₘ a ::ₘ b ::ₘ 0).erase b).sum = a + a := erase_sum_of hbT (by simp; abel)
  have ea : ((a ::ₘ a ::ₘ b ::ₘ 0).erase a).sum = a + b := by simp
  obtain ⟨c₁, c₂, Y, hc₁, hc₂, hY, hq, hg, hZ₁, hY₁⟩ :=
    B1 ℓ hℓ hW hy hsf hLC hZ'2 hZ hU hWT hT h3' hbT
  rw [eb] at hZ₁ hg
  have hS := filter_not_two hq hg hY
  rw [← hZ₁] at hS
  have hab_in : a + b ∈ (c₁ + c₂) ::ₘ (a + a) ::ₘ 0 := by
    obtain ⟨q, hq'⟩ := Sform a haT
    rw [← hS, hq', ea]; simp
  -- the representation `{aa, c₁c₂, Y}` of `Z'`
  have hYs : (Y.map ({·})).map Multiset.sum = Y := by simp [Multiset.map_map]
  have hq' : (c₁ ::ₘ c₂ ::ₘ 0).sum ∉ W := by simpa using hq
  obtain ⟨K, hK, hKZ'⟩ := split_elem ℓ hℓ hW Z' (g₁ := {a}) (g₂ := {a})
    (P₀ := (c₁ ::ₘ c₂ ::ₘ 0) ::ₘ Y.map ({·}))
    (by
      have : (c₁ ::ₘ c₂ ::ₘ 0) + Y = b ::ₘ U := by rw [← hY₁]; simp
      rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_singleton, ← add_assoc,
        add_assoc _ (c₁ ::ₘ c₂ ::ₘ 0) Y, this, hWT]
      simp [Multiset.cons_swap b a])
    (by rw [hZ₁]; simp [Multiset.map_map, Multiset.cons_swap])
    (by simp) (by simp)
  have hK2 : K.val = a ::ₘ a ::ₘ (c₁ ::ₘ c₂ ::ₘ 0).sum ::ₘ Y := by
    rw [hK, Multiset.map_cons, hYs, Multiset.sum_singleton]
  obtain ⟨e, f, hef, hKe⟩ := cov_simple ℓ hℓ hy hsf hZ hU (hLC' K hKZ')
  have hwK : a ::ₘ a ::ₘ Y = (e ::ₘ f ::ₘ U).filter (· ∈ W) := by
    rw [← hKe, hK2, wpart_cons_mem _ haW, wpart_cons_mem _ haW, wpart_cons_not _ hq',
      wpart_all hY]
  have hsK : (c₁ ::ₘ c₂ ::ₘ 0).sum ::ₘ 0 = (e ::ₘ f ::ₘ U).filter (· ∉ W) := by
    rw [← hKe, hK2, nfilter_cons_mem _ haW, nfilter_cons_mem _ haW, nfilter_cons_not _ hq',
      nfilter_all hY]
  have key : ∃ f', (c₁ ::ₘ c₂ ::ₘ 0).sum + f' = x ∧ a ::ₘ a ::ₘ Y = f' ::ₘ U := by
    by_cases he : e ∈ W
    · by_cases hf : f ∈ W
      · rw [nfilter_cons_mem _ he, nfilter_cons_mem _ hf, nfilter_all hU] at hsK
        simp at hsK
      · rw [nfilter_cons_mem _ he, nfilter_cons_not _ hf, nfilter_all hU] at hsK
        rw [wpart_cons_mem _ he, wpart_cons_not _ hf, wpart_all hU] at hwK
        have : (c₁ ::ₘ c₂ ::ₘ 0).sum = f := by simpa using hsK
        exact ⟨e, by rw [this, add_comm, hef], hwK⟩
    · by_cases hf : f ∈ W
      · rw [nfilter_cons_not _ he, nfilter_cons_mem _ hf, nfilter_all hU] at hsK
        rw [wpart_cons_not _ he, wpart_cons_mem _ hf, wpart_all hU] at hwK
        have : (c₁ ::ₘ c₂ ::ₘ 0).sum = e := by simpa using hsK
        exact ⟨f, by rw [this, hef], hwK⟩
      · rw [nfilter_cons_not _ he, nfilter_cons_not _ hf, nfilter_all hU] at hsK
        have := congrArg Multiset.card hsK
        simp at this
  obtain ⟨f', hf'x, hf'U⟩ := key
  have hx : x = a + a + b := by rw [← hT]; simp [add_assoc]
  have hcs : (c₁ ::ₘ c₂ ::ₘ 0).sum = c₁ + c₂ := by simp
  rw [hcs] at hf'x
  by_cases hab : a = b
  · -- `T = aaa`
    subst hab
    by_cases hfa : f' = a
    · rw [hfa] at hf'U
      have hUY : U = a ::ₘ Y := ((Multiset.cons_inj_right _).mp hf'U).symm
      have hc : c₁ + c₂ = a + a := by
        have := cancel_pair (hY₁.trans (by rw [hUY]))
        have := congrArg Multiset.sum this
        simpa using this
      left
      refine ⟨a, ?_, ?_, ?_⟩
      · have : W = (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + Y := by rw [hWT, hUY]; simp
        rw [this]; exact Multiset.le_add_right _ _
      · have : W - (a ::ₘ a ::ₘ a ::ₘ 0) = a ::ₘ Y := by rw [hWT, hUY, add_tsub_cancel_left]
        rw [this, hZ, hUY, hx, add_comm (a ::ₘ Y), Multiset.singleton_add]
      · have : W - (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) = Y := by
          have e : W = (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) + Y := by rw [hWT, hUY]; simp
          rw [e, add_tsub_cancel_left]
        rw [this, hZ₁, hc, add_comm Y, Multiset.cons_add, Multiset.cons_add, zero_add]
    · exfalso
      have hfY : f' ∈ Y := by
        have : f' ∈ a ::ₘ a ::ₘ Y := by rw [hf'U]; exact Multiset.mem_cons_self _ _
        simp only [Multiset.mem_cons] at this
        rcases this with h | h | h
        · exact absurd h hfa
        · exact absurd h hfa
        · exact h
      obtain ⟨Y₁, rfl⟩ := Multiset.exists_cons_of_mem hfY
      have hU1 : U = a ::ₘ a ::ₘ Y₁ := by
        have : f' ::ₘ (a ::ₘ a ::ₘ Y₁) = f' ::ₘ U := by
          rw [← hf'U, Multiset.cons_swap a f', Multiset.cons_swap a f']
        exact ((Multiset.cons_inj_right _).mp this).symm
      have h4 : c₁ ::ₘ c₂ ::ₘ f' ::ₘ Y₁ = a ::ₘ a ::ₘ a ::ₘ Y₁ := by rw [hY₁, hU1]
      have h5 : c₁ ::ₘ c₂ ::ₘ f' ::ₘ 0 = a ::ₘ a ::ₘ a ::ₘ 0 := by
        have e : ∀ p q r : α, p ::ₘ q ::ₘ r ::ₘ Y₁ = (p ::ₘ q ::ₘ r ::ₘ 0) + Y₁ := by
          intros; simp
        rw [e, e] at h4
        exact add_right_cancel h4
      have : f' ∈ a ::ₘ a ::ₘ a ::ₘ 0 := by rw [← h5]; simp
      simp at this
      exact hfa this
  · -- `T = aab`, `a ≠ b`
    have hc : c₁ + c₂ = a + b := by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hab_in
      rcases hab_in with h | h
      · exact h.symm
      · exact absurd (add_left_cancel h).symm hab
    have hfa : f' = a := by
      rw [hc, hx] at hf'x
      have : (a + b) + f' = (a + b) + a := by rw [hf'x]; abel
      exact add_left_cancel this
    rw [hfa] at hf'U
    have hUY : U = a ::ₘ Y := ((Multiset.cons_inj_right _).mp hf'U).symm
    right; left
    refine ⟨a, b, hab, ?_, ?_, ?_⟩
    · have : W = (a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0) + Y := by
        rw [hWT, hUY]; simp only [Multiset.cons_add, zero_add]
        rw [Multiset.cons_swap b a]
      rw [this]; exact Multiset.le_add_right _ _
    · have : W - (a ::ₘ a ::ₘ b ::ₘ 0) = a ::ₘ Y := by rw [hWT, hUY, add_tsub_cancel_left]
      rw [this, hZ, hUY, hx, add_comm (a ::ₘ Y), Multiset.singleton_add]
    · have : W - (a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0) = Y := by
        have e : W = (a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0) + Y := by
          rw [hWT, hUY]; simp only [Multiset.cons_add, zero_add]
          rw [Multiset.cons_swap b a]
        rw [e, add_tsub_cancel_left]
      rw [this, hZ₁, hc, add_comm Y, Multiset.cons_add, Multiset.cons_add, zero_add,
        Multiset.cons_swap]

include ℓ hℓ hW hy hsf in
theorem caseB {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z')
    (hLC' : ∀ K : GInt W y, K ⋖ Z' → K ⋖ Z) (h1 : mcnt W Z.val = 1) (hZ'2 : 2 ≤ mcnt W Z'.val)
    (hr : 2 ≤ W.card - Z.val.card) : Forms W Z.val Z'.val := by
  obtain ⟨x, U, T, hZ, -, hU, hWT, hT, -⟩ := simple_dec hW hy hsf Z h1
  have h3 := rank_simple hZ hWT hr
  rcases Nat.lt_or_ge T.card 4 with h | h
  · exact caseB3 ℓ hℓ hW hy hsf hLC hLC' hZ'2 hZ hU hWT hT (by omega)
  · exact caseB4 ℓ hℓ hW hy hsf hLC hLC' hZ'2 hZ hU hWT hT h

include ℓ hℓ hW hy hsf in
/-- **Theorem 3.5.** Two different elements of rank at least two of a sum-free interval with
the same lower covers are, up to order, `⟨aaa⟩, [aa, aa]`, `⟨aab⟩, [aa, ab]` (`a ≠ b`) or
`⟨aaaa⟩, [aaa, aa]`. -/
theorem same_lc (htf : ∀ a b : α, 3 • a = 3 • b → a = b) (Z Z' : GInt W y) (hne : Z ≠ Z')
    (hr : 2 ≤ W.card - Z.val.card) (hr' : 2 ≤ W.card - Z'.val.card) (hEq : LC Z = LC Z') :
    Forms W Z.val Z'.val ∨ Forms W Z'.val Z.val := by
  have hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z' := fun K h => by
    have : K ∈ LC Z := h
    rw [hEq] at this; exact this
  have hLC' : ∀ K : GInt W y, K ⋖ Z' → K ⋖ Z := fun K h => by
    have : K ∈ LC Z' := h
    rw [← hEq] at this; exact this
  have m0 : mcnt W Z.val ≠ 0 := by
    intro h; have := rank_zero hW hy hsf Z h; rw [this] at hr; omega
  have m0' : mcnt W Z'.val ≠ 0 := by
    intro h; have := rank_zero hW hy hsf Z' h; rw [this] at hr'; omega
  by_cases h1 : mcnt W Z.val = 1
  · by_cases h1' : mcnt W Z'.val = 1
    · exact absurd (caseA ℓ hℓ hW hy hsf hLC hLC' h1 h1' hr hr') hne
    · exact Or.inl (caseB ℓ hℓ hW hy hsf hLC hLC' h1 (by omega) hr)
  · by_cases h1' : mcnt W Z'.val = 1
    · exact Or.inr (caseB ℓ hℓ hW hy hsf hLC' hLC h1' (by omega) hr')
    · exact absurd hEq (lc_ne ℓ hℓ hW hy hsf htf Z Z' (by unfold NonSimple; unfold mcnt at h1 m0; omega)
        (by unfold NonSimple; unfold mcnt at h1' m0'; omega) hne)

end same

end OMA.S_oeis_a369713.Gen

#print axioms OMA.S_oeis_a369713.Gen.same_lc
