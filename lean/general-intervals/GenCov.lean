import GenProd

/-!
# Lower covers in general intervals

Tools for Section 3: representations of elements, lower covers as splittings of one entry
(`covby_cases`, `covby_of`), splitting a block of a representation (`split_elem`), and the
consequences of sum-freeness (`big_not_mem`, `merged_block`, `merge_not_mem`).
-/

namespace OMA.S_oeis_a369713.Gen

theorem mem_msum {γ : Type*} {S : Multiset (Multiset γ)} {x : γ} :
    x ∈ S.sum ↔ ∃ s ∈ S, x ∈ s := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih => simp [ih]

theorem card_sum_le {γ : Type*} {Q : Multiset (Multiset γ)} (h : ∀ B ∈ Q, B.card ≤ 1) :
    Q.sum.card ≤ Q.card := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons B Q ih =>
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
    have := h B (Multiset.mem_cons_self _ _)
    have := ih (fun C hC => h C (Multiset.mem_cons_of_mem hC))
    omega

section cov

variable {α : Type*} [AddCancelCommMonoid α] {W y : Multiset α}

theorem pos_of_ne (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) {v : α} (h : v ≠ 0) : 0 < ℓ v :=
  Nat.pos_of_ne_zero (fun h0 => h (hℓ v h0))

theorem add_ne_zero_l (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) {a b : α} (ha : a ≠ 0) :
    a + b ≠ 0 := by
  intro h
  have h1 := congrArg ℓ h
  rw [map_add, map_zero] at h1
  have := pos_of_ne ℓ hℓ ha
  omega

theorem sum_ne_zero_of (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) {B : Multiset α} (hB : B ≠ 0)
    (h0 : ∀ x ∈ B, x ≠ 0) : B.sum ≠ 0 := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hB
  obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.sum_cons]
  exact add_ne_zero_l ℓ hℓ (h0 x hx)

theorem card_lt_of_lt {Z Z' : GInt W y} (h : Z < Z') : Z'.val.card < Z.val.card := by
  have := vrefines_card h.le Z'.2.1
  rcases lt_or_eq_of_le this.1 with h1 | h1
  · exact h1
  · exact absurd (Subtype.ext (this.2 h1)) h.ne

theorem covby_of {K Z : GInt W y} (hle : K ≤ Z) (hc : K.val.card = Z.val.card + 1) : K ⋖ Z := by
  refine ⟨lt_of_le_of_ne hle (fun h => by rw [h] at hc; omega), fun J h1 h2 => ?_⟩
  have := card_lt_of_lt h1
  have := card_lt_of_lt h2
  omega

theorem merge_le (b₁ b₂ : α) (X : Multiset α) :
    VRefines (b₁ ::ₘ b₂ ::ₘ X) ((b₁ + b₂) ::ₘ X) := by
  refine ⟨(b₁ ::ₘ b₂ ::ₘ 0) ::ₘ X.map ({·}), ?_, ?_⟩
  · simp [Multiset.sum_map_singleton]
  · simp [Multiset.map_map]

/-- **Lower covers split one entry.** -/
theorem covby_cases (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) {K Z : GInt W y} (h : K ⋖ Z) :
    ∃ b₁ b₂ X, K.val = b₁ ::ₘ b₂ ::ₘ X ∧ Z.val = (b₁ + b₂) ::ₘ X := by
  obtain ⟨Q, hQ, hQZ⟩ := h.lt.le
  have hQ0 : ∀ B ∈ Q, B ≠ 0 := by
    rintro B hB rfl
    exact Z.2.1 (by rw [← hQZ]; exact Multiset.mem_map.mpr ⟨0, hB, Multiset.sum_zero⟩)
  have hbig : ∃ B ∈ Q, 2 ≤ B.card := by
    by_contra hn
    push_neg at hn
    have h1 := card_sum_le (fun B hB => Nat.lt_succ_iff.mp (hn B hB))
    have h2 := (card_le_of_blocks hQ0)
    have := h2.2 (le_antisymm h2.1 h1)
    exact h.lt.ne (Subtype.ext (by rw [← hQ, ← hQZ, this]))
  obtain ⟨B, hB, hB2⟩ := hbig
  obtain ⟨Q', rfl⟩ := Multiset.exists_cons_of_mem hB
  obtain ⟨b₁, B₁, rfl⟩ : ∃ b₁ B₁, B = b₁ ::ₘ B₁ := by
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B.card)
    obtain ⟨B₁, rfl⟩ := Multiset.exists_cons_of_mem hb
    exact ⟨b, B₁, rfl⟩
  obtain ⟨b₂, B', rfl⟩ : ∃ b₂ B', B₁ = b₂ ::ₘ B' := by
    rw [Multiset.card_cons] at hB2
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B₁.card)
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hb
    exact ⟨b, B', rfl⟩
  have hK : K.val = b₁ ::ₘ b₂ ::ₘ (B' + Q'.sum) := by
    rw [← hQ]; simp
  have hb₁ : b₁ ≠ 0 := fun h0 => K.2.1 (by rw [hK, h0]; exact Multiset.mem_cons_self _ _)
  let J : GInt W y := ⟨(b₁ + b₂) ::ₘ (B' + Q'.sum), by
      rw [Multiset.mem_cons]; rintro (h0 | h0)
      · exact add_ne_zero_l ℓ hℓ hb₁ h0.symm
      · exact K.2.1 (by rw [hK]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h0)),
    vrefines_trans K.2.2.1 (hK ▸ merge_le b₁ b₂ _), by
      refine vrefines_trans ?_ Z.2.2.2
      refine ⟨((b₁ + b₂) ::ₘ B') ::ₘ Q', by simp, ?_⟩
      rw [← hQZ]; simp [add_assoc]⟩
  have hKJ : K ≤ J := by
    show VRefines K.val J.val
    rw [hK]; exact merge_le b₁ b₂ _
  have hJZ : J ≤ Z := by
    show VRefines J.val Z.val
    refine ⟨((b₁ + b₂) ::ₘ B') ::ₘ Q', by simp [J], ?_⟩
    rw [← hQZ]; simp [add_assoc]
  have hKJ' : K < J := lt_of_le_of_ne hKJ (fun e => by
    have := congrArg (fun T : GInt W y => T.val.card) e
    simp only [hK, J, Multiset.card_cons] at this; omega)
  have hJ : J = Z := by
    by_contra hne
    exact h.2 hKJ' (lt_of_le_of_ne hJZ hne)
  exact ⟨b₁, b₂, B' + Q'.sum, hK, by rw [← hJ]⟩

/-- **Splitting a block of a representation gives a lower cover.** -/
theorem split_elem (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) (hW : 0 ∉ W) (Z : GInt W y)
    {g₁ g₂ : Multiset α} {P₀ : Multiset (Multiset α)} (hP : ((g₁ + g₂) ::ₘ P₀).sum = W)
    (hPZ : ((g₁ + g₂) ::ₘ P₀).map Multiset.sum = Z.val) (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) :
    ∃ K : GInt W y, K.val = g₁.sum ::ₘ g₂.sum ::ₘ P₀.map Multiset.sum ∧ K ⋖ Z := by
  have hmem : ∀ x, x ∈ g₁ + g₂ → x ≠ 0 := by
    intro x hx h0
    apply hW
    rw [← hP, ← h0, Multiset.sum_cons]
    exact Multiset.mem_add.mpr (Or.inl hx)
  have n₁ : g₁.sum ≠ 0 := sum_ne_zero_of ℓ hℓ h₁
    (fun x hx => hmem x (Multiset.mem_add.mpr (Or.inl hx)))
  have n₂ : g₂.sum ≠ 0 := sum_ne_zero_of ℓ hℓ h₂
    (fun x hx => hmem x (Multiset.mem_add.mpr (Or.inr hx)))
  have hZ : Z.val = (g₁.sum + g₂.sum) ::ₘ P₀.map Multiset.sum := by
    rw [← hPZ]; simp
  have hle : VRefines (g₁.sum ::ₘ g₂.sum ::ₘ P₀.map Multiset.sum) Z.val := by
    rw [hZ]; exact merge_le _ _ _
  let K : GInt W y := ⟨g₁.sum ::ₘ g₂.sum ::ₘ P₀.map Multiset.sum, by
      simp only [Multiset.mem_cons]
      rintro (h0 | h0 | h0)
      · exact n₁ h0.symm
      · exact n₂ h0.symm
      · exact Z.2.1 (by rw [hZ]; exact Multiset.mem_cons_of_mem h0),
    ⟨g₁ ::ₘ g₂ ::ₘ P₀, by rw [← hP]; simp [add_assoc], by simp⟩,
    vrefines_trans hle Z.2.2.2⟩
  exact ⟨K, rfl, covby_of hle (by simp [K, hZ])⟩

variable (W y) in
/-- The realization of `y` obtained from a representation of an element. -/
theorem real_of_rep (hy : 0 ∉ y) (Z : GInt W y) {P : Multiset (Multiset α)} (hP : P.sum = W)
    (hPZ : P.map Multiset.sum = Z.val) {B : Multiset α} (hB : B ∈ P) :
    ∃ R, IsReal W y R ∧ ∃ C ∈ R, B ≤ C := by
  obtain ⟨Q, hQ, hQy⟩ := Z.2.2.2
  rw [← hPZ] at hQ
  obtain ⟨PP, hPP, hPPQ⟩ := lift_nested hQ
  refine ⟨PP.map Multiset.sum, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro C hC h0
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hC
    apply hy
    rw [← hQy, ← hPPQ, Multiset.map_map]
    refine Multiset.mem_map.mpr ⟨b, hb, ?_⟩
    simp only [Function.comp_apply]
    rw [← sum_sum_eq, h0, Multiset.sum_zero]
  · rw [← sum_sum_eq, hPP, hP]
  · rw [← hQy, ← hPPQ, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl (fun b _ => by simp [sum_sum_eq])
  · rw [← hPP] at hB
    obtain ⟨b, hb, hBb⟩ := mem_msum.mp hB
    exact ⟨b.sum, Multiset.mem_map_of_mem _ hb, Multiset.le_sum_of_mem hBb⟩

/-- **Lemma 2.5.** A block with at least two elements has a sum outside `W`. -/
theorem big_not_mem (hsf : SumFree W y) (hy : 0 ∉ y) (Z : GInt W y)
    {P : Multiset (Multiset α)} (hP : P.sum = W) (hPZ : P.map Multiset.sum = Z.val)
    {B : Multiset α} (hB : B ∈ P) (h2 : 2 ≤ B.card) : B.sum ∉ W :=
  hsf B ⟨h2, real_of_rep W y hy Z hP hPZ hB⟩

/-- A merged entry is the sum of a block with at least two elements. -/
theorem merged_block (Z : GInt W y) {P : Multiset (Multiset α)} (hP : P.sum = W)
    (hPZ : P.map Multiset.sum = Z.val) {x : α} (hx : x ∈ Z.val) (hxW : x ∉ W) :
    ∃ B P₀, P = B ::ₘ P₀ ∧ B.sum = x ∧ 2 ≤ B.card := by
  rw [← hPZ] at hx
  obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨P₀, rfl⟩ := Multiset.exists_cons_of_mem hB
  refine ⟨B, P₀, rfl, rfl, ?_⟩
  by_contra hc
  push_neg at hc
  interval_cases h : B.card
  · have hB0 := Multiset.card_eq_zero.mp h
    subst hB0
    exact Z.2.1 (by rw [← hPZ]; exact Multiset.mem_map.mpr ⟨0, Multiset.mem_cons_self _ _, rfl⟩)
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp h
    apply hxW
    rw [← hP, Multiset.sum_cons, Multiset.sum_singleton]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self b))

/-- **The sum of two merged entries is merged.** -/
theorem merge_not_mem (hsf : SumFree W y) (hy : 0 ∉ y) {K Z : GInt W y} {b₁ b₂ : α}
    {X : Multiset α} (hK : K.val = b₁ ::ₘ b₂ ::ₘ X) (hZ : Z.val = (b₁ + b₂) ::ₘ X) :
    b₁ + b₂ ∉ W := by
  obtain ⟨P, hP, hPK⟩ := K.2.2.1
  rw [hK, ← Multiset.singleton_add] at hPK
  obtain ⟨P₁, P₂, rfl, e1, e2⟩ := map_eq_add_lift hPK
  obtain ⟨B₁, rfl, hB₁⟩ := Multiset.map_eq_singleton.mp e1
  rw [← Multiset.singleton_add] at e2
  obtain ⟨P₃, P₄, rfl, e3, e4⟩ := map_eq_add_lift e2
  obtain ⟨B₂, rfl, hB₂⟩ := Multiset.map_eq_singleton.mp e3
  have n₁ : B₁ ≠ 0 := by
    rintro rfl
    exact K.2.1 (by rw [hK, ← hB₁, Multiset.sum_zero]; exact Multiset.mem_cons_self _ _)
  have n₂ : B₂ ≠ 0 := by
    rintro rfl
    exact K.2.1 (by
      rw [hK, ← hB₂, Multiset.sum_zero]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have c2 : 2 ≤ (B₁ + B₂).card := by
    rw [Multiset.card_add]
    have := Multiset.card_pos.mpr n₁
    have := Multiset.card_pos.mpr n₂
    omega
  have := big_not_mem hsf hy Z (P := (B₁ + B₂) ::ₘ P₄) (by rw [← hP]; simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_singleton]; abel)
    (by rw [hZ, ← e4, ← hB₁, ← hB₂]; simp) (Multiset.mem_cons_self _ _) c2
  rwa [Multiset.sum_add, hB₁, hB₂] at this

end cov

end OMA.S_oeis_a369713.Gen
