import GenCov

/-!
# Theorem 3.3: non-simple elements are determined by their lower covers

Values: a cancellative additive commutative monoid with an additive `ℓ : α →+ ℕ` vanishing only
at `0` and with `3 • a = 3 • b → a = b`; `0 ∉ W`, `0 ∉ y`, and `(W, y)` is sum-free.
The proof follows the paper (steps 1–5); merged entries are the entries outside `W`
(Lemma 2.5).
-/

namespace OMA.S_oeis_a369713.Gen

section lc

variable {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] {W y : Multiset α}

/-! ### Multisets of two elements -/

theorem add_eq_self_zero {a b : α} (h : a + b = a) : b = 0 :=
  add_left_cancel (h.trans (add_zero a).symm)

theorem add_eq_self_zero' {a b : α} (h : a + b = b) : a = 0 :=
  add_right_cancel (h.trans (zero_add b).symm)

theorem pr_eq_pr {a b c d : α} :
    a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0 ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    rw [Multiset.cons_eq_cons] at h
    rcases h with ⟨h1, h2⟩ | ⟨-, cs, h2, h3⟩
    · left
      refine ⟨h1, ?_⟩
      have := congrArg (fun m => b ∈ m) h2
      simpa using this
    · right
      have hc : cs = 0 := by
        have := congrArg Multiset.card h2
        simp only [Multiset.card_cons, Multiset.card_zero] at this
        exact Multiset.card_eq_zero.mp (by omega)
      subst hc
      have e2 : b = c := by simpa using congrArg (fun m => b ∈ m) h2
      have e3 : d = a := by simpa using congrArg (fun m => d ∈ m) h3
      exact ⟨e3.symm, e2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.cons_swap _ _ _

theorem pair_of_mem {x a b : α} (h : x ∈ a ::ₘ b ::ₘ 0) :
    ∃ e, a ::ₘ b ::ₘ 0 = x ::ₘ e ::ₘ 0 ∧ a + b = x + e := by
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨b, rfl, rfl⟩
  · exact ⟨a, Multiset.cons_swap _ _ _, add_comm _ _⟩

theorem le_of_add_eq_disj {p q r t : Multiset α} (h : p + q = r + t) (hd : ∀ x ∈ p, x ∉ t) :
    p ≤ r := by
  rw [Multiset.le_iff_count]
  intro x
  have e := congrArg (Multiset.count x) h
  simp only [Multiset.count_add] at e
  by_cases hx : x ∈ p
  · have := Multiset.count_eq_zero.mpr (hd x hx); omega
  · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _

theorem mem_of_add_eq_disj {p q r t : Multiset α} (h : p + q = r + t) {x : α} (hx : x ∈ p)
    (ht : x ∉ t) : x ∈ r := by
  have e := congrArg (Multiset.count x) h
  simp only [Multiset.count_add] at e
  have h1 := Multiset.count_pos.mpr hx
  have h2 := Multiset.count_eq_zero.mpr ht
  exact Multiset.count_pos.mp (by omega)

theorem pair_eq_of {p q p' q' Z₀ Z₀' : Multiset α} (h1 : p + Z₀ = p' + Z₀')
    (h2 : q + Z₀ = q' + Z₀') (d1 : ∀ x ∈ p, x ∉ p') (d2 : ∀ x ∈ q, x ∉ q') : p = q := by
  ext x
  have e1 := congrArg (Multiset.count x) h1
  have e2 := congrArg (Multiset.count x) h2
  simp only [Multiset.count_add] at e1 e2
  have a1 : Multiset.count x p = 0 ∨ Multiset.count x p' = 0 := by
    by_cases hx : x ∈ p
    · exact Or.inr (Multiset.count_eq_zero.mpr (d1 x hx))
    · exact Or.inl (Multiset.count_eq_zero.mpr hx)
  have a2 : Multiset.count x q = 0 ∨ Multiset.count x q' = 0 := by
    by_cases hx : x ∈ q
    · exact Or.inr (Multiset.count_eq_zero.mpr (d2 x hx))
    · exact Or.inl (Multiset.count_eq_zero.mpr hx)
  omega

/-- Pairs from two splittings with different remainders have no common element. -/
theorem disj_of {c d c' d' : α} {Z₀ Z₀' : Multiset α} (h : c ::ₘ d ::ₘ Z₀ = c' ::ₘ d' ::ₘ Z₀')
    (hs : c + d = c' + d') (hne : Z₀ ≠ Z₀') : ∀ x ∈ c ::ₘ d ::ₘ 0, x ∉ c' ::ₘ d' ::ₘ 0 := by
  have key : ∀ {a b : α}, a + b = c' + d' → a ::ₘ b ::ₘ Z₀ = c' ::ₘ d' ::ₘ Z₀' →
      a ≠ c' ∧ a ≠ d' := by
    intro a b hab h'
    constructor
    · rintro rfl
      have hb : b = d' := add_left_cancel hab
      subst hb
      exact hne ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h'))
    · rintro rfl
      have hb : b = c' := add_left_cancel (hab.trans (add_comm _ _))
      subst hb
      rw [Multiset.cons_swap] at h'
      exact hne ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h'))
  intro x hx hx'
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx hx'
  have k1 := key hs h
  have k2 := key ((add_comm d c).trans hs) (by rw [Multiset.cons_swap]; exact h)
  rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
  · exact k1.1 rfl
  · exact k1.2 rfl
  · exact k2.1 rfl
  · exact k2.2 rfl

/-! ### Counting an entry in lower covers -/

theorem count_cov {K Z : GInt W y} {b₁ b₂ : α} {X : Multiset α} (hK : K.val = b₁ ::ₘ b₂ ::ₘ X)
    (hZ : Z.val = (b₁ + b₂) ::ₘ X) (s : α) :
    (b₁ + b₂ = s → Multiset.count s K.val + 1 = Multiset.count s Z.val) ∧
    (b₁ + b₂ ≠ s → Multiset.count s Z.val ≤ Multiset.count s K.val) := by
  have n1 : b₁ ≠ 0 := fun h => K.2.1 (by rw [hK, h]; exact Multiset.mem_cons_self _ _)
  have n2 : b₂ ≠ 0 := fun h => K.2.1 (by
    rw [hK, h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  constructor
  · intro hs
    have h1 : b₁ ≠ s := by rintro rfl; exact n2 (add_eq_self_zero hs)
    have h2 : b₂ ≠ s := by rintro rfl; exact n1 (add_eq_self_zero' hs)
    rw [hK, hZ, hs, Multiset.count_cons_of_ne (Ne.symm h1), Multiset.count_cons_of_ne (Ne.symm h2),
      Multiset.count_cons_self]
  · intro hs
    rw [hK, hZ, Multiset.count_cons_of_ne (Ne.symm hs)]
    exact Multiset.count_le_of_le s ((Multiset.le_cons_self X b₂).trans (Multiset.le_cons_self _ b₁))

variable (ℓ : α →+ ℕ) (hℓ : ∀ v, ℓ v = 0 → v = 0) (hW : 0 ∉ W) (hy : 0 ∉ y)
  (hsf : SumFree W y)

include hℓ hW in
/-- A merged entry can be split. -/
theorem split_merged (Z : GInt W y) {x : α} (hx : x ∈ Z.val) (hxW : x ∉ W) :
    ∃ Z₀ c d, Z.val = x ::ₘ Z₀ ∧ c + d = x ∧ ∃ K : GInt W y, K.val = c ::ₘ d ::ₘ Z₀ ∧ K ⋖ Z := by
  obtain ⟨P, hP, hPZ⟩ := Z.2.2.1
  obtain ⟨B, P₀, rfl, hBx, hB2⟩ := merged_block Z hP hPZ hx hxW
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B.card)
  obtain ⟨B₁, rfl⟩ := Multiset.exists_cons_of_mem he
  have hB₁ : B₁ ≠ 0 := by
    rintro rfl; simp at hB2
  have e1 : ({e} + B₁) = e ::ₘ B₁ := Multiset.singleton_add _ _
  obtain ⟨K, hK, hKZ⟩ := split_elem ℓ hℓ hW Z (g₁ := {e}) (g₂ := B₁) (P₀ := P₀)
    (by rw [e1]; exact hP) (by rw [e1]; exact hPZ) (Multiset.singleton_ne_zero e) hB₁
  refine ⟨P₀.map Multiset.sum, e, B₁.sum, ?_, ?_, K, ?_, hKZ⟩
  · rw [← hPZ, Multiset.map_cons, hBx]
  · rw [← hBx, Multiset.sum_cons]
  · rw [hK, Multiset.sum_singleton]

include hℓ hW hy hsf in
/-- **Step 1.** -/
theorem step1 {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z') (hZ : NonSimple Z)
    {s : α} (hs : s ∈ Z.val) (hsW : s ∉ W) :
    ∃ t ∈ Z'.val, t ∉ W ∧ ℓ s ≤ ℓ t ∧ (s ∈ Z'.val ∨ ℓ s < ℓ t) := by
  have hsS : s ∈ Z.val.filter (· ∉ W) := Multiset.mem_filter.mpr ⟨hs, hsW⟩
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hsS
  have hc := hZ
  unfold NonSimple at hc
  rw [hS', Multiset.card_cons] at hc
  obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S'.card)
  obtain ⟨S'', rfl⟩ := Multiset.exists_cons_of_mem hu
  have hle : s ::ₘ u ::ₘ S'' ≤ Z.val := hS' ▸ Multiset.filter_le _ _
  have huS : u ∈ Z.val.filter (· ∉ W) := by
    rw [hS']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  obtain ⟨huZ, huW⟩ := Multiset.mem_filter.mp huS
  obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hle
  obtain ⟨Z₀, c, d, hZ₀, -, K, hK, hKZ⟩ := split_merged ℓ hℓ hW Z huZ huW
  have hsZ₀ : s ∈ Z₀ := by
    have e : u ::ₘ Z₀ = u ::ₘ (s ::ₘ (S'' + rest)) := by
      rw [← hZ₀, hrest, Multiset.cons_add, Multiset.cons_add, Multiset.cons_swap]
    rw [(Multiset.cons_inj_right _).mp e]
    exact Multiset.mem_cons_self _ _
  have hsK : s ∈ K.val := by
    rw [hK]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsZ₀)
  obtain ⟨b₁, b₂, X, hK', hZ'⟩ := covby_cases ℓ hℓ (hLC K hKZ)
  have n1 : b₁ ≠ 0 := fun h => K.2.1 (by rw [hK', h]; exact Multiset.mem_cons_self _ _)
  have n2 : b₂ ≠ 0 := fun h => K.2.1 (by
    rw [hK', h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have tW := merge_not_mem hsf hy hK' hZ'
  have tZ : b₁ + b₂ ∈ Z'.val := by rw [hZ']; exact Multiset.mem_cons_self _ _
  rw [hK'] at hsK
  simp only [Multiset.mem_cons] at hsK
  rcases hsK with rfl | rfl | hX
  · have := pos_of_ne ℓ hℓ n2
    refine ⟨s + b₂, tZ, tW, ?_, Or.inr ?_⟩ <;> rw [map_add] <;> omega
  · have := pos_of_ne ℓ hℓ n1
    refine ⟨b₁ + s, tZ, tW, ?_, Or.inr ?_⟩ <;> rw [map_add] <;> omega
  · have : s ∈ Z'.val := by rw [hZ']; exact Multiset.mem_cons_of_mem hX
    exact ⟨s, this, hsW, le_rfl, Or.inl this⟩

include hℓ hW in
/-- **Step 2** (one inequality). -/
theorem step2 {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z') {s : α}
    (hs : s ∈ Z.val) (hsW : s ∉ W) : Multiset.count s Z'.val ≤ Multiset.count s Z.val := by
  obtain ⟨Z₀, c, d, hZ₀, hcd, K, hK, hKZ⟩ := split_merged ℓ hℓ hW Z hs hsW
  have e1 := (count_cov hK (by rw [hZ₀, hcd]) s).1 hcd
  obtain ⟨b₁, b₂, X, hK', hZ'⟩ := covby_cases ℓ hℓ (hLC K hKZ)
  have c2 := count_cov hK' hZ' s
  by_cases hb : b₁ + b₂ = s
  · have := c2.1 hb; omega
  · have := c2.2 hb; omega

include hℓ in
/-- **Step 3**: lower covers of `Z` that split `s` are lower covers of `Z'` that split `s`. -/
theorem uniq {Z Z' : GInt W y} (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z') {s : α}
    (hcount : Multiset.count s Z.val = Multiset.count s Z'.val) {Z₀ Z₀' : Multiset α}
    (hZ₀ : Z.val = s ::ₘ Z₀) (hZ₀' : Z'.val = s ::ₘ Z₀') {c d : α} (hcd : c + d = s)
    {K : GInt W y} (hK : K.val = c ::ₘ d ::ₘ Z₀) (hKZ : K ⋖ Z) :
    ∃ c' d', c' + d' = s ∧ c ::ₘ d ::ₘ Z₀ = c' ::ₘ d' ::ₘ Z₀' := by
  have e1 := (count_cov hK (by rw [hZ₀, hcd]) s).1 hcd
  obtain ⟨b₁, b₂, X, hK', hZ'⟩ := covby_cases ℓ hℓ (hLC K hKZ)
  have c2 := count_cov hK' hZ' s
  by_cases hb : b₁ + b₂ = s
  · refine ⟨b₁, b₂, hb, ?_⟩
    rw [← hK, hK']
    have : X = Z₀' := by
      rw [hZ₀', hb] at hZ'; exact ((Multiset.cons_inj_right _).mp hZ').symm
    rw [this]
  · have := c2.2 hb; omega

/-! ### The shape of a group whose splittings all give one pair -/

/-- A pair `{a, b}` of elements of `W`, or `{w, 2w}` with `2w ∉ W`. -/
def PairType (W : Multiset α) (p : Multiset α) : Prop :=
  (∀ x ∈ p, x ∈ W) ∨ ∃ w, w ∈ W ∧ w + w ∉ W ∧ p = w ::ₘ (w + w) ::ₘ 0

include hℓ hW hy hsf in
theorem group_shape (Z : GInt W y) {B : Multiset α} {P₀ : Multiset (Multiset α)}
    (hP : (B ::ₘ P₀).sum = W) (hPZ : (B ::ₘ P₀).map Multiset.sum = Z.val) (hB2 : 2 ≤ B.card)
    {p : Multiset α}
    (U : ∀ g₁ g₂ : Multiset α, g₁ ≠ 0 → g₂ ≠ 0 → g₁ + g₂ = B → g₁.sum ::ₘ g₂.sum ::ₘ 0 = p) :
    B = p ∨ ∃ w, w ∈ W ∧ w + w ∉ W ∧ p = w ::ₘ (w + w) ::ₘ 0 := by
  have hBW : ∀ x ∈ B, x ∈ W := fun x hx => by
    rw [← hP, Multiset.sum_cons]; exact Multiset.mem_add.mpr (Or.inl hx)
  have hne : ∀ x ∈ B, x ≠ 0 := fun x hx h0 => hW (h0 ▸ hBW x hx)
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B.card)
  obtain ⟨B₁, rfl⟩ := Multiset.exists_cons_of_mem he
  have hB₁ : B₁ ≠ 0 := by rintro rfl; simp at hB2
  have hp : p = e ::ₘ B₁.sum ::ₘ 0 := by
    rw [← U {e} B₁ (Multiset.singleton_ne_zero e) hB₁ (Multiset.singleton_add _ _),
      Multiset.sum_singleton]
  have hc1 : 1 ≤ B₁.card := Multiset.card_pos.mpr hB₁
  rcases Nat.lt_or_ge B₁.card 2 with hc | hc
  · left
    obtain ⟨f, rfl⟩ := Multiset.card_eq_one.mp (by omega : B₁.card = 1)
    rw [hp, Multiset.sum_singleton]; rfl
  · right
    have all : ∀ x ∈ B₁, x = e := by
      intro x hx
      obtain ⟨h, rfl⟩ := Multiset.exists_cons_of_mem hx
      have hh : h ≠ 0 := by rintro rfl; simp at hc
      have := U {x} (e ::ₘ h) (Multiset.singleton_ne_zero x) (Multiset.cons_ne_zero)
        (by rw [Multiset.singleton_add, Multiset.cons_swap])
      rw [hp, Multiset.sum_singleton, pr_eq_pr] at this
      rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exfalso
        rw [Multiset.sum_cons] at h2
        exact sum_ne_zero_of ℓ hℓ hh (fun z hz => hne z (by simp [hz]))
          (add_eq_self_zero h2)
    obtain ⟨x₁, hx₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < B₁.card)
    obtain ⟨B₂, rfl⟩ := Multiset.exists_cons_of_mem hx₁
    have hx1e := (all x₁ (Multiset.mem_cons_self _ _)).symm
    subst hx1e
    obtain ⟨x₂, hx₂⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by rw [Multiset.card_cons] at hc; omega : 0 < B₂.card)
    obtain ⟨B₃, rfl⟩ := Multiset.exists_cons_of_mem hx₂
    have hx2e := (all x₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).symm
    subst hx2e
    have heW : e ∈ W := hBW e (Multiset.mem_cons_self _ _)
    have he0 : e ≠ 0 := fun h0 => hW (h0 ▸ heW)
    by_cases hB₃ : B₃ = 0
    · subst hB₃
      refine ⟨e, heW, ?_, ?_⟩
      · obtain ⟨K, hK, -⟩ := split_elem ℓ hℓ hW Z (g₁ := e ::ₘ e ::ₘ 0) (g₂ := {e})
          (P₀ := P₀) (by rw [← hP]; simp) (by rw [← hPZ]; simp) (by simp) (by simp)
        have := big_not_mem hsf hy K (P := (e ::ₘ e ::ₘ 0) ::ₘ {e} ::ₘ P₀)
          (by rw [← hP]; simp) (by rw [hK]; simp) (Multiset.mem_cons_self _ _) (by simp)
        simpa using this
      · rw [hp]; simp
    · exfalso
      obtain ⟨x₃, hx₃⟩ := Multiset.exists_mem_of_ne_zero hB₃
      obtain ⟨B₄, rfl⟩ := Multiset.exists_cons_of_mem hx₃
      have hx3e := (all x₃ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
        (Multiset.mem_cons_self _ _)))).symm
      subst hx3e
      have := U (e ::ₘ e ::ₘ 0) (e ::ₘ e ::ₘ B₄) (by simp) (by simp) (by simp)
      rw [hp, pr_eq_pr] at this
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at this
      rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact he0 (add_eq_self_zero h1)
      · have h2 : e + (e + B₄.sum) = e := (add_left_cancel h1).symm
        exact add_ne_zero_l ℓ hℓ he0 (add_eq_self_zero h2)

/-! ### Step 4 -/

theorem three_nsmul' (a : α) : 3 • a = a + (a + a) := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul, add_assoc]

theorem pair_add (a b : α) : a ::ₘ b ::ₘ 0 = {a} + {b} := by simp

include hℓ hW hy hsf in
theorem step4 (htf : ∀ a b : α, 3 • a = 3 • b → a = b) {Z Z' : GInt W y}
    (hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z') {s c d c' d' : α} (hcd : c + d = s)
    (hcd' : c' + d' = s) (E : Z.val + (c ::ₘ d ::ₘ 0) = Z'.val + (c' ::ₘ d' ::ₘ 0))
    (hd : ∀ x ∈ c ::ₘ d ::ₘ 0, x ∉ c' ::ₘ d' ::ₘ 0) (T : PairType W (c ::ₘ d ::ₘ 0))
    (T' : PairType W (c' ::ₘ d' ::ₘ 0)) {u : α} (hu : u ∈ Z.val) (huW : u ∉ W) : u = s := by
  by_contra hus
  obtain ⟨Zu, u₁, u₂, hZu, hu12, K, hK, hKZ⟩ := split_merged ℓ hℓ hW Z hu huW
  have n1 : u₁ ≠ 0 := fun h => K.2.1 (by rw [hK, h]; exact Multiset.mem_cons_self _ _)
  have n2 : u₂ ≠ 0 := fun h => K.2.1 (by
    rw [hK, h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  obtain ⟨b₁, b₂, X, hK', hZ'⟩ := covby_cases ℓ hℓ (hLC K hKZ)
  have bW := merge_not_mem hsf hy hK' hZ'
  have hX : {b₁} + ({b₂} + X) = {u₁} + ({u₂} + Zu) := by
    simp only [Multiset.singleton_add]; rw [← hK', hK]
  simp only [pair_add] at E hd T T'
  have F0 : ({u} + ((({c} + {d}) + ({b₁} + {b₂})))) + Zu =
      ({b₁ + b₂} + (({u₁} + {u₂}) + ({c'} + {d'}))) + Zu := by
    calc ({u} + ((({c} + {d}) + ({b₁} + {b₂})))) + Zu
        = (({u} + Zu) + ({c} + {d})) + ({b₁} + {b₂}) := by abel
      _ = (Z.val + ({c} + {d})) + ({b₁} + {b₂}) := by rw [hZu, Multiset.singleton_add]
      _ = (Z'.val + ({c'} + {d'})) + ({b₁} + {b₂}) := by rw [E]
      _ = ({b₁ + b₂} + ({c'} + {d'})) + ({b₁} + ({b₂} + X)) := by
          rw [hZ', ← Multiset.singleton_add]; abel
      _ = ({b₁ + b₂} + ({c'} + {d'})) + ({u₁} + ({u₂} + Zu)) := by rw [hX]
      _ = _ := by abel
  have F := add_right_cancel F0
  have huR : u ∈ ({b₁ + b₂} : Multiset α) + (({u₁} + {u₂}) + ({c'} + {d'})) := by
    rw [← F]; simp
  simp only [Multiset.mem_add, Multiset.mem_singleton] at huR
  rcases huR with hb | (h1 | h2) | hu'
  · -- `u = b₁ + b₂`
    rw [hb] at F
    have F' := add_left_cancel F
    have hle := le_of_add_eq_disj F' hd
    have heq : {c} + {d} = {u₁} + {u₂} :=
      Multiset.eq_of_le_of_card_le hle (by simp)
    apply hus
    have := congrArg Multiset.sum heq
    simp only [Multiset.sum_add, Multiset.sum_singleton] at this
    rw [← hu12, ← hcd, this]
  · subst h1; exact n2 (add_eq_self_zero hu12)
  · subst h2; exact n1 (add_eq_self_zero' hu12)
  · have hu'' : u ∈ ({c'} : Multiset α) + {d'} := by rcases hu' with h | h <;> simp [h]
    rcases T' with hT' | ⟨w', hw'W, hww', hpw'⟩
    · exact huW (hT' u hu'')
    have hpw2 : ({c'} : Multiset α) + {d'} = {w'} + {w' + w'} := by simpa only [pair_add] using hpw'
    have hu2 : u = w' + w' := by
      have := hu''
      rw [hpw2] at this
      simp only [Multiset.mem_add, Multiset.mem_singleton] at this
      rcases this with rfl | h
      · exact absurd hw'W huW
      · exact h
    have hw'0 : w' ≠ 0 := fun h0 => hW (h0 ▸ hw'W)
    have hs' : s = w' + (w' + w') := by
      have := congrArg Multiset.sum hpw2
      simp only [Multiset.sum_add, Multiset.sum_singleton] at this
      rw [← hcd', this]
    rw [hpw2, hu2] at F
    have F1 : (({c} : Multiset α) + {d}) + ({b₁} + {b₂}) = ({b₁ + b₂} + ({u₁} + {u₂})) + {w'} := by
      apply add_left_cancel (a := ({w' + w'} : Multiset α))
      rw [F]; abel
    have hw'p : w' ∉ ({c} : Multiset α) + {d} := fun h => hd w' h
      (by rw [hpw2]; simp)
    have hw'b : w' ∈ ({b₁} : Multiset α) + {b₂} := by
      have : w' ∈ (({c} : Multiset α) + {d}) + ({b₁} + {b₂}) := by rw [F1]; simp
      rcases Multiset.mem_add.mp this with h | h
      · exact absurd h hw'p
      · exact h
    obtain ⟨β, hβ, hβs⟩ := pair_of_mem (by rw [pair_add]; exact hw'b : w' ∈ b₁ ::ₘ b₂ ::ₘ 0)
    rw [pair_add, pair_add] at hβ
    rw [hβ, hβs] at F1
    have F2 : (({c} : Multiset α) + {d}) + {β} = {w' + β} + ({u₁} + {u₂}) := by
      apply add_left_cancel (a := ({w'} : Multiset α))
      calc {w'} + (({c} + {d}) + {β}) = ({c} + {d}) + ({w'} + {β}) := by abel
        _ = _ := F1
        _ = _ := by abel
    have hβR : β ∈ ({w' + β} : Multiset α) + ({u₁} + {u₂}) := by rw [← F2]; simp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hβR
    rcases hβR with h | hβu
    · exact hw'0 (add_eq_self_zero' h.symm)
    obtain ⟨γ, hγ, hγs⟩ := pair_of_mem
      (by simpa [Multiset.mem_add] using hβu : β ∈ u₁ ::ₘ u₂ ::ₘ 0)
    rw [pair_add, pair_add] at hγ
    rw [hγ] at F2
    have F3 : ({c} : Multiset α) + {d} = {w' + β} + {γ} := by
      apply add_right_cancel (b := ({β} : Multiset α))
      rw [F2]; abel
    have hbW : w' + β ∉ W := by rw [← hβs]; exact bW
    rcases T with hT | ⟨w, hwW, hww, hpw⟩
    · exact hbW (hT _ (by rw [F3]; simp))
    rw [pair_add] at hpw
    rw [hpw, ← pair_add, ← pair_add, pr_eq_pr] at F3
    rcases F3 with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hbW (h1 ▸ hwW)
    have hs : s = w + (w + w) := by
      have := congrArg Multiset.sum hpw
      simp only [Multiset.sum_add, Multiset.sum_singleton] at this
      rw [← hcd, this]
    have hww' : w = w' := htf w w' (by rw [three_nsmul', three_nsmul', ← hs, ← hs'])
    subst hww'
    exact hd w (by rw [hpw]; simp) (by rw [hpw2]; simp)

/-! ### Step 5 -/

theorem content {P : Multiset (Multiset α)} {p : Multiset α} (hp2 : p.card = 2)
    (h : ∀ B ∈ P, B.card = 1 ∨ B = p) :
    P.sum = P.count p • p + (P.filter (· ≠ p)).map Multiset.sum ∧
    P.map Multiset.sum = P.count p • {p.sum} + (P.filter (· ≠ p)).map Multiset.sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    have ih' := ih (fun C hC => h C (Multiset.mem_cons_of_mem hC))
    rcases h B (Multiset.mem_cons_self _ _) with h1 | rfl
    · have hBp : B ≠ p := fun e => by rw [e] at h1; omega
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp h1
      rw [Multiset.count_cons_of_ne hBp.symm, Multiset.filter_cons_of_pos (p := fun x => x ≠ p) _ hBp]
      simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_singleton]
      rw [ih'.1, ih'.2]
      constructor
      · rw [← Multiset.singleton_add]; abel
      · rw [← Multiset.singleton_add, ← Multiset.singleton_add]; abel
    · rw [Multiset.count_cons_self, Multiset.filter_cons_of_neg (p := fun x => x ≠ B) _ (by simp)]
      simp only [Multiset.sum_cons, Multiset.map_cons]
      rw [ih'.1, ih'.2, succ_nsmul, succ_nsmul]
      constructor
      · abel
      · rw [← Multiset.singleton_add]; abel

include hW in
theorem step5 (Z : GInt W y) {s c d : α} (hsW : s ∉ W) (hcd : c + d = s)
    {P : Multiset (Multiset α)} (hP : P.sum = W) (hPZ : P.map Multiset.sum = Z.val)
    (hall : ∀ B ∈ P, B.card = 1 ∨ B = c ::ₘ d ::ₘ 0) :
    ∃ L, W = Multiset.count s Z.val • (c ::ₘ d ::ₘ 0) + L ∧
      Z.val = Multiset.count s Z.val • {s} + L := by
  obtain ⟨h1, h2⟩ := content (by simp) hall
  set L := (P.filter (· ≠ c ::ₘ d ::ₘ 0)).map Multiset.sum
  have hsum : (c ::ₘ d ::ₘ 0).sum = s := by simp [hcd]
  rw [hsum] at h2
  have hLW : L ≤ W := by rw [← hP, h1]; exact le_add_self
  have hsL : Multiset.count s L = 0 :=
    Multiset.count_eq_zero.mpr (fun h => hsW (Multiset.mem_of_le hLW h))
  have hk : Multiset.count s Z.val = P.count (c ::ₘ d ::ₘ 0) := by
    rw [← hPZ, h2, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self, hsL]
    simp
  refine ⟨L, ?_, ?_⟩
  · rw [hk, ← hP, h1]
  · rw [hk, ← hPZ, h2]

theorem final {p p' L L' : Multiset α} {k : ℕ} (hk : 2 ≤ k) (h1 : k • p + L = k • p' + L')
    (h2 : L + p = L' + p') : p = p' := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h3 : j • p + (L + p) = j • p' + (L' + p') := by
    rw [succ_nsmul, succ_nsmul] at h1
    calc j • p + (L + p) = j • p + p + L := by abel
      _ = j • p' + p' + L' := h1
      _ = j • p' + (L' + p') := by abel
  rw [h2] at h3
  have h4 := add_right_cancel h3
  ext x
  have := congrArg (Multiset.count x) h4
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-! ### The theorem -/

include hℓ hW hy hsf in
theorem side_props (Z : GInt W y) {s c d : α} {Z₀ : Multiset α} (hZ₀ : Z.val = s ::ₘ Z₀)
    (U₀ : ∀ e f, e + f = s → ∀ K : GInt W y, K.val = e ::ₘ f ::ₘ Z₀ → K ⋖ Z →
      e ::ₘ f ::ₘ 0 = c ::ₘ d ::ₘ 0)
    {P : Multiset (Multiset α)} (hP : P.sum = W) (hPZ : P.map Multiset.sum = Z.val)
    {B : Multiset α} (hB : B ∈ P) (hBs : B.sum = s) (hB2 : 2 ≤ B.card) :
    B = c ::ₘ d ::ₘ 0 ∨ ∃ w, w ∈ W ∧ w + w ∉ W ∧ c ::ₘ d ::ₘ 0 = w ::ₘ (w + w) ::ₘ 0 := by
  obtain ⟨P₀, rfl⟩ := Multiset.exists_cons_of_mem hB
  have hP₀ : P₀.map Multiset.sum = Z₀ := by
    rw [Multiset.map_cons, hBs, hZ₀] at hPZ
    exact (Multiset.cons_inj_right _).mp hPZ
  refine group_shape ℓ hℓ hW hy hsf Z hP hPZ hB2 ?_
  intro g₁ g₂ h₁ h₂ hg
  obtain ⟨K, hK, hKZ⟩ := split_elem ℓ hℓ hW Z (g₁ := g₁) (g₂ := g₂) (P₀ := P₀)
    (by rw [hg]; exact hP) (by rw [hg]; exact hPZ) h₁ h₂
  exact U₀ _ _ (by rw [← Multiset.sum_add, hg, hBs]) K (by rw [hK, hP₀]) hKZ

theorem cons_two_add (a b x : α) (X : Multiset α) :
    (x ::ₘ X) + (a ::ₘ b ::ₘ 0) = x ::ₘ a ::ₘ b ::ₘ X := by
  simp only [← Multiset.singleton_add]; abel

include hℓ hW hy hsf in
/-- **Theorem 3.3.** Distinct non-simple elements of a sum-free interval have different sets
of lower covers. -/
theorem lc_ne (htf : ∀ a b : α, 3 • a = 3 • b → a = b) (Z Z' : GInt W y) (hZ : NonSimple Z)
    (hZ' : NonSimple Z') (hne : Z ≠ Z') : LC Z ≠ LC Z' := by
  intro hEq
  have hLC : ∀ K : GInt W y, K ⋖ Z → K ⋖ Z' := fun K h => by
    have : K ∈ LC Z := h
    rw [hEq] at this; exact this
  have hLC' : ∀ K : GInt W y, K ⋖ Z' → K ⋖ Z := fun K h => by
    have : K ∈ LC Z' := h
    rw [← hEq] at this; exact this
  -- a merged value with maximal `ℓ`
  have hne0 : ∀ T : GInt W y, NonSimple T → (T.val.filter (· ∉ W)).toFinset.Nonempty := by
    intro T hT
    apply Multiset.toFinset_nonempty.mpr
    intro h0
    unfold NonSimple at hT
    rw [h0] at hT
    simp at hT
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_max_image _ ℓ (hne0 Z hZ)
  obtain ⟨s', hsS', hmax'⟩ := Finset.exists_max_image _ ℓ (hne0 Z' hZ')
  rw [Multiset.mem_toFinset, Multiset.mem_filter] at hsS hsS'
  obtain ⟨hs, hsW⟩ := hsS
  obtain ⟨hs', hs'W⟩ := hsS'
  obtain ⟨t, ht, htW, hst, hor⟩ := step1 ℓ hℓ hW hy hsf hLC hZ hs hsW
  obtain ⟨t₂, ht₂, ht₂W, hst₂, -⟩ := step1 ℓ hℓ hW hy hsf hLC' hZ' hs' hs'W
  have l1 : ℓ t ≤ ℓ s' := hmax' t (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ht, htW⟩))
  have l2 : ℓ t₂ ≤ ℓ s :=
    hmax t₂ (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ht₂, ht₂W⟩))
  have hsZ' : s ∈ Z'.val := hor.resolve_right (by omega)
  -- step 2
  have hcnt : Multiset.count s Z.val = Multiset.count s Z'.val :=
    le_antisymm (step2 ℓ hℓ hW hLC' hsZ' hsW) (step2 ℓ hℓ hW hLC hs hsW)
  obtain ⟨Z₀, hZ₀⟩ := Multiset.exists_cons_of_mem hs
  obtain ⟨Z₀', hZ₀'⟩ := Multiset.exists_cons_of_mem hsZ'
  have hZne : Z₀ ≠ Z₀' := fun e => hne (Subtype.ext (by rw [hZ₀, hZ₀', e]))
  -- step 3
  obtain ⟨Z₁, c, d, hZ₁, hcd, K, hK, hKZ⟩ := split_merged ℓ hℓ hW Z hs hsW
  have hZ₁₀ : Z₀ = Z₁ := by rw [hZ₀] at hZ₁; exact (Multiset.cons_inj_right _).mp hZ₁
  subst hZ₁₀
  obtain ⟨c', d', hcd', hE0⟩ := uniq ℓ hℓ hLC hcnt hZ₀ hZ₀' hcd hK hKZ
  have hd := disj_of hE0 (hcd.trans hcd'.symm) hZne
  have hd' := disj_of hE0.symm (hcd'.trans hcd.symm) hZne.symm
  have ca : ∀ (a b : α) (X : Multiset α), (a ::ₘ b ::ₘ 0) + X = a ::ₘ b ::ₘ X := by
    intros; simp
  have U₀ : ∀ e f, e + f = s → ∀ K : GInt W y, K.val = e ::ₘ f ::ₘ Z₀ → K ⋖ Z →
      e ::ₘ f ::ₘ 0 = c ::ₘ d ::ₘ 0 := by
    intro e f hef K hK hKZ
    obtain ⟨e', f', hef', hE⟩ := uniq ℓ hℓ hLC hcnt hZ₀ hZ₀' hef hK hKZ
    have hd2 := disj_of hE (hef.trans hef'.symm) hZne
    exact (pair_eq_of (by rw [ca, ca]; exact hE0) (by rw [ca, ca]; exact hE) hd hd2).symm
  have U₀' : ∀ e f, e + f = s → ∀ K : GInt W y, K.val = e ::ₘ f ::ₘ Z₀' → K ⋖ Z' →
      e ::ₘ f ::ₘ 0 = c' ::ₘ d' ::ₘ 0 := by
    intro e f hef K hK hKZ
    obtain ⟨e', f', hef', hE⟩ := uniq ℓ hℓ hLC' hcnt.symm hZ₀' hZ₀ hef hK hKZ
    have hd2 := disj_of hE (hef.trans hef'.symm) hZne.symm
    exact (pair_eq_of (by rw [ca, ca]; exact hE0.symm) (by rw [ca, ca]; exact hE) hd' hd2).symm
  -- the pair types
  have ptype : ∀ (T : GInt W y) (Y : Multiset α) (a b : α), T.val = s ::ₘ Y → s ∈ T.val →
      (∀ e f, e + f = s → ∀ K : GInt W y, K.val = e ::ₘ f ::ₘ Y → K ⋖ T →
        e ::ₘ f ::ₘ 0 = a ::ₘ b ::ₘ 0) → PairType W (a ::ₘ b ::ₘ 0) := by
    intro T Y a b hY hsT U
    obtain ⟨P, hP, hPT⟩ := T.2.2.1
    obtain ⟨B, P₀, rfl, hBs, hB2⟩ := merged_block T hP hPT hsT hsW
    rcases side_props ℓ hℓ hW hy hsf T hY U hP hPT (Multiset.mem_cons_self _ _) hBs hB2 with
      h | ⟨w, hw, hww, hpw⟩
    · left
      intro x hx
      rw [← h] at hx
      rw [← hP, Multiset.sum_cons]; exact Multiset.mem_add.mpr (Or.inl hx)
    · exact Or.inr ⟨w, hw, hww, hpw⟩
  have T := ptype Z Z₀ c d hZ₀ hs U₀
  have T' := ptype Z' Z₀' c' d' hZ₀' hsZ' U₀'
  have E : Z.val + (c ::ₘ d ::ₘ 0) = Z'.val + (c' ::ₘ d' ::ₘ 0) := by
    rw [hZ₀, hZ₀', cons_two_add, cons_two_add, hE0]
  -- step 4
  have all : ∀ u ∈ Z.val, u ∉ W → u = s := fun u hu huW =>
    step4 ℓ hℓ hW hy hsf htf hLC hcd hcd' E hd T T' hu huW
  have all' : ∀ u ∈ Z'.val, u ∉ W → u = s := fun u hu huW =>
    step4 ℓ hℓ hW hy hsf htf hLC' hcd' hcd E.symm hd' T' T hu huW
  -- the pairs consist of elements of `W`
  have inW : ∀ (a b a' b' : α) (T₁ T₂ : GInt W y), a + b = s →
      T₁.val + (a ::ₘ b ::ₘ 0) = T₂.val + (a' ::ₘ b' ::ₘ 0) →
      (∀ x ∈ a ::ₘ b ::ₘ 0, x ∉ a' ::ₘ b' ::ₘ 0) → PairType W (a ::ₘ b ::ₘ 0) →
      (∀ u ∈ T₂.val, u ∉ W → u = s) → ∀ x ∈ a ::ₘ b ::ₘ 0, x ∈ W := by
    intro a b a' b' T₁ T₂ hab hE hdd hT hall x hx
    rcases hT with h | ⟨w, hw, hww, hpw⟩
    · exact h x hx
    exfalso
    have hm : w + w ∈ a ::ₘ b ::ₘ 0 := by rw [hpw]; simp
    have h2 : w + w ∈ T₂.val :=
      mem_of_add_eq_disj (by rw [add_comm, hE, add_comm]) hm (hdd _ hm)
    have h3 := hall _ h2 hww
    have hs3 : s = w + (w + w) := by
      have := congrArg Multiset.sum hpw
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at this
      rw [← hab, this]
    rw [hs3] at h3
    exact (fun h0 : w = 0 => hW (h0 ▸ hw)) (add_eq_self_zero' h3.symm)
  have pW := inW c d c' d' Z Z' hcd E hd T all'
  have pW' := inW c' d' c d Z' Z hcd' E.symm hd' T' all
  -- every block is a singleton or the pair
  have blocks : ∀ (T : GInt W y) (Y : Multiset α) (a b : α), T.val = s ::ₘ Y →
      (∀ e f, e + f = s → ∀ K : GInt W y, K.val = e ::ₘ f ::ₘ Y → K ⋖ T →
        e ::ₘ f ::ₘ 0 = a ::ₘ b ::ₘ 0) → (∀ u ∈ T.val, u ∉ W → u = s) →
      (∀ x ∈ a ::ₘ b ::ₘ 0, x ∈ W) → a + b = s →
      ∃ L, W = Multiset.count s T.val • (a ::ₘ b ::ₘ 0) + L ∧
        T.val = Multiset.count s T.val • {s} + L := by
    intro T Y a b hY U hall hpW hab
    obtain ⟨P, hP, hPT⟩ := T.2.2.1
    refine step5 hW T hsW hab hP hPT ?_
    intro B hB
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact T.2.1 (by rw [← hPT]; exact Multiset.mem_map.mpr ⟨0, hB, rfl⟩)
    rcases Nat.lt_or_ge B.card 2 with h | h
    · left; have := Multiset.card_pos.mpr hB0; omega
    · right
      have hBW := big_not_mem hsf hy T hP hPT hB h
      have hBs : B.sum = s := hall _ (by rw [← hPT]; exact Multiset.mem_map_of_mem _ hB) hBW
      rcases side_props ℓ hℓ hW hy hsf T hY U hP hPT hB hBs h with h' | ⟨w, -, hww, hpw⟩
      · exact h'
      · exact absurd (hpW (w + w) (by rw [hpw]; simp)) hww
  obtain ⟨L, hW1, hZ1⟩ := blocks Z Z₀ c d hZ₀ U₀ all pW hcd
  obtain ⟨L', hW2, hZ2⟩ := blocks Z' Z₀' c' d' hZ₀' U₀' all' pW' hcd'
  have hk : 2 ≤ Multiset.count s Z.val := by
    have hf : Z.val.filter (· ∉ W) = Multiset.replicate (Z.val.filter (· ∉ W)).card s :=
      Multiset.eq_replicate_card.mpr (fun b hb => by
        obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hb
        exact all b h1 h2)
    have := Multiset.count_le_of_le s (Multiset.filter_le (· ∉ W) Z.val)
    rw [hf, Multiset.count_replicate_self] at this
    unfold NonSimple at hZ
    omega
  rw [← hcnt] at hW2 hZ2
  have h2 : L + (c ::ₘ d ::ₘ 0) = L' + (c' ::ₘ d' ::ₘ 0) := by
    rw [hZ1, hZ2, add_assoc, add_assoc] at E
    exact add_left_cancel E
  have hpp := final hk (hW1.symm.trans hW2) h2
  exact hd c (Multiset.mem_cons_self _ _) (by rw [← hpp]; exact Multiset.mem_cons_self _ _)

end lc

end OMA.S_oeis_a369713.Gen

#print axioms OMA.S_oeis_a369713.Gen.lc_ne
