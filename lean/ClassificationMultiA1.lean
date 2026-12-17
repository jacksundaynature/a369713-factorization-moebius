import ClassificationDistinct

/-!
# Repeated blocks, part 1: atoms below rank-two elements

The blocks may repeat. A rank-two element above a refinement is a triangle `T(u,v,w)` (three blocks
merged into one) or a pure two-pair element `P(ab|cd)`; an impure two-pair element is a triangle
written differently.

* `belowT`: the atoms below a triangle are its three inner pairs and the extra pairs `(u+v, w)` with
  `u + v` among the untouched blocks.
* `belowP`: the atoms below a pure two-pair element are its two pairs.
* `push_pb`, `pull_pb`: an isomorphism of the upper intervals carries the atoms below an element to
  the atoms below its image.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiA1

variable {α : Type*} [DecidableEq α]

/-- The changed parts of two descriptions of one merge. -/
theorem change_eq {W M A B A' B' R R' : Multiset (Multiset α)} (h1 : W = A + R) (h2 : M = B + R)
    (h3 : W = A' + R') (h4 : M = B' + R') : A + B' = A' + B := by
  have : A + B' + (R + R') = A' + B + (R + R') := by
    calc A + B' + (R + R') = (A + R) + (B' + R') := by abel
      _ = (A' + R') + (B + R) := by rw [← h1, ← h4, ← h3, ← h2]
      _ = A' + B + (R + R') := by abel
  exact add_right_cancel this

/-- If no member of `B` lies in `A` and none of `B'` in `A'`, then `A + B' = A' + B` forces
`A = A'` and `B = B'`. -/
theorem dj_unique {γ : Type*} [DecidableEq γ] {A B A' B' : Multiset γ} (h : A + B' = A' + B)
    (h1 : ∀ x ∈ B, x ∉ A) (h2 : ∀ x ∈ B', x ∉ A') : A = A' ∧ B = B' := by
  have hc : ∀ x, A.count x + B'.count x = A'.count x + B.count x := fun x => by
    have := congrArg (Multiset.count x) h
    simpa only [Multiset.count_add] using this
  have key : ∀ x, A.count x = A'.count x ∧ B.count x = B'.count x := by
    intro x
    have e := hc x
    by_cases hB : x ∈ B
    · have hA : A.count x = 0 := Multiset.count_eq_zero.mpr (h1 x hB)
      have hB0 : 0 < B.count x := Multiset.count_pos.mpr hB
      have hB' : x ∈ B' := Multiset.count_pos.mp (by omega)
      have hA' : A'.count x = 0 := Multiset.count_eq_zero.mpr (h2 x hB')
      omega
    · have hB0 : B.count x = 0 := Multiset.count_eq_zero.mpr hB
      by_cases hB' : x ∈ B'
      · have hA' : A'.count x = 0 := Multiset.count_eq_zero.mpr (h2 x hB')
        have := Multiset.count_pos.mpr hB'
        omega
      · have := Multiset.count_eq_zero.mpr hB'
        omega
  exact ⟨Multiset.ext' (fun x => (key x).1), Multiset.ext' (fun x => (key x).2)⟩

theorem two_eq {a b c d : Multiset α} (H : a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0) : PEq c d a b := by
  rcases Multiset.cons_eq_cons.mp H with ⟨h1, h2⟩ | ⟨-, cs, h2, h3⟩
  · rw [Multiset.cons_zero, Multiset.cons_zero, Multiset.singleton_inj] at h2
    exact Or.inl ⟨h1.symm, h2.symm⟩
  · have hc : cs = 0 := by
      have := congrArg Multiset.card h2
      simp only [Multiset.card_cons, Multiset.card_zero] at this
      exact Multiset.card_eq_zero.mp (by omega)
    rw [hc, Multiset.cons_zero, Multiset.cons_zero, Multiset.singleton_inj] at h2 h3
    exact Or.inr ⟨h2.symm, h3⟩

theorem mem3 {g u v w : Multiset α} (h : g ∈ u ::ₘ v ::ₘ w ::ₘ 0) : g = u ∨ g = v ∨ g = w := by
  simp only [Multiset.mem_cons] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h (Multiset.notMem_zero _)

theorem mem4 {g a b c d : Multiset α} (h : g ∈ a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) :
    g = a ∨ g = b ∨ g = c ∨ g = d := by
  simp only [Multiset.mem_cons] at h
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact absurd h (Multiset.notMem_zero _)

/-- Three-element multisets: which two of the first list are the first two of the second. -/
theorem three_split {u v w g h z : Multiset α} (H : u ::ₘ v ::ₘ w ::ₘ 0 = g ::ₘ h ::ₘ z ::ₘ 0) :
    (PEq g h u v ∧ z = w) ∨ (PEq g h u w ∧ z = v) ∨ (PEq g h v w ∧ z = u) := by
  have hg : g ∈ u ::ₘ v ::ₘ w ::ₘ 0 := by rw [H]; exact Multiset.mem_cons_self _ _
  rcases mem3 hg with rfl | rfl | rfl
  · rw [Multiset.cons_inj_right] at H
    rcases two_eq H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
  · rw [Multiset.cons_swap u g, Multiset.cons_inj_right] at H
    rcases two_eq H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
  · rw [Multiset.cons_swap v g, Multiset.cons_swap u g, Multiset.cons_inj_right] at H
    rcases two_eq H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩)

theorem cpos {a : Multiset α} (h : a ≠ 0) : 0 < a.card := Multiset.card_pos.mpr h

theorem sum_peq {p q a b : Multiset α} (h : p + q = a + b) (hp : p = a ∨ p = b ∨ q = a ∨ q = b) :
    PEq p q a b := by
  rcases hp with hp | hp | hp | hp
  · rw [hp] at h ⊢; exact Or.inl ⟨rfl, add_left_cancel h⟩
  · rw [hp, add_comm a b] at h; rw [hp]; exact Or.inr ⟨rfl, add_left_cancel h⟩
  · rw [hp, add_comm p a] at h; rw [hp]; exact Or.inr ⟨add_left_cancel h, rfl⟩
  · rw [hp] at h ⊢; exact Or.inl ⟨add_right_cancel h, rfl⟩

/-- Two pairs out of four blocks with the sum of one of the pairs `{a,b}`, `{c,d}`. -/
theorem pair4 {a b c d p q r t : Multiset α}
    (H : a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = p ::ₘ q ::ₘ r ::ₘ t ::ₘ 0)
    (hs : p + q = a + b ∨ p + q = c + d) : PEq p q a b ∨ PEq p q c d := by
  have hp : p ∈ a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by rw [H]; exact Multiset.mem_cons_self _ _
  rcases mem4 hp with e1 | e1 | e1 | e1
  · rw [e1, Multiset.cons_inj_right] at H
    have hq : q ∈ b ::ₘ c ::ₘ d ::ₘ 0 := by rw [H]; exact Multiset.mem_cons_self _ _
    rcases mem3 hq with e2 | e2 | e2
    · exact Or.inl (Or.inl ⟨e1, e2⟩)
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inl e1))
      · exact Or.inr (sum_peq hs (Or.inr (Or.inr (Or.inl e2))))
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inl e1))
      · exact Or.inr (sum_peq hs (Or.inr (Or.inr (Or.inr e2))))
  · rw [e1, Multiset.cons_swap a b, Multiset.cons_inj_right] at H
    have hq : q ∈ a ::ₘ c ::ₘ d ::ₘ 0 := by rw [H]; exact Multiset.mem_cons_self _ _
    rcases mem3 hq with e2 | e2 | e2
    · exact Or.inl (Or.inr ⟨e1, e2⟩)
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inr (Or.inl e1)))
      · exact Or.inr (sum_peq hs (Or.inr (Or.inr (Or.inl e2))))
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inr (Or.inl e1)))
      · exact Or.inr (sum_peq hs (Or.inr (Or.inr (Or.inr e2))))
  · rw [e1, Multiset.cons_swap b c, Multiset.cons_swap a c, Multiset.cons_inj_right] at H
    have hq : q ∈ a ::ₘ b ::ₘ d ::ₘ 0 := by rw [H]; exact Multiset.mem_cons_self _ _
    rcases mem3 hq with e2 | e2 | e2
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inr (Or.inr (Or.inl e2))))
      · exact Or.inr (sum_peq hs (Or.inl e1))
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inr (Or.inr (Or.inr e2))))
      · exact Or.inr (sum_peq hs (Or.inl e1))
    · exact Or.inr (Or.inl ⟨e1, e2⟩)
  · rw [e1, Multiset.cons_swap c d, Multiset.cons_swap b d, Multiset.cons_swap a d,
      Multiset.cons_inj_right] at H
    have hq : q ∈ a ::ₘ b ::ₘ c ::ₘ 0 := by rw [H]; exact Multiset.mem_cons_self _ _
    rcases mem3 hq with e2 | e2 | e2
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inr (Or.inr (Or.inl e2))))
      · exact Or.inr (sum_peq hs (Or.inr (Or.inl e1)))
    · rcases hs with hs | hs
      · exact Or.inl (sum_peq hs (Or.inr (Or.inr (Or.inr e2))))
      · exact Or.inr (sum_peq hs (Or.inr (Or.inl e1)))
    · exact Or.inr (Or.inr ⟨e1, e2⟩)

/-- The four shapes of a rank-two value above the atom `{p,q}`. -/
theorem dich2 {W M : Multiset (Multiset α)} {p q : Multiset α} (h : PB W M p q) :
    (∃ r R, W = p ::ₘ q ::ₘ r ::ₘ R ∧ M = (p + q + r) ::ₘ R) ∨
    (∃ r t R, W = p ::ₘ q ::ₘ r ::ₘ t ::ₘ R ∧ M = (p + q) ::ₘ (r + t) ::ₘ R ∧
        r ≠ p + q ∧ t ≠ p + q ∧ p ≠ r + t ∧ q ≠ r + t) ∨
    (∃ r t R, W = q ::ₘ r ::ₘ t ::ₘ p ::ₘ R ∧ M = (q + r + t) ::ₘ p ::ₘ R ∧ p = r + t) ∨
    (∃ r t R, W = p ::ₘ r ::ₘ t ::ₘ q ::ₘ R ∧ M = (p + r + t) ::ₘ q ::ₘ R ∧ q = r + t) := by
  obtain ⟨X, hWe, hMr⟩ := h
  rcases sl hMr with ⟨r, R, hX, hM⟩ | ⟨r, t, R, hX, hM⟩
  · exact Or.inl ⟨r, R, by rw [hWe, hX], hM⟩
  · rw [hX] at hWe
    by_cases e1 : r = p + q
    · obtain ⟨a, b⟩ := tri_of_sum hWe hM e1
      exact Or.inl ⟨t, _, a, b⟩
    by_cases e2 : t = p + q
    · have hWe' : W = p ::ₘ q ::ₘ t ::ₘ r ::ₘ R := by rw [hWe, Multiset.cons_swap r t]
      have hM' : M = (p + q) ::ₘ (t + r) ::ₘ R := by rw [hM, add_comm r t]
      obtain ⟨a, b⟩ := tri_of_sum hWe' hM' e2
      exact Or.inl ⟨r, _, a, b⟩
    by_cases e3 : p = r + t
    · refine Or.inr (Or.inr (Or.inl ⟨r, t, R, ?_, ?_, e3⟩))
      · rw [hWe]
        simp only [← Multiset.singleton_add]; abel
      · rw [hM, e3]
        rw [show r + t + q = q + r + t by abel, Multiset.cons_swap]
    by_cases e4 : q = r + t
    · refine Or.inr (Or.inr (Or.inr ⟨r, t, R, ?_, ?_, e4⟩))
      · rw [hWe]
        simp only [← Multiset.singleton_add]; abel
      · rw [hM, e4]
        rw [show p + (r + t) = p + r + t by abel, Multiset.cons_swap]
    exact Or.inr (Or.inl ⟨r, t, R, hWe, hM, e1, e2, e3, e4⟩)

theorem cons3_add (u v w : Multiset α) (R : Multiset (Multiset α)) :
    u ::ₘ v ::ₘ w ::ₘ R = (u ::ₘ v ::ₘ w ::ₘ 0) + R := by
  simp only [Multiset.cons_add, zero_add]

theorem cons4_add (u v w z : Multiset α) (R : Multiset (Multiset α)) :
    u ::ₘ v ::ₘ w ::ₘ z ::ₘ R = (u ::ₘ v ::ₘ w ::ₘ z ::ₘ 0) + R := by
  simp only [Multiset.cons_add, zero_add]

theorem cons1_add (u : Multiset α) (R : Multiset (Multiset α)) : u ::ₘ R = (u ::ₘ 0) + R := by
  simp only [Multiset.cons_add, zero_add]

theorem cons2_add (u v : Multiset α) (R : Multiset (Multiset α)) :
    u ::ₘ v ::ₘ R = (u ::ₘ v ::ₘ 0) + R := by
  simp only [Multiset.cons_add, zero_add]

/-- The sum of three nonzero blocks is none of them. -/
theorem sum3_out {u v w : Multiset α} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∀ x ∈ ((u + v + w) ::ₘ 0 : Multiset (Multiset α)), x ∉ u ::ₘ v ::ₘ w ::ₘ 0 := by
  intro x hx hxA
  have hx' : x = u + v + w := by simpa using hx
  subst hx'
  have := cpos hu; have := cpos hv; have := cpos hw
  rcases mem3 hxA with e | e | e <;>
  · have := congrArg Multiset.card e
    simp only [Multiset.card_add] at this
    omega

/-- The two sums of a pure two-pair value are none of the four blocks. -/
theorem sum22_out {a b c d : Multiset α} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s1 : c ≠ a + b) (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) :
    ∀ x ∈ ((a + b) ::ₘ (c + d) ::ₘ 0 : Multiset (Multiset α)), x ∉ a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
  have := cpos ha; have := cpos hb; have := cpos hc; have := cpos hd
  intro x hx hxA
  simp only [Multiset.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · rcases mem4 hxA with e | e | e | e
    · have := congrArg Multiset.card e; simp only [Multiset.card_add] at this; omega
    · have := congrArg Multiset.card e; simp only [Multiset.card_add] at this; omega
    · exact s1 e.symm
    · exact s2 e.symm
  · rcases mem4 hxA with e | e | e | e
    · exact s3 e.symm
    · exact s4 e.symm
    · have := congrArg Multiset.card e; simp only [Multiset.card_add] at this; omega
    · have := congrArg Multiset.card e; simp only [Multiset.card_add] at this; omega
  · exact absurd hx (Multiset.notMem_zero _)

theorem card3 (u v w : Multiset α) : (u ::ₘ v ::ₘ w ::ₘ (0 : Multiset (Multiset α))).card = 3 := by
  simp

theorem card4 (u v w z : Multiset α) :
    (u ::ₘ v ::ₘ w ::ₘ z ::ₘ (0 : Multiset (Multiset α))).card = 4 := by
  simp

/-- **Atoms below a triangle.** -/
theorem belowT {W M R : Multiset (Multiset α)} {u v w p q : Multiset α}
    (h0 : ∀ x ∈ W, x ≠ 0) (hW : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R)
    (h : PB W M p q) :
    PEq p q u v ∨ PEq p q u w ∨ PEq p q v w ∨
      (PEq p q (u + v) w ∧ u + v ∈ R) ∨ (PEq p q (u + w) v ∧ u + w ∈ R) ∨
      (PEq p q (v + w) u ∧ v + w ∈ R) := by
  have mW : ∀ g, g ∈ W → g ≠ 0 := h0
  have hu := mW u (by rw [hW]; simp)
  have hv := mW v (by rw [hW]; simp)
  have hw := mW w (by rw [hW]; simp)
  have hA : W = (u ::ₘ v ::ₘ w ::ₘ 0) + R := by rw [hW, cons3_add]
  have hB : M = ((u + v + w) ::ₘ 0) + R := by rw [hM, cons1_add]
  rcases dich2 h with ⟨r, R', h1, h2⟩ | ⟨r, t, R', h1, h2, n1, n2, n3, n4⟩ |
      ⟨r, t, R', h1, h2, e⟩ | ⟨r, t, R', h1, h2, e⟩
  · have hp := mW p (by rw [h1]; simp)
    have hq := mW q (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    rw [cons3_add] at h1; rw [cons1_add] at h2
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1 h2) (sum3_out hu hv hw) (sum3_out hp hq hr)
    rcases three_split hAA with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
  · have hp := mW p (by rw [h1]; simp)
    have hq := mW q (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    have ht := mW t (by rw [h1]; simp)
    rw [cons4_add] at h1; rw [cons2_add] at h2
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1 h2) (sum3_out hu hv hw)
      (sum22_out hp hq hr ht n1 n2 n3 n4)
    have := congrArg Multiset.card hAA
    rw [card3, card4] at this
    omega
  · have hq := mW q (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    have ht := mW t (by rw [h1]; simp)
    have h1' : W = (r ::ₘ t ::ₘ q ::ₘ 0) + (p ::ₘ R') := by
      rw [h1, cons3_add, ← cons3_add, ← cons3_add]
      rw [Multiset.cons_swap q r, Multiset.cons_swap q t]
    have h2' : M = ((r + t + q) ::ₘ 0) + (p ::ₘ R') := by
      rw [h2, cons1_add, show q + r + t = r + t + q by abel]
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1' h2') (sum3_out hu hv hw) (sum3_out hr ht hq)
    have hR : R = p ::ₘ R' := by
      rw [hA, hAA] at h1'
      exact add_left_cancel h1'
    have pR : p ∈ R := by rw [hR]; exact Multiset.mem_cons_self _ _
    rcases three_split hAA with ⟨e2, rfl⟩ | ⟨e2, rfl⟩ | ⟨e2, rfl⟩
    · have : p = u + v := by
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · rw [e, add_comm]
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, pR⟩)))
    · have : p = u + w := by
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · rw [e, add_comm]
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, pR⟩))))
    · have : p = v + w := by
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · rw [e, add_comm]
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, pR⟩))))
  · have hp := mW p (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    have ht := mW t (by rw [h1]; simp)
    have h1' : W = (r ::ₘ t ::ₘ p ::ₘ 0) + (q ::ₘ R') := by
      rw [h1, cons3_add, ← cons3_add, ← cons3_add]
      rw [Multiset.cons_swap p r, Multiset.cons_swap p t]
    have h2' : M = ((r + t + p) ::ₘ 0) + (q ::ₘ R') := by
      rw [h2, cons1_add, show p + r + t = r + t + p by abel]
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1' h2') (sum3_out hu hv hw) (sum3_out hr ht hp)
    have hR : R = q ::ₘ R' := by
      rw [hA, hAA] at h1'
      exact add_left_cancel h1'
    have qR : q ∈ R := by rw [hR]; exact Multiset.mem_cons_self _ _
    rcases three_split hAA with ⟨e2, rfl⟩ | ⟨e2, rfl⟩ | ⟨e2, rfl⟩
    · have : q = u + v := by
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · rw [e, add_comm]
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, qR⟩)))
    · have : q = u + w := by
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · rw [e, add_comm]
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, qR⟩))))
    · have : q = v + w := by
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · rw [e, add_comm]
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, qR⟩))))

/-- **Atoms below a pure two-pair element.** -/
theorem belowP {W M R : Multiset (Multiset α)} {a b c d p q : Multiset α}
    (h0 : ∀ x ∈ W, x ≠ 0) (hW : W = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R)
    (hM : M = (a + b) ::ₘ (c + d) ::ₘ R) (s1 : c ≠ a + b) (s2 : d ≠ a + b) (s3 : a ≠ c + d)
    (s4 : b ≠ c + d) (h : PB W M p q) : PEq p q a b ∨ PEq p q c d := by
  have mW : ∀ g, g ∈ W → g ≠ 0 := h0
  have ha := mW a (by rw [hW]; simp)
  have hb := mW b (by rw [hW]; simp)
  have hc := mW c (by rw [hW]; simp)
  have hd := mW d (by rw [hW]; simp)
  have hA : W = (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) + R := by rw [hW, cons4_add]
  have hB : M = ((a + b) ::ₘ (c + d) ::ₘ 0) + R := by rw [hM, cons2_add]
  have dAB := sum22_out ha hb hc hd s1 s2 s3 s4
  rcases dich2 h with ⟨r, R', h1, h2⟩ | ⟨r, t, R', h1, h2, n1, n2, n3, n4⟩ |
      ⟨r, t, R', h1, h2, e⟩ | ⟨r, t, R', h1, h2, e⟩
  · have hp := mW p (by rw [h1]; simp)
    have hq := mW q (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    rw [cons3_add] at h1; rw [cons1_add] at h2
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1 h2) dAB (sum3_out hp hq hr)
    have := congrArg Multiset.card hAA
    rw [card3, card4] at this
    omega
  · have hp := mW p (by rw [h1]; simp)
    have hq := mW q (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    have ht := mW t (by rw [h1]; simp)
    rw [cons4_add] at h1; rw [cons2_add] at h2
    obtain ⟨hAA, hBB⟩ := dj_unique (change_eq hA hB h1 h2) dAB
      (sum22_out hp hq hr ht n1 n2 n3 n4)
    have hs : p + q = a + b ∨ p + q = c + d := by
      rcases two_eq hBB with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl e1
      · exact Or.inr e1
    exact pair4 hAA hs
  · have hq := mW q (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    have ht := mW t (by rw [h1]; simp)
    have h1' : W = (q ::ₘ r ::ₘ t ::ₘ 0) + (p ::ₘ R') := by
      rw [h1, cons3_add]
    have h2' : M = ((q + r + t) ::ₘ 0) + (p ::ₘ R') := by rw [h2, cons1_add]
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1' h2') dAB (sum3_out hq hr ht)
    have := congrArg Multiset.card hAA
    rw [card3, card4] at this
    omega
  · have hp := mW p (by rw [h1]; simp)
    have hr := mW r (by rw [h1]; simp)
    have ht := mW t (by rw [h1]; simp)
    have h1' : W = (p ::ₘ r ::ₘ t ::ₘ 0) + (q ::ₘ R') := by
      rw [h1, cons3_add]
    have h2' : M = ((p + r + t) ::ₘ 0) + (q ::ₘ R') := by rw [h2, cons1_add]
    obtain ⟨hAA, -⟩ := dj_unique (change_eq hA hB h1' h2') dAB (sum3_out hp hr ht)
    have := congrArg Multiset.card hAA
    rw [card3, card4] at this
    omega

/-- An extra pair below a triangle. -/
theorem pbT_ex {W M R : Multiset (Multiset α)} {u v w : Multiset α}
    (hW : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R) (h : u + v ∈ R) :
    PB W M (u + v) w := by
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem h
  refine ⟨u ::ₘ v ::ₘ R', ?_, u, v, (u + v + w) ::ₘ R', ?_, ?_⟩
  · rw [hW]
    simp only [← Multiset.singleton_add]; abel
  · simp only [← Multiset.singleton_add]; abel
  · rw [hM, Multiset.cons_swap]

/-- The two pairs of a two-pair value are below it. -/
theorem pbP {W M R : Multiset (Multiset α)} {a b c d : Multiset α}
    (hW : W = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (hM : M = (a + b) ::ₘ (c + d) ::ₘ R) :
    PB W M a b ∧ PB W M c d := by
  refine ⟨⟨c ::ₘ d ::ₘ R, hW, c, d, (a + b) ::ₘ R, ?_, ?_⟩,
    ⟨a ::ₘ b ::ₘ R, ?_, a, b, (c + d) ::ₘ R, ?_, hM⟩⟩
  · rw [Multiset.cons_swap (a + b) c, Multiset.cons_swap (a + b) d]
  · rw [hM, Multiset.cons_swap]
  · rw [hW, Multiset.cons_swap b c, Multiset.cons_swap a c, Multiset.cons_swap b d,
      Multiset.cons_swap a d]
  · rw [Multiset.cons_swap (c + d) a, Multiset.cons_swap (c + d) b]

end multiA1

section multiA1b

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- Atoms below an element go to atoms below its image. -/
theorem push_pb (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {Z : Set.Ici x} {c d : Multiset α} {u v : Multiset β} (h : PB x.blocks Z.1.blocks c d)
    (hA : AR x y Φ c d u v) : PB y.blocks (Φ Z).1.blocks u v := by
  obtain ⟨e, he, hez⟩ := pb_atom x Z.1 h
  obtain ⟨E, iE, jE⟩ := hA
  have hEe : E.1 = e := iE.eq he
  have hcov : E.1 ⋖ Z.1 := hEe ▸ hez
  exact pb_of_cov jE (push_cov x y Φ hcov)

/-- Atoms below the image of an element come from atoms below the element. -/
theorem pull_pb (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {Z : Set.Ici x} {u v : Multiset β} (h : PB y.blocks (Φ Z).1.blocks u v) :
    ∃ c d, AR x y Φ c d u v ∧ PB x.blocks Z.1.blocks c d := by
  obtain ⟨f, hf, hfz⟩ := pb_atom y (Φ Z).1 h
  let F : Set.Ici y := ⟨f, hf.cov.le⟩
  have hc : x ⋖ (Φ.symm F).1 := pull_atom x y Φ F hf.cov
  obtain ⟨c, d, hcd⟩ := isAt_of_cov hc
  have h2 : (Φ.symm F).1 ⋖ (Φ.symm (Φ Z)).1 := pull_cov x y Φ (E := F) (Z := Φ Z) hfz
  rw [OrderIso.symm_apply_apply] at h2
  refine ⟨c, d, ⟨Φ.symm F, hcd, ?_⟩, pb_of_cov hcd h2⟩
  rw [OrderIso.apply_symm_apply]
  exact hf

end multiA1b

end OMA.S_oeis_a369713
