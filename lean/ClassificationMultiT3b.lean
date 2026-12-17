import ClassificationMultiT3

/-!
# Three different blocks, five blocks: `{a, a, 2a, 2a, 3a}`

`multiA_aa22c`: if `x` has the blocks `a, a, 2a, 2a, 3a`, then every isomorphism
`[x, 1̂] ≃o [y, 1̂]` comes from a bijection of blocks that sends atoms to atoms.

The shape of `y` comes from the numbers of upper covers (`npairs`): `y = {p, p, q, q, r}` with
`r = p + q` (no atom with six covers) and `q = 2p` or `p = 2q` (one atom with two covers).
The atoms are then told apart by the two covers of the atom `aa` (three and two covers) and by
the element `{3a, 3a, 3a}` (one cover) above the atom `a, 2a`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

set_option hygiene false in
local macro "t3perm" : tactic =>
  `(tactic| first | done | rfl | (simp only [← Multiset.singleton_add]; abel))

set_option hygiene false in
local macro "t6c" : tactic =>
  `(tactic| (intro hh; have hh2 := congrArg Multiset.card hh; simp only [Multiset.card_add, Multiset.card_zero] at hh2; omega))

section multiT3b

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-! ### Merging two of four entries -/

theorem t6_rest3 {γ : Type*} {w2 w3 w4 B : γ} {R : Multiset γ}
    (h : w2 ::ₘ w3 ::ₘ w4 ::ₘ 0 = B ::ₘ R) :
    (B = w2 ∧ R = w3 ::ₘ w4 ::ₘ 0) ∨ (B = w3 ∧ R = w2 ::ₘ w4 ::ₘ 0) ∨
      (B = w4 ∧ R = w2 ::ₘ w3 ::ₘ 0) := by
  have hB : B ∈ w2 ::ₘ w3 ::ₘ w4 ::ₘ (0 : Multiset γ) := by
    rw [h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hB
  rcases hB with hB | hB | hB
  · refine Or.inl ⟨hB, ?_⟩
    rw [hB] at h
    exact ((Multiset.cons_inj_right _).mp h).symm
  · refine Or.inr (Or.inl ⟨hB, ?_⟩)
    rw [hB] at h
    have h' : w3 ::ₘ w2 ::ₘ w4 ::ₘ (0 : Multiset γ) = w3 ::ₘ R := by
      rw [← h]; t3perm
    exact ((Multiset.cons_inj_right _).mp h').symm
  · refine Or.inr (Or.inr ⟨hB, ?_⟩)
    rw [hB] at h
    have h' : w4 ::ₘ w2 ::ₘ w3 ::ₘ (0 : Multiset γ) = w4 ::ₘ R := by
      rw [← h]; t3perm
    exact ((Multiset.cons_inj_right _).mp h').symm

theorem t6_rest4 {γ : Type*} {w1 w2 w3 w4 A : γ} {R : Multiset γ}
    (h : w1 ::ₘ w2 ::ₘ w3 ::ₘ w4 ::ₘ 0 = A ::ₘ R) :
    (A = w1 ∧ R = w2 ::ₘ w3 ::ₘ w4 ::ₘ 0) ∨ (A = w2 ∧ R = w1 ::ₘ w3 ::ₘ w4 ::ₘ 0) ∨
      (A = w3 ∧ R = w1 ::ₘ w2 ::ₘ w4 ::ₘ 0) ∨ (A = w4 ∧ R = w1 ::ₘ w2 ::ₘ w3 ::ₘ 0) := by
  have hA : A ∈ w1 ::ₘ w2 ::ₘ w3 ::ₘ w4 ::ₘ (0 : Multiset γ) := by
    rw [h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hA
  rcases hA with hA | hA | hA | hA
  · refine Or.inl ⟨hA, ?_⟩
    rw [hA] at h
    exact ((Multiset.cons_inj_right _).mp h).symm
  · refine Or.inr (Or.inl ⟨hA, ?_⟩)
    rw [hA] at h
    have h' : w2 ::ₘ w1 ::ₘ w3 ::ₘ w4 ::ₘ (0 : Multiset γ) = w2 ::ₘ R := by
      rw [← h]; t3perm
    exact ((Multiset.cons_inj_right _).mp h').symm
  · refine Or.inr (Or.inr (Or.inl ⟨hA, ?_⟩))
    rw [hA] at h
    have h' : w3 ::ₘ w1 ::ₘ w2 ::ₘ w4 ::ₘ (0 : Multiset γ) = w3 ::ₘ R := by
      rw [← h]; t3perm
    exact ((Multiset.cons_inj_right _).mp h').symm
  · refine Or.inr (Or.inr (Or.inr ⟨hA, ?_⟩))
    rw [hA] at h
    have h' : w4 ::ₘ w1 ::ₘ w2 ::ₘ w3 ::ₘ (0 : Multiset γ) = w4 ::ₘ R := by
      rw [← h]; t3perm
    exact ((Multiset.cons_inj_right _).mp h').symm

set_option hygiene false in
local macro "t6pick" : tactic => `(tactic| first
  | exact Or.inl rfl
  | exact Or.inr (Or.inl rfl)
  | exact Or.inr (Or.inr (Or.inl rfl))
  | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | exact Or.inl (congrArg (fun z => z ::ₘ _) (add_comm _ _))
  | exact Or.inr (Or.inl (congrArg (fun z => z ::ₘ _) (add_comm _ _)))
  | exact Or.inr (Or.inr (Or.inl (congrArg (fun z => z ::ₘ _) (add_comm _ _))))
  | exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg (fun z => z ::ₘ _) (add_comm _ _)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (fun z => z ::ₘ _) (add_comm _ _))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg (fun z => z ::ₘ _) (add_comm _ _)))))))

theorem t6_mrg4 {γ : Type*} [AddCommMonoid γ] {w1 w2 w3 w4 A B : γ} {R : Multiset γ}
    (h : w1 ::ₘ w2 ::ₘ w3 ::ₘ w4 ::ₘ 0 = A ::ₘ B ::ₘ R) :
    (A + B) ::ₘ R = (w1 + w2) ::ₘ w3 ::ₘ w4 ::ₘ 0 ∨ (A + B) ::ₘ R = (w1 + w3) ::ₘ w2 ::ₘ w4 ::ₘ 0 ∨
      (A + B) ::ₘ R = (w1 + w4) ::ₘ w2 ::ₘ w3 ::ₘ 0 ∨
      (A + B) ::ₘ R = (w2 + w3) ::ₘ w1 ::ₘ w4 ::ₘ 0 ∨
      (A + B) ::ₘ R = (w2 + w4) ::ₘ w1 ::ₘ w3 ::ₘ 0 ∨
      (A + B) ::ₘ R = (w3 + w4) ::ₘ w1 ::ₘ w2 ::ₘ 0 := by
  rcases t6_rest4 h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    rcases t6_rest3 h2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> t6pick

theorem t6_cov4 {γ : Type*} [DecidableEq γ] {r : Multiset γ} {F Z : MultisetPartition r}
    {w1 w2 w3 w4 : Multiset γ} (hF : F.blocks = w1 ::ₘ w2 ::ₘ w3 ::ₘ w4 ::ₘ 0) (h : F ⋖ Z) :
    Z.blocks = (w1 + w2) ::ₘ w3 ::ₘ w4 ::ₘ 0 ∨ Z.blocks = (w1 + w3) ::ₘ w2 ::ₘ w4 ::ₘ 0 ∨
      Z.blocks = (w1 + w4) ::ₘ w2 ::ₘ w3 ::ₘ 0 ∨ Z.blocks = (w2 + w3) ::ₘ w1 ::ₘ w4 ::ₘ 0 ∨
      Z.blocks = (w2 + w4) ::ₘ w1 ::ₘ w3 ::ₘ 0 ∨ Z.blocks = (w3 + w4) ::ₘ w1 ::ₘ w2 ::ₘ 0 := by
  obtain ⟨A, B, R, -, -, h1, h2⟩ := (covBy_iff_split F Z).mp h
  rw [h2]
  exact t6_mrg4 (hF.symm.trans h1)

/-! ### Counting pairs -/

theorem t6_ge2 {γ : Type*} [DecidableEq γ] {A B C : γ} (h : B ≠ C) :
    2 ≤ npairs (A ::ₘ B ::ₘ C ::ₘ (0 : Multiset γ)) := by
  by_cases hA : A ∈ B ::ₘ C ::ₘ (0 : Multiset γ)
  · have hA' : A = B ∨ A = C := by simpa using hA
    rcases hA' with rfl | rfl
    · rw [t3_npairs_cons_one hA (by simp [h]), t5_np2e h]
    · rw [t3_npairs_cons_one hA (by simp [h]), t5_np2e h]
  · rw [npairs_cons_out hA, t5_np2e h, t3_tf2 h]
    omega

theorem t6_ge2any {γ : Type*} [DecidableEq γ] {A B C : γ} (h : A ≠ B ∨ A ≠ C ∨ B ≠ C) :
    2 ≤ npairs (A ::ₘ B ::ₘ C ::ₘ (0 : Multiset γ)) := by
  rcases h with h | h | h
  · rw [show A ::ₘ B ::ₘ C ::ₘ (0 : Multiset γ) = C ::ₘ A ::ₘ B ::ₘ 0 by t3perm]
    exact t6_ge2 h
  · rw [show A ::ₘ B ::ₘ C ::ₘ (0 : Multiset γ) = B ::ₘ A ::ₘ C ::ₘ 0 by t3perm]
    exact t6_ge2 h
  · exact t6_ge2 h

section forms

variable {γ : Type*} [DecidableEq γ] {P : Multiset γ}

theorem t6_N11 (hP : 0 < Multiset.card P) :
    npairs ((P + P) ::ₘ (P + P) ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) = 2 := by
  rw [npairs_cons_two (by simp)]
  exact t5_np_uuw (by t6c)

theorem t6_N12 (hP : 0 < Multiset.card P) :
    3 ≤ npairs ((P + (P + P)) ::ₘ P ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) := by
  rw [show (P + (P + P)) ::ₘ P ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ (0 : Multiset (Multiset γ)) =
    P ::ₘ (P + (P + P)) ::ₘ (P + (P + P)) ::ₘ (P + P) ::ₘ 0 by t3perm]
  exact t5_np_zuuw_ge (by t6c) (by t6c)

theorem t6_N13 (hP : 0 < Multiset.card P) :
    3 ≤ npairs ((P + (P + (P + P))) ::ₘ P ::ₘ (P + P) ::ₘ (P + P) ::ₘ 0) := by
  rw [show (P + (P + (P + P))) ::ₘ P ::ₘ (P + P) ::ₘ (P + P) ::ₘ (0 : Multiset (Multiset γ)) =
    P ::ₘ (P + P) ::ₘ (P + P) ::ₘ (P + (P + (P + P))) ::ₘ 0 by t3perm]
  exact t5_np_zuuw_ge (by t6c) (by t6c)

theorem t6_N22 (hP : 0 < Multiset.card P) :
    3 ≤ npairs (((P + P) + (P + P)) ::ₘ P ::ₘ P ::ₘ (P + (P + P)) ::ₘ 0) :=
  t5_np_zuuw_ge (by t6c) (by t6c)

theorem t6_N23 (hP : 0 < Multiset.card P) :
    3 ≤ npairs (((P + P) + (P + (P + P))) ::ₘ P ::ₘ P ::ₘ (P + P) ::ₘ 0) :=
  t5_np_zuuw_ge (by t6c) (by t6c)

theorem t6_U12 : npairs ((P + (P + P)) ::ₘ P ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) ≤ 4 := by
  rw [show (P + (P + P)) ::ₘ P ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ (0 : Multiset (Multiset γ)) =
    P ::ₘ (P + (P + P)) ::ₘ (P + (P + P)) ::ₘ (P + P) ::ₘ 0 by t3perm]
  exact t5_np_zuuw_le _ _ _

theorem t6_U13 : npairs ((P + (P + (P + P))) ::ₘ P ::ₘ (P + P) ::ₘ (P + P) ::ₘ 0) ≤ 4 := by
  rw [show (P + (P + (P + P))) ::ₘ P ::ₘ (P + P) ::ₘ (P + P) ::ₘ (0 : Multiset (Multiset γ)) =
    P ::ₘ (P + P) ::ₘ (P + P) ::ₘ (P + (P + (P + P))) ::ₘ 0 by t3perm]
  exact t5_np_zuuw_le _ _ _

theorem t6_NC4 (hP : 0 < Multiset.card P) :
    npairs (((P + P) + (P + P)) ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) = 3 :=
  t3_np3 (by t6c) (by t6c) (by t6c)

theorem t6_NC5 (hP : 0 < Multiset.card P) :
    npairs (((P + P) + (P + (P + P))) ::ₘ (P + P) ::ₘ (P + P) ::ₘ 0) = 2 := by
  rw [show ((P + P) + (P + (P + P))) ::ₘ (P + P) ::ₘ (P + P) ::ₘ (0 : Multiset (Multiset γ)) =
    (P + P) ::ₘ (P + P) ::ₘ ((P + P) + (P + (P + P))) ::ₘ 0 by t3perm]
  exact t5_np_uuw (by t6c)

/-- Covers of the atom `{2, 2, 2, 3}` with three covers contain a block `4`. -/
theorem t6_F1 {r : Multiset γ} {F Z : MultisetPartition r} (hP : 0 < Multiset.card P)
    (hF : F.blocks = (P + P) ::ₘ (P + P) ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) (h : F ⋖ Z)
    (hN : npairs Z.blocks = 3) : ∃ m ∈ Z.blocks, Multiset.card m = 4 * Multiset.card P := by
  rcases t6_cov4 hF h with e | e | e | e | e | e <;> rw [e] at hN ⊢ <;>
    first
    | exact ⟨_, Multiset.mem_cons_self _ _, by simp only [Multiset.card_add]; omega⟩
    | (have := le_trans (le_of_eq hN.symm) (t3_np_zuu _ _); omega)

/-- Covers of the atom `{2, 2, 2, 3}` with two covers contain a block `5`. -/
theorem t6_F2 {r : Multiset γ} {F Z : MultisetPartition r} (hP : 0 < Multiset.card P)
    (hF : F.blocks = (P + P) ::ₘ (P + P) ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) (h : F ⋖ Z)
    (hN : npairs Z.blocks = 2) : ∃ m ∈ Z.blocks, Multiset.card m = 5 * Multiset.card P := by
  rcases t6_cov4 hF h with e | e | e | e | e | e <;> rw [e] at hN ⊢ <;>
    first
    | exact ⟨_, Multiset.mem_cons_self _ _, by simp only [Multiset.card_add]; omega⟩
    | (rw [t3_np3 (by t6c) (by t6c) (by t6c)] at hN; omega)

/-- Covers of the atom `{5, 1, 1, 2}` have no block `4`. -/
theorem t6_F3 {r : Multiset γ} {F Z : MultisetPartition r} (hP : 0 < Multiset.card P)
    (hF : F.blocks = ((P + P) + (P + (P + P))) ::ₘ P ::ₘ P ::ₘ (P + P) ::ₘ 0) (h : F ⋖ Z) :
    ∀ m ∈ Z.blocks, Multiset.card m ≠ 4 * Multiset.card P := by
  intro m hm
  rcases t6_cov4 hF h with e | e | e | e | e | e <;> rw [e] at hm <;>
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm <;>
    rcases hm with rfl | rfl | rfl <;> (try simp only [Multiset.card_add]) <;> omega

/-- Covers of the atom `{3, 1, 2, 3}` do not have two covers. -/
theorem t6_F4 {r : Multiset γ} {F Z : MultisetPartition r} (hP : 0 < Multiset.card P)
    (hF : F.blocks = (P + (P + P)) ::ₘ P ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) (h : F ⋖ Z) :
    npairs Z.blocks ≠ 2 := by
  rcases t6_cov4 hF h with e | e | e | e | e | e <;> rw [e] <;>
    first
    | (rw [t3_np3 (by t6c) (by t6c) (by t6c)]; omega)
    | (have := t5_np_uuu (P + (P + P)); omega)

/-- Covers of the atom `{4, 1, 1, 3}` with two covers have no block `5`. -/
theorem t6_F5 {r : Multiset γ} {F Z : MultisetPartition r} (hP : 0 < Multiset.card P)
    (hF : F.blocks = ((P + P) + (P + P)) ::ₘ P ::ₘ P ::ₘ (P + (P + P)) ::ₘ 0) (h : F ⋖ Z)
    (hN : npairs Z.blocks = 2) : ∀ m ∈ Z.blocks, Multiset.card m ≠ 5 * Multiset.card P := by
  intro m hm
  rcases t6_cov4 hF h with e | e | e | e | e | e <;> rw [e] at hm hN <;>
    first
    | (exfalso; rw [t3_np3 (by t6c) (by t6c) (by t6c)] at hN; omega)
    | (simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
       rcases hm with rfl | rfl | rfl <;> (try simp only [Multiset.card_add]) <;> omega)

/-- Covers of the atom `{4, 1, 1, 3}` have at least two covers. -/
theorem t6_F6 {r : Multiset γ} {F Z : MultisetPartition r} (hP : 0 < Multiset.card P)
    (hF : F.blocks = ((P + P) + (P + P)) ::ₘ P ::ₘ P ::ₘ (P + (P + P)) ::ₘ 0) (h : F ⋖ Z) :
    2 ≤ npairs Z.blocks := by
  rcases t6_cov4 hF h with e | e | e | e | e | e <;> rw [e] <;>
    first
    | exact t6_ge2any (Or.inl (by t6c))
    | exact t6_ge2any (Or.inr (Or.inl (by t6c)))
    | exact t6_ge2any (Or.inr (Or.inr (by t6c)))

end forms

/-- The atoms of `{P, P, Q, Q, R}`. -/
theorem t6_cls {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y f : MultisetPartition r}
    {P Q R : Multiset γ} (hy : y.blocks = P ::ₘ P ::ₘ Q ::ₘ Q ::ₘ R ::ₘ 0) (nPQ : P ≠ Q)
    (nPR : P ≠ R) (nQR : Q ≠ R) {d1 d2 : Multiset γ} (h : IsAt y f d1 d2) :
    PEq d1 d2 P P ∨ PEq d1 d2 P Q ∨ PEq d1 d2 P R ∨ PEq d1 d2 Q Q ∨ PEq d1 d2 Q R := by
  obtain ⟨X, h1, -⟩ := h
  have cR : (d1 ::ₘ d2 ::ₘ X).count R = 1 := by
    rw [← h1, hy]; simp [nPR, nPR.symm, nQR.symm]
  have m1 : d1 ∈ P ::ₘ P ::ₘ Q ::ₘ Q ::ₘ R ::ₘ (0 : Multiset (Multiset γ)) := by
    rw [← hy, h1]; simp
  have m2 : d2 ∈ P ::ₘ P ::ₘ Q ::ₘ Q ::ₘ R ::ₘ (0 : Multiset (Multiset γ)) := by
    rw [← hy, h1]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self_left] at m1 m2
  unfold PEq
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
    simp_all [Multiset.count_cons]

set_option hygiene false in
local macro "t6np" : tactic => `(tactic| (unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> first
  | exact d12 h1 | exact d12 h2 | exact d13 h1 | exact d13 h2 | exact d23 h1 | exact d23 h2
  | exact d12 h1.symm | exact d12 h2.symm | exact d13 h1.symm | exact d13 h2.symm
  | exact d23 h1.symm | exact d23 h2.symm))

set_option maxHeartbeats 4000000 in
/-- **(A) for `{a, a, 2a, 2a, 3a}`**, with `y` of the same shape. -/
theorem t6_core (x : MultisetPartition s) (y : MultisetPartition t) {a : Multiset α}
    {P : Multiset β} (hx : x.blocks = a ::ₘ a ::ₘ (a + a) ::ₘ (a + a) ::ₘ (a + (a + a)) ::ₘ 0)
    (hy : y.blocks = P ::ₘ P ::ₘ (P + P) ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have h0x : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have ka : 0 < Multiset.card a := Multiset.card_pos.mpr (h0x a (by rw [hx]; simp))
  have kP : 0 < Multiset.card P :=
    Multiset.card_pos.mpr (y.blocks_ne_zero P (by rw [hy]; simp))
  have a0 : a ≠ 0 := h0x a (by rw [hx]; simp)
  have d12 : a ≠ a + a := by t6c
  have d13 : a ≠ a + (a + a) := by t6c
  have d23 : a + a ≠ a + (a + a) := by t6c
  have e12 : P ≠ P + P := by t6c
  have e13 : P ≠ P + (P + P) := by t6c
  have e23 : P + P ≠ P + (P + P) := by t6c
  -- the atoms of `x`
  have x12 : x.blocks = a ::ₘ (a + a) ::ₘ (a ::ₘ (a + a) ::ₘ (a + (a + a)) ::ₘ 0) := by
    rw [hx]; t3perm
  have x13 : x.blocks = a ::ₘ (a + (a + a)) ::ₘ (a ::ₘ (a + a) ::ₘ (a + a) ::ₘ 0) := by
    rw [hx]; t3perm
  have x22 : x.blocks = (a + a) ::ₘ (a + a) ::ₘ (a ::ₘ a ::ₘ (a + (a + a)) ::ₘ 0) := by
    rw [hx]; t3perm
  have x23 : x.blocks = (a + a) ::ₘ (a + (a + a)) ::ₘ (a ::ₘ a ::ₘ (a + a) ::ₘ 0) := by
    rw [hx]; t3perm
  obtain ⟨E11, i11, k11⟩ := isAt_exists x hx
  obtain ⟨E12, i12, k12⟩ := isAt_exists x x12
  obtain ⟨E13, i13, k13⟩ := isAt_exists x x13
  obtain ⟨E22, i22, k22⟩ := isAt_exists x x22
  obtain ⟨E23, i23, k23⟩ := isAt_exists x x23
  let A11 : Set.Ici x := ⟨E11, i11.cov.le⟩
  let A12 : Set.Ici x := ⟨E12, i12.cov.le⟩
  let A13 : Set.Ici x := ⟨E13, i13.cov.le⟩
  let A22 : Set.Ici x := ⟨E22, i22.cov.le⟩
  let A23 : Set.Ici x := ⟨E23, i23.cov.le⟩
  -- the elements `{4, 2, 3}`, `{5, 2, 2}` above `aa` and `{3, 3, 3}` above `a, 2a`
  have k11a : E11.blocks = (a + a) ::ₘ (a + a) ::ₘ ((a + a) ::ₘ (a + (a + a)) ::ₘ 0) := k11
  have k11b : E11.blocks = (a + a) ::ₘ (a + (a + a)) ::ₘ ((a + a) ::ₘ (a + a) ::ₘ 0) := by
    rw [k11]; t3perm
  have k12a : E12.blocks = a ::ₘ (a + a) ::ₘ ((a + (a + a)) ::ₘ (a + (a + a)) ::ₘ 0) := by
    rw [k12]; t3perm
  obtain ⟨G4, g4, kG4⟩ := isAt_exists E11 k11a
  obtain ⟨G5, g5, kG5⟩ := isAt_exists E11 k11b
  obtain ⟨G1, g1, kG1⟩ := isAt_exists E12 k12a
  let C4 : Set.Ici x := ⟨G4, le_trans i11.cov.le g4.cov.le⟩
  let C5 : Set.Ici x := ⟨G5, le_trans i11.cov.le g5.cov.le⟩
  let Z1 : Set.Ici x := ⟨G1, le_trans i12.cov.le g1.cov.le⟩
  have n2 : a + a ≠ 0 := by t6c
  have n3 : a + (a + a) ≠ 0 := by t6c
  have c12_4 : E12 ⋖ G4 := (covBy_iff_split E12 G4).mpr ⟨a, a + (a + a),
    (a + (a + a)) ::ₘ (a + a) ::ₘ 0, a0, n3, by rw [k12]; t3perm,
    by rw [kG4, show a + a + (a + a) = a + (a + (a + a)) by abel]; t3perm⟩
  have c13_4 : E13 ⋖ G4 := (covBy_iff_split E13 G4).mpr ⟨a, a + a,
    (a + (a + (a + a))) ::ₘ (a + a) ::ₘ 0, a0, n2, by rw [k13]; t3perm,
    by rw [kG4, show a + a + (a + a) = a + (a + (a + a)) by abel]; t3perm⟩
  have c13_5 : E13 ⋖ G5 := (covBy_iff_split E13 G5).mpr ⟨a + (a + (a + a)), a,
    (a + a) ::ₘ (a + a) ::ₘ 0, by t6c, a0, by rw [k13]; t3perm,
    by rw [kG5, show a + a + (a + (a + a)) = a + (a + (a + a)) + a by abel]⟩
  have c22_4 : E22 ⋖ G4 := (covBy_iff_split E22 G4).mpr ⟨a, a,
    ((a + a) + (a + a)) ::ₘ (a + (a + a)) ::ₘ 0, a0, a0, by rw [k22]; t3perm,
    by rw [kG4]; t3perm⟩
  have c23_5 : E23 ⋖ G5 := (covBy_iff_split E23 G5).mpr ⟨a, a,
    ((a + a) + (a + (a + a))) ::ₘ (a + a) ::ₘ 0, a0, a0, by rw [k23]; t3perm,
    by rw [kG5]; t3perm⟩
  -- the numbers of upper covers in `x`
  have N11 : npairs E11.blocks = 2 := by rw [k11]; exact t6_N11 ka
  have N12 : 3 ≤ npairs E12.blocks := by rw [k12]; exact t6_N12 ka
  have N13 : 3 ≤ npairs E13.blocks := by rw [k13]; exact t6_N13 ka
  have N22 : 3 ≤ npairs E22.blocks := by rw [k22]; exact t6_N22 ka
  have N23 : 3 ≤ npairs E23.blocks := by rw [k23]; exact t6_N23 ka
  have NC4 : npairs G4.blocks = 3 := by rw [kG4]; exact t6_NC4 ka
  have NC5 : npairs G5.blocks = 2 := by rw [kG5]; exact t6_NC5 ka
  have NZ1 : npairs G1.blocks ≤ 1 := by rw [kG1]; exact t5_np_uuu _
  -- the forms of the atoms of `y`
  have y11 : y.blocks = P ::ₘ P ::ₘ ((P + P) ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) := hy
  have y12 : y.blocks = P ::ₘ (P + P) ::ₘ (P ::ₘ (P + P) ::ₘ (P + (P + P)) ::ₘ 0) := by
    rw [hy]; t3perm
  have y13 : y.blocks = P ::ₘ (P + (P + P)) ::ₘ (P ::ₘ (P + P) ::ₘ (P + P) ::ₘ 0) := by
    rw [hy]; t3perm
  have y22 : y.blocks = (P + P) ::ₘ (P + P) ::ₘ (P ::ₘ P ::ₘ (P + (P + P)) ::ₘ 0) := by
    rw [hy]; t3perm
  have y23 : y.blocks = (P + P) ::ₘ (P + (P + P)) ::ₘ (P ::ₘ P ::ₘ (P + P) ::ₘ 0) := by
    rw [hy]; t3perm
  have iso : ∀ E : Set.Ici x, npairs E.1.blocks = npairs (Φ E).1.blocks := npairs_iso Φ
  have dif : ∀ {E F : MultisetPartition s} {p q p' q' : Multiset α}, IsAt x E p q →
      IsAt x F p' q' → ¬ PEq p q p' q' → E ≠ F := by
    intro E F p q p' q' i j n e
    subst e
    exact n (i.pair j)
  have injΦ : ∀ {U V : Set.Ici x}, U.1 ≠ V.1 → (Φ U).1 ≠ (Φ V).1 := by
    intro U V h e
    exact h (congrArg Subtype.val (Φ.injective (Subtype.ext e)))
  have n1112 : (Φ A11).1 ≠ (Φ A12).1 := injΦ (dif i11 i12 (by t6np))
  have n1113 : (Φ A11).1 ≠ (Φ A13).1 := injΦ (dif i11 i13 (by t6np))
  have n1122 : (Φ A11).1 ≠ (Φ A22).1 := injΦ (dif i11 i22 (by t6np))
  have n1123 : (Φ A11).1 ≠ (Φ A23).1 := injΦ (dif i11 i23 (by t6np))
  have n1213 : (Φ A12).1 ≠ (Φ A13).1 := injΦ (dif i12 i13 (by t6np))
  have n1222 : (Φ A12).1 ≠ (Φ A22).1 := injΦ (dif i12 i22 (by t6np))
  have n1223 : (Φ A12).1 ≠ (Φ A23).1 := injΦ (dif i12 i23 (by t6np))
  have n1322 : (Φ A13).1 ≠ (Φ A22).1 := injΦ (dif i13 i22 (by t6np))
  have n1323 : (Φ A13).1 ≠ (Φ A23).1 := injΦ (dif i13 i23 (by t6np))
  have n2223 : (Φ A22).1 ≠ (Φ A23).1 := injΦ (dif i22 i23 (by t6np))
  -- the atom `aa` goes to the atom `PP`
  obtain ⟨d1, d2, j11⟩ := isAt_of_cov (push_atom x y Φ A11 i11.cov)
  have j11' : IsAt y (Φ A11).1 P P := by
    have h := iso A11
    rw [show A11.1 = E11 from rfl, N11] at h
    rcases t6_cls hy e12 e13 e23 j11 with g | g | g | g | g <;> replace j11 := j11.of_peq g
    · exact j11
    · rw [t3_isAt_blk j11 y12] at h; have := t6_N12 kP; omega
    · rw [t3_isAt_blk j11 y13] at h; have := t6_N13 kP; omega
    · rw [t3_isAt_blk j11 y22] at h; have := t6_N22 kP; omega
    · rw [t3_isAt_blk j11 y23] at h; have := t6_N23 kP; omega
  have b11 := t3_isAt_blk j11' y11
  -- the covers `C4`, `C5` and `Z1`, pushed to `y`
  have p4 : (Φ A11).1 ⋖ (Φ C4).1 := push_cov x y Φ (E := A11) (Z := C4) g4.cov
  have p5 : (Φ A11).1 ⋖ (Φ C5).1 := push_cov x y Φ (E := A11) (Z := C5) g5.cov
  have NC4' : npairs (Φ C4).1.blocks = 3 := by rw [← iso C4]; exact NC4
  have NC5' : npairs (Φ C5).1.blocks = 2 := by rw [← iso C5]; exact NC5
  have NZ1' : npairs (Φ Z1).1.blocks ≤ 1 := by rw [← iso Z1]; exact NZ1
  obtain ⟨m4, hm4, cm4⟩ := t6_F1 kP b11 p4 NC4'
  obtain ⟨m5, hm5, cm5⟩ := t6_F2 kP b11 p5 NC5'
  have k5_12 : ∀ E : Set.Ici x, E.1 ⋖ C5.1 → IsAt y (Φ E).1 P (P + P) → False := by
    intro E hc j
    exact t6_F4 kP (t3_isAt_blk j y12) (push_cov x y Φ hc) NC5'
  have k5_22 : ∀ E : Set.Ici x, E.1 ⋖ C5.1 → IsAt y (Φ E).1 (P + P) (P + P) → False := by
    intro E hc j
    exact t6_F5 kP (t3_isAt_blk j y22) (push_cov x y Φ hc) NC5' m5 hm5 cm5
  have k4_23 : ∀ E : Set.Ici x, E.1 ⋖ C4.1 → IsAt y (Φ E).1 (P + P) (P + (P + P)) → False := by
    intro E hc j
    exact t6_F3 kP (t3_isAt_blk j y23) (push_cov x y Φ hc) m4 hm4 cm4
  have kZ_22 : ∀ E : Set.Ici x, E.1 ⋖ Z1.1 → IsAt y (Φ E).1 (P + P) (P + P) → False := by
    intro E hc j
    have := t6_F6 kP (t3_isAt_blk j y22) (push_cov x y Φ hc)
    omega
  -- the finish
  have finish : IsAt y (Φ A12).1 P (P + P) → IsAt y (Φ A13).1 P (P + (P + P)) →
      IsAt y (Φ A22).1 (P + P) (P + P) → IsAt y (Φ A23).1 (P + P) (P + (P + P)) →
      ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
        (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
    intro kB kC kD kE
    let π : Multiset α → Multiset β :=
      fun v => if v = a then P else if v = a + a then P + P else P + (P + P)
    have πa : π a = P := if_pos rfl
    have πb : π (a + a) = P + P := by
      show (if a + a = a then P else if a + a = a + a then P + P else P + (P + P)) = P + P
      rw [if_neg d12.symm, if_pos rfl]
    have πc : π (a + (a + a)) = P + (P + P) := by
      show (if a + (a + a) = a then P else if a + (a + a) = a + a then P + P
        else P + (P + P)) = P + (P + P)
      rw [if_neg d13.symm, if_neg d23.symm]
    refine ⟨π, ?_, ?_, ?_⟩
    · rw [hx, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.map_zero, πa, πb, πc, hy]
    · intro u hu v hv huv
      rw [hx] at hu hv
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self_left] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [πa, πb, πc] at huv <;>
        first | rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
    · intro e u v h
      rcases t6_cls hx d12 d13 d23 h with hp | hp | hp | hp | hp
      · have : e = A11 := Subtype.ext ((h.of_peq hp).eq i11)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa] at h2
        exact j11'.of_peq h2.symm'
      · have : e = A12 := Subtype.ext ((h.of_peq hp).eq i12)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa, πb] at h2
        exact kB.of_peq h2.symm'
      · have : e = A13 := Subtype.ext ((h.of_peq hp).eq i13)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa, πc] at h2
        exact kC.of_peq h2.symm'
      · have : e = A22 := Subtype.ext ((h.of_peq hp).eq i22)
        subst this
        have h2 := t3_peq_map π hp
        rw [πb] at h2
        exact kD.of_peq h2.symm'
      · have : e = A23 := Subtype.ext ((h.of_peq hp).eq i23)
        subst this
        have h2 := t3_peq_map π hp
        rw [πb, πc] at h2
        exact kE.of_peq h2.symm'
  obtain ⟨f1, f2, j12⟩ := isAt_of_cov (push_atom x y Φ A12 i12.cov)
  obtain ⟨f3, f4, j13⟩ := isAt_of_cov (push_atom x y Φ A13 i13.cov)
  obtain ⟨f5, f6, j22⟩ := isAt_of_cov (push_atom x y Φ A22 i22.cov)
  obtain ⟨f7, f8, j23⟩ := isAt_of_cov (push_atom x y Φ A23 i23.cov)
  rcases t6_cls hy e12 e13 e23 j12 with g | g | g | g | g <;> replace j12 := j12.of_peq g <;>
    rcases t6_cls hy e12 e13 e23 j13 with g | g | g | g | g <;> replace j13 := j13.of_peq g <;>
    rcases t6_cls hy e12 e13 e23 j22 with g | g | g | g | g <;> replace j22 := j22.of_peq g <;>
    rcases t6_cls hy e12 e13 e23 j23 with g | g | g | g | g <;> replace j23 := j23.of_peq g <;>
    first
    | exact absurd (j11'.eq j12) n1112
    | exact absurd (j11'.eq j13) n1113
    | exact absurd (j11'.eq j22) n1122
    | exact absurd (j11'.eq j23) n1123
    | exact absurd (j12.eq j13) n1213
    | exact absurd (j12.eq j22) n1222
    | exact absurd (j12.eq j23) n1223
    | exact absurd (j13.eq j22) n1322
    | exact absurd (j13.eq j23) n1323
    | exact absurd (j22.eq j23) n2223
    | exact (k5_12 A13 c13_5 j13).elim
    | exact (k5_22 A13 c13_5 j13).elim
    | exact (k4_23 A13 c13_4 j13).elim
    | exact (k5_12 A23 c23_5 j23).elim
    | exact (k5_22 A23 c23_5 j23).elim
    | exact (k4_23 A12 c12_4 j12).elim
    | exact (k4_23 A22 c22_4 j22).elim
    | exact (kZ_22 A12 g1.cov j12).elim
    | exact finish j12 j13 j22 j23

theorem t6_np_x {γ : Type*} [DecidableEq γ] {a : Multiset γ} (ka : 0 < Multiset.card a) :
    npairs (a ::ₘ a ::ₘ (a + a) ::ₘ (a + a) ::ₘ (a + (a + a)) ::ₘ 0) = 5 := by
  have d12 : a ≠ a + a := by t6c
  have d13 : a ≠ a + (a + a) := by t6c
  have d23 : a + a ≠ a + (a + a) := by t6c
  rw [t3_npairs_cons_one (by simp) (by simp [d12, d13]),
    npairs_cons_out (by simp [d12, d13]), t5_np_uuw d23]
  have : ((a + a) ::ₘ (a + a) ::ₘ (a + (a + a)) ::ₘ (0 : Multiset (Multiset γ))).toFinset.card
      = 2 := by simp [d23]
  omega

/-- **The shape of five blocks with five upper covers.** -/
theorem t6_shape221 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (hc : W.card = 5)
    (hn : npairs W = 5) :
    ∃ p q r, W = p ::ₘ p ::ₘ q ::ₘ q ::ₘ r ::ₘ 0 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  by_cases h2 : ∃ u, 2 ≤ W.count u
  · obtain ⟨u, hu⟩ := h2
    obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < W.count u by omega))
    have hu1 : 0 < W1.count u := by rw [Multiset.count_cons_self] at hu; omega
    obtain ⟨W2, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hu1)
    have hc3 : W2.card = 3 := by simp at hc; omega
    obtain ⟨v, w, z, rfl⟩ := Multiset.card_eq_three.mp hc3
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at hn ⊢
    by_cases hu3 : u = v ∨ u = w ∨ u = z
    · exfalso
      have e : ∃ p q, u ::ₘ u ::ₘ v ::ₘ w ::ₘ z ::ₘ (0 : Multiset γ) =
          u ::ₘ u ::ₘ u ::ₘ p ::ₘ q ::ₘ 0 := by
        rcases hu3 with rfl | rfl | rfl
        · exact ⟨w, z, rfl⟩
        · exact ⟨v, z, by t3perm⟩
        · exact ⟨v, w, by t3perm⟩
      obtain ⟨p, q, e⟩ := e
      rw [e, npairs_cons_two (by simp)] at hn
      have h1 := npairs_cons_le (X := u ::ₘ p ::ₘ q ::ₘ (0 : Multiset γ)) (z := u) (by simp)
      have h3 : npairs (u ::ₘ p ::ₘ q ::ₘ (0 : Multiset γ)) ≤ 3 :=
        le_trans (t3_npairs_le_choose _) (by
          rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero]
          decide)
      omega
    · simp only [not_or] at hu3
      obtain ⟨huv, huw, huz⟩ := hu3
      rw [t3_npairs_cons_one (by simp) (by simp [huv, huw, huz]),
        npairs_cons_out (by simp [huv, huw, huz])] at hn
      by_cases hvw : v = w
      · subst hvw
        by_cases hvz : v = z
        · subst hvz
          exfalso
          have := t5_np_uuu v
          have h3 : (v ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)).toFinset.card = 1 := by simp
          omega
        · exact ⟨u, v, z, rfl, huv, huz, hvz⟩
      by_cases hvz : v = z
      · subst hvz
        exact ⟨u, v, w, by t3perm, huv, huw, hvw⟩
      by_cases hwz : w = z
      · subst hwz
        exact ⟨u, w, v, by t3perm, huw, huv, Ne.symm hvw⟩
      exfalso
      rw [t3_np3 hvw hvz hwz, Multiset.toFinset_card_of_nodup (by simp [hvw, hvz, hwz])] at hn
      simp at hn
  · exfalso
    have hnd : W.Nodup := Multiset.nodup_iff_count_le_one.mpr (fun z => by
      by_contra hz
      exact h2 ⟨z, by omega⟩)
    have h := hnd.powersetCard (n := 2)
    unfold npairs at hn
    rw [Multiset.toFinset_card_of_nodup h, Multiset.card_powersetCard, hc] at hn
    exact absurd hn (by decide)

set_option maxHeartbeats 1000000 in
/-- **(A) for `{a, a, 2a, 2a, 3a}`.** -/
theorem multiA_aa22c (x : MultisetPartition s) (y : MultisetPartition t) {a b c : Multiset α}
    (hx : x.blocks = a ::ₘ a ::ₘ b ::ₘ b ::ₘ c ::ₘ 0) (hb : a + a = b) (hc : a + b = c)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  subst hb
  subst hc
  have h0x : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have ka : 0 < Multiset.card a := Multiset.card_pos.mpr (h0x a (by rw [hx]; simp))
  have d12 : a ≠ a + a := by t6c
  have d13 : a ≠ a + (a + a) := by t6c
  have d23 : a + a ≠ a + (a + a) := by t6c
  -- the shape of `y`
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by rw [hx]; simp)
  have hnp : npairs y.blocks = 5 := by
    have hbot : Φ ⟨x, le_refl x⟩ = ⟨y, le_refl y⟩ := fI_zero y _ (by rw [fI_iso]; simp [fI])
    have h := npairs_iso Φ ⟨x, le_refl x⟩
    rw [hbot] at h
    rw [← h, hx]
    exact t6_np_x ka
  obtain ⟨p, q, r, hy, nPQ, nPR, nQR⟩ := t6_shape221 (by rw [← hcard, hx]; simp) hnp
  have h0y : ∀ w ∈ y.blocks, w ≠ 0 := y.blocks_ne_zero
  have kp : 0 < Multiset.card p := Multiset.card_pos.mpr (h0y p (by rw [hy]; simp))
  have kq : 0 < Multiset.card q := Multiset.card_pos.mpr (h0y q (by rw [hy]; simp))
  have kr : 0 < Multiset.card r := Multiset.card_pos.mpr (h0y r (by rw [hy]; simp))
  -- every atom of `x` has at most four upper covers
  have x12 : x.blocks = a ::ₘ (a + a) ::ₘ (a ::ₘ (a + a) ::ₘ (a + (a + a)) ::ₘ 0) := by
    rw [hx]; t3perm
  have x13 : x.blocks = a ::ₘ (a + (a + a)) ::ₘ (a ::ₘ (a + a) ::ₘ (a + a) ::ₘ 0) := by
    rw [hx]; t3perm
  have x22 : x.blocks = (a + a) ::ₘ (a + a) ::ₘ (a ::ₘ a ::ₘ (a + (a + a)) ::ₘ 0) := by
    rw [hx]; t3perm
  have x23 : x.blocks = (a + a) ::ₘ (a + (a + a)) ::ₘ (a ::ₘ a ::ₘ (a + a) ::ₘ 0) := by
    rw [hx]; t3perm
  have xN4 : ∀ E : Set.Ici x, x ⋖ E.1 → npairs E.1.blocks ≤ 4 := by
    intro E hE
    obtain ⟨u, v, i⟩ := isAt_of_cov hE
    rcases t6_cls hx d12 d13 d23 i with g | g | g | g | g <;> replace i := i.of_peq g
    · rw [t3_isAt_blk i hx, t6_N11 ka]; omega
    · rw [t3_isAt_blk i x12]; exact t6_U12
    · rw [t3_isAt_blk i x13]; exact t6_U13
    · rw [t3_isAt_blk i x22]; exact t5_np_zuuw_le _ _ _
    · rw [t3_isAt_blk i x23]; exact t5_np_zuuw_le _ _ _
  have yN4 : ∀ F : Set.Ici y, y ⋖ F.1 → npairs F.1.blocks ≤ 4 := by
    intro F hF
    have h1 := xN4 (Φ.symm F) (pull_atom x y Φ F hF)
    have h2 := npairs_iso Φ (Φ.symm F)
    rw [Φ.apply_symm_apply] at h2
    omega
  -- no atom with six covers: `r = p + q`
  have hR : p + q = r := by
    have hy' : y.blocks = p ::ₘ q ::ₘ (p ::ₘ q ::ₘ r ::ₘ 0) := by rw [hy]; t3perm
    obtain ⟨F, iF, kF⟩ := isAt_exists y hy'
    have h := yN4 ⟨F, iF.cov.le⟩ iF.cov
    change npairs F.blocks ≤ 4 at h
    rw [kF] at h
    by_contra hne
    rw [t5_np6 (by t6c) (by t6c) hne nPQ nPR nQR] at h
    omega
  -- the atom with two covers
  obtain ⟨E11, i11, k11⟩ := isAt_exists x hx
  let A11 : Set.Ici x := ⟨E11, i11.cov.le⟩
  obtain ⟨d1, d2, j11⟩ := isAt_of_cov (push_atom x y Φ A11 i11.cov)
  have h11 : npairs (Φ A11).1.blocks = 2 := by
    rw [← npairs_iso Φ A11]
    show npairs E11.blocks = 2
    rw [k11]; exact t6_N11 ka
  have kpr : Multiset.card r = Multiset.card p + Multiset.card q := by
    rw [← hR, Multiset.card_add]
  have two : p + p = q ∨ q + q = p := by
    rcases t6_cls hy nPQ nPR nQR j11 with g | g | g | g | g <;> replace j11 := j11.of_peq g
    · by_cases e : p + p = q
      · exact Or.inl e
      exfalso
      have e' : p + p ≠ r := fun h => nPQ (add_left_cancel (h.trans hR.symm))
      rw [t3_isAt_blk j11 hy, npairs_cons_out (by simp [e, e']), t5_np_uuw nQR] at h11
      have : (q ::ₘ q ::ₘ r ::ₘ (0 : Multiset (Multiset β))).toFinset.card = 2 := by
        simp [nQR]
      omega
    · exfalso
      have hy' : y.blocks = p ::ₘ q ::ₘ (p ::ₘ q ::ₘ r ::ₘ 0) := by rw [hy]; t3perm
      rw [t3_isAt_blk j11 hy', hR,
        show r ::ₘ p ::ₘ q ::ₘ r ::ₘ (0 : Multiset (Multiset β)) = p ::ₘ r ::ₘ r ::ₘ q ::ₘ 0 by
          t3perm] at h11
      have := t5_np_zuuw_ge nPR (Ne.symm nQR)
      omega
    · exfalso
      have hy' : y.blocks = p ::ₘ r ::ₘ (p ::ₘ q ::ₘ q ::ₘ 0) := by rw [hy]; t3perm
      rw [t3_isAt_blk j11 hy',
        show (p + r) ::ₘ p ::ₘ q ::ₘ q ::ₘ (0 : Multiset (Multiset β)) =
          (p + r) ::ₘ q ::ₘ q ::ₘ p ::ₘ 0 by t3perm] at h11
      have := t5_np_zuuw_ge (z := p + r) (u := q) (w := p) (by t6c) (Ne.symm nPQ)
      omega
    · by_cases e : q + q = p
      · exact Or.inr e
      exfalso
      have e' : q + q ≠ r := fun h => nPQ (add_right_cancel ((h.trans hR.symm).symm))
      have hy' : y.blocks = q ::ₘ q ::ₘ (p ::ₘ p ::ₘ r ::ₘ 0) := by rw [hy]; t3perm
      rw [t3_isAt_blk j11 hy', npairs_cons_out (by simp [e, e']), t5_np_uuw nPR] at h11
      have : (p ::ₘ p ::ₘ r ::ₘ (0 : Multiset (Multiset β))).toFinset.card = 2 := by
        simp [nPR]
      omega
    · exfalso
      have hy' : y.blocks = q ::ₘ r ::ₘ (p ::ₘ p ::ₘ q ::ₘ 0) := by rw [hy]; t3perm
      rw [t3_isAt_blk j11 hy'] at h11
      have := t5_np_zuuw_ge (z := q + r) (u := p) (w := q) (by t6c) nPQ
      omega
  rcases two with e | e
  · subst e
    subst hR
    exact t6_core x y hx hy Φ
  · subst e
    subst hR
    exact t6_core x y hx (P := q) (by rw [hy, show q + q + q = q + (q + q) by abel]; t3perm) Φ

end multiT3b

end OMA.S_oeis_a369713
