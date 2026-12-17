import ClassificationMultiS4
import ClassificationMultiCov

/-!
# Three different blocks, four blocks: `{a, a, b, c}`

`multiA_aabc`: if `x` has the blocks `a, a, b, c` (pairwise different) with no relation
`2a ∈ {b, c}`, `a + b = c`, `a + c = b`, `b + c = a`, then every isomorphism
`[x, 1̂] ≃o [y, 1̂]` comes from a bijection of blocks that sends atoms to atoms.

The proof counts upper covers (`npairs`, `ClassificationMultiCov`): the shape of `y`, the atom
merging `b, c` (two covers, the others three), and a triangle of `y` that separates the atom
merging `a, a` from the atoms merging `a, b` and `a, c`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

set_option hygiene false in
local macro "t3perm" : tactic =>
  `(tactic| first | done | rfl | (simp only [← Multiset.singleton_add]; abel))

set_option hygiene false in
local macro "t3ne" : tactic => `(tactic| first
  | exact hab e1 | exact hab e2 | exact hac e1 | exact hac e2
  | exact hab e1.symm | exact hab e2.symm | exact hac e1.symm | exact hac e2.symm
  | exact r5 e1.symm | exact r5 e2.symm | exact r5 e1 | exact r5 e2)

section multiT3

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-! ### Counting pairs in small multisets -/

theorem t3_npairs_le_choose {γ : Type*} [DecidableEq γ] (W : Multiset γ) :
    npairs W ≤ W.card.choose 2 := by
  unfold npairs
  calc ((W.powersetCard 2).toFinset).card ≤ (W.powersetCard 2).card :=
        Multiset.toFinset_card_le _
    _ = W.card.choose 2 := Multiset.card_powersetCard _ _

theorem t3_npairs_cons_types {γ : Type*} [DecidableEq γ] (z : γ) (X : Multiset γ) :
    npairs (z ::ₘ X) ≤ npairs X + X.toFinset.card := by
  unfold npairs
  rw [pairs_cons]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem t3_npairs_cons_one {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ} (hz : z ∈ X)
    (h1 : X.count z = 1) : npairs (z ::ₘ X) = npairs X + 1 := by
  apply le_antisymm (npairs_cons_le hz)
  unfold npairs
  rw [pairs_cons]
  have hn : z ::ₘ ({z} : Multiset γ) ∉ (X.powersetCard 2).toFinset := by
    rw [Multiset.mem_toFinset, Multiset.mem_powersetCard]
    rintro ⟨hle, -⟩
    have := Multiset.count_le_of_le z hle
    simp only [Multiset.count_cons_self, Multiset.count_singleton_self] at this
    omega
  have hm : z ::ₘ ({z} : Multiset γ) ∈ X.toFinset.image (fun w => z ::ₘ {w}) :=
    Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩
  calc ((X.powersetCard 2).toFinset).card + 1
      = (insert (z ::ₘ ({z} : Multiset γ)) (X.powersetCard 2).toFinset).card :=
        (Finset.card_insert_of_notMem hn).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset (Finset.mem_union_right _ hm)
        Finset.subset_union_left)

theorem t3_np1 {γ : Type*} [DecidableEq γ] (u : γ) : npairs (u ::ₘ (0 : Multiset γ)) = 0 := by
  have h := t3_npairs_le_choose (u ::ₘ (0 : Multiset γ))
  rw [Multiset.card_cons, Multiset.card_zero, Nat.choose_eq_zero_of_lt (by norm_num)] at h
  omega

theorem t3_np2 {γ : Type*} [DecidableEq γ] (u v : γ) : npairs (u ::ₘ v ::ₘ (0 : Multiset γ)) ≤ 1 := by
  have h := t3_npairs_le_choose (u ::ₘ v ::ₘ (0 : Multiset γ))
  rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_zero, Nat.choose_self] at h
  exact h

theorem t3_tf2 {γ : Type*} [DecidableEq γ] {v w : γ} (hvw : v ≠ w) :
    (v ::ₘ w ::ₘ (0 : Multiset γ)).toFinset.card = 2 := by
  rw [Multiset.toFinset_card_of_nodup (by simp [hvw])]
  simp

theorem t3_np3 {γ : Type*} [DecidableEq γ] {u v w : γ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    npairs (u ::ₘ v ::ₘ w ::ₘ (0 : Multiset γ)) = 3 := by
  rw [npairs_cons_out (by simp [huv, huw]), npairs_cons_out (by simp [hvw]), t3_np1, t3_tf2 hvw]
  simp

theorem t3_np_zuu {γ : Type*} [DecidableEq γ] (z u : γ) :
    npairs (z ::ₘ u ::ₘ u ::ₘ (0 : Multiset γ)) ≤ 2 := by
  have h1 := t3_npairs_cons_types z (u ::ₘ u ::ₘ (0 : Multiset γ))
  have h2 := t3_np2 u u
  have h3 : (u ::ₘ u ::ₘ (0 : Multiset γ)).toFinset.card = 1 := by simp
  omega

theorem t3_np_uuuw {γ : Type*} [DecidableEq γ] (u w : γ) :
    npairs (u ::ₘ u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) ≤ 2 := by
  rw [npairs_cons_two (by simp)]
  have h1 := npairs_cons_le (X := u ::ₘ w ::ₘ (0 : Multiset γ)) (z := u) (by simp)
  have h2 := t3_np2 u w
  omega

theorem t3_np_uuvv {γ : Type*} [DecidableEq γ] (u v : γ) :
    npairs (u ::ₘ u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)) ≤ 3 := by
  have h1 := npairs_cons_le (X := u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)) (z := u) (by simp)
  have h2 := t3_np_zuu u v
  omega

theorem t3_np_aabc {γ : Type*} [DecidableEq γ] {a b c : γ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : npairs (a ::ₘ a ::ₘ b ::ₘ c ::ₘ (0 : Multiset γ)) = 4 := by
  rw [t3_npairs_cons_one (by simp) (by simp [hab, hac]), t3_np3 hab hac hbc]

/-- **The shape of four blocks with four upper covers.** -/
theorem t3_shape4 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (hc : W.card = 4)
    (hn : npairs W = 4) :
    ∃ u v w, W = u ::ₘ u ::ₘ v ::ₘ w ::ₘ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  by_cases h2 : ∃ u, 2 ≤ W.count u
  · obtain ⟨u, hu⟩ := h2
    obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (show 0 < W.count u by omega))
    have hu1 : 0 < W1.count u := by rw [Multiset.count_cons_self] at hu; omega
    obtain ⟨W2, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hu1)
    have hc2 : W2.card = 2 := by simp at hc; omega
    obtain ⟨v, w, rfl⟩ := Multiset.card_eq_two.mp hc2
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at hn ⊢
    by_cases huv : u = v
    · subst huv
      have := t3_np_uuuw u w
      omega
    by_cases huw : u = w
    · subst huw
      have e : u ::ₘ u ::ₘ v ::ₘ u ::ₘ (0 : Multiset γ) = u ::ₘ u ::ₘ u ::ₘ v ::ₘ 0 := by t3perm
      rw [e] at hn
      have := t3_np_uuuw u v
      omega
    by_cases hvw : v = w
    · subst hvw
      have := t3_np_uuvv u v
      omega
    exact ⟨u, v, w, rfl, huv, huw, hvw⟩
  · exfalso
    have hnd : W.Nodup := Multiset.nodup_iff_count_le_one.mpr (fun z => by
      by_contra hz
      exact h2 ⟨z, by omega⟩)
    obtain ⟨w1, hw1⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < W.card by omega)
    obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem hw1
    have hc3 : W1.card = 3 := by simp at hc; omega
    obtain ⟨w2, w3, w4, rfl⟩ := Multiset.card_eq_three.mp hc3
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at hn hnd
    have hnd' := hnd
    simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false, not_or]
      at hnd'
    obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd'
    rw [npairs_cons_out (by simp [n12, n13, n14]), t3_np3 n23 n24 n34,
      Multiset.toFinset_card_of_nodup (Multiset.nodup_cons.mp hnd).2] at hn
    simp at hn

/-! ### Small multiset facts -/

theorem t3_one {γ : Type*} {r a : γ} {R : Multiset γ} (h : r ::ₘ R = a ::ₘ a ::ₘ 0) :
    r = a ∧ R = a ::ₘ 0 := by
  have hr : r ∈ a ::ₘ a ::ₘ (0 : Multiset γ) := by rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hr
  subst hr
  exact ⟨rfl, (Multiset.cons_inj_right r).mp h⟩

theorem t3_two {γ : Type*} {r t a : γ} {R : Multiset γ} (h : r ::ₘ t ::ₘ R = a ::ₘ a ::ₘ 0) :
    r = a ∧ t = a ∧ R = 0 := by
  obtain ⟨rfl, h2⟩ := t3_one h
  have ht : t ∈ r ::ₘ (0 : Multiset γ) := by rw [← h2]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
  subst ht
  exact ⟨rfl, rfl, (Multiset.cons_inj_right t).mp h2⟩

theorem t3_isAt_blk {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y f : MultisetPartition r}
    {p q : Multiset γ} {Y : Multiset (Multiset γ)} (h : IsAt y f p q)
    (hy : y.blocks = p ::ₘ q ::ₘ Y) : f.blocks = (p + q) ::ₘ Y := by
  obtain ⟨X, h1, h2⟩ := h
  rw [h2, (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (h1.symm.trans hy))]

theorem t3_pb_peq {W M : Multiset (Multiset α)} {p q p' q' : Multiset α} (h : PB W M p q)
    (e : PEq p q p' q') : PB W M p' q' := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.swap

/-- The atoms of `{P, P, Q, R}`. -/
theorem t3_cls4 {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y f : MultisetPartition r}
    {P Q R : Multiset γ} (hy : y.blocks = P ::ₘ P ::ₘ Q ::ₘ R ::ₘ 0) (nPQ : P ≠ Q) (nPR : P ≠ R)
    (nQR : Q ≠ R) {d1 d2 : Multiset γ} (h : IsAt y f d1 d2) :
    PEq d1 d2 P P ∨ PEq d1 d2 P Q ∨ PEq d1 d2 P R ∨ PEq d1 d2 Q R := by
  obtain ⟨X, h1, -⟩ := h
  have cQ : (d1 ::ₘ d2 ::ₘ X).count Q = 1 := by
    rw [← h1, hy]; simp [Multiset.count_cons, nPQ, nPQ.symm, nQR]
  have cR : (d1 ::ₘ d2 ::ₘ X).count R = 1 := by
    rw [← h1, hy]; simp [Multiset.count_cons, nPR, nPR.symm, nQR.symm]
  have m1 : d1 ∈ P ::ₘ P ::ₘ Q ::ₘ R ::ₘ (0 : Multiset (Multiset γ)) := by rw [← hy, h1]; simp
  have m2 : d2 ∈ P ::ₘ P ::ₘ Q ::ₘ R ::ₘ (0 : Multiset (Multiset γ)) := by rw [← hy, h1]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self_left] at m1 m2
  unfold PEq
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
    simp_all [Multiset.count_cons]

/-- **No triangle covers the atoms `aa`, `bc` and `ab`** of `{a, a, b, c}`. -/
theorem t3_noT {W M : Multiset (Multiset α)} {a b c : Multiset α}
    (hW : W = a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) (h0 : ∀ x ∈ W, x ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
    (r1 : a + a ≠ b) (r2 : a + a ≠ c) (r5 : b + c ≠ a)
    (paa : PB W M a a) (pbc : PB W M b c) (pab : PB W M a b) : False := by
  have w1 : W = b ::ₘ c ::ₘ (a ::ₘ a ::ₘ 0) := by rw [hW]; t3perm
  rcases dich2 pbc with ⟨r, R, h1, h2⟩ | ⟨r, t, R, h1, h2, -, -, -, -⟩ |
      ⟨r, t, R, h1, h2, e⟩ | ⟨r, t, R, h1, h2, e⟩
  · obtain ⟨rfl, rfl⟩ := t3_one ((Multiset.cons_inj_right c).mp
      ((Multiset.cons_inj_right b).mp (h1.symm.trans w1)))
    rcases belowT h0 h1 h2 paa with h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> t3ne
  · obtain ⟨rfl, rfl, rfl⟩ := t3_two ((Multiset.cons_inj_right c).mp
      ((Multiset.cons_inj_right b).mp (h1.symm.trans w1)))
    rcases belowP h0 h1 h2 (fun e => r5 e.symm) (fun e => r5 e.symm) (fun e => r1 e.symm)
      (fun e => r2 e.symm) pab with h | h <;>
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> t3ne
  · have w2 : W = c ::ₘ b ::ₘ (a ::ₘ a ::ₘ 0) := by rw [hW]; t3perm
    have h1' : W = c ::ₘ b ::ₘ (r ::ₘ t ::ₘ R) := by rw [h1]; t3perm
    obtain ⟨rfl, rfl, -⟩ := t3_two ((Multiset.cons_inj_right b).mp
      ((Multiset.cons_inj_right c).mp (h1'.symm.trans w2)))
    exact r1 e.symm
  · have h1' : W = b ::ₘ c ::ₘ (r ::ₘ t ::ₘ R) := by rw [h1]; t3perm
    obtain ⟨rfl, rfl, -⟩ := t3_two ((Multiset.cons_inj_right c).mp
      ((Multiset.cons_inj_right b).mp (h1'.symm.trans w1)))
    exact r2 e.symm

set_option hygiene false in
local macro "t3np" : tactic => `(tactic| first
  | exact hab h1 | exact hab h2 | exact hac h1 | exact hac h2 | exact hbc h1 | exact hbc h2
  | exact hab h1.symm | exact hab h2.symm | exact hac h1.symm | exact hac h2.symm
  | exact hbc h1.symm | exact hbc h2.symm)

theorem t3_peq_map {γ δ : Type*} (f : Multiset γ → Multiset δ) {a b c d : Multiset γ}
    (h : PEq a b c d) : PEq (f a) (f b) (f c) (f d) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **(A) for `{a, a, b, c}` without relations.** -/
theorem multiA_aabc (x : MultisetPartition s) (y : MultisetPartition t) {a b c : Multiset α}
    (hx : x.blocks = a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r1 : a + a ≠ b) (r2 : a + a ≠ c) (r3 : a + b ≠ c) (r4 : a + c ≠ b) (r5 : b + c ≠ a)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have h0x : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have b0 : b ≠ 0 := h0x b (by rw [hx]; simp)
  have c0 : c ≠ 0 := h0x c (by rw [hx]; simp)
  have x1 : x.blocks = a ::ₘ b ::ₘ (a ::ₘ c ::ₘ 0) := by rw [hx]; t3perm
  have x2 : x.blocks = a ::ₘ c ::ₘ (a ::ₘ b ::ₘ 0) := by rw [hx]; t3perm
  have x3 : x.blocks = b ::ₘ c ::ₘ (a ::ₘ a ::ₘ 0) := by rw [hx]; t3perm
  obtain ⟨Ea, ia, ka⟩ := isAt_exists x hx
  obtain ⟨Eb, ib, kb⟩ := isAt_exists x x1
  obtain ⟨Ec, ic, kc⟩ := isAt_exists x x2
  obtain ⟨Ed, iD, kd⟩ := isAt_exists x x3
  let A : Set.Ici x := ⟨Ea, ia.cov.le⟩
  let B : Set.Ici x := ⟨Eb, ib.cov.le⟩
  let C : Set.Ici x := ⟨Ec, ic.cov.le⟩
  let D : Set.Ici x := ⟨Ed, iD.cov.le⟩
  have dif : ∀ {E F : MultisetPartition s} {p q p' q' : Multiset α}, IsAt x E p q →
      IsAt x F p' q' → ¬ PEq p q p' q' → E ≠ F := by
    intro E F p q p' q' i j n e
    subst e
    exact n (i.pair j)
  have injΦ : ∀ {U V : Set.Ici x}, U.1 ≠ V.1 → (Φ U).1 ≠ (Φ V).1 := by
    intro U V h e
    exact h (congrArg Subtype.val (Φ.injective (Subtype.ext e)))
  have nAB : (Φ A).1 ≠ (Φ B).1 := injΦ (dif ia ib (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nAC : (Φ A).1 ≠ (Φ C).1 := injΦ (dif ia ic (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nAD : (Φ A).1 ≠ (Φ D).1 := injΦ (dif ia iD (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nBC : (Φ B).1 ≠ (Φ C).1 := injΦ (dif ib ic (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nBD : (Φ B).1 ≠ (Φ D).1 := injΦ (dif ib iD (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nCD : (Φ C).1 ≠ (Φ D).1 := injΦ (dif ic iD (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  -- the shape of `y`
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by rw [hx]; simp)
  have hnp : npairs y.blocks = 4 := by
    have hbot : Φ ⟨x, le_refl x⟩ = ⟨y, le_refl y⟩ := fI_zero y _ (by rw [fI_iso]; simp [fI])
    have h := npairs_iso Φ ⟨x, le_refl x⟩
    rw [hbot] at h
    rw [← h, hx]
    exact t3_np_aabc hab hac hbc
  obtain ⟨P, Q, R, hy, nPQ, nPR, nQR⟩ := t3_shape4 (by rw [← hcard, hx]; simp) hnp
  -- the numbers of upper covers of the atoms
  have NA : npairs Ea.blocks = 3 := by rw [ka]; exact t3_np3 r1 r2 hbc
  have NB : npairs Eb.blocks = 3 := by
    rw [kb]; exact t3_np3 (fun h => b0 (add_left_cancel (h.trans (add_zero a).symm))) r3 hac
  have NC : npairs Ec.blocks = 3 := by
    rw [kc]; exact t3_np3 (fun h => c0 (add_left_cancel (h.trans (add_zero a).symm))) r4 hab
  have kill : ∀ E : Set.Ici x, npairs E.1.blocks = 3 → IsAt y (Φ E).1 Q R → False := by
    intro E hE j
    have hy' : y.blocks = Q ::ₘ R ::ₘ (P ::ₘ P ::ₘ 0) := by rw [hy]; t3perm
    have hb := t3_isAt_blk j hy'
    have h := npairs_iso Φ E
    rw [hE, hb] at h
    have := t3_np_zuu (Q + R) P
    omega
  -- the triangle `{P + Q + R, P}` of `y`, pulled back to `x`
  have hyT : y.blocks = P ::ₘ Q ::ₘ R ::ₘ (P ::ₘ 0) := by rw [hy]; t3perm
  obtain ⟨e1, he1, hb1⟩ := isAt_exists y hyT
  obtain ⟨z1, hz1, hbz⟩ := isAt_exists e1 hb1
  obtain ⟨pPQ, pPR, pQR⟩ := tf_pb hyT hbz
  let Zy : Set.Ici y := ⟨z1, le_trans he1.cov.le hz1.cov.le⟩
  let Z : Set.Ici x := Φ.symm Zy
  have hZ : Φ Z = Zy := Φ.apply_symm_apply Zy
  have pull : ∀ {u v : Multiset β} {c' d' : Multiset α}, PB y.blocks z1.blocks u v →
      AR x y Φ c' d' u v → PB x.blocks Z.1.blocks c' d' := by
    intro u v c' d' h hA
    have h' : PB y.blocks (Φ Z).1.blocks u v := by rw [hZ]; exact h
    obtain ⟨c2, d2, hA2, hP⟩ := pull_pb x y Φ h'
    exact t3_pb_peq hP (AR.inj' hA2 hA)
  have noT := t3_noT (M := Z.1.blocks) hx h0x hab hac r1 r2 r5
  have hx' : x.blocks = a ::ₘ a ::ₘ c ::ₘ b ::ₘ 0 := by rw [hx]; t3perm
  have noT' := t3_noT (M := Z.1.blocks) hx' h0x hac hab r2 r1 (by rw [add_comm]; exact r5)
  -- the finish, given the images of `a, b, c`
  have finish : ∀ Q' R' : Multiset β, P ::ₘ P ::ₘ Q' ::ₘ R' ::ₘ 0 = y.blocks → P ≠ Q' →
      P ≠ R' → Q' ≠ R' → IsAt y (Φ A).1 P P → IsAt y (Φ B).1 P Q' → IsAt y (Φ C).1 P R' →
      IsAt y (Φ D).1 Q' R' →
      ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
        (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
    intro Q' R' hm n1 n2 n3 kA kB kC kD
    let π : Multiset α → Multiset β := fun v => if v = a then P else if v = b then Q' else R'
    have πa : π a = P := if_pos rfl
    have πb : π b = Q' := by
      show (if b = a then P else if b = b then Q' else R') = Q'
      rw [if_neg hab.symm, if_pos rfl]
    have πc : π c = R' := by
      show (if c = a then P else if c = b then Q' else R') = R'
      rw [if_neg hac.symm, if_neg hbc.symm]
    refine ⟨π, ?_, ?_, ?_⟩
    · rw [hx, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_zero, πa, πb, πc, hm]
    · intro u hu v hv huv
      rw [hx] at hu hv
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self_left] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [πa, πb, πc] at huv <;>
        first | rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
    · intro e u v h
      rcases t3_cls4 hx hab hac hbc h with hp | hp | hp | hp
      · have : e = A := Subtype.ext ((h.of_peq hp).eq ia)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa] at h2
        exact kA.of_peq h2.symm'
      · have : e = B := Subtype.ext ((h.of_peq hp).eq ib)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa, πb] at h2
        exact kB.of_peq h2.symm'
      · have : e = C := Subtype.ext ((h.of_peq hp).eq ic)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa, πc] at h2
        exact kC.of_peq h2.symm'
      · have : e = D := Subtype.ext ((h.of_peq hp).eq iD)
        subst this
        have h2 := t3_peq_map π hp
        rw [πb, πc] at h2
        exact kD.of_peq h2.symm'
  have hyS : P ::ₘ P ::ₘ R ::ₘ Q ::ₘ 0 = y.blocks := by rw [hy]; t3perm
  obtain ⟨d1, d2, jA⟩ := isAt_of_cov (push_atom x y Φ A ia.cov)
  obtain ⟨d3, d4, jB⟩ := isAt_of_cov (push_atom x y Φ B ib.cov)
  obtain ⟨d5, d6, jC⟩ := isAt_of_cov (push_atom x y Φ C ic.cov)
  obtain ⟨d7, d8, jD⟩ := isAt_of_cov (push_atom x y Φ D iD.cov)
  rcases t3_cls4 hy nPQ nPR nQR jA with gA | gA | gA | gA <;> replace jA := jA.of_peq gA <;>
    rcases t3_cls4 hy nPQ nPR nQR jB with gB | gB | gB | gB <;> replace jB := jB.of_peq gB <;>
    rcases t3_cls4 hy nPQ nPR nQR jC with gC | gC | gC | gC <;> replace jC := jC.of_peq gC <;>
    rcases t3_cls4 hy nPQ nPR nQR jD with gD | gD | gD | gD <;> replace jD := jD.of_peq gD <;>
    first
    | exact absurd (jA.eq jB) nAB
    | exact absurd (jA.eq jC) nAC
    | exact absurd (jA.eq jD) nAD
    | exact absurd (jB.eq jC) nBC
    | exact absurd (jB.eq jD) nBD
    | exact absurd (jC.eq jD) nCD
    | exact (kill A NA jA).elim
    | exact (kill B NB jB).elim
    | exact (kill C NC jC).elim
    | exact finish Q R hy.symm nPQ nPR nQR jA jB jC jD
    | exact finish R Q hyS nPR nPQ nQR.symm jA jB jC jD.swap
    | exact (noT (pull pPQ ⟨A, ia, jA⟩) (pull pQR ⟨D, iD, jD⟩) (pull pPR ⟨B, ib, jB⟩)).elim
    | exact (noT (pull pPR ⟨A, ia, jA⟩) (pull pQR ⟨D, iD, jD⟩) (pull pPQ ⟨B, ib, jB⟩)).elim
    | exact (noT' (pull pPQ ⟨A, ia, jA⟩) (pull pQR ⟨D, iD, jD⟩).swap
        (pull pPR ⟨C, ic, jC⟩)).elim
    | exact (noT' (pull pPR ⟨A, ia, jA⟩) (pull pQR ⟨D, iD, jD⟩).swap
        (pull pPQ ⟨C, ic, jC⟩)).elim

/-! ### The exceptions and the dispatch for four blocks -/

theorem t3_rel {W : Multiset (Multiset α)} {a b c : Multiset α}
    (hW : W = a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ¬ Exc W) :
    a + a ≠ b ∧ a + a ≠ c ∧ a + b ≠ c ∧ a + c ≠ b ∧ b + c ≠ a := by
  refine ⟨fun e => hE ?_, fun e => hE ?_, fun e => hE ?_, fun e => hE ?_, fun e => hE ?_⟩
  · refine Or.inr (Or.inr ⟨a, c, Ne.symm hac, fun h => hbc (e.symm.trans h.symm), ?_⟩)
    rw [hW, ← e]; simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; t3perm
  · refine Or.inr (Or.inr ⟨a, b, Ne.symm hab, fun h => hbc (h.trans e), ?_⟩)
    rw [hW, ← e]; simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; t3perm
  · rw [add_comm] at e
    refine Or.inr (Or.inl ⟨b, a, Ne.symm hab, ?_⟩)
    rw [hW, ← e]; simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; t3perm
  · rw [add_comm] at e
    refine Or.inr (Or.inl ⟨c, a, Ne.symm hac, ?_⟩)
    rw [hW, ← e]; simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; t3perm
  · refine Or.inl ⟨b, c, hbc, ?_⟩
    rw [hW, ← e]; simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]; t3perm

/-- Four blocks with three different blocks: `{a, a, b, c}`. -/
theorem t3_shape_types {γ : Type*} [DecidableEq γ] {W : Multiset γ} (hc : W.card = 4)
    (ht : W.toFinset.card = 3) :
    ∃ u v w, W = u ::ₘ u ::ₘ v ::ₘ w ::ₘ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  by_cases h2 : ∃ u, 2 ≤ W.count u
  · obtain ⟨u, hu⟩ := h2
    obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < W.count u by omega))
    have hu1 : 0 < W1.count u := by rw [Multiset.count_cons_self] at hu; omega
    obtain ⟨W2, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hu1)
    have hc2 : W2.card = 2 := by simp at hc; omega
    obtain ⟨v, w, rfl⟩ := Multiset.card_eq_two.mp hc2
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at ht ⊢
    by_cases huv : u = v
    · subst huv
      have := types_le2 (W := u ::ₘ u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) (a := u) (b := w)
        (by intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto)
      omega
    by_cases huw : u = w
    · subst huw
      have := types_le2 (W := u ::ₘ u ::ₘ v ::ₘ u ::ₘ (0 : Multiset γ)) (a := u) (b := v)
        (by intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto)
      omega
    by_cases hvw : v = w
    · subst hvw
      have := types_le2 (W := u ::ₘ u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)) (a := u) (b := v)
        (by intro z hz; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; tauto)
      omega
    exact ⟨u, v, w, rfl, huv, huw, hvw⟩
  · exfalso
    have hnd : W.Nodup := Multiset.nodup_iff_count_le_one.mpr (fun z => by
      by_contra hz
      exact h2 ⟨z, by omega⟩)
    rw [Multiset.toFinset_card_of_nodup hnd] at ht
    omega

/-- **(A) for four blocks with three different blocks**, outside the exceptions. -/
theorem multiA_k4T3 (x : MultisetPartition s) (y : MultisetPartition t)
    (hc : x.blocks.card = 4) (ht : x.blocks.toFinset.card = 3) (hE : ¬ Exc x.blocks)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  obtain ⟨a, b, c, hx, hab, hac, hbc⟩ := t3_shape_types hc ht
  obtain ⟨r1, r2, r3, r4, r5⟩ := t3_rel hx hab hac hbc hE
  exact multiA_aabc x y hx hab hac hbc r1 r2 r3 r4 r5 Φ

/-! ### Five blocks `{a, a, a, b, c}` -/

theorem t5_mono {γ : Type*} [DecidableEq γ] (z : γ) (X : Multiset γ) :
    npairs X ≤ npairs (z ::ₘ X) := by
  unfold npairs
  rw [pairs_cons]
  exact Finset.card_le_card Finset.subset_union_left

theorem t5_np2e {γ : Type*} [DecidableEq γ] {u w : γ} (h : u ≠ w) :
    npairs (u ::ₘ w ::ₘ (0 : Multiset γ)) = 1 := by
  rw [npairs_cons_out (by simp [h]), t3_np1]; simp

theorem t5_np_uuw {γ : Type*} [DecidableEq γ] {u w : γ} (h : u ≠ w) :
    npairs (u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) = 2 := by
  rw [t3_npairs_cons_one (by simp) (by simp [h]), t5_np2e h]

theorem t5_np_uuw_le {γ : Type*} [DecidableEq γ] (u w : γ) :
    npairs (u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) ≤ 2 := by
  have h1 := npairs_cons_le (X := u ::ₘ w ::ₘ (0 : Multiset γ)) (z := u) (by simp)
  have h2 := t3_np2 u w
  omega

theorem t5_np_uuu {γ : Type*} [DecidableEq γ] (u : γ) :
    npairs (u ::ₘ u ::ₘ u ::ₘ (0 : Multiset γ)) ≤ 1 := by
  rw [npairs_cons_two (by simp)]; exact t3_np2 u u

theorem t5_np_zuuu {γ : Type*} [DecidableEq γ] (z u : γ) :
    npairs (z ::ₘ u ::ₘ u ::ₘ u ::ₘ (0 : Multiset γ)) ≤ 2 := by
  have h1 := t3_npairs_cons_types z (u ::ₘ u ::ₘ u ::ₘ (0 : Multiset γ))
  have h2 := t5_np_uuu u
  have h3 : (u ::ₘ u ::ₘ u ::ₘ (0 : Multiset γ)).toFinset.card = 1 := by simp
  omega

theorem t5_np_zuuw_le {γ : Type*} [DecidableEq γ] (z u w : γ) :
    npairs (z ::ₘ u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) ≤ 4 := by
  have h1 := t3_npairs_cons_types z (u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ))
  have h2 := t5_np_uuw_le u w
  have h3 := types_le2 (W := u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) (a := u) (b := w)
    (by intro g hg; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hg; tauto)
  omega

theorem t5_np_zuuw_ge {γ : Type*} [DecidableEq γ] {z u w : γ} (hzu : z ≠ u) (huw : u ≠ w) :
    3 ≤ npairs (z ::ₘ u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)) := by
  by_cases hzw : z = w
  · subst hzw
    rw [t3_npairs_cons_one (by simp) (by simp [hzu, huw.symm]), t5_np_uuw huw]
  · rw [npairs_cons_out (by simp [hzu, hzw]), t5_np_uuw huw]
    have : (u ::ₘ u ::ₘ w ::ₘ (0 : Multiset γ)).toFinset.card = 2 := by simp [huw]
    omega

theorem t5_np6 {γ : Type*} [DecidableEq γ] {z a b c : γ} (hza : z ≠ a) (hzb : z ≠ b)
    (hzc : z ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    npairs (z ::ₘ a ::ₘ b ::ₘ c ::ₘ (0 : Multiset γ)) = 6 := by
  rw [npairs_cons_out (by simp [hza, hzb, hzc]), t3_np3 hab hac hbc,
    Multiset.toFinset_card_of_nodup (by simp [hab, hac, hbc])]
  simp

theorem t5_np_x {γ : Type*} [DecidableEq γ] {a b c : γ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : npairs (a ::ₘ a ::ₘ a ::ₘ b ::ₘ c ::ₘ (0 : Multiset γ)) = 4 := by
  rw [npairs_cons_two (by simp [hab, hac]), t3_np_aabc hab hac hbc]

theorem t5_np4d {γ : Type*} [DecidableEq γ] {a b c d : γ} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    npairs (a ::ₘ b ::ₘ c ::ₘ d ::ₘ (0 : Multiset γ)) = 6 :=
  t5_np6 hab hac had hbc hbd hcd

/-- **The shape of five blocks with four upper covers.** -/
theorem t5_shape {γ : Type*} [DecidableEq γ] {W : Multiset γ} (hc : W.card = 5)
    (hn : npairs W = 4) :
    ∃ u v w, W = u ::ₘ u ::ₘ u ::ₘ v ::ₘ w ::ₘ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  by_cases h2 : ∃ u, 2 ≤ W.count u
  · obtain ⟨u, hu⟩ := h2
    obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < W.count u by omega))
    have hu1 : 0 < W1.count u := by rw [Multiset.count_cons_self] at hu; omega
    obtain ⟨W2, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hu1)
    have hc3 : W2.card = 3 := by simp at hc; omega
    obtain ⟨v, w, z, rfl⟩ := Multiset.card_eq_three.mp hc3
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at hn ⊢
    -- bring a third copy of `u` to the front when there is one
    by_cases hu3 : u = v ∨ u = w ∨ u = z
    · have e : ∃ p q, u ::ₘ u ::ₘ v ::ₘ w ::ₘ z ::ₘ (0 : Multiset γ) =
          u ::ₘ u ::ₘ u ::ₘ p ::ₘ q ::ₘ 0 := by
        rcases hu3 with rfl | rfl | rfl
        · exact ⟨w, z, rfl⟩
        · exact ⟨v, z, by t3perm⟩
        · exact ⟨v, w, by t3perm⟩
      obtain ⟨p, q, e⟩ := e
      rw [e] at hn ⊢
      by_cases hpu : p = u
      · subst hpu
        rw [npairs_cons_two (by simp), npairs_cons_two (by simp)] at hn
        have := t5_np_uuw_le p q
        omega
      by_cases hqu : q = u
      · subst hqu
        have e2 : q ::ₘ q ::ₘ q ::ₘ p ::ₘ q ::ₘ (0 : Multiset γ) =
            q ::ₘ q ::ₘ q ::ₘ q ::ₘ p ::ₘ 0 := by t3perm
        rw [e2, npairs_cons_two (by simp), npairs_cons_two (by simp)] at hn
        have := t5_np_uuw_le q p
        omega
      by_cases hpq : p = q
      · subst hpq
        rw [npairs_cons_two (by simp)] at hn
        have h1 := npairs_cons_le (X := u ::ₘ p ::ₘ p ::ₘ (0 : Multiset γ)) (z := u) (by simp)
        have h2 := t3_np_zuu u p
        omega
      exact ⟨u, p, q, rfl, Ne.symm hpu, Ne.symm hqu, hpq⟩
    · exfalso
      simp only [not_or] at hu3
      obtain ⟨huv, huw, huz⟩ := hu3
      rw [t3_npairs_cons_one (by simp) (by simp [huv, huw, huz])] at hn
      rw [npairs_cons_out (by simp [huv, huw, huz])] at hn
      by_cases hvw : v = w
      · subst hvw
        by_cases hvz : v = z
        · subst hvz
          have := t5_np_uuu v
          have h3 : (v ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)).toFinset.card = 1 := by simp
          omega
        · rw [t5_np_uuw hvz] at hn
          have h3 : (v ::ₘ v ::ₘ z ::ₘ (0 : Multiset γ)).toFinset.card = 2 := by simp [hvz]
          omega
      by_cases hvz : v = z
      · subst hvz
        have e2 : v ::ₘ w ::ₘ v ::ₘ (0 : Multiset γ) = v ::ₘ v ::ₘ w ::ₘ 0 := by t3perm
        rw [e2, t5_np_uuw hvw] at hn
        have h3 : (v ::ₘ v ::ₘ w ::ₘ (0 : Multiset γ)).toFinset.card = 2 := by simp [hvw]
        omega
      by_cases hwz : w = z
      · subst hwz
        have e2 : v ::ₘ w ::ₘ w ::ₘ (0 : Multiset γ) = w ::ₘ w ::ₘ v ::ₘ 0 := by t3perm
        rw [e2, t5_np_uuw (Ne.symm hvw)] at hn
        have h3 : (w ::ₘ w ::ₘ v ::ₘ (0 : Multiset γ)).toFinset.card = 2 := by
          simp [Ne.symm hvw]
        omega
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

/-- The atoms of `{P, P, P, Q, R}`. -/
theorem t5_cls {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y f : MultisetPartition r}
    {P Q R : Multiset γ} (hy : y.blocks = P ::ₘ P ::ₘ P ::ₘ Q ::ₘ R ::ₘ 0) (nPQ : P ≠ Q)
    (nPR : P ≠ R) (nQR : Q ≠ R) {d1 d2 : Multiset γ} (h : IsAt y f d1 d2) :
    PEq d1 d2 P P ∨ PEq d1 d2 P Q ∨ PEq d1 d2 P R ∨ PEq d1 d2 Q R := by
  obtain ⟨X, h1, -⟩ := h
  have cQ : (d1 ::ₘ d2 ::ₘ X).count Q = 1 := by
    rw [← h1, hy]; simp [nPQ, nPQ.symm, nQR]
  have cR : (d1 ::ₘ d2 ::ₘ X).count R = 1 := by
    rw [← h1, hy]; simp [nPR, nPR.symm, nQR.symm]
  have m1 : d1 ∈ P ::ₘ P ::ₘ P ::ₘ Q ::ₘ R ::ₘ (0 : Multiset (Multiset γ)) := by
    rw [← hy, h1]; simp
  have m2 : d2 ∈ P ::ₘ P ::ₘ P ::ₘ Q ::ₘ R ::ₘ (0 : Multiset (Multiset γ)) := by
    rw [← hy, h1]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self_left] at m1 m2
  unfold PEq
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
    simp_all [Multiset.count_cons]

theorem t5_one3 {γ : Type*} {r a : γ} {R : Multiset γ} (h : r ::ₘ R = a ::ₘ a ::ₘ a ::ₘ 0) :
    r = a ∧ R = a ::ₘ a ::ₘ 0 := by
  have hr : r ∈ a ::ₘ a ::ₘ a ::ₘ (0 : Multiset γ) := by
    rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hr
  subst hr
  exact ⟨rfl, (Multiset.cons_inj_right r).mp h⟩

theorem t5_two3 {γ : Type*} {r t a : γ} {R : Multiset γ}
    (h : r ::ₘ t ::ₘ R = a ::ₘ a ::ₘ a ::ₘ 0) : r = a ∧ t = a ∧ R = a ::ₘ 0 := by
  obtain ⟨rfl, h2⟩ := t5_one3 h
  obtain ⟨rfl, h3⟩ := t3_one h2
  exact ⟨rfl, rfl, h3⟩

set_option hygiene false in
local macro "t5c" h:ident : tactic => `(tactic|
  (have hh := congrArg Multiset.card $h; simp only [Multiset.card_add] at hh; omega))

set_option hygiene false in
local macro "t5ne" : tactic => `(tactic| first
  | exact hab e1 | exact hab e2 | exact hac e1 | exact hac e2
  | exact hab e1.symm | exact hab e2.symm | exact hac e1.symm | exact hac e2.symm
  | t5c e1 | t5c e2)

/-- **With `2a = b`, no element of rank two with at most two covers is above `aa` and `bc`.** -/
theorem t5_noT {W M : Multiset (Multiset α)} {a b c : Multiset α}
    (hW : W = a ::ₘ a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) (h0 : ∀ x ∈ W, x ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (e : a + a = b) (paa : PB W M a a) (pbc : PB W M b c) (hN : npairs M ≤ 2) :
    False := by
  have ca : 0 < Multiset.card a :=
    Multiset.card_pos.mpr (h0 a (by rw [hW]; simp))
  have cc : 0 < Multiset.card c :=
    Multiset.card_pos.mpr (h0 c (by rw [hW]; simp))
  have cb : Multiset.card a + Multiset.card a = Multiset.card b := by
    rw [← Multiset.card_add, e]
  have w1 : W = b ::ₘ c ::ₘ (a ::ₘ a ::ₘ a ::ₘ 0) := by rw [hW]; t3perm
  rcases dich2 pbc with ⟨r, R, h1, h2⟩ | ⟨r, t, R, h1, h2, -, -, -, -⟩ |
      ⟨r, t, R, h1, h2, e3⟩ | ⟨r, t, R, h1, h2, e3⟩
  · obtain ⟨rfl, rfl⟩ := t5_one3 ((Multiset.cons_inj_right c).mp
      ((Multiset.cons_inj_right b).mp (h1.symm.trans w1)))
    rcases belowT h0 h1 h2 paa with h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> t5ne
  · obtain ⟨rfl, rfl, rfl⟩ := t5_two3 ((Multiset.cons_inj_right c).mp
      ((Multiset.cons_inj_right b).mp (h1.symm.trans w1)))
    rw [h2, t3_np3 (by intro h; t5c h) (by intro h; t5c h) (by intro h; t5c h)] at hN
    omega
  · have w2 : W = c ::ₘ b ::ₘ (a ::ₘ a ::ₘ a ::ₘ 0) := by rw [hW]; t3perm
    have h1' : W = c ::ₘ b ::ₘ (r ::ₘ t ::ₘ R) := by rw [h1]; t3perm
    obtain ⟨rfl, rfl, rfl⟩ := t5_two3 ((Multiset.cons_inj_right b).mp
      ((Multiset.cons_inj_right c).mp (h1'.symm.trans w2)))
    rw [h2, t3_np3 (by intro h; t5c h) (by intro h; t5c h) (fun h => hab h.symm)] at hN
    omega
  · have h1' : W = b ::ₘ c ::ₘ (r ::ₘ t ::ₘ R) := by rw [h1]; t3perm
    obtain ⟨rfl, rfl, -⟩ := t5_two3 ((Multiset.cons_inj_right c).mp
      ((Multiset.cons_inj_right b).mp (h1'.symm.trans w1)))
    exact hbc (e.symm.trans e3.symm)

/-- **(A) for `{a, a, a, b, c}`**, with any relations. -/
theorem multiA_aaabc (x : MultisetPartition s) (y : MultisetPartition t) {a b c : Multiset α}
    (hx : x.blocks = a ::ₘ a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have h0x : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have ca : 0 < Multiset.card a := Multiset.card_pos.mpr (h0x a (by rw [hx]; simp))
  have cb : 0 < Multiset.card b := Multiset.card_pos.mpr (h0x b (by rw [hx]; simp))
  have cc : 0 < Multiset.card c := Multiset.card_pos.mpr (h0x c (by rw [hx]; simp))
  have x1 : x.blocks = a ::ₘ b ::ₘ (a ::ₘ a ::ₘ c ::ₘ 0) := by rw [hx]; t3perm
  have x2 : x.blocks = a ::ₘ c ::ₘ (a ::ₘ a ::ₘ b ::ₘ 0) := by rw [hx]; t3perm
  have x3 : x.blocks = b ::ₘ c ::ₘ (a ::ₘ a ::ₘ a ::ₘ 0) := by rw [hx]; t3perm
  obtain ⟨Ea, ia, ka⟩ := isAt_exists x hx
  obtain ⟨Eb, ib, kb⟩ := isAt_exists x x1
  obtain ⟨Ec, ic, kc⟩ := isAt_exists x x2
  obtain ⟨Ed, iD, kd⟩ := isAt_exists x x3
  let A : Set.Ici x := ⟨Ea, ia.cov.le⟩
  let B : Set.Ici x := ⟨Eb, ib.cov.le⟩
  let C : Set.Ici x := ⟨Ec, ic.cov.le⟩
  let D : Set.Ici x := ⟨Ed, iD.cov.le⟩
  have dif : ∀ {E F : MultisetPartition s} {p q p' q' : Multiset α}, IsAt x E p q →
      IsAt x F p' q' → ¬ PEq p q p' q' → E ≠ F := by
    intro E F p q p' q' i j n e
    subst e
    exact n (i.pair j)
  have injΦ : ∀ {U V : Set.Ici x}, U.1 ≠ V.1 → (Φ U).1 ≠ (Φ V).1 := by
    intro U V h e
    exact h (congrArg Subtype.val (Φ.injective (Subtype.ext e)))
  have nAB : (Φ A).1 ≠ (Φ B).1 :=
    injΦ (dif ia ib (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nAC : (Φ A).1 ≠ (Φ C).1 :=
    injΦ (dif ia ic (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nAD : (Φ A).1 ≠ (Φ D).1 :=
    injΦ (dif ia iD (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nBC : (Φ B).1 ≠ (Φ C).1 :=
    injΦ (dif ib ic (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nBD : (Φ B).1 ≠ (Φ D).1 :=
    injΦ (dif ib iD (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  have nCD : (Φ C).1 ≠ (Φ D).1 :=
    injΦ (dif ic iD (by unfold PEq; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> t3np))
  -- the shape of `y`
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by rw [hx]; simp)
  have hnp : npairs y.blocks = 4 := by
    have hbot : Φ ⟨x, le_refl x⟩ = ⟨y, le_refl y⟩ := fI_zero y _ (by rw [fI_iso]; simp [fI])
    have h := npairs_iso Φ ⟨x, le_refl x⟩
    rw [hbot] at h
    rw [← h, hx]
    exact t5_np_x hab hac hbc
  obtain ⟨P, Q, R, hy, nPQ, nPR, nQR⟩ := t5_shape (by rw [← hcard, hx]; simp) hnp
  -- the numbers of upper covers of the atoms
  have NA : 3 ≤ npairs Ea.blocks := by
    rw [ka]
    have := t5_mono (a + a) (a ::ₘ b ::ₘ c ::ₘ 0)
    rw [t3_np3 hab hac hbc] at this
    exact this
  have NB : 3 ≤ npairs Eb.blocks := by
    rw [kb]; exact t5_np_zuuw_ge (by intro h; t5c h) hac
  have NC : 3 ≤ npairs Ec.blocks := by
    rw [kc]; exact t5_np_zuuw_ge (by intro h; t5c h) hab
  have kill : ∀ E : Set.Ici x, 3 ≤ npairs E.1.blocks → IsAt y (Φ E).1 Q R → False := by
    intro E hE j
    have hy' : y.blocks = Q ::ₘ R ::ₘ (P ::ₘ P ::ₘ P ::ₘ 0) := by rw [hy]; t3perm
    have hb := t3_isAt_blk j hy'
    have h := npairs_iso Φ E
    rw [hb] at h
    have := t5_np_zuuu (Q + R) P
    omega
  -- the triangle `{P + Q + R, P, P}` of `y`, pulled back to `x`
  have hyT : y.blocks = P ::ₘ Q ::ₘ R ::ₘ (P ::ₘ P ::ₘ 0) := by rw [hy]; t3perm
  obtain ⟨e1, he1, hb1⟩ := isAt_exists y hyT
  obtain ⟨z1, hz1, hbz⟩ := isAt_exists e1 hb1
  obtain ⟨pPQ, pPR, pQR⟩ := tf_pb hyT hbz
  let Zy : Set.Ici y := ⟨z1, le_trans he1.cov.le hz1.cov.le⟩
  let Z : Set.Ici x := Φ.symm Zy
  have hZ : Φ Z = Zy := Φ.apply_symm_apply Zy
  have pull : ∀ {u v : Multiset β} {c' d' : Multiset α}, PB y.blocks z1.blocks u v →
      AR x y Φ c' d' u v → PB x.blocks Z.1.blocks c' d' := by
    intro u v c' d' h hA
    have h' : PB y.blocks (Φ Z).1.blocks u v := by rw [hZ]; exact h
    obtain ⟨c2, d2, hA2, hP⟩ := pull_pb x y Φ h'
    exact t3_pb_peq hP (AR.inj' hA2 hA)
  have hNZ : npairs Z.1.blocks ≤ 2 := by
    have h := npairs_iso Φ Z
    rw [hZ] at h
    rw [h]
    show npairs z1.blocks ≤ 2
    rw [hbz]
    exact t3_np_zuu _ _
  have hx' : x.blocks = a ::ₘ a ::ₘ a ::ₘ c ::ₘ b ::ₘ 0 := by rw [hx]; t3perm
  have two : npairs Ea.blocks ≤ 4 → a + a = b ∨ a + a = c := by
    intro hle
    by_contra hn
    simp only [not_or] at hn
    rw [ka, t5_np6 (by intro h; t5c h) hn.1 hn.2 hab hac hbc] at hle
    omega
  have bad : ∀ {u : Multiset β}, PB y.blocks z1.blocks P u → npairs Ea.blocks ≤ 4 →
      IsAt y (Φ A).1 P u → IsAt y (Φ D).1 Q R → False := by
    intro u hu hle jA jD
    have paa := pull hu ⟨A, ia, jA⟩
    have pbc := pull pQR ⟨D, iD, jD⟩
    rcases two hle with e | e
    · exact t5_noT hx h0x hab hac hbc e paa pbc hNZ
    · exact t5_noT hx' h0x hac hab hbc.symm e paa pbc.swap hNZ
  have leQ : IsAt y (Φ A).1 P Q → npairs Ea.blocks ≤ 4 := by
    intro j
    have hy' : y.blocks = P ::ₘ Q ::ₘ (P ::ₘ P ::ₘ R ::ₘ 0) := by rw [hy]; t3perm
    have h := npairs_iso Φ A
    rw [t3_isAt_blk j hy'] at h
    show npairs Ea.blocks ≤ 4
    have := t5_np_zuuw_le (P + Q) P R
    exact h ▸ this
  have leR : IsAt y (Φ A).1 P R → npairs Ea.blocks ≤ 4 := by
    intro j
    have hy' : y.blocks = P ::ₘ R ::ₘ (P ::ₘ P ::ₘ Q ::ₘ 0) := by rw [hy]; t3perm
    have h := npairs_iso Φ A
    rw [t3_isAt_blk j hy'] at h
    show npairs Ea.blocks ≤ 4
    have := t5_np_zuuw_le (P + R) P Q
    exact h ▸ this
  -- the finish, given the images of `a, b, c`
  have finish : ∀ Q' R' : Multiset β, P ::ₘ P ::ₘ P ::ₘ Q' ::ₘ R' ::ₘ 0 = y.blocks → P ≠ Q' →
      P ≠ R' → Q' ≠ R' → IsAt y (Φ A).1 P P → IsAt y (Φ B).1 P Q' → IsAt y (Φ C).1 P R' →
      IsAt y (Φ D).1 Q' R' →
      ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
        (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
    intro Q' R' hm n1 n2 n3 kA kB kC kD
    let π : Multiset α → Multiset β := fun v => if v = a then P else if v = b then Q' else R'
    have πa : π a = P := if_pos rfl
    have πb : π b = Q' := by
      show (if b = a then P else if b = b then Q' else R') = Q'
      rw [if_neg hab.symm, if_pos rfl]
    have πc : π c = R' := by
      show (if c = a then P else if c = b then Q' else R') = R'
      rw [if_neg hac.symm, if_neg hbc.symm]
    refine ⟨π, ?_, ?_, ?_⟩
    · rw [hx, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.map_zero, πa, πb, πc, hm]
    · intro u hu v hv huv
      rw [hx] at hu hv
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self_left] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [πa, πb, πc] at huv <;>
        first | rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
    · intro e u v h
      rcases t5_cls hx hab hac hbc h with hp | hp | hp | hp
      · have : e = A := Subtype.ext ((h.of_peq hp).eq ia)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa] at h2
        exact kA.of_peq h2.symm'
      · have : e = B := Subtype.ext ((h.of_peq hp).eq ib)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa, πb] at h2
        exact kB.of_peq h2.symm'
      · have : e = C := Subtype.ext ((h.of_peq hp).eq ic)
        subst this
        have h2 := t3_peq_map π hp
        rw [πa, πc] at h2
        exact kC.of_peq h2.symm'
      · have : e = D := Subtype.ext ((h.of_peq hp).eq iD)
        subst this
        have h2 := t3_peq_map π hp
        rw [πb, πc] at h2
        exact kD.of_peq h2.symm'
  have hyS : P ::ₘ P ::ₘ P ::ₘ R ::ₘ Q ::ₘ 0 = y.blocks := by rw [hy]; t3perm
  obtain ⟨d1, d2, jA⟩ := isAt_of_cov (push_atom x y Φ A ia.cov)
  obtain ⟨d3, d4, jB⟩ := isAt_of_cov (push_atom x y Φ B ib.cov)
  obtain ⟨d5, d6, jC⟩ := isAt_of_cov (push_atom x y Φ C ic.cov)
  obtain ⟨d7, d8, jD⟩ := isAt_of_cov (push_atom x y Φ D iD.cov)
  rcases t5_cls hy nPQ nPR nQR jA with gA | gA | gA | gA <;> replace jA := jA.of_peq gA <;>
    rcases t5_cls hy nPQ nPR nQR jB with gB | gB | gB | gB <;> replace jB := jB.of_peq gB <;>
    rcases t5_cls hy nPQ nPR nQR jC with gC | gC | gC | gC <;> replace jC := jC.of_peq gC <;>
    rcases t5_cls hy nPQ nPR nQR jD with gD | gD | gD | gD <;> replace jD := jD.of_peq gD <;>
    first
    | exact absurd (jA.eq jB) nAB
    | exact absurd (jA.eq jC) nAC
    | exact absurd (jA.eq jD) nAD
    | exact absurd (jB.eq jC) nBC
    | exact absurd (jB.eq jD) nBD
    | exact absurd (jC.eq jD) nCD
    | exact (kill A NA jA).elim
    | exact (kill B NB jB).elim
    | exact (kill C NC jC).elim
    | exact finish Q R hy.symm nPQ nPR nQR jA jB jC jD
    | exact finish R Q hyS nPR nPQ nQR.symm jA jB jC jD.swap
    | exact (bad pPQ (leQ jA) jA jD).elim
    | exact (bad pPR (leR jA) jA jD).elim

end multiT3

end OMA.S_oeis_a369713
