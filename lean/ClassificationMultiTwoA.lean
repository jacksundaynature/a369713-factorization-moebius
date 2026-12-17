import ClassificationMultiSmall

/-!
# Statement `(A)` with at most two different blocks, and `multiB2`

* `tb_type1`, `tb_one_double`, `tb_one_gen`: a `TB` for `{a^k}` (`k ≥ 3`), `{2c, c^n}` and
  `{a, b^n}` (`n ≥ 4`, `a ≠ 2b`). The shape of `y` comes from `npairs y = npairs x`, the atoms
  from the number of covers of their images. `ha21 : HA21 α β`.
* `ha2_of : HA3 α β → HA2 α β`: for `{a^m, b^n}` (`m, n ≥ 2`, `k ≥ 6`), `HA3` at the atom
  `[ab]` (three different blocks) gives `π(a+b) = πa + πb`; this fixes the image of `[ab]`,
  and the loops are told apart by counting `πa` one level higher (`loop_img`).
* `multiB2`: the conclusion of `multiB` for `k ≥ 6` and at most two different blocks, from `HA3`.
* `multiB6`: the same for every `x` with `k ≥ 6` (`multiB2` and `multiB3`), from `HA3`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section twoA

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- Three different pairs below `W`. -/
theorem npairs_ge3 {γ : Type*} [DecidableEq γ] {W P1 P2 P3 : Multiset γ}
    (h1 : P1 ≤ W) (h2 : P2 ≤ W) (h3 : P3 ≤ W) (c1 : P1.card = 2) (c2 : P2.card = 2)
    (c3 : P3.card = 2) (n12 : P1 ≠ P2) (n13 : P1 ≠ P3) (n23 : P2 ≠ P3) : 3 ≤ npairs W := by
  unfold npairs
  have : ({P1, P2, P3} : Finset (Multiset γ)) ⊆ (W.powersetCard 2).toFinset := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rw [Multiset.mem_toFinset, Multiset.mem_powersetCard]
    rcases hP with rfl | rfl | rfl
    · exact ⟨h1, c1⟩
    · exact ⟨h2, c2⟩
    · exact ⟨h3, c3⟩
  have := Finset.card_le_card this
  rw [Finset.card_insert_of_notMem (by simp [n12, n13]),
    Finset.card_insert_of_notMem (by simp [n23]), Finset.card_singleton] at this
  exact this

theorem npairs_ge2 {γ : Type*} [DecidableEq γ] {W P1 P2 : Multiset γ}
    (h1 : P1 ≤ W) (h2 : P2 ≤ W) (c1 : P1.card = 2) (c2 : P2.card = 2) (n12 : P1 ≠ P2) :
    2 ≤ npairs W := by
  unfold npairs
  have : ({P1, P2} : Finset (Multiset γ)) ⊆ (W.powersetCard 2).toFinset := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rw [Multiset.mem_toFinset, Multiset.mem_powersetCard]
    rcases hP with rfl | rfl
    · exact ⟨h1, c1⟩
    · exact ⟨h2, c2⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair n12] at this

theorem pp_le {γ : Type*} [DecidableEq γ] {W : Multiset γ} {d : γ} (h : 2 ≤ W.count d) :
    d ::ₘ ({d} : Multiset γ) ≤ W := by
  rw [Multiset.le_iff_count]; intro z
  by_cases e : z = d
  · subst e; simp; omega
  · simp [Multiset.count_cons, Multiset.count_singleton, e]

theorem pq_ne_pp {γ : Type*} {p q d : γ} (h : p ≠ q) : p ::ₘ ({q} : Multiset γ) ≠ d ::ₘ {d} := by
  intro e
  rcases pair_eqG e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h (h1.trans h2.symm)

theorem pp_ne_pp {γ : Type*} {p q : γ} (h : p ≠ q) : p ::ₘ ({p} : Multiset γ) ≠ q ::ₘ {q} := by
  intro e
  rcases pair_eqG e with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

/-- Two different values in `W`. -/
theorem two_distinct {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : 2 ≤ W.toFinset.card) :
    ∃ p q, p ≠ q ∧ p ∈ W ∧ q ∈ W := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < W.toFinset.card by omega)
  exact ⟨p, q, hpq, Multiset.mem_toFinset.mp hp, Multiset.mem_toFinset.mp hq⟩

/-- **`npairs W ≤ 1` forces one value.** -/
theorem one_val {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h1 : npairs W ≤ 1)
    (hk : 3 ≤ W.card) : ∃ d, W = Multiset.replicate W.card d := by
  by_cases hc : W.toFinset.card ≤ 1
  · have hne : W ≠ 0 := by intro h; rw [h] at hk; simp at hk
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    refine ⟨d, Multiset.eq_replicate.mpr ⟨rfl, fun w hw => ?_⟩⟩
    by_contra hwd
    have : ({w, d} : Finset γ) ⊆ W.toFinset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simpa
    have := Finset.card_le_card this
    rw [Finset.card_pair hwd] at this; omega
  exfalso
  obtain ⟨p, q, hpq, hp, hq⟩ := two_distinct (by omega : 2 ≤ W.toFinset.card)
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp (pair_le hp hq (Ne.symm hpq))
  have hR0 : R ≠ 0 := by
    intro h; rw [h, add_zero] at hR; rw [hR] at hk; simp at hk
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hR0
  have hpqW : p ::ₘ ({q} : Multiset γ) ≤ W := pair_le hp hq (Ne.symm hpq)
  have hrW : r ∈ W := by rw [hR]; simp [hr]
  have cnt : 2 ≤ W.count r ∨ (r ≠ p ∧ r ≠ q) := by
    by_cases rp : r = p
    · left; subst rp
      rw [hR, Multiset.count_add]
      have := Multiset.count_pos.mpr hr
      simp; omega
    by_cases rq : r = q
    · left; subst rq
      rw [hR, Multiset.count_add]
      have := Multiset.count_pos.mpr hr
      simp [Ne.symm hpq]; omega
    right; exact ⟨rp, rq⟩
  rcases cnt with c2 | ⟨rp, rq⟩
  · have := npairs_ge2 hpqW (pp_le c2) (by simp) (by simp) (pq_ne_pp hpq)
    omega
  · have := npairs_ge2 hpqW (pair_le hp hrW rp) (by simp) (by simp) (by
      intro e
      rcases pair_eqG e with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact rq h2.symm
      · exact rp h1.symm)
    omega

theorem np_pp_rep {γ : Type*} [DecidableEq γ] {p q : γ} (hpq : p ≠ q) (m : ℕ) (hm : 2 ≤ m) :
    npairs (p ::ₘ p ::ₘ Multiset.replicate m q) = 3 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
    · have e : (p ::ₘ p ::ₘ Multiset.replicate 2 q) =
          ({1, 1, 0, 0} : Multiset ℕ).map (fun i => if i = 1 then p else q) := by
        simp [Multiset.replicate_succ]
      rw [e, npairs_map (by
        intro i hi j hj h
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          simp_all [Ne.symm hpq])]
      decide
    · have e : p ::ₘ p ::ₘ Multiset.replicate (m + 1) q =
          q ::ₘ (p ::ₘ p ::ₘ Multiset.replicate m q) := by
        rw [Multiset.replicate_succ, Multiset.cons_swap p q, Multiset.cons_swap p q]
      rw [e, npairs_cons_two (by simp [Ne.symm hpq]; omega), ih h2]

theorem np_three_rep {γ : Type*} [DecidableEq γ] {p r q : γ} (hpr : p ≠ r) (hpq : p ≠ q)
    (hrq : r ≠ q) (m : ℕ) (h2 : 2 ≤ m) : npairs (p ::ₘ r ::ₘ Multiset.replicate m q) = 4 := by
  have t1 : (Multiset.replicate m q).toFinset = {q} := by
    ext z
    simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [npairs_cons_out (by simp [hpr, hpq, Multiset.mem_replicate]),
    npairs_cons_out (by simp [hrq, Multiset.mem_replicate]), npairs_rep q m h2,
    Multiset.toFinset_cons, t1, Finset.card_pair hrq]
  simp

theorem two_val_eqG {γ : Type*} [DecidableEq γ] {a b : γ} (hab : a ≠ b) (G : Multiset γ)
    (hG : ∀ u ∈ G, u = a ∨ u = b) :
    G = Multiset.replicate (G.count a) a + Multiset.replicate (G.count b) b := by
  ext u
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases ua : u = a
  · subst ua; simp [hab, Ne.symm hab]
  by_cases ub : u = b
  · subst ub; simp [hab, Ne.symm hab]
  rw [if_neg (Ne.symm ua), if_neg (Ne.symm ub), Multiset.count_eq_zero.mpr]
  intro hu; rcases hG u hu with h | h <;> contradiction

/-- **`npairs W = 2`** with at least four elements: one value once, the other the rest. -/
theorem two_val {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h2 : npairs W = 2)
    (hk : 4 ≤ W.card) : ∃ e d, e ≠ d ∧ W = e ::ₘ Multiset.replicate (W.card - 1) d := by
  by_cases c1 : W.toFinset.card ≤ 1
  · exfalso
    have hne : W ≠ 0 := by intro h; rw [h] at hk; simp at hk
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    have : W = Multiset.replicate W.card d := Multiset.eq_replicate.mpr ⟨rfl, fun w hw => by
      by_contra hwd
      have : ({w, d} : Finset γ) ⊆ W.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simpa
      have := Finset.card_le_card this
      rw [Finset.card_pair hwd] at this; omega⟩
    rw [this, npairs_rep d _ (by omega)] at h2; omega
  by_cases c3 : 3 ≤ W.toFinset.card
  · exfalso
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp (show 2 < W.toFinset.card by omega)
    rw [Multiset.mem_toFinset] at hp hq hr
    have := npairs_ge3 (pair_le hp hq (Ne.symm hpq)) (pair_le hp hr (Ne.symm hpr))
      (pair_le hq hr (Ne.symm hqr)) (by simp) (by simp) (by simp)
      (by intro e; rcases pair_eqG e with ⟨-, h⟩ | ⟨h, -⟩
          · exact hqr h
          · exact hpr h)
      (by intro e; rcases pair_eqG e with ⟨h, -⟩ | ⟨h, -⟩
          · exact hpq h
          · exact hpr h)
      (by intro e; rcases pair_eqG e with ⟨h, -⟩ | ⟨-, h⟩
          · exact hpq h
          · exact hqr h.symm)
    omega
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
  have ck : W.card = W.count p + W.count q := by conv_lhs => rw [e]
                                                 simp
  rcases (show W.count p = 1 ∨ W.count q = 1 ∨ (2 ≤ W.count p ∧ 2 ≤ W.count q) by omega) with
    h | h | ⟨h1, h2'⟩
  · refine ⟨p, q, hpq, ?_⟩
    conv_lhs => rw [e]
    rw [h, show W.card - 1 = W.count q by omega]; simp
  · refine ⟨q, p, Ne.symm hpq, ?_⟩
    conv_lhs => rw [e]
    rw [h, show W.card - 1 = W.count p by omega, Multiset.replicate_one, Multiset.add_comm,
      Multiset.singleton_add]
  · exfalso
    have := npairs_ge3 (pair_le hp hq (Ne.symm hpq)) (pp_le h1) (pp_le h2') (by simp) (by simp)
      (by simp) (pq_ne_pp hpq) (pq_ne_pp hpq) (pp_ne_pp hpq)
    omega

/-- The pairs of `{e, d^n}`. -/
theorem shape_pairs {γ : Type*} [DecidableEq γ] {e d P Q : γ} {R : Multiset γ} (hed : e ≠ d)
    {n : ℕ} (hn : 2 ≤ n) (h : e ::ₘ Multiset.replicate n d = P ::ₘ Q ::ₘ R) :
    (P = d ∧ Q = d ∧ R = e ::ₘ Multiset.replicate (n - 2) d) ∨
      (P = e ∧ Q = d ∧ R = Multiset.replicate (n - 1) d) ∨
      (P = d ∧ Q = e ∧ R = Multiset.replicate (n - 1) d) := by
  obtain ⟨n2, rfl⟩ : ∃ n2, n = n2 + 2 := ⟨n - 2, by omega⟩
  simp only [Multiset.replicate_succ] at h
  simp only [show n2 + 2 - 2 = n2 by omega, show n2 + 2 - 1 = n2 + 1 by omega,
    Multiset.replicate_succ]
  have hP : P ∈ e ::ₘ d ::ₘ d ::ₘ Multiset.replicate n2 d := by rw [h]; simp
  simp only [Multiset.mem_cons, Multiset.mem_replicate] at hP
  have hPd : P = e ∨ P = d := by tauto
  rcases hPd with hPe | hPd
  · rw [hPe] at h ⊢
    have h' := (Multiset.cons_inj_right _).mp h
    have hQ : Q ∈ d ::ₘ d ::ₘ Multiset.replicate n2 d := by rw [h']; simp
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hQ
    have hQd : Q = d := by tauto
    rw [hQd] at h' ⊢
    exact Or.inr (Or.inl ⟨rfl, rfl, ((Multiset.cons_inj_right _).mp h').symm⟩)
  · rw [hPd] at h ⊢
    rw [Multiset.cons_swap] at h
    have h' := (Multiset.cons_inj_right _).mp h
    have hQ : Q ∈ e ::ₘ d ::ₘ Multiset.replicate n2 d := by rw [h']; simp
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hQ
    have hQd : Q = e ∨ Q = d := by tauto
    rcases hQd with hQe | hQd
    · rw [hQe] at h' ⊢
      exact Or.inr (Or.inr ⟨rfl, rfl, ((Multiset.cons_inj_right _).mp h').symm⟩)
    · rw [hQd] at h' ⊢
      rw [Multiset.cons_swap] at h'
      exact Or.inl ⟨rfl, rfl, ((Multiset.cons_inj_right _).mp h').symm⟩


theorem npairs_mono {γ : Type*} [DecidableEq γ] {V W : Multiset γ} (h : V ≤ W) :
    npairs V ≤ npairs W := by
  unfold npairs
  apply Finset.card_le_card
  intro P hP
  rw [Multiset.mem_toFinset, Multiset.mem_powersetCard] at hP ⊢
  exact ⟨le_trans hP.1 h, hP.2⟩

theorem np_ppqr {γ : Type*} [DecidableEq γ] {p q r : γ} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    npairs (p ::ₘ p ::ₘ q ::ₘ ({r} : Multiset γ)) = 4 := by
  rw [show p ::ₘ p ::ₘ q ::ₘ ({r} : Multiset γ) = q ::ₘ r ::ₘ p ::ₘ {p} by
    simp only [← Multiset.singleton_add]; abel]
  rw [npairs_cons_out (by simp [Ne.symm pq, qr]), npairs_cons_out (by simp [Ne.symm pr]),
    npairs_pp]
  simp [Multiset.toFinset_cons, Finset.card_insert_of_notMem, pq, pr, Ne.symm pr, Ne.symm pq, qr]

/-- **`npairs W = 3`** with at least four elements: two values, each at least twice. -/
theorem three_val {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : npairs W = 3)
    (hk : 4 ≤ W.card) : ∃ e d, e ≠ d ∧ 2 ≤ W.count e ∧ 2 ≤ W.count d ∧
      ∀ v ∈ W, v = e ∨ v = d := by
  by_cases c1 : W.toFinset.card ≤ 1
  · exfalso
    have hne : W ≠ 0 := by intro h; rw [h] at hk; simp at hk
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    have : W = Multiset.replicate W.card d := Multiset.eq_replicate.mpr ⟨rfl, fun w hw => by
      by_contra hwd
      have : ({w, d} : Finset γ) ⊆ W.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simpa
      have := Finset.card_le_card this
      rw [Finset.card_pair hwd] at this; omega⟩
    rw [this, npairs_rep d _ (by omega)] at h3; omega
  by_cases c3 : 3 ≤ W.toFinset.card
  · exfalso
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
      Finset.two_lt_card.mp (show 2 < W.toFinset.card by omega)
    rw [Multiset.mem_toFinset] at hp hq hr
    obtain ⟨W1, rfl⟩ := Multiset.exists_cons_of_mem hp
    have hq1 : q ∈ W1 := by simpa [Ne.symm hpq] using hq
    obtain ⟨W2, rfl⟩ := Multiset.exists_cons_of_mem hq1
    have hr2 : r ∈ W2 := by simpa [Ne.symm hpr, Ne.symm hqr] using hr
    obtain ⟨W3, rfl⟩ := Multiset.exists_cons_of_mem hr2
    have hW3 : W3 ≠ 0 := by intro h; rw [h] at hk; simp at hk
    obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hW3
    have hle : p ::ₘ q ::ₘ r ::ₘ ({v} : Multiset γ) ≤ p ::ₘ q ::ₘ r ::ₘ W3 := by
      simp only [Multiset.cons_le_cons_iff, Multiset.singleton_le]; exact hv
    have h4 : 4 ≤ npairs (p ::ₘ q ::ₘ r ::ₘ ({v} : Multiset γ)) := by
      by_cases vp : v = p
      · rw [vp, show p ::ₘ q ::ₘ r ::ₘ ({p} : Multiset γ) = p ::ₘ p ::ₘ q ::ₘ {r} by
          simp only [← Multiset.singleton_add]; abel, np_ppqr hpq hpr hqr]
      by_cases vq : v = q
      · rw [vq, show p ::ₘ q ::ₘ r ::ₘ ({q} : Multiset γ) = q ::ₘ q ::ₘ p ::ₘ {r} by
          simp only [← Multiset.singleton_add]; abel, np_ppqr (Ne.symm hpq) hqr hpr]
      by_cases vr : v = r
      · rw [vr, show p ::ₘ q ::ₘ r ::ₘ ({r} : Multiset γ) = r ::ₘ r ::ₘ p ::ₘ {q} by
          simp only [← Multiset.singleton_add]; abel, np_ppqr (Ne.symm hpr) (Ne.symm hqr) hpq]
      rw [npairs_cons_out (by simp [hpq, hpr, Ne.symm vp]),
        npairs_cons_out (by simp [hqr, Ne.symm vq]), npairs_cons_out (by simp [Ne.symm vr]),
        npairs_one]
      simp [Multiset.toFinset_cons, Finset.card_insert_of_notMem, hpq, hpr, hqr, Ne.symm vp,
        Ne.symm vq, Ne.symm vr, vp, vq, vr]
    have := npairs_mono hle
    omega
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
  refine ⟨p, q, hpq, ?_, ?_, hval⟩
  · by_contra h
    have h1 : W.count p = 1 := by omega
    rw [e, h1, Multiset.replicate_one, Multiset.singleton_add,
      npairs_one_rep hpq _ (by omega)] at h3
    omega
  · by_contra h
    have h1 : W.count q = 1 := by omega
    rw [e, h1, Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add,
      npairs_one_rep (Ne.symm hpq) _ (by omega)] at h3
    omega

theorem np_two_rep {γ : Type*} [DecidableEq γ] {p q : γ} (hpq : p ≠ q) (m n : ℕ) (hm : 2 ≤ m)
    (hn : 2 ≤ n) : npairs (Multiset.replicate m p + Multiset.replicate n q) = 3 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
    · simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
        Multiset.zero_add]
      exact np_pp_rep hpq n hn
    · rw [Multiset.replicate_succ, Multiset.cons_add, npairs_cons_two (by
        rw [Multiset.count_add, Multiset.count_replicate_self]; omega), ih h2]

variable {x : MultisetPartition s} {y : MultisetPartition t}

theorem phi_bot (Φ : Set.Ici x ≃o Set.Ici y) : Φ ⟨x, le_refl x⟩ = ⟨y, le_refl y⟩ :=
  fI_zero y _ (by rw [fI_iso]; simp [fI])

/-- The image of an atom is an atom. -/
theorem phi_atom (Φ : Set.Ici x ≃o Set.Ici y) (e : Set.Ici x) (h : x ⋖ e.1) : y ⋖ (Φ e).1 := by
  have h1 : (⟨x, le_refl x⟩ : Set.Ici x) ⋖ e := (covBy_ici_iff x _ e).mpr h
  have h2 := (apply_covBy_apply_iff Φ).mpr h1
  rw [phi_bot] at h2
  exact (covBy_ici_iff y _ _).mp h2

theorem npairs_bot (Φ : Set.Ici x ≃o Set.Ici y) : npairs x.blocks = npairs y.blocks := by
  have := npairs_iso Φ ⟨x, le_refl x⟩
  rw [phi_bot] at this
  exact this

/-- **`(A)` for type one.** -/
theorem tb_type1 (Φ : Set.Ici x ≃o Set.Ici y) {a : Multiset α} {k : ℕ} (hk : 3 ≤ k)
    (hx : x.blocks = Multiset.replicate k a) : Nonempty (TB x y Φ) := by
  have hck := (card_le_of_ici_iso x y Φ (by rw [hx]; simp; omega)).2
  have hnp := npairs_bot Φ
  rw [hx, npairs_rep a k (by omega)] at hnp
  obtain ⟨d, hd⟩ := one_val (W := y.blocks) (by omega) (by rw [← hck, hx]; simp; omega)
  rw [← hck, hx, Multiset.card_replicate] at hd
  refine ⟨⟨fun _ => d, by rw [hx, Multiset.map_replicate, hd], ?_, ?_⟩⟩
  · intro u hu v hv _
    rw [hx] at hu hv
    rw [Multiset.eq_of_mem_replicate hu, Multiset.eq_of_mem_replicate hv]
  · intro e u v hat
    obtain ⟨P, Q, R, -, -, hyb, hb⟩ := (covBy_iff_split _ _).mp (phi_atom Φ e hat.cov)
    have hP : P = d := Multiset.eq_of_mem_replicate (show P ∈ Multiset.replicate k d by
      rw [← hd, hyb]; simp)
    have hQ : Q = d := Multiset.eq_of_mem_replicate (show Q ∈ Multiset.replicate k d by
      rw [← hd, hyb]; simp)
    subst hP; subst hQ
    exact ⟨R, hyb, hb⟩

theorem ne_self_add {γ : Type*} {c : Multiset γ} (hc : c ≠ 0) (u : Multiset γ) : u + c ≠ u := by
  intro e; apply hc
  have : u + c = u + 0 := by rw [add_zero]; exact e
  exact add_left_cancel this

/-- **`(A)` for `x = {2c, c^n}`, `n ≥ 4`.** -/
theorem tb_one_double (Φ : Set.Ici x ≃o Set.Ici y) {c : Multiset α} {n : ℕ} (hn : 4 ≤ n)
    (hx : x.blocks = (c + c) ::ₘ Multiset.replicate n c) : Nonempty (TB x y Φ) := by
  have hcx : c ∈ x.blocks := by
    rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hc0 : c ≠ 0 := x.blocks_ne_zero c hcx
  have hcc : c + c ≠ c := ne_self_add hc0 c
  have hck := (card_le_of_ici_iso x y Φ (by rw [hx]; simp; omega)).2
  have hnp : npairs y.blocks = 2 := by
    rw [← npairs_bot Φ, hx, npairs_one_rep hcc n (by omega)]
  obtain ⟨e, d, hed, hy⟩ := two_val hnp (by rw [← hck, hx]; simp; omega)
  rw [← hck, hx, Multiset.card_cons, Multiset.card_replicate, Nat.add_sub_cancel] at hy
  have hdy : d ∈ y.blocks := by
    rw [hy]; exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hey : e ∈ y.blocks := by rw [hy]; simp
  have hd0 : d ≠ 0 := y.blocks_ne_zero d hdy
  have he0 : e ≠ 0 := y.blocks_ne_zero e hey
  -- images of atoms
  have img : ∀ f : Set.Ici x, x ⋖ f.1 →
      ((Φ f).1.blocks = (d + d) ::ₘ e ::ₘ Multiset.replicate (n - 2) d ∧
        IsAt y (Φ f).1 d d) ∨
      ((Φ f).1.blocks = (e + d) ::ₘ Multiset.replicate (n - 1) d ∧ IsAt y (Φ f).1 e d) ∨
      ((Φ f).1.blocks = (d + e) ::ₘ Multiset.replicate (n - 1) d ∧ IsAt y (Φ f).1 d e) := by
    intro f hf
    obtain ⟨P, Q, R, -, -, hyb, hb⟩ := (covBy_iff_split _ _).mp (phi_atom Φ f hf)
    rcases shape_pairs hed (by omega) (hy.symm.trans hyb) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨hb, ⟨_, hyb, hb⟩⟩
    · exact Or.inr (Or.inl ⟨hb, ⟨_, hyb, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨hb, ⟨_, hyb, hb⟩⟩)
  have hed' : e + d ≠ d := by
    intro h; apply he0
    have : e + d = 0 + d := by rw [zero_add]; exact h
    exact add_right_cancel this
  have np_ed : npairs ((e + d) ::ₘ Multiset.replicate (n - 1) d) = 2 :=
    npairs_one_rep hed' (n - 1) (by omega)
  have np_de : npairs ((d + e) ::ₘ Multiset.replicate (n - 1) d) = 2 := by
    rw [add_comm]; exact np_ed
  have np_f : ∀ f : Set.Ici x, npairs f.1.blocks = npairs (Φ f).1.blocks := fun f => npairs_iso Φ f
  -- `e = d + d` from the atom `c + c`
  have hW : x.blocks = c ::ₘ c ::ₘ ((c + c) ::ₘ Multiset.replicate (n - 2) c) := by
    rw [hx]
    obtain ⟨n2, rfl⟩ : ∃ n2, n = n2 + 2 := ⟨n - 2, by omega⟩
    simp only [Multiset.replicate_succ, show n2 + 2 - 2 = n2 by omega]
    rw [Multiset.cons_swap (c + c) c, Multiset.cons_swap (c + c) c]
  have np_cc : npairs ((c + c) ::ₘ (c + c) ::ₘ Multiset.replicate (n - 2) c) = 3 :=
    np_pp_rep hcc (n - 2) (by omega)
  obtain ⟨f0, hf0, hf0b⟩ := isAt_exists x hW
  have hed2 : e = d + d := by
    by_contra hne
    have h3 := np_f ⟨f0, hf0.cov.le⟩
    simp only at h3
    rw [hf0b, np_cc] at h3
    rcases img ⟨f0, hf0.cov.le⟩ hf0.cov with ⟨hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
    · rw [hb, np_three_rep (Ne.symm hne) (ne_self_add hd0 d) hed (n - 2) (by omega)] at h3
      omega
    · rw [hb, np_ed] at h3; omega
    · rw [hb, np_de] at h3; omega
  have np_dd : npairs ((d + d) ::ₘ e ::ₘ Multiset.replicate (n - 2) d) = 3 := by
    rw [← hed2]; rw [hed2]; exact np_pp_rep (ne_self_add hd0 d) (n - 2) (by omega)
  -- the map
  refine ⟨⟨fun u => if u = c + c then e else d, ?_, ?_, ?_⟩⟩
  · rw [hx, Multiset.map_cons, Multiset.map_replicate, if_pos rfl, if_neg (Ne.symm hcc), hy]
  · intro u hu v hv huv
    rw [hx] at hu hv
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu hv
    rcases hu with rfl | ⟨-, rfl⟩ <;> rcases hv with rfl | ⟨-, rfl⟩
    · rfl
    · simp [Ne.symm hcc] at huv; exact absurd huv hed
    · simp [Ne.symm hcc] at huv; exact absurd huv.symm hed
    · rfl
  · intro f a b hat
    obtain ⟨X, hxa, hfb⟩ := hat
    have hf := np_f f
    rw [hfb] at hf
    have hcov : x ⋖ f.1 := IsAt.cov ⟨_, hxa, hfb⟩
    have h3c : c + c + c ≠ c := by
      intro h
      have := congrArg Multiset.card h
      simp only [Multiset.card_add] at this
      exact hc0 (Multiset.card_eq_zero.mp (by omega))
    rcases shape_pairs hcc (by omega) (hx.symm.trans hxa) with
      ⟨ha, hb', hX⟩ | ⟨ha, hb', hX⟩ | ⟨ha, hb', hX⟩
    · rw [ha, hb', hX, np_cc] at hf
      rw [ha, hb', if_neg (Ne.symm hcc)]
      rcases img f hcov with ⟨-, h⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
      · exact h
      · rw [hb, np_ed] at hf; omega
      · rw [hb, np_de] at hf; omega
    · rw [ha, hb', hX, npairs_one_rep h3c (n - 1) (by omega)] at hf
      rw [ha, hb', if_pos rfl, if_neg (Ne.symm hcc)]
      rcases img f hcov with ⟨hb, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [hb, np_dd] at hf; omega
      · exact h
      · exact h.swap
    · rw [ha, hb', hX, add_comm, npairs_one_rep h3c (n - 1) (by omega)] at hf
      rw [ha, hb', if_pos rfl, if_neg (Ne.symm hcc)]
      rcases img f hcov with ⟨hb, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [hb, np_dd] at hf; omega
      · exact h.swap
      · exact h

/-- **`(A)` for `x = {a, b^n}`, `n ≥ 4`, `a ≠ b + b`.** -/
theorem tb_one_gen (Φ : Set.Ici x ≃o Set.Ici y) {a b : Multiset α} {n : ℕ} (hn : 4 ≤ n)
    (hab : a ≠ b) (ha2 : a ≠ b + b) (hx : x.blocks = a ::ₘ Multiset.replicate n b) :
    Nonempty (TB x y Φ) := by
  have hbx : b ∈ x.blocks := by
    rw [hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hax : a ∈ x.blocks := by rw [hx]; simp
  have hb0 : b ≠ 0 := x.blocks_ne_zero b hbx
  have ha0 : a ≠ 0 := x.blocks_ne_zero a hax
  have hck := (card_le_of_ici_iso x y Φ (by rw [hx]; simp; omega)).2
  have hnp : npairs y.blocks = 2 := by
    rw [← npairs_bot Φ, hx, npairs_one_rep hab n (by omega)]
  obtain ⟨e, d, hed, hy⟩ := two_val hnp (by rw [← hck, hx]; simp; omega)
  rw [← hck, hx, Multiset.card_cons, Multiset.card_replicate, Nat.add_sub_cancel] at hy
  have hdy : d ∈ y.blocks := by
    rw [hy]; exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hey : e ∈ y.blocks := by rw [hy]; simp
  have hd0 : d ≠ 0 := y.blocks_ne_zero d hdy
  have he0 : e ≠ 0 := y.blocks_ne_zero e hey
  have img : ∀ f : Set.Ici x, x ⋖ f.1 →
      ((Φ f).1.blocks = (d + d) ::ₘ e ::ₘ Multiset.replicate (n - 2) d ∧
        IsAt y (Φ f).1 d d) ∨
      ((Φ f).1.blocks = (e + d) ::ₘ Multiset.replicate (n - 1) d ∧ IsAt y (Φ f).1 e d) ∨
      ((Φ f).1.blocks = (d + e) ::ₘ Multiset.replicate (n - 1) d ∧ IsAt y (Φ f).1 d e) := by
    intro f hf
    obtain ⟨P, Q, R, -, -, hyb, hb⟩ := (covBy_iff_split _ _).mp (phi_atom Φ f hf)
    rcases shape_pairs hed (by omega) (hy.symm.trans hyb) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨hb, ⟨_, hyb, hb⟩⟩
    · exact Or.inr (Or.inl ⟨hb, ⟨_, hyb, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨hb, ⟨_, hyb, hb⟩⟩)
  have hed' : e + d ≠ d := by
    intro h; apply he0
    have : e + d = 0 + d := by rw [zero_add]; exact h
    exact add_right_cancel this
  have np_ed : npairs ((e + d) ::ₘ Multiset.replicate (n - 1) d) = 2 :=
    npairs_one_rep hed' (n - 1) (by omega)
  have np_de : npairs ((d + e) ::ₘ Multiset.replicate (n - 1) d) = 2 := by
    rw [add_comm]; exact np_ed
  have np_dd : 3 ≤ npairs ((d + d) ::ₘ e ::ₘ Multiset.replicate (n - 2) d) := by
    by_cases h : e = d + d
    · rw [h, np_pp_rep (ne_self_add hd0 d) (n - 2) (by omega)]
    · rw [np_three_rep (Ne.symm h) (ne_self_add hd0 d) hed (n - 2) (by omega)]; omega
  have np_f : ∀ f : Set.Ici x, npairs f.1.blocks = npairs (Φ f).1.blocks := fun f => npairs_iso Φ f
  have hab' : a + b ≠ b := by
    intro h; apply ha0
    have : a + b = 0 + b := by rw [zero_add]; exact h
    exact add_right_cancel this
  refine ⟨⟨fun u => if u = a then e else d, ?_, ?_, ?_⟩⟩
  · rw [hx, Multiset.map_cons, Multiset.map_replicate, if_pos rfl, if_neg (Ne.symm hab), hy]
  · intro u hu v hv huv
    rw [hx] at hu hv
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hu hv
    rcases hu with hu | ⟨-, hu⟩ <;> rcases hv with hv | ⟨-, hv⟩ <;> rw [hu, hv] at huv ⊢
    · simp [hab, Ne.symm hab] at huv; exact absurd huv hed
    · simp [hab, Ne.symm hab] at huv; exact absurd huv.symm hed
  · intro f u v hat
    obtain ⟨X, hxa, hfb⟩ := hat
    have hf := np_f f
    rw [hfb] at hf
    have hcov : x ⋖ f.1 := IsAt.cov ⟨_, hxa, hfb⟩
    rcases shape_pairs hab (by omega) (hx.symm.trans hxa) with
      ⟨hu, hv, hX⟩ | ⟨hu, hv, hX⟩ | ⟨hu, hv, hX⟩
    · rw [hu, hv, hX, np_three_rep (Ne.symm ha2) (ne_self_add hb0 b) hab (n - 2) (by omega)] at hf
      rw [hu, hv, if_neg (Ne.symm hab)]
      rcases img f hcov with ⟨-, h⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
      · exact h
      · rw [hb, np_ed] at hf; omega
      · rw [hb, np_de] at hf; omega
    · rw [hu, hv, hX, npairs_one_rep hab' (n - 1) (by omega)] at hf
      rw [hu, hv, if_pos rfl, if_neg (Ne.symm hab)]
      rcases img f hcov with ⟨hb, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [hb] at hf; omega
      · exact h
      · exact h.swap
    · rw [hu, hv, hX, add_comm, npairs_one_rep hab' (n - 1) (by omega)] at hf
      rw [hu, hv, if_pos rfl, if_neg (Ne.symm hab)]
      rcases img f hcov with ⟨hb, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [hb] at hf; omega
      · exact h.swap
      · exact h

/-- `HA21` holds. -/
theorem ha21 : HA21 α β := by
  intro s' t' x' y' Φ' c n hn hx
  exact tb_one_double Φ' (by omega) hx

theorem ne_add_self {γ : Type*} {c : Multiset γ} (hc : c ≠ 0) (u : Multiset γ) : c + u ≠ u := by
  rw [add_comm]; exact ne_self_add hc u

theorem eq_of_blocks {f g : Set.Ici x} (h : f.1.blocks = g.1.blocks) : f = g :=
  Subtype.ext (MultisetPartition.ext h)

/-- **A loop atom is not sent to the other loop**, when its block occurs at least three times. -/
theorem loop_img (Φ : Set.Ici x ≃o Set.Ici y) (f : Set.Ici x) (C1 : TB f.1 (Φ f).1 (restr Φ f))
    {p q : Multiset α} {X1 : Multiset (Multiset α)} {up uq : Multiset β}
    (hup : C1.π p = up) (hupq : up ≠ uq)
    (hx : x.blocks = p ::ₘ p ::ₘ p ::ₘ q ::ₘ X1) (hf : f.1.blocks = (p + q) ::ₘ p ::ₘ p ::ₘ X1)
    (hyv : ∀ v ∈ y.blocks, v = up ∨ v = uq)
    (hlt : (Φ f).1.blocks.count up < y.blocks.count up)
    (h : Set.Ici x) (hh : IsAt x h.1 p p) :
    IsAt y (Φ h).1 up up ∨ IsAt y (Φ h).1 up uq := by
  have hp0 : p ≠ 0 := x.blocks_ne_zero p (by rw [hx]; simp)
  have hq0 : q ≠ 0 := x.blocks_ne_zero q (by rw [hx]; simp)
  obtain ⟨P, Q, Z, -, -, hyb, hhb⟩ := (covBy_iff_split _ _).mp (phi_atom Φ h hh.cov)
  have hP : P = up ∨ P = uq := hyv P (by rw [hyb]; simp)
  have hQ : Q = up ∨ Q = uq := hyv Q (by rw [hyb]; simp)
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP, hQ] at hyb hhb
  · exact Or.inl ⟨Z, hyb, hhb⟩
  · exact Or.inr ⟨Z, hyb, hhb⟩
  · exact Or.inr (IsAt.swap ⟨Z, hyb, hhb⟩)
  exfalso
  -- the element `g` above `f` and `h`
  have hf2 : f.1.blocks = p ::ₘ p ::ₘ ((p + q) ::ₘ X1) := by rw [hf]; mperm
  obtain ⟨g0, hg0, hg0b⟩ := isAt_exists f.1 hf2
  let g : Set.Ici x := ⟨g0, le_trans f.2 hg0.cov.le⟩
  obtain ⟨Xh, hxh, hhb'⟩ := hh
  have hXh : Xh = p ::ₘ q ::ₘ X1 :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (hxh.symm.trans hx))
  have hcov : h.1 ⋖ g.1 := (covBy_iff_split _ _).mpr ⟨p, q, (p + p) ::ₘ X1, hp0, hq0,
    by rw [hhb', hXh]; mperm, by show g0.blocks = _; rw [hg0b]; mperm⟩
  have hΦ := cov_image Φ hcov
  obtain ⟨P2, Q2, Z2, -, -, hb1, hb2⟩ := (covBy_iff_split _ _).mp hΦ
  have hg2 : IsAt (Φ f).1 (Φ g).1 up up := by
    have := C1.hat ⟨g0, hg0.cov.le⟩ p p hg0
    rw [hup] at this
    exact this
  obtain ⟨X3, hf3, hg3⟩ := hg2
  have hu0 : up ≠ 0 := (Φ f).1.blocks_ne_zero up (by rw [hf3]; simp)
  have c1 := congrArg (Multiset.count up) hf3
  have c2 := congrArg (Multiset.count up) hg3
  have c3 := congrArg (Multiset.count up) hyb
  have c4 := congrArg (Multiset.count up) hhb
  have c5 := congrArg (Multiset.count up) hb1
  have c6 := congrArg (Multiset.count up) hb2
  simp only [Multiset.count_cons, if_neg hupq, if_neg (ne_self_add hu0 up).symm,
    if_pos rfl, if_true, ↓reduceIte] at c1 c2 c3 c4 c5 c6
  have : (if up = P2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have : (if up = Q2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have : 0 ≤ (if up = uq + uq then 1 else 0) := Nat.zero_le _
  have : 0 ≤ (if up = P2 + Q2 then 1 else 0) := Nat.zero_le _
  omega

/-- **The other loop.** -/
theorem loop_two (Φ : Set.Ici x ≃o Set.Ici y) {p q : Multiset α} {up uq : Multiset β}
    (hpq : p ≠ q) (h2 : 2 ≤ x.blocks.count p) (hyv : ∀ v ∈ y.blocks, v = up ∨ v = uq)
    (hb : Set.Ici x) (hbq : IsAt x hb.1 q q) (hbi : IsAt y (Φ hb).1 uq uq)
    (h : Set.Ici x) (hh : IsAt x h.1 p p) :
    IsAt y (Φ h).1 up up ∨ IsAt y (Φ h).1 up uq := by
  obtain ⟨P, Q, Z, -, -, hyb, hhb⟩ := (covBy_iff_split _ _).mp (phi_atom Φ h hh.cov)
  have hP : P = up ∨ P = uq := hyv P (by rw [hyb]; simp)
  have hQ : Q = up ∨ Q = uq := hyv Q (by rw [hyb]; simp)
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP, hQ] at hyb hhb
  · exact Or.inl ⟨Z, hyb, hhb⟩
  · exact Or.inr ⟨Z, hyb, hhb⟩
  · exact Or.inr (IsAt.swap ⟨Z, hyb, hhb⟩)
  exfalso
  have e1 := isAt_blocks hbi hyb
  have : Φ h = Φ hb := Subtype.ext (MultisetPartition.ext (by rw [hhb, e1]))
  have e2 : h = hb := Φ.injective this
  obtain ⟨X1, hx1, hh1⟩ := hh
  obtain ⟨X2, hx2, hb2⟩ := hbq
  rw [e2, hb2] at hh1
  have c1 := congrArg (Multiset.count p) hx1
  have c2 := congrArg (Multiset.count p) hx2
  have c3 := congrArg (Multiset.count p) hh1
  have hp0 : p ≠ 0 := x.blocks_ne_zero p (by rw [hx1]; simp)
  simp only [Multiset.count_cons, if_neg hpq, if_neg (ne_self_add hp0 p).symm, ↓reduceIte] at c1 c2 c3
  have : 0 ≤ (if p = q + q then 1 else 0) := Nat.zero_le _
  omega

/-- **The atom of two different blocks is not a loop.** -/
theorem not_cross {p q : Multiset α} (hpq : p ≠ q) (h f : Set.Ici x) (hh : IsAt x h.1 p p)
    (hf : IsAt x f.1 p q) : h ≠ f := by
  intro e
  rw [e] at hh
  obtain ⟨X1, hx1, hh1⟩ := hh
  obtain ⟨X2, hx2, hf2⟩ := hf
  have hq0 : q ≠ 0 := x.blocks_ne_zero q (by rw [hx2]; simp)
  have hp0 : p ≠ 0 := x.blocks_ne_zero p (by rw [hx2]; simp)
  have c1 := congrArg (Multiset.count q) hx1
  have c2 := congrArg (Multiset.count q) hx2
  have c3 := congrArg (Multiset.count q) (hh1.symm.trans hf2)
  simp only [Multiset.count_cons, if_neg (Ne.symm hpq),
    if_neg (ne_add_self hp0 q).symm, ↓reduceIte] at c1 c2 c3
  have : 0 ≤ (if q = p + p then 1 else 0) := Nat.zero_le _
  omega
/-- **`(A)` for two different blocks, each at least twice, `k ≥ 6`, from `HA3`.** -/
theorem ha2_core (hA3 : HA3 α β) (Φ : Set.Ici x ≃o Set.Ici y) {a b : Multiset α}
    {R : Multiset (Multiset α)} {m n : ℕ} (hab : a ≠ b) (hk : 2 ≤ m + n)
    (hx : x.blocks = Multiset.replicate (m + 2) a + Multiset.replicate (n + 2) b)
    (hW : x.blocks = a ::ₘ b ::ₘ R) :
    ∃ C : TB x y Φ, ∃ C1 : TB (upMap x (atomP hW)).1 (Φ (upMap x (atomP hW))).1
      (restr Φ (upMap x (atomP hW))),
      C1.π (a + b) = C.π a + C.π b ∧ C1.π a = C.π a ∧ C1.π b = C.π b := by
  have hx' : x.blocks = a ::ₘ b ::ₘ (a ::ₘ b ::ₘ
      (Multiset.replicate m a + Multiset.replicate n b)) := by
    rw [hx]; simp only [Multiset.replicate_succ]; mperm
  have hR : R = a ::ₘ b ::ₘ (Multiset.replicate m a + Multiset.replicate n b) :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (hW.symm.trans hx'))
  have ha0 : a ≠ 0 := x.blocks_ne_zero a (by rw [hW]; simp)
  have hb0 : b ≠ 0 := x.blocks_ne_zero b (by rw [hW]; simp)
  have hsa : a + b ≠ a := ne_self_add hb0 a
  have hsb : a + b ≠ b := ne_add_self ha0 b
  set f := upMap x (atomP hW) with hfdef
  have hfR : f.1.blocks = (a + b) ::ₘ R := TB.upMap_atomP hW
  have hf : f.1.blocks = (a + b) ::ₘ a ::ₘ b ::ₘ
      (Multiset.replicate m a + Multiset.replicate n b) := by rw [hfR, hR]
  have hfx : IsAt x f.1 a b := ⟨R, hW, hfR⟩
  have h3 : f.1.blocks.toFinset.card = 3 := by
    have e : f.1.blocks.toFinset = {a + b, a, b} := by
      ext v
      rw [hf]
      simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_add,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [e, Finset.card_insert_of_notMem (by simp [hsa, hsb]), Finset.card_pair hab]
  have hk5 : 5 ≤ f.1.blocks.card := by rw [hf]; simp; omega
  have hk4 : 4 ≤ f.1.blocks.card := by omega
  have hexc : ¬ Exc f.1.blocks := fun h => by have := exc_card h; omega
  obtain ⟨C1⟩ := hA3 _ _ f.1 (Φ f).1 (restr Φ f) (by omega) hexc
  have ha_f : a ∈ f.1.blocks := by rw [hf]; simp
  have hb_f : b ∈ f.1.blocks := by rw [hf]; simp
  obtain ⟨u, hu⟩ : ∃ u, C1.π a = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, C1.π b = w := ⟨_, rfl⟩
  have huw : u ≠ w := fun h => hab (C1.inj a ha_f b hb_f (hu.trans (h.trans hw.symm)))
  have hrel : C1.π (a + b) = u + w := by
    rw [← hu, ← hw]
    have hf' : f.1.blocks = a ::ₘ b ::ₘ ((a + b) ::ₘ
        (Multiset.replicate m a + Multiset.replicate n b)) := by rw [hf]; mperm
    exact (C1.rel_ne3 h3 hk4 hf' (by simp) hab).mp rfl
  have hΦf : (Φ f).1.blocks = (u + w) ::ₘ u ::ₘ w ::ₘ
      (Multiset.replicate m u + Multiset.replicate n w) := by
    rw [← C1.map, hf]
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.map_replicate, hrel, hu, hw]
  have hu0 : u ≠ 0 := (Φ f).1.blocks_ne_zero u (by rw [hΦf]; simp)
  have hw0 : w ≠ 0 := (Φ f).1.blocks_ne_zero w (by rw [hΦf]; simp)
  have hzu : u + w ≠ u := ne_self_add hw0 u
  have hzw : u + w ≠ w := ne_add_self hu0 w
  -- the shape of `y`
  have hck : x.blocks.card = y.blocks.card :=
    (card_le_of_ici_iso x y Φ (by rw [hx]; simp; try omega)).2
  have hnx : npairs x.blocks = 3 := by rw [hx]; exact np_two_rep hab _ _ (by omega) (by omega)
  obtain ⟨e, d, -, hce, hcd, hvy⟩ := three_val (W := y.blocks)
    (by rw [← npairs_bot Φ]; exact hnx) (by rw [← hck, hx]; simp; try omega)
  have hy2 : ∀ v ∈ y.blocks, 2 ≤ y.blocks.count v := fun v hv => by
    rcases hvy v hv with h | h <;> rw [h] <;> assumption
  -- the image of `f`
  obtain ⟨P, Q, R', hP0, hQ0, hyb, hfb⟩ := (covBy_iff_split _ _).mp (phi_atom Φ f hfx.cov)
  have hA : P + Q = u + w := by
    by_contra hne
    have c1 := congrArg (Multiset.count (u + w)) (hfb.symm.trans hΦf)
    simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
      if_neg (Ne.symm hne), if_neg hzu, if_neg hzw, if_neg (Ne.symm hzu), if_neg (Ne.symm hzw),
      ↓reduceIte] at c1
    have mz : u + w ∈ y.blocks := by
      rw [hyb]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.count_pos.mp (by omega)))
    have c2 := hy2 _ mz
    rw [hyb] at c2
    simp only [Multiset.count_cons] at c2
    have hPQ : P = u + w ∨ Q = u + w := by
      by_contra h
      push_neg at h
      rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at c2
      omega
    have hm : P + Q ∈ (Φ f).1.blocks := by rw [hfb]; simp
    rw [hΦf] at hm
    simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate] at hm
    have key : P + Q = u + w ∨ P + Q = u ∨ P + Q = w := by tauto
    have cP := Multiset.card_pos.mpr hP0
    have cQ := Multiset.card_pos.mpr hQ0
    have cu := Multiset.card_pos.mpr hu0
    have cw := Multiset.card_pos.mpr hw0
    rcases hPQ with h | h <;> have hc := congrArg Multiset.card h <;>
      simp only [Multiset.card_add] at hc <;>
      rcases key with k | k | k <;>
      first
      | exact hne k
      | (have hk' := congrArg Multiset.card k; simp only [Multiset.card_add] at hk'; omega)
  have hR' : R' = u ::ₘ w ::ₘ (Multiset.replicate m u + Multiset.replicate n w) := by
    have := hfb.symm.trans hΦf
    rw [hA] at this
    exact (Multiset.cons_inj_right _).mp this
  have mu : u ∈ y.blocks := by rw [hyb, hR']; simp
  have mw : w ∈ y.blocks := by rw [hyb, hR']; simp
  have hval2 : ∀ v ∈ y.blocks, v = u ∨ v = w := by
    intro v hv
    rcases hvy v hv with h1 | h1 <;> rcases hvy u mu with h2 | h2 <;>
      rcases hvy w mw with h3 | h3 <;>
      first
      | exact absurd (h2.trans h3.symm) huw
      | (left; rw [h1, h2]; done)
      | (right; rw [h1, h3]; done)
  have hPv := hval2 P (by rw [hyb]; simp)
  have hQv := hval2 Q (by rw [hyb]; simp)
  have hyU : y.blocks = u ::ₘ w ::ₘ R' := by
    rcases hPv with hP | hP <;> rcases hQv with hQ | hQ <;> rw [hP, hQ] at hA
    · exact absurd (add_left_cancel hA) huw
    · rw [hyb, hP, hQ]
    · rw [hyb, hP, hQ, Multiset.cons_swap]
    · exact absurd (add_right_cancel hA).symm huw
  have hΦf' : (Φ f).1.blocks = (u + w) ::ₘ R' := by rw [hfb, hA]
  have hyrep : y.blocks = Multiset.replicate (m + 2) u + Multiset.replicate (n + 2) w := by
    rw [hyU, hR']; simp only [Multiset.replicate_succ]; mperm
  -- atoms
  have cross_ex : ∀ h : Set.Ici x, IsAt y (Φ h).1 u w → h = f := by
    intro h hh
    apply Φ.injective
    apply eq_of_blocks
    rw [isAt_blocks hh hyU, hΦf']
  have key_ab : ∀ h : Set.Ici x, IsAt x h.1 a b → IsAt y (Φ h).1 u w := by
    intro h hh
    have : h = f := eq_of_blocks (by rw [isAt_blocks hh hW, hfR])
    rw [this]
    exact ⟨R', hyU, hΦf'⟩
  have hlt_u : (Φ f).1.blocks.count u < y.blocks.count u := by
    rw [hΦf', hyU]
    simp only [Multiset.count_cons, if_neg (Ne.symm hzu), if_neg huw, ↓reduceIte]
    omega
  have hlt_w : (Φ f).1.blocks.count w < y.blocks.count w := by
    rw [hΦf', hyU]
    simp only [Multiset.count_cons, if_neg (Ne.symm hzw), if_neg (Ne.symm huw), ↓reduceIte]
    omega
  have hval2' : ∀ v ∈ y.blocks, v = w ∨ v = u := fun v hv => (hval2 v hv).symm
  have loopA : 1 ≤ m → ∀ h : Set.Ici x, IsAt x h.1 a a → IsAt y (Φ h).1 u u := by
    intro hm1 h hh
    obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
    rcases loop_img Φ f C1 (p := a) (q := b) (X1 := Multiset.replicate m1 a + Multiset.replicate (n + 1) b) hu huw
      (by rw [hx]; simp only [Multiset.replicate_succ]; mperm)
      (by rw [hf]; simp only [Multiset.replicate_succ]; mperm) hval2 hlt_u h hh with h1 | h1
    · exact h1
    · exact absurd (cross_ex h h1) (not_cross hab h f hh hfx)
  have loopB : 1 ≤ n → ∀ h : Set.Ici x, IsAt x h.1 b b → IsAt y (Φ h).1 w w := by
    intro hn1 h hh
    obtain ⟨n1, rfl⟩ : ∃ n1, n = n1 + 1 := ⟨n - 1, by omega⟩
    rcases loop_img Φ f C1 (p := b) (q := a) (X1 := Multiset.replicate (m + 1) a + Multiset.replicate n1 b) hw
      (Ne.symm huw)
      (by rw [hx]; simp only [Multiset.replicate_succ]; mperm)
      (by rw [hf, add_comm b a]; simp only [Multiset.replicate_succ]; mperm) hval2' hlt_w h hh
      with h1 | h1
    · exact h1
    · exact absurd (cross_ex h h1.swap) (not_cross (Ne.symm hab) h f hh hfx.swap)
  obtain ⟨ga, hga, -⟩ := isAt_exists x (a := a) (b := a)
    (X := b ::ₘ b ::ₘ (Multiset.replicate m a + Multiset.replicate n b))
    (by rw [hx]; simp only [Multiset.replicate_succ]; mperm)
  obtain ⟨gb, hgb, -⟩ := isAt_exists x (a := b) (b := b)
    (X := a ::ₘ a ::ₘ (Multiset.replicate m a + Multiset.replicate n b))
    (by rw [hx]; simp only [Multiset.replicate_succ]; mperm)
  have cA : 2 ≤ x.blocks.count a := by
    rw [hx, Multiset.count_add, Multiset.count_replicate_self]; omega
  have cB : 2 ≤ x.blocks.count b := by
    rw [hx, Multiset.count_add, Multiset.count_replicate_self (n := n + 2)]; omega
  have key_aa : ∀ h : Set.Ici x, IsAt x h.1 a a → IsAt y (Φ h).1 u u := by
    intro h hh
    by_cases hm1 : 1 ≤ m
    · exact loopA hm1 h hh
    rcases loop_two Φ hab cA hval2 ⟨gb, hgb.cov.le⟩ hgb (loopB (by omega) ⟨gb, hgb.cov.le⟩ hgb)
      h hh with h1 | h1
    · exact h1
    · exact absurd (cross_ex h h1) (not_cross hab h f hh hfx)
  have key_bb : ∀ h : Set.Ici x, IsAt x h.1 b b → IsAt y (Φ h).1 w w := by
    intro h hh
    by_cases hn1 : 1 ≤ n
    · exact loopB hn1 h hh
    rcases loop_two Φ (Ne.symm hab) cB hval2' ⟨ga, hga.cov.le⟩ hga
      (loopA (by omega) ⟨ga, hga.cov.le⟩ hga) h hh with h1 | h1
    · exact h1
    · exact absurd (cross_ex h h1.swap) (not_cross (Ne.symm hab) h f hh hfx.swap)
  have hxv : ∀ v ∈ x.blocks, v = a ∨ v = b := by
    intro v hv
    rw [hx] at hv
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hv
    rcases hv with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨⟨fun v => if v = a then u else w, ?_, ?_, ?_⟩, C1, ?_, ?_, ?_⟩
  · rw [hx, hyrep]
    simp only [Multiset.map_add, Multiset.map_replicate, ↓reduceIte, if_neg (Ne.symm hab)]
  · intro p hp q hq hpq
    rcases hxv p hp with h1 | h1 <;> rcases hxv q hq with h2 | h2 <;> rw [h1, h2] at hpq ⊢
    · simp only [↓reduceIte, if_neg (Ne.symm hab)] at hpq; exact absurd hpq huw
    · simp only [↓reduceIte, if_neg (Ne.symm hab)] at hpq; exact absurd hpq.symm huw
  · intro h p q hh
    have hp : p ∈ x.blocks := by obtain ⟨X, hX, -⟩ := hh; rw [hX]; simp
    have hq : q ∈ x.blocks := by obtain ⟨X, hX, -⟩ := hh; rw [hX]; simp
    rcases hxv p hp with h1 | h1 <;> rcases hxv q hq with h2 | h2 <;> rw [h1, h2] at hh ⊢ <;>
      simp only [↓reduceIte, if_neg (Ne.symm hab)]
    · exact key_aa h hh
    · exact key_ab h hh
    · exact (key_ab h hh.swap).swap
    · exact key_bb h hh
  · simp only [↓reduceIte, if_neg (Ne.symm hab)]; exact hrel
  · simp only [↓reduceIte]; exact hu
  · simp only [if_neg (Ne.symm hab)]; exact hw

/-- **`HA2` follows from `HA3`.** -/
theorem ha2_of (hA3 : HA3 α β) : HA2 α β := by
  intro s' t' x y Φ a b R hab hval hm hn hk hW
  obtain ⟨m, hm'⟩ : ∃ m, x.blocks.count a = m + 2 := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  obtain ⟨n, hn'⟩ : ∃ n, x.blocks.count b = n + 2 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  have e := two_val_eq hab x.blocks hval
  have hck : x.blocks.card = m + 2 + (n + 2) := by
    conv_lhs => rw [e]
    simp [hm', hn']; omega
  rw [hm', hn'] at e
  obtain ⟨C, C1, h1, h2, h3⟩ := ha2_core hA3 Φ hab (by omega) e hW
  refine ⟨C, C1, ?_⟩
  intro G hG
  simp only [atomP, Multiset.mem_cons, Multiset.mem_map] at hG
  rcases hG with rfl | ⟨r, hr, rfl⟩
  · simp [sπ, h1]
  · have hrx : r ∈ x.blocks := by rw [hW]; simp [hr]
    simp only [sπ, Multiset.sum_singleton, Multiset.map_singleton]
    rcases hval r hrx with rfl | rfl
    · exact h2
    · exact h3

/-- **`(B)` with at most two different blocks, `k ≥ 6`**, from `HA3`. -/
theorem multiB2 (hA3 : HA3 α β) (x : MultisetPartition s)
    (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y) (hk : 6 ≤ x.blocks.card)
    (h2 : x.blocks.toFinset.card ≤ 2) :
    ∃ (π : Multiset α → Multiset β) (hT : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hT A) := by
  have hC : Nonempty (TB x y Φ) := by
    have hpos : 0 < x.blocks.toFinset.card := by
      rw [Finset.card_pos, Multiset.toFinset_nonempty]
      intro h; rw [h] at hk; simp at hk
    rcases (show x.blocks.toFinset.card = 1 ∨ x.blocks.toFinset.card = 2 by omega) with h1 | h2'
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hall : ∀ w ∈ x.blocks, w = a := fun w hw => by
        have : w ∈ x.blocks.toFinset := Multiset.mem_toFinset.mpr hw
        rw [ha] at this; simpa using this
      exact tb_type1 Φ (by omega) (Multiset.eq_replicate.mpr ⟨rfl, hall⟩)
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h2'
    have hval : ∀ w ∈ x.blocks, w = a ∨ w = b := fun w hw => by
      have : w ∈ x.blocks.toFinset := Multiset.mem_toFinset.mpr hw
      rw [he] at this; simpa using this
    have hax : a ∈ x.blocks := Multiset.mem_toFinset.mp (by rw [he]; simp)
    have hbx : b ∈ x.blocks := Multiset.mem_toFinset.mp (by rw [he]; simp)
    have e := two_val_eq hab x.blocks hval
    have ca : 1 ≤ x.blocks.count a := Multiset.count_pos.mpr hax
    have cb : 1 ≤ x.blocks.count b := Multiset.count_pos.mpr hbx
    have ck : x.blocks.card = x.blocks.count a + x.blocks.count b := by
      conv_lhs => rw [e]
      simp
    have one : ∀ p q : Multiset α, p ≠ q →
        x.blocks = p ::ₘ Multiset.replicate (x.blocks.card - 1) q → Nonempty (TB x y Φ) := by
      intro p q hpq hx
      by_cases d : p = q + q
      · rw [d] at hx; exact tb_one_double Φ (by omega) hx
      · exact tb_one_gen Φ (by omega) hpq d hx
    rcases (show x.blocks.count a = 1 ∨ x.blocks.count b = 1 ∨
        (2 ≤ x.blocks.count a ∧ 2 ≤ x.blocks.count b) by omega) with h | h | ⟨h1, h2⟩
    · apply one a b hab
      conv_lhs => rw [e]
      rw [h, show x.blocks.card - 1 = x.blocks.count b by omega]; simp
    · apply one b a (Ne.symm hab)
      conv_lhs => rw [e]
      rw [h, show x.blocks.card - 1 = x.blocks.count a by omega, Multiset.replicate_one,
        Multiset.add_comm, Multiset.singleton_add]
    · obtain ⟨R1, hR1⟩ := Multiset.exists_cons_of_mem hax
      have hbR1 : b ∈ R1 := by
        rw [hR1, Multiset.mem_cons] at hbx; exact hbx.resolve_left (Ne.symm hab)
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hbR1
      obtain ⟨C, -⟩ := ha2_of hA3 s t x y Φ a b R hab hval h1 h2 hk (by rw [hR1, hR])
      exact ⟨C⟩
  obtain ⟨C, hall⟩ := good_le2 hA3 (ha2_of hA3) ha21 hC h2 hk
  exact ⟨C.π, C.map, C.inj, hall⟩

/-- **`(B)` for every `x` with at least six blocks**, from `HA3`. -/
theorem multiB6 (hA3 : HA3 α β) (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (hk : 6 ≤ x.blocks.card) :
    ∃ (π : Multiset α → Multiset β) (hT : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hT A) := by
  by_cases h2 : x.blocks.toFinset.card ≤ 2
  · exact multiB2 hA3 x y Φ hk h2
  · exact multiB3 hA3 x y Φ (by omega) (fun h => by have := exc_card h; omega)

end twoA

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.tb_type1
#print axioms OMA.S_oeis_a369713.tb_one_double
#print axioms OMA.S_oeis_a369713.tb_one_gen
#print axioms OMA.S_oeis_a369713.ha2_of
#print axioms OMA.S_oeis_a369713.multiB2
#print axioms OMA.S_oeis_a369713.multiB6
