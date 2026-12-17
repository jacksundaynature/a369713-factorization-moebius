import ClassificationMultiS1

/-!
# The atoms when one block is single and the others are equal

`multiA_single`: if `x.blocks = a :: u^n` with `a ≠ u`, `n ≥ 3`, and not `(n = 3 ∧ a = 2u)`, then
every isomorphism `[x, 1̂] ≃o [y, 1̂]` has `y.blocks = c :: q^n` and the map `u ↦ q`, `a ↦ c`
has the properties of `multiA`. The case `{2u, u, u, u}` is a genuine exception.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiS2

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- Three pairwise distinct atoms above `x`. -/
def Three {γ : Type*} [DecidableEq γ] {r : Multiset γ} (x : MultisetPartition r) : Prop :=
  ∃ e1 e2 e3 : MultisetPartition r, x ⋖ e1 ∧ x ⋖ e2 ∧ x ⋖ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3

theorem not_peq {γ : Type*} {a b c d : Multiset γ} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    ¬ PEq a b c d := by
  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
  · rcases h1 with h | h <;> exact h (by assumption)
  · rcases h2 with h | h <;> exact h (by assumption)

theorem three_of_isAt {γ : Type*} [DecidableEq γ] {r : Multiset γ} {x e1 e2 e3 : MultisetPartition r}
    {a1 b1 a2 b2 a3 b3 : Multiset γ} (h1 : IsAt x e1 a1 b1) (h2 : IsAt x e2 a2 b2)
    (h3 : IsAt x e3 a3 b3) (n12 : ¬ PEq a1 b1 a2 b2) (n13 : ¬ PEq a1 b1 a3 b3)
    (n23 : ¬ PEq a2 b2 a3 b3) : Three x := by
  refine ⟨e1, e2, e3, h1.cov, h2.cov, h3.cov, ?_, ?_, ?_⟩
  · rintro rfl; exact n12 (h1.pair h2)
  · rintro rfl; exact n13 (h1.pair h3)
  · rintro rfl; exact n23 (h2.pair h3)

theorem three_iso (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (h : Three x) : Three y := by
  obtain ⟨e1, e2, e3, c1, c2, c3, n12, n13, n23⟩ := h
  have inj : ∀ (a b : MultisetPartition s) (ha : x ≤ a) (hb : x ≤ b), a ≠ b →
      (Φ ⟨a, ha⟩).1 ≠ (Φ ⟨b, hb⟩).1 := by
    intro a b ha hb hab e
    exact hab (congrArg Subtype.val (Φ.injective (Subtype.ext e)))
  exact ⟨_, _, _, push_atom x y Φ ⟨e1, c1.le⟩ c1, push_atom x y Φ ⟨e2, c2.le⟩ c2,
    push_atom x y Φ ⟨e3, c3.le⟩ c3, inj _ _ _ _ n12, inj _ _ _ _ n13, inj _ _ _ _ n23⟩

/-- In `c :: q^m`, every atom merges `(q, q)` or `(c, q)`. -/
theorem isAt_single {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y f : MultisetPartition r}
    {c q : Multiset γ} {m : ℕ} (hy : y.blocks = c ::ₘ Multiset.replicate m q) (hcq : c ≠ q)
    {d1 d2 : Multiset γ} (h : IsAt y f d1 d2) : (d1 = q ∧ d2 = q) ∨ PEq d1 d2 c q := by
  have m1 := h.mem_l
  have m2 := h.mem_r
  rw [hy] at m1 m2
  simp only [Multiset.mem_cons, Multiset.mem_replicate] at m1 m2
  have hcc : ¬ (d1 = c ∧ d2 = c) := by
    rintro ⟨e1, e2⟩
    obtain ⟨X, h1, -⟩ := h
    have hc := congrArg (Multiset.count c) h1
    rw [hy, e1, e2] at hc
    simp only [Multiset.count_cons_self, Multiset.count_replicate, if_neg (Ne.symm hcq)] at hc
    omega
  rcases m1 with e1 | ⟨-, e1⟩ <;> rcases m2 with e2 | ⟨-, e2⟩
  · exact absurd ⟨e1, e2⟩ hcc
  · exact Or.inr (Or.inl ⟨e1, e2⟩)
  · exact Or.inr (Or.inr ⟨e1, e2⟩)
  · exact Or.inl ⟨e1, e2⟩

theorem not_three_single {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y : MultisetPartition r}
    {c q : Multiset γ} {m : ℕ} (hy : y.blocks = c ::ₘ Multiset.replicate m q) (hcq : c ≠ q) :
    ¬ Three y := by
  rintro ⟨e1, e2, e3, c1, c2, c3, n12, n13, n23⟩
  have cl : ∀ (e : MultisetPartition r), y ⋖ e → IsAt y e q q ∨ IsAt y e c q := by
    intro e he
    obtain ⟨a, b, h⟩ := isAt_of_cov he
    rcases isAt_single hy hcq h with ⟨rfl, rfl⟩ | hp
    · exact Or.inl h
    · exact Or.inr (h.of_peq hp)
  rcases cl e1 c1 with g1 | g1 <;> rcases cl e2 c2 with g2 | g2 <;>
    rcases cl e3 c3 with g3 | g3 <;>
    first
    | exact n12 (g1.eq g2)
    | exact n13 (g1.eq g3)
    | exact n23 (g2.eq g3)

theorem cons_cons_of_count {γ : Type*} [DecidableEq γ] {W : Multiset (Multiset γ)} {p : Multiset γ}
    (h : 2 ≤ W.count p) : ∃ X, W = p ::ₘ p ::ₘ X := by
  have := (Multiset.le_count_iff_replicate_le).mp h
  obtain ⟨X, hX⟩ := Multiset.le_iff_exists_add.mp this
  exact ⟨X, by rw [hX]; simp [Multiset.replicate_succ]⟩

theorem single_of {γ : Type*} [DecidableEq γ] {W : Multiset (Multiset γ)} {p q : Multiset γ}
    (hp : p ∈ W) (hall : ∀ r ∈ W, r = p ∨ r = q) (h1 : W.count p ≤ 1) :
    W = p ::ₘ Multiset.replicate (W.card - 1) q := by
  obtain ⟨X, hX⟩ := Multiset.exists_cons_of_mem hp
  have hXq : ∀ r ∈ X, r = q := by
    intro r hr
    rcases hall r (by rw [hX]; exact Multiset.mem_cons_of_mem hr) with e | e
    · exfalso
      rw [e] at hr
      have : 2 ≤ W.count p := by
        rw [hX, Multiset.count_cons_self]
        have := Multiset.count_pos.mpr hr
        omega
      omega
    · exact e
  rw [hX, Multiset.card_cons, Nat.add_sub_cancel, ← Multiset.eq_replicate_card.mpr hXq]

/-- With at least two values and no three distinct atoms, the blocks are `c :: q^(k-1)`. -/
theorem struct_two {γ : Type*} [DecidableEq γ] {r : Multiset γ} (y : MultisetPartition r)
    (hn3 : ¬ Three y) {p q : Multiset γ} (hp : p ∈ y.blocks) (hq : q ∈ y.blocks) (hpq : p ≠ q) :
    ∃ c q', c ≠ q' ∧ y.blocks = c ::ₘ Multiset.replicate (y.blocks.card - 1) q' := by
  have hall : ∀ r' ∈ y.blocks, r' = p ∨ r' = q := by
    intro r' hr
    by_contra hc
    push_neg at hc
    obtain ⟨X1, h1⟩ := decomp2 hp hq hpq
    obtain ⟨X2, h2⟩ := decomp2 hp hr (Ne.symm hc.1)
    obtain ⟨X3, h3⟩ := decomp2 hq hr (Ne.symm hc.2)
    obtain ⟨f1, i1, -⟩ := isAt_exists y h1
    obtain ⟨f2, i2, -⟩ := isAt_exists y h2
    obtain ⟨f3, i3, -⟩ := isAt_exists y h3
    exact hn3 (three_of_isAt i1 i2 i3 (not_peq (Or.inr (Ne.symm hc.2)) (Or.inl (Ne.symm hc.1)))
      (not_peq (Or.inl hpq) (Or.inl (Ne.symm hc.1))) (not_peq (Or.inl hpq) (Or.inl (Ne.symm hc.1))))
  have hnot : ¬ (2 ≤ y.blocks.count p ∧ 2 ≤ y.blocks.count q) := by
    rintro ⟨cp, cq⟩
    obtain ⟨X1, h1⟩ := cons_cons_of_count cp
    obtain ⟨X2, h2⟩ := cons_cons_of_count cq
    obtain ⟨X3, h3⟩ := decomp2 hp hq hpq
    obtain ⟨f1, i1, -⟩ := isAt_exists y h1
    obtain ⟨f2, i2, -⟩ := isAt_exists y h2
    obtain ⟨f3, i3, -⟩ := isAt_exists y h3
    exact hn3 (three_of_isAt i1 i2 i3 (not_peq (Or.inl hpq) (Or.inl hpq))
      (not_peq (Or.inr hpq) (Or.inl hpq)) (not_peq (Or.inl (Ne.symm hpq)) (Or.inr (Ne.symm hpq))))
  by_cases cp : y.blocks.count p ≤ 1
  · exact ⟨p, q, hpq, single_of hp hall cp⟩
  · have cq : y.blocks.count q ≤ 1 := by
      by_contra h
      exact hnot ⟨by omega, by omega⟩
    exact ⟨q, p, Ne.symm hpq, single_of hq (fun r' hr => (hall r' hr).symm) cq⟩

/-- **One single block, the others equal.** -/
theorem multiA_single (x : MultisetPartition s) (y : MultisetPartition t) {a u : Multiset α} {n : ℕ}
    (hx : x.blocks = a ::ₘ Multiset.replicate n u) (hau : a ≠ u) (hn : 3 ≤ n)
    (h4 : n = 3 → a ≠ u + u) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hu0 : u ≠ 0 := x.blocks_ne_zero u (by rw [hx]; simp)
  have huu : u + u ≠ u := by
    intro h; apply hu0; simpa using h
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by rw [hx]; simp)
  have hk : y.blocks.card = m + 4 := by rw [← hcard, hx]; simp
  set R := Multiset.replicate m u with hR
  have hx' : x.blocks = a ::ₘ u ::ₘ u ::ₘ u ::ₘ R := by
    rw [hx]; simp [Multiset.replicate_succ, hR]
  have hL : x.blocks = u ::ₘ u ::ₘ (a ::ₘ u ::ₘ R) := by
    rw [hx', Multiset.cons_swap a u, Multiset.cons_swap a u]
  have hE : x.blocks = a ::ₘ u ::ₘ (u ::ₘ u ::ₘ R) := hx'
  obtain ⟨L, iL, bL⟩ := isAt_exists x hL
  obtain ⟨E, iE, -⟩ := isAt_exists x hE
  have hLE : L ≠ E := by
    rintro rfl
    rcases iL.pair iE with ⟨h, -⟩ | ⟨-, h⟩
    · exact hau h.symm
    · exact hau h.symm
  -- every atom of `x` is `L` or `E`
  have atX : ∀ f : MultisetPartition s, x ⋖ f → f = L ∨ f = E := by
    intro f hf
    obtain ⟨d1, d2, h⟩ := isAt_of_cov hf
    rcases isAt_single hx hau h with ⟨rfl, rfl⟩ | hp
    · exact Or.inl (h.eq iL)
    · exact Or.inr ((h.of_peq hp).eq iE)
  let L' : Set.Ici x := ⟨L, iL.cov.le⟩
  let E' : Set.Ici x := ⟨E, iE.cov.le⟩
  have atY : ∀ f : MultisetPartition t, y ⋖ f → f = (Φ L').1 ∨ f = (Φ E').1 := by
    intro f hf
    have hc := pull_atom x y Φ ⟨f, hf.le⟩ hf
    rcases atX _ hc with h | h
    · left
      have : Φ.symm ⟨f, hf.le⟩ = L' := Subtype.ext h
      rw [← this, OrderIso.apply_symm_apply]
    · right
      have : Φ.symm ⟨f, hf.le⟩ = E' := Subtype.ext h
      rw [← this, OrderIso.apply_symm_apply]
  have hLE' : (Φ L').1 ≠ (Φ E').1 := by
    intro h
    exact hLE (congrArg Subtype.val (Φ.injective (Subtype.ext h)))
  have hn3 : ¬ Three y := by
    rintro ⟨f1, f2, f3, c1, c2, c3, n12, n13, n23⟩
    rcases atY f1 c1 with g1 | g1 <;> rcases atY f2 c2 with g2 | g2 <;>
      rcases atY f3 c3 with g3 | g3 <;>
      first
      | exact n12 (g1.trans g2.symm)
      | exact n13 (g1.trans g3.symm)
      | exact n23 (g2.trans g3.symm)
  -- `y` has two distinct values
  have hne : ∃ p ∈ y.blocks, ∃ q ∈ y.blocks, p ≠ q := by
    by_contra hc
    push_neg at hc
    obtain ⟨p0, hp0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < y.blocks.card by omega)
    have := atom_unique_of_const y (fun w hw => hc w hw p0 hp0)
      (push_atom x y Φ L' iL.cov) (push_atom x y Φ E' iE.cov)
    exact hLE (congrArg Subtype.val (Φ.injective this))
  obtain ⟨p, hp, q, hq, hpq⟩ := hne
  obtain ⟨c, q', hcq, hy⟩ := struct_two y hn3 hp hq hpq
  have hy3 : m + 4 - 1 = m + 3 := by omega
  rw [hk, hy3] at hy
  have hc0 : c ≠ 0 := y.blocks_ne_zero c (by rw [hy]; simp)
  -- `Φ L` is the loop
  have hΦL : IsAt y (Φ L').1 q' q' := by
    obtain ⟨d1, d2, h⟩ := isAt_of_cov (push_atom x y Φ L' iL.cov)
    rcases isAt_single hy hcq h with ⟨rfl, rfl⟩ | hp'
    · exact h
    · exfalso
      have he := h.of_peq hp'
      obtain ⟨Z, hz1, hz2⟩ := he
      have hZ : Z = Multiset.replicate (m + 2) q' := by
        rw [hy] at hz1
        simp only [Multiset.cons_inj_right] at hz1
        rw [show m + 3 = (m + 2) + 1 from rfl, Multiset.replicate_succ, Multiset.cons_inj_right]
          at hz1
        exact hz1.symm
      have hcq' : c + q' ≠ q' := by
        intro h; apply hc0; simpa using h
      have hn := not_three_single (hz2.trans (by rw [hZ])) hcq'
      apply hn
      apply three_iso L (Φ L').1 (restrM Φ L')
      by_cases ha2 : a = u + u
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · exact absurd ha2 (h4 (by omega))
          · omega⟩
        have hR' : R = u ::ₘ Multiset.replicate m' u := by rw [hR, Multiset.replicate_succ]
        have b1 : L.blocks = a ::ₘ (u + u) ::ₘ (u ::ₘ R) := by
          rw [bL, Multiset.cons_swap]
        have b2 : L.blocks = (u + u) ::ₘ u ::ₘ (a ::ₘ R) := by
          rw [bL, Multiset.cons_swap a u]
        have b3 : L.blocks = u ::ₘ u ::ₘ ((u + u) ::ₘ a ::ₘ Multiset.replicate m' u) := by
          rw [bL, hR', Multiset.cons_swap a u, Multiset.cons_swap (u + u) u,
            Multiset.cons_swap a u, Multiset.cons_swap (u + u) u]
        obtain ⟨g1, j1, -⟩ := isAt_exists L b1
        obtain ⟨g2, j2, -⟩ := isAt_exists L b2
        obtain ⟨g3, j3, -⟩ := isAt_exists L b3
        exact three_of_isAt j1 j2 j3 (not_peq (Or.inr huu) (Or.inl hau))
          (not_peq (Or.inl hau) (Or.inl hau)) (not_peq (Or.inl huu) (Or.inl huu))
      · have b1 : L.blocks = a ::ₘ (u + u) ::ₘ (u ::ₘ R) := by
          rw [bL, Multiset.cons_swap]
        have b2 : L.blocks = (u + u) ::ₘ u ::ₘ (a ::ₘ R) := by
          rw [bL, Multiset.cons_swap a u]
        have b3 : L.blocks = a ::ₘ u ::ₘ ((u + u) ::ₘ R) := by
          rw [bL, Multiset.cons_swap, Multiset.cons_swap (u + u) u]
        obtain ⟨g1, j1, -⟩ := isAt_exists L b1
        obtain ⟨g2, j2, -⟩ := isAt_exists L b2
        obtain ⟨g3, j3, -⟩ := isAt_exists L b3
        exact three_of_isAt j1 j2 j3 (not_peq (Or.inr huu) (Or.inl hau))
          (not_peq (Or.inr huu) (Or.inl hau))
          (not_peq (Or.inl (fun h => ha2 h.symm)) (Or.inl (fun h => huu h)))
  -- `Φ E` is the edge
  have hΦE : IsAt y (Φ E').1 c q' := by
    obtain ⟨d1, d2, h⟩ := isAt_of_cov (push_atom x y Φ E' iE.cov)
    rcases isAt_single hy hcq h with ⟨rfl, rfl⟩ | hp'
    · exact absurd (hΦL.eq h) hLE'
    · exact h.of_peq hp'
  let π : Multiset α → Multiset β := fun w => if w = u then q' else c
  have πu : π u = q' := if_pos rfl
  have πa : π a = c := if_neg hau
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [hx, hy, Multiset.map_cons, Multiset.map_replicate, πa, πu]
  · intro v hv w hw hvw
    rw [hx] at hv hw
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hv hw
    rcases hv with rfl | ⟨-, rfl⟩ <;> rcases hw with rfl | ⟨-, rfl⟩
    · rfl
    · rw [πa, πu] at hvw; exact absurd hvw hcq
    · rw [πa, πu] at hvw; exact absurd hvw.symm hcq
    · rfl
  · intro e d1 d2 h
    rcases isAt_single hx hau h with ⟨rfl, rfl⟩ | hp'
    · have : e = L' := Subtype.ext (h.eq iL)
      rw [this, πu]; exact hΦL
    · have : e = E' := Subtype.ext ((h.of_peq hp').eq iE)
      rw [this]
      rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [πa, πu]; exact hΦE
      · rw [πa, πu]; exact hΦE.swap

end multiS2

end OMA.S_oeis_a369713
