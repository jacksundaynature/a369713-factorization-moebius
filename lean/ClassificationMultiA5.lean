import ClassificationMultiS5

/-!
# Repeated blocks with at least five block values

The induction of `multiA` with `5 ≤` block values in place of `6 ≤`. Step 1 is `GS.step1two`
(two further values, the sum relation `GS.l2`), the partner in `q ∉ π(X)` may be a copy of `a`
(`GS.caseA5`, `GS.caseB5`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiA5

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

theorem rich_step2 (h5 : 5 ≤ x.blocks.toFinset.card) :
    ∀ x0 ∈ G.X, ∃ d1 d2, d1 ∈ G.X ∧ d2 ∈ G.X ∧ d1 ≠ d2 ∧
      d1 ≠ G.a ∧ d1 ≠ G.b ∧ d1 ≠ x0 ∧ d2 ≠ G.a ∧ d2 ≠ G.b ∧ d2 ≠ x0 := by
  intro x0 _
  have c1 := Finset.card_le_card_sdiff_add_card (s := x.blocks.toFinset) (t := {G.a, G.b, x0})
  have c2 : ({G.a, G.b, x0} : Finset (Multiset α)).card ≤ 3 := Finset.card_le_three
  obtain ⟨d1, m1, d2, m2, n12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (x.blocks.toFinset \ {G.a, G.b, x0}).card)
  have key : ∀ d ∈ x.blocks.toFinset \ {G.a, G.b, x0}, d ∈ G.X ∧ d ≠ G.a ∧ d ≠ G.b ∧ d ≠ x0 := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact ⟨G.memX_of_fin h1 h2.1 h2.2.1, h2⟩
  obtain ⟨x1, a1, b1, c1'⟩ := key d1 m1
  obtain ⟨x2, a2, b2, c2'⟩ := key d2 m2
  exact ⟨d1, d2, x1, x2, n12, a1, b1, c1', a2, b2, c2'⟩

/-- With five values, the partner `d` may be a copy of `a`. Used only where `b ∉ X`. -/
theorem rich_r5 (h5 : 5 ≤ x.blocks.toFinset.card) (haX : G.a ∈ G.X) :
    ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b := by
  intro c _ _
  obtain ⟨T, cT, mT⟩ := avoid2 x.blocks.toFinset {G.b, c} (fun d => c + d = G.a)
    (fun d => c + d = G.b) (fun u v hu hv => add_left_cancel (hu.trans hv.symm))
    (fun u v hu hv => add_left_cancel (hu.trans hv.symm))
  have c2 : ({G.b, c} : Finset (Multiset α)).card ≤ 2 := Finset.card_le_two
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨h1, h2, h3, h4⟩ := mT d hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  refine ⟨d, ?_, h2.2, h3, h4⟩
  by_cases hda : d = G.a
  · rw [hda]; exact haX
  · exact G.memX_of_fin h1 hda h2.1

theorem rich_two5 (h5 : 5 ≤ x.blocks.toFinset.card) :
    ∃ d1 d2, d1 ∈ G.X ∧ d2 ∈ G.X ∧ d1 ≠ d2 ∧ d1 ≠ G.a ∧ d2 ≠ G.a ∧ d1 ≠ G.b ∧
      G.a + d1 ≠ G.b ∧ G.a + d2 ≠ G.b := by
  obtain ⟨T, cT, mT⟩ := avoid1 x.blocks.toFinset {G.a, G.b} (fun d => G.a + d = G.b)
    (fun u v hu hv => add_left_cancel (hu.trans hv.symm))
  have c2 : ({G.a, G.b} : Finset (Multiset α)).card ≤ 2 := Finset.card_le_two
  obtain ⟨d1, m1, d2, m2, n12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  obtain ⟨h1, h2, h3⟩ := mT d1 m1
  obtain ⟨h1', h2', h3'⟩ := mT d2 m2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2 h2'
  exact ⟨d1, d2, G.memX_of_fin h1 h2.1 h2.2, G.memX_of_fin h1' h2'.1 h2'.2, n12, h2.1, h2'.1,
    h2.2, h3, h3'⟩

end GS

/-- The step of the induction: the data `GS` for an atom `{a, b}` from the induction hypothesis. -/
theorem build5 (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {a b : Multiset α} {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ b ::ₘ X) (hab : a ≠ b)
    (htX : a + b ∉ X) (hrep : a ∈ X ∨ b ∈ X)
    (IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
      x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
      5 ≤ x'.blocks.toFinset.card → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
      ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
        (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b → IsAt y' (Φ' e).1 (π a) (π b))
    (h6 : 5 ≤ x.blocks.toFinset.card) (hlt : x.blocks.toFinset.card < x.blocks.card) :
    ∃ G : GS x y Φ, G.a = a ∧ G.b = b ∧ G.X = X := by
  obtain ⟨e, he, heb⟩ := isAt_exists x hx
  let E : Set.Ici x := ⟨e, he.cov.le⟩
  obtain ⟨p, q, Y, hy, hE'⟩ := isAt_of_cov (push_atom x y Φ E he.cov)
  have hcx : x.blocks.card = X.card + 2 := by rw [hx]; simp
  have hce : e.blocks.card = X.card + 1 := by rw [heb]; simp
  have hfe : e.blocks.toFinset.card = X.toFinset.card + 1 := by
    rw [heb, Multiset.toFinset_cons, Finset.card_insert_of_notMem]
    rwa [Multiset.mem_toFinset]
  have hfx : x.blocks.toFinset.card ≤ X.toFinset.card + 1 := by
    rw [hx, Multiset.toFinset_cons, Multiset.toFinset_cons]
    rcases hrep with h | h
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))]
      exact Finset.card_insert_le _ _
    · rw [Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr h)]
      exact Finset.card_insert_le _ _
  have hle := Multiset.toFinset_card_le e.blocks
  obtain ⟨π, hπ, hinj, hat⟩ := IH e (Φ E).1 (by omega) (by omega) (restrM Φ E)
  have hπ' : ((a + b) ::ₘ X).map π = (p + q) ::ₘ Y := by rw [← heb, ← hE']; exact hπ
  have hinj' : ∀ u ∈ (a + b) ::ₘ X, ∀ v ∈ (a + b) ::ₘ X, π u = π v → u = v := by
    rw [← heb]; exact hinj
  have hat' : ∀ Z : Set.Ici x, E ≤ Z → ∀ u v, IsAt E.1 Z.1 u v →
      IsAt (Φ E).1 (Φ Z).1 (π u) (π v) := fun Z hEZ u v h => hat ⟨Z.1, hEZ⟩ u v h
  exact ⟨GS.mk a b X hx E heb p q Y hy hE' π hπ' hinj' hat' hab htX, rfl, rfl, rfl⟩

theorem multiA5_aux : ∀ n (x : MultisetPartition s) (y : MultisetPartition t),
    x.blocks.card - x.blocks.toFinset.card = n → 5 ≤ x.blocks.toFinset.card →
    ∀ Φ : Set.Ici x ≃o Set.Ici y,
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h6 Φ
    have hle := Multiset.toFinset_card_le x.blocks
    by_cases hnd : x.blocks.Nodup
    · obtain ⟨π, hπ, hat⟩ := thm_distinct x y hnd (by omega) Φ
      have hny := nodup_of_ici_iso x y Φ hnd (by omega)
      exact ⟨π, hπ, Multiset.inj_on_of_nodup_map (by rw [hπ]; exact hny), hat⟩
    have hlt : x.blocks.toFinset.card < x.blocks.card := lt_of_le_of_ne hle
      (fun h => hnd (Multiset.toFinset_card_eq_card_iff_nodup.mp h))
    have IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
        x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
        5 ≤ x'.blocks.toFinset.card → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
        ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
          (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
          ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b →
            IsAt y' (Φ' e).1 (π a) (π b) :=
      fun x' y' h1 h2 Φ' => ih _ (by omega) x' y' rfl h2 Φ'
    have hne : x.blocks.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨M0, hM0, hmax0⟩ := Finset.exists_max_image x.blocks.toFinset Multiset.card hne
    have hmax : ∀ w ∈ x.blocks, w.card ≤ M0.card := fun w hw =>
      hmax0 w (Multiset.mem_toFinset.mpr hw)
    have hM0' : M0 ∈ x.blocks := Multiset.mem_toFinset.mp hM0
    have big : ∀ v, v ≠ 0 → ∀ w ∈ x.blocks, M0 + v ≠ w := fun v hv w hw h => by
      have := hmax w hw
      rw [← h, Multiset.card_add] at this
      have := cpos hv
      omega
    obtain ⟨r, hr⟩ : ∃ r, 1 < x.blocks.count r := by
      by_contra H
      push Not at H
      exact hnd (Multiset.nodup_iff_count_le_one.mpr H)
    by_cases hA : ∃ a ∈ x.blocks, 2 ≤ x.blocks.count a ∧ a ≠ M0
    · -- case A
      obtain ⟨a, ha, ha2, haM⟩ := hA
      obtain ⟨X, hX⟩ := decomp2 ha hM0' haM
      have haX : a ∈ X := by
        have := congrArg (Multiset.count a) hX
        rw [Multiset.count_cons_self, Multiset.count_cons_of_ne haM] at this
        exact Multiset.count_pos.mp (by omega)
      have htX : a + M0 ∉ X := fun h => big a (x.blocks_ne_zero a ha) _
        (by rw [hX]; simp [h]) (add_comm M0 a)
      obtain ⟨G, rfl, rfl, rfl⟩ := build5 x y Φ hX haM htX (Or.inl haX) IH h6 hlt
      have h1 := G.step1two (G.rich_step2 h6)
      obtain ⟨d1, d2, m1, m2, n12, a1, a2, b1, s1, s2⟩ := G.rich_two5 h6
      exact G.caseA5 h1 hmax haX m1 m2 n12 a1 a2 b1 s1 s2 (G.rich_r5 h6 haX)
    · -- case B
      push Not at hA
      have hrM : r = M0 := by
        by_contra h
        have := hA r (Multiset.count_pos.mp (by omega)) (by omega)
        exact h this
      rw [hrM] at hr
      obtain ⟨b, hb, hbM⟩ : ∃ b ∈ x.blocks, b ≠ M0 := by
        by_contra H
        push Not at H
        have : x.blocks.toFinset ⊆ {M0} := fun w hw =>
          Finset.mem_singleton.mpr (H w (Multiset.mem_toFinset.mp hw))
        have := Finset.card_le_card this
        rw [Finset.card_singleton] at this
        omega
      have hb1 : x.blocks.count b ≤ 1 := by
        by_contra h
        exact hbM (hA b hb (by omega))
      obtain ⟨X, hX⟩ := decomp2 hM0' hb (Ne.symm hbM)
      have hMX : M0 ∈ X := by
        have := congrArg (Multiset.count M0) hX
        rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm hbM)] at this
        exact Multiset.count_pos.mp (by omega)
      have hbX : b ∉ X := by
        intro h
        have := congrArg (Multiset.count b) hX
        rw [Multiset.count_cons_of_ne hbM, Multiset.count_cons_self] at this
        have := Multiset.count_pos.mpr h
        omega
      have htX : M0 + b ∉ X := fun h => big b (x.blocks_ne_zero b hb) _
        (by rw [hX]; simp [h]) rfl
      obtain ⟨G, rfl, rfl, rfl⟩ := build5 x y Φ hX (Ne.symm hbM) htX (Or.inl hMX) IH h6 hlt
      have h1 := G.step1two (G.rich_step2 h6)
      obtain ⟨d1, d2, m1, -, -, a1, -, -, -, -⟩ := G.rich_two5 h6
      exact G.caseB5 h1 hmax hbX hMX m1 a1 (G.rich_r5 h6 hMX)

/-- **Repeated blocks, at least five block values.** Every isomorphism of the upper intervals comes
with an injective map of the blocks that carries the blocks of `x` to those of `y` (with
multiplicities) and the atom of `a, b` to the atom of `π a, π b`. -/
theorem multiA5 (x : MultisetPartition s) (y : MultisetPartition t)
    (h6 : 5 ≤ x.blocks.toFinset.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA5_aux _ x y rfl h6 Φ

end multiA5

end OMA.S_oeis_a369713
