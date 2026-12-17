import ClassificationMultiA4

/-!
# Upper intervals with repeated blocks: the atoms

`multiA`: if `x` has at least six different block values, then for every isomorphism
`Φ : [x, 1̂] ≃o [y, 1̂]` there is a map of blocks `π`, injective on the blocks of `x`, with
`x.blocks.map π = y.blocks` (with multiplicities), and `Φ` carries the atom merging `a, b` to the atom
merging `π a, π b` (also when `a = b`).

The proof is an induction on the excess `card − (number of block values)`. The case of excess `0` is
`thm_distinct`. Otherwise one merges an atom `{a, b}` (case A: `a` repeated and `b` of the largest
size; case B: `a` repeated of the largest size and `b` single) and uses the induction hypothesis on
the interval above the atom.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiA

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The interval above `e` is carried to the interval above `Φ e`. -/
def restrM {x : MultisetPartition s} {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y)
    (e : Set.Ici x) : Set.Ici e.1 ≃o Set.Ici (Φ e).1 where
  toFun z := ⟨(Φ ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩).1,
    show Φ e ≤ Φ ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩ from
      Φ.monotone (show e.1 ≤ z.1 from z.2)⟩
  invFun w := ⟨(Φ.symm ⟨w.1, show y ≤ w.1 from le_trans (Φ e).2 w.2⟩).1, by
    have h : Φ e ≤ ⟨w.1, show y ≤ w.1 from le_trans (Φ e).2 w.2⟩ := w.2
    have h2 := Φ.symm.monotone h
    rw [Φ.symm_apply_apply] at h2
    exact h2⟩
  left_inv z := by
    have h := congrArg Subtype.val (Φ.symm_apply_apply ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩)
    exact Subtype.ext h
  right_inv w := by
    have h := congrArg Subtype.val
      (Φ.apply_symm_apply ⟨w.1, show y ≤ w.1 from le_trans (Φ e).2 w.2⟩)
    exact Subtype.ext h
  map_rel_iff' := by
    intro z z'
    show Φ ⟨z.1, _⟩ ≤ Φ ⟨z'.1, _⟩ ↔ z.1 ≤ z'.1
    rw [Φ.le_iff_le]
    rfl

theorem avoid1 {γ : Type*} [DecidableEq γ] (S F : Finset γ) (P : γ → Prop) [DecidablePred P]
    (hP : ∀ u v, P u → P v → u = v) :
    ∃ T : Finset γ, S.card ≤ F.card + 1 + T.card ∧ ∀ d ∈ T, d ∈ S ∧ d ∉ F ∧ ¬ P d := by
  refine ⟨(S \ F).filter (fun d => ¬ P d), ?_, ?_⟩
  · have h1 := Finset.card_le_card_sdiff_add_card (s := S) (t := F)
    have h2 := Finset.card_filter_add_card_filter_not (s := S \ F) P
    have h3 : ((S \ F).filter P).card ≤ 1 := Finset.card_le_one.mpr (fun u hu v hv =>
      hP u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    omega
  · intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp h1
    exact ⟨h3, h4, h2⟩

theorem avoid2 {γ : Type*} [DecidableEq γ] (S F : Finset γ) (P Q : γ → Prop) [DecidablePred P]
    [DecidablePred Q] (hP : ∀ u v, P u → P v → u = v) (hQ : ∀ u v, Q u → Q v → u = v) :
    ∃ T : Finset γ, S.card ≤ F.card + 2 + T.card ∧ ∀ d ∈ T, d ∈ S ∧ d ∉ F ∧ ¬ P d ∧ ¬ Q d := by
  obtain ⟨T1, c1, m1⟩ := avoid1 S F P hP
  obtain ⟨T2, c2, m2⟩ := avoid1 T1 ∅ Q hQ
  refine ⟨T2, ?_, ?_⟩
  · rw [Finset.card_empty] at c2; omega
  · intro d hd
    obtain ⟨h1, -, h2⟩ := m2 d hd
    obtain ⟨h3, h4, h5⟩ := m1 d h1
    exact ⟨h3, h4, h5, h2⟩

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

theorem memX_of_fin {d : Multiset α} (hd : d ∈ x.blocks.toFinset) (ha : d ≠ G.a) (hb : d ≠ G.b) :
    d ∈ G.X := G.mem_x_ne (Multiset.mem_toFinset.mp hd) ha hb

theorem rich_step1 (h6 : 6 ≤ x.blocks.toFinset.card) :
    ∀ x0 ∈ G.X, ∃ d1 d2 d3, d1 ∈ G.X ∧ d2 ∈ G.X ∧ d3 ∈ G.X ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
      ∀ d, (d = d1 ∨ d = d2 ∨ d = d3) → d ≠ G.a ∧ d ≠ G.b ∧ d ≠ x0 := by
  intro x0 _
  have c1 := Finset.card_le_card_sdiff_add_card (s := x.blocks.toFinset) (t := {G.a, G.b, x0})
  have c2 : ({G.a, G.b, x0} : Finset (Multiset α)).card ≤ 3 := Finset.card_le_three
  obtain ⟨d1, d2, d3, m1, m2, m3, n12, n13, n23⟩ := Finset.two_lt_card_iff.mp (by omega :
    2 < (x.blocks.toFinset \ {G.a, G.b, x0}).card)
  have key : ∀ d ∈ x.blocks.toFinset \ {G.a, G.b, x0}, d ∈ G.X ∧ d ≠ G.a ∧ d ≠ G.b ∧ d ≠ x0 := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact ⟨G.memX_of_fin h1 h2.1 h2.2.1, h2⟩
  obtain ⟨x1, a1, b1, c1'⟩ := key d1 m1
  obtain ⟨x2, a2, b2, c2'⟩ := key d2 m2
  obtain ⟨x3, a3, b3, c3'⟩ := key d3 m3
  refine ⟨d1, d2, d3, x1, x2, x3, n12, n13, n23, ?_⟩
  rintro d (rfl | rfl | rfl)
  · exact ⟨a1, b1, c1'⟩
  · exact ⟨a2, b2, c2'⟩
  · exact ⟨a3, b3, c3'⟩

theorem rich_r (h6 : 6 ≤ x.blocks.toFinset.card) :
    ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b := by
  intro c _ _
  obtain ⟨T, cT, mT⟩ := avoid2 x.blocks.toFinset {G.a, G.b, c} (fun d => c + d = G.a)
    (fun d => c + d = G.b) (fun u v hu hv => add_left_cancel (hu.trans hv.symm))
    (fun u v hu hv => add_left_cancel (hu.trans hv.symm))
  have c2 : ({G.a, G.b, c} : Finset (Multiset α)).card ≤ 3 := Finset.card_le_three
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨h1, h2, h3, h4⟩ := mT d hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  exact ⟨d, G.memX_of_fin h1 h2.1 h2.2.1, h2.1, h2.2.2, h3, h4⟩

theorem rich_two (h6 : 6 ≤ x.blocks.toFinset.card) :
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
theorem build (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {a b : Multiset α} {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ b ::ₘ X) (hab : a ≠ b)
    (htX : a + b ∉ X) (hrep : a ∈ X ∨ b ∈ X)
    (IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
      x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
      6 ≤ x'.blocks.toFinset.card → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
      ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
        (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b → IsAt y' (Φ' e).1 (π a) (π b))
    (h6 : 6 ≤ x.blocks.toFinset.card) (hlt : x.blocks.toFinset.card < x.blocks.card) :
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

theorem decomp2 {W : Multiset (Multiset α)} {a b : Multiset α} (ha : a ∈ W) (hb : b ∈ W)
    (hab : a ≠ b) : ∃ X, W = a ::ₘ b ::ₘ X := by
  obtain ⟨X1, h⟩ := Multiset.exists_cons_of_mem ha
  have : b ∈ X1 := by
    rw [h] at hb
    rcases Multiset.mem_cons.mp hb with e | e
    · exact absurd e.symm hab
    · exact e
  obtain ⟨X, h2⟩ := Multiset.exists_cons_of_mem this
  exact ⟨X, by rw [h, h2]⟩

theorem multiA_aux : ∀ n (x : MultisetPartition s) (y : MultisetPartition t),
    x.blocks.card - x.blocks.toFinset.card = n → 6 ≤ x.blocks.toFinset.card →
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
        6 ≤ x'.blocks.toFinset.card → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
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
      obtain ⟨G, rfl, rfl, rfl⟩ := build x y Φ hX haM htX (Or.inl haX) IH h6 hlt
      have h1 := G.step1 (G.rich_step1 h6)
      obtain ⟨d1, d2, m1, m2, n12, a1, a2, b1, s1, s2⟩ := G.rich_two h6
      exact G.caseA h1 hmax haX m1 m2 n12 a1 a2 b1 s1 s2 (G.rich_r h6)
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
      obtain ⟨G, rfl, rfl, rfl⟩ := build x y Φ hX (Ne.symm hbM) htX (Or.inl hMX) IH h6 hlt
      have h1 := G.step1 (G.rich_step1 h6)
      obtain ⟨d1, d2, m1, -, -, a1, -, -, -, -⟩ := G.rich_two h6
      exact G.caseB h1 hmax hbX hMX m1 a1 (G.rich_r h6)

/-- **Repeated blocks, at least six block values.** Every isomorphism of the upper intervals comes
with an injective map of the blocks that carries the blocks of `x` to those of `y` (with
multiplicities) and the atom of `a, b` to the atom of `π a, π b`. -/
theorem multiA (x : MultisetPartition s) (y : MultisetPartition t)
    (h6 : 6 ≤ x.blocks.toFinset.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA_aux _ x y rfl h6 Φ

end multiA

end OMA.S_oeis_a369713
