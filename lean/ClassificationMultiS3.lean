import ClassificationMultiS2

/-!
# The atoms for three distinct blocks, and the distinct case with injectivity

`multiA_three`: if `x` has exactly three blocks, pairwise distinct, then every isomorphism
`[x, 1̂] ≃o [y, 1̂]` comes from a bijection of blocks that sends atoms to atoms.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiS3

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem PEq.map {γ δ : Type*} (f : Multiset γ → Multiset δ) {a b c d : Multiset γ}
    (h : PEq a b c d) : PEq (f a) (f b) (f c) (f d) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

set_option hygiene false in
local macro "ne3" : tactic =>
  `(tactic| (first | exact hpq | exact hpq.symm | exact hpw | exact hpw.symm | exact hqw | exact hqw.symm))

set_option hygiene false in
local macro "perm3" : tactic => `(tactic| (first | rfl | (rw [Multiset.cons_swap q p]; done) | (rw [Multiset.cons_swap w q]; done) | (rw [Multiset.cons_swap w p, Multiset.cons_swap q p]; done) | (rw [Multiset.cons_swap w p, Multiset.cons_swap w q]; done) | (rw [Multiset.cons_swap q p, Multiset.cons_swap w p, Multiset.cons_swap w q]; done)))

set_option hygiene false in
local macro "k2" h:ident : tactic => `(tactic| (first | exact $h | exact ($h).swap))

set_option hygiene false in
local macro "fin3" P:ident Q:ident R:ident : tactic => `(tactic|
  exact finish $P $Q $R (by rw [hy]; try perm3) (by ne3) (by ne3) (by ne3)
    (by k2 jA) (by k2 jB) (by k2 jC))

theorem cls3 {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y f : MultisetPartition r}
    {p q w : Multiset γ} (hy : y.blocks = p ::ₘ q ::ₘ w ::ₘ 0) (hn : y.blocks.Nodup)
    {d1 d2 : Multiset γ} (h : IsAt y f d1 d2) : PEq d1 d2 q w ∨ PEq d1 d2 p w ∨ PEq d1 d2 p q := by
  have ne := h.ne' hn
  have m1 := h.mem_l
  have m2 := h.mem_r
  rw [hy] at m1 m2
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at m1 m2
  unfold PEq
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;> simp_all

theorem ne_of_three {γ : Type*} [DecidableEq γ] {r : Multiset γ} {y : MultisetPartition r}
    {w z : Multiset γ} (hy : y.blocks = w ::ₘ w ::ₘ z ::ₘ 0) (h3 : Three y) : False := by
  by_cases hz : z = w
  · obtain ⟨e1, e2, -, c1, c2, -, n12, -, -⟩ := h3
    have hu : ∀ v ∈ y.blocks, v = w := by
      intro v hv
      rw [hy, hz] at hv
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hv
      exact hv
    have := atom_unique_of_const (E := ⟨e1, c1.le⟩) (F := ⟨e2, c2.le⟩) y hu c1 c2
    exact n12 (congrArg Subtype.val this)
  · have hy' : y.blocks = z ::ₘ Multiset.replicate 2 w := by
      rw [hy, Multiset.cons_swap w z, Multiset.cons_swap w z]
      simp [Multiset.replicate_succ]
    exact not_three_single hy' hz h3

/-- **Three distinct blocks.** -/
theorem multiA_three (x : MultisetPartition s) (y : MultisetPartition t) {a b c : Multiset α}
    (hx : x.blocks = a ::ₘ b ::ₘ c ::ₘ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have hnx : x.blocks.Nodup := by rw [hx]; simp [hab, hac, hbc]
  have h1 : x.blocks = b ::ₘ c ::ₘ (a ::ₘ 0) := by
    rw [hx, Multiset.cons_swap a b, Multiset.cons_swap a c]
  have h2 : x.blocks = a ::ₘ c ::ₘ (b ::ₘ 0) := by
    rw [hx, Multiset.cons_swap b c]
  obtain ⟨Ea, ia, -⟩ := isAt_exists x h1
  obtain ⟨Eb, ib, -⟩ := isAt_exists x h2
  obtain ⟨Ec, ic, -⟩ := isAt_exists x hx
  have hT : Three x := three_of_isAt ia ib ic
    (not_peq (Or.inl hab.symm) (Or.inl hbc)) (not_peq (Or.inl hab.symm) (Or.inr hac.symm))
    (not_peq (Or.inr hbc.symm) (Or.inl hab))
  have hTy := three_iso x y Φ hT
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by rw [hx]; simp)
  obtain ⟨p, q, w, hy⟩ := Multiset.card_eq_three.mp (show y.blocks.card = 3 by
    rw [← hcard, hx]; simp)
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at hy
  have hpq : p ≠ q := by
    intro e; rw [← e] at hy; exact ne_of_three hy hTy
  have hpw : p ≠ w := by
    intro e; rw [← e] at hy
    exact ne_of_three (w := p) (z := q) (hy.trans (by rw [Multiset.cons_swap q p])) hTy
  have hqw : q ≠ w := by
    intro e; rw [← e] at hy
    exact ne_of_three (w := q) (z := p) (hy.trans (by rw [Multiset.cons_swap p q, Multiset.cons_swap p q])) hTy
  have hny : y.blocks.Nodup := by rw [hy]; simp [hpq, hpw, hqw]
  let A : Set.Ici x := ⟨Ea, ia.cov.le⟩
  let B : Set.Ici x := ⟨Eb, ib.cov.le⟩
  let C : Set.Ici x := ⟨Ec, ic.cov.le⟩
  have injΦ : ∀ {U V : Set.Ici x}, U.1 ≠ V.1 → (Φ U).1 ≠ (Φ V).1 := by
    intro U V h e
    exact h (congrArg Subtype.val (Φ.injective (Subtype.ext e)))
  have nAB : (Φ A).1 ≠ (Φ B).1 := injΦ (fun e => by
    rcases ia.pair ((show Ea = Eb from e) ▸ ib) with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab.symm h
    · exact hbc h)
  have nAC : (Φ A).1 ≠ (Φ C).1 := injΦ (fun e => by
    rcases ia.pair ((show Ea = Ec from e) ▸ ic) with ⟨h, -⟩ | ⟨-, h⟩
    · exact hab.symm h
    · exact hac.symm h)
  have nBC : (Φ B).1 ≠ (Φ C).1 := injΦ (fun e => by
    rcases ib.pair ((show Eb = Ec from e) ▸ ic) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hbc.symm h
    · exact hab h)
  obtain ⟨d1, d2, jA⟩ := isAt_of_cov (push_atom x y Φ A ia.cov)
  obtain ⟨d3, d4, jB⟩ := isAt_of_cov (push_atom x y Φ B ib.cov)
  obtain ⟨d5, d6, jC⟩ := isAt_of_cov (push_atom x y Φ C ic.cov)
  -- the general finish, given the images of `a, b, c`
  have finish : ∀ P Q R : Multiset β, P ::ₘ Q ::ₘ R ::ₘ 0 = y.blocks → P ≠ Q → P ≠ R → Q ≠ R →
      IsAt y (Φ A).1 Q R → IsAt y (Φ B).1 P R → IsAt y (Φ C).1 P Q →
      ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
        (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
    intro P Q R hm nPQ nPR nQR kA kB kC
    let π : Multiset α → Multiset β := fun v => if v = a then P else if v = b then Q else R
    have πa : π a = P := if_pos rfl
    have πb : π b = Q := by
      show (if b = a then P else if b = b then Q else R) = Q
      rw [if_neg hab.symm, if_pos rfl]
    have πc : π c = R := by
      show (if c = a then P else if c = b then Q else R) = R
      rw [if_neg hac.symm, if_neg hbc.symm]
    refine ⟨π, ?_, ?_, ?_⟩
    · rw [hx, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, πa, πb,
        πc, hm]
    · intro u hu v hv huv
      rw [hx] at hu hv
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [πa, πb, πc] at huv <;> first | rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
    · intro e u v h
      rcases cls3 hx hnx h with hp | hp | hp
      · have : e = A := Subtype.ext ((h.of_peq hp).eq ia)
        subst this
        have h2 := hp.map π
        rw [πb, πc] at h2
        exact kA.of_peq h2.symm'
      · have : e = B := Subtype.ext ((h.of_peq hp).eq ib)
        subst this
        have h2 := hp.map π
        rw [πa, πc] at h2
        exact kB.of_peq h2.symm'
      · have : e = C := Subtype.ext ((h.of_peq hp).eq ic)
        subst this
        have h2 := hp.map π
        rw [πa, πb] at h2
        exact kC.of_peq h2.symm'
  rcases cls3 hy hny jA with gA | gA | gA <;> replace jA := jA.of_peq gA <;>
    rcases cls3 hy hny jB with gB | gB | gB <;> replace jB := jB.of_peq gB <;>
    rcases cls3 hy hny jC with gC | gC | gC <;> replace jC := jC.of_peq gC <;>
    first
    | exact absurd (jA.eq jB) nAB
    | exact absurd (jA.eq jC) nAC
    | exact absurd (jB.eq jC) nBC
    | skip
  -- six permutations remain
  all_goals first
    | fin3 p q w | fin3 p w q | fin3 q p w | fin3 q w p | fin3 w p q | fin3 w q p

/-- **Distinct blocks, at least three**, with injectivity. -/
theorem multiA_nodup (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hk : 3 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  rcases Nat.lt_or_ge x.blocks.card 4 with h3 | h4
  · obtain ⟨a, b, c, hx⟩ := Multiset.card_eq_three.mp (show x.blocks.card = 3 by omega)
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at hx
    have hn' := hn
    rw [hx] at hn'
    simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
      not_or] at hn'
    exact multiA_three x y hx hn'.1.1 hn'.1.2 hn'.2.1 Φ
  · obtain ⟨π, hm, ha⟩ := thm_distinct x y hn h4 Φ
    have hny := nodup_of_ici_iso x y Φ hn (by omega)
    refine ⟨π, hm, ?_, ha⟩
    rw [← hm] at hny
    exact Multiset.inj_on_of_nodup_map hny

end multiS3

end OMA.S_oeis_a369713
