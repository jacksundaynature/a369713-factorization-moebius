import ClassificationMultiT3c

/-!
# Three block values: new 2

Case A with `b ∉ X` and `a + c = b` (the three block values are `a, b, c`): `π a ∈ {p, q}`.

* `n2_ac`: below `z(a,c)` (the atoms `{a,a}` and `{a,c}` are both below it), `p` or `q` is
  `π a + π c`.
* `n2_at`: if `c ≠ a + a` and `p ≠ q`, the three atoms `{p,q}, {p,πa}, {q,πa}` below `Φ z(a,t)`
  come from only two atoms `{a,b}, {a,a}` below `z(a,t)`.
* `n2_ct`: if `p = q = π a + π c`, the three atoms `{a,b}, {a,c}, {b,c}` below `z(c,t)` go to only
  two atoms.
* `n2_cc`: if `c = a + a`, the number of pairs of `x` and `y` differ (with `relH` for `c` repeated).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

set_option hygiene false in
local macro "t3dperm" : tactic =>
  `(tactic| first | done | rfl | (simp only [← Multiset.singleton_add]; abel))

section multiT3d

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem t3d_np_eq (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) : npairs x.blocks = npairs y.blocks := by
  have hbot : Φ ⟨x, le_refl x⟩ = ⟨y, le_refl y⟩ := fI_zero y _ (by rw [fI_iso]; simp [fI])
  have e := npairs_iso Φ ⟨x, le_refl x⟩
  rw [hbot] at e
  exact e

theorem t3d_np_one {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u : γ} (h : ∀ w ∈ W, w = u) :
    npairs W ≤ 1 := by
  unfold npairs
  have hsub : (W.powersetCard 2).toFinset ⊆ ({u ::ₘ {u}} : Finset (Multiset γ)) := by
    intro P hP
    rw [mem_pairs] at hP
    obtain ⟨r, s', rfl⟩ := Multiset.card_eq_two.mp hP.2
    have hr : r ∈ W := Multiset.mem_of_le hP.1 (by simp)
    have hs : s' ∈ W := Multiset.mem_of_le hP.1 (by simp)
    rw [h r hr, h s' hs]
    simp [Multiset.insert_eq_cons]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem t3d_tf_two {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u v : γ}
    (h : ∀ w ∈ W, w = u ∨ w = v) : W.toFinset.card ≤ 2 := by
  have hsub : W.toFinset ⊆ ({u, v} : Finset γ) := by
    intro w hw
    rcases h w (Multiset.mem_toFinset.mp hw) with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem t3d_tf_one {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u : γ}
    (h : ∀ w ∈ W, w = u) : W.toFinset.card ≤ 1 := by
  have hsub : W.toFinset ⊆ ({u} : Finset γ) := by
    intro w hw
    rw [h w (Multiset.mem_toFinset.mp hw)]
    simp
  exact (Finset.card_le_card hsub).trans (by simp)

theorem t3d_tf_uuvv {γ : Type*} [DecidableEq γ] {u v : γ} (huv : u ≠ v) :
    (u ::ₘ u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)).toFinset.card = 2 := by
  have : (u ::ₘ u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)).toFinset = {u, v} := by
    ext w; simp only [Multiset.toFinset_cons, Multiset.toFinset_zero, Finset.mem_insert,
      Finset.mem_singleton, insert_empty_eq]; tauto
  rw [this, Finset.card_pair huv]

theorem t3d_np_uuvv {γ : Type*} [DecidableEq γ] {u v : γ} (huv : u ≠ v) :
    3 ≤ npairs (u ::ₘ u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)) := by
  have e1 : npairs (v ::ₘ v ::ₘ (0 : Multiset γ)) = 1 := by
    have := npairs_pp v
    simpa using this
  have e2 : npairs (u ::ₘ v ::ₘ v ::ₘ (0 : Multiset γ)) = 2 := by
    rw [npairs_cons_out (by simp [huv]), e1]
    simp
  rw [t3_npairs_cons_one (by simp) (by simp [huv]), e2]

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

theorem t3d_Ym (h1 : G.π (G.a + G.b) = G.p + G.q) : G.X.map G.π = G.Y := by
  have := G.hπ
  rw [Multiset.map_cons, h1, Multiset.cons_inj_right] at this
  exact this

theorem t3d_memY (h1 : G.π (G.a + G.b) = G.p + G.q) {u : Multiset α} (hu : u ∈ G.X) :
    G.π u ∈ y.blocks := by
  rw [G.hy, ← G.t3d_Ym h1]
  exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu))

section new2

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (haX : G.a ∈ G.X) (hbX : G.b ∉ G.X)
  {c : Multiset α} (mc : c ∈ G.X) (ca : c ≠ G.a) (hs : G.a + c = G.b)

include h1 haX hbX mc ca hs in
/-- Below `z(a,c)`: `p` or `q` is `π a + π c`. -/
theorem n2_ac : G.p = G.π G.a + G.π c ∨ G.q = G.π G.a + G.π c := by
  obtain ⟨Z, hZ⟩ := G.pairX haX mc (Ne.symm ca)
  obtain ⟨z, hz, hz', hxz, hyz⟩ := G.page_P1 h1 hZ
  by_contra hcon
  rw [not_or] at hcon
  have cb : c ≠ G.b := fun e => hbX (e ▸ mc)
  have hy2 : y.blocks = G.π G.a ::ₘ G.π c ::ₘ G.p ::ₘ G.q ::ₘ Z.map G.π := by
    rw [hyz]; t3dperm
  have hz2 : (Φ z).1.blocks = (G.π G.a + G.π c) ::ₘ (G.p + G.q) ::ₘ Z.map G.π := by
    rw [hz', Multiset.cons_swap]
  have s3 : G.π G.a ≠ G.p + G.q := h1 ▸ G.inj_t haX
  have s4 : G.π c ≠ G.p + G.q := h1 ▸ G.inj_t mc
  have B : ∀ {g k : Multiset β}, PB y.blocks (Φ z).1.blocks g k →
      PEq g k (G.π G.a) (G.π c) ∨ PEq g k G.p G.q := fun P =>
    belowP y.blocks_ne_zero hy2 hz2 hcon.1 hcon.2 s3 s4 P
  have paa : PB x.blocks z.1.blocks G.a G.a := by
    refine ⟨G.b ::ₘ c ::ₘ Z, by rw [hxz]; t3dperm, G.a + G.a, c, G.b ::ₘ Z, by t3dperm, ?_⟩
    rw [hz, add_assoc, hs]
  have pac : PB x.blocks z.1.blocks G.a c :=
    (pbP (show x.blocks = G.a ::ₘ c ::ₘ G.a ::ₘ G.b ::ₘ Z by rw [hxz]; t3dperm)
      (show z.1.blocks = (G.a + c) ::ₘ (G.a + G.b) ::ₘ Z by rw [hz, Multiset.cons_swap])).1
  obtain ⟨g1, k1, A1⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ G.a ::ₘ G.b ::ₘ c ::ₘ Z by
    rw [hxz]; t3dperm)
  obtain ⟨g2, k2, A2⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ c ::ₘ G.a ::ₘ G.b ::ₘ Z by
    rw [hxz]; t3dperm)
  rcases B (push_pb x y Φ paa A1) with e1 | e1
  · rcases B (push_pb x y Φ pac A2) with e2 | e2
    · rcases AR.inj' (A1.of_peq e1) (A2.of_peq e2) with ⟨-, e⟩ | ⟨e, -⟩
      · exact ca e.symm
      · exact ca e.symm
    · rcases AR.inj' (A2.of_peq e2) G.ar_ab with ⟨-, e⟩ | ⟨e, -⟩
      · exact cb e
      · exact G.hab e
  · rcases AR.inj' (A1.of_peq e1) G.ar_ab with ⟨-, e⟩ | ⟨e, -⟩
    · exact G.hab e
    · exact G.hab e

include h1 haX hbX mc ca hs in
/-- Below `z(a,t)`, with `c ≠ a + a` and `p ≠ q`. -/
theorem n2_at (hXac : ∀ w ∈ G.X, w = G.a ∨ w = c) (hc2 : c ≠ G.a + G.a) (hpq : G.p ≠ G.q)
    (hpa : G.π G.a ≠ G.p) (hqa : G.π G.a ≠ G.q) : False := by
  obtain ⟨Z1, hZ1⟩ := Multiset.exists_cons_of_mem haX
  obtain ⟨z, hz, hz', hxz, hyz⟩ := G.page_T1 h1 hZ1
  obtain ⟨-, tpa, tqa⟩ := tf_pb hyz hz'
  have key : ∀ {u v : Multiset β}, PB y.blocks (Φ z).1.blocks u v →
      AR x y Φ G.a G.b u v ∨ AR x y Φ G.a G.a u v := by
    intro u v P
    obtain ⟨g, k, A, pb⟩ := pull_pb x y Φ P
    rcases belowT x.blocks_ne_zero hxz hz pb with e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · exact Or.inl (A.of_peql e)
    · exact Or.inr (A.of_peql e)
    · exact Or.inl (A.of_peql (e.trans' (PEq.swap' _ _)))
    · exact absurd (G.memZ hZ1 _ m) G.htX
    · exfalso
      rcases hXac _ (G.memZ hZ1 _ m) with e | e
      · exact GS.ne_self_add G.a0 e
      · exact hc2 e.symm
    · exact absurd (by rw [add_comm]; exact G.memZ hZ1 _ m) G.htX
  rcases key tpa with A | A <;> rcases key tqa with B | B
  · rcases AR.fun' A G.ar_ab with ⟨-, e⟩ | ⟨e, -⟩
    · exact hqa e
    · exact hpq e
  · rcases AR.fun' A G.ar_ab with ⟨-, e⟩ | ⟨e, -⟩
    · exact hqa e
    · exact hpq e
  · rcases AR.fun' B G.ar_ab with ⟨e, -⟩ | ⟨-, e⟩
    · exact hpq e.symm
    · exact hpa e
  · rcases AR.fun' A B with ⟨e, -⟩ | ⟨e, -⟩
    · exact hpq e
    · exact hpa e.symm

include h1 haX hbX mc ca hs in
/-- Below `z(c,t)`, with `p = q = π a + π c`. -/
theorem n2_ct (hXac : ∀ w ∈ G.X, w = G.a ∨ w = c) (hp : G.p = G.π G.a + G.π c)
    (hq : G.q = G.π G.a + G.π c) : False := by
  have cb : c ≠ G.b := fun e => hbX (e ▸ mc)
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (G.t3d_memY h1 haX)
  have hC0 : G.π c ≠ 0 := y.blocks_ne_zero _ (G.t3d_memY h1 mc)
  have cA := cpos hA0
  have cC := cpos hC0
  have hqp : G.q = G.p := hq.trans hp.symm
  obtain ⟨Z2, hZ2⟩ := Multiset.exists_cons_of_mem mc
  obtain ⟨z, hz, hz', hxz, hyz⟩ := G.page_T1 h1 hZ2
  obtain ⟨-, pac, pbc⟩ := tf_pb hxz hz
  have out : ∀ r : Multiset β, r ∈ Z2.map G.π → r ≠ G.π G.a + G.π c + G.π c := by
    intro r hr e
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr
    have := congrArg Multiset.card e
    simp only [Multiset.card_add] at this
    rcases hXac u (G.memZ hZ2 _ hu) with rfl | rfl <;> omega
  have cls : ∀ {g k : Multiset β}, PB y.blocks (Φ z).1.blocks g k →
      PEq g k G.p G.p ∨ PEq g k G.p (G.π c) := by
    intro g k P
    rcases belowT y.blocks_ne_zero hyz hz' P with e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · rw [hqp] at e; exact Or.inl e
    · exact Or.inr e
    · rw [hqp] at e; exact Or.inr e
    · exact absurd m (G.t_notin h1 (G.memZ hZ2))
    · exact (out _ m (by rw [hp])).elim
    · exact (out _ m (by rw [hq])).elim
  obtain ⟨g1, k1, A1⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ c ::ₘ G.b ::ₘ Z2 by
    rw [hxz]; t3dperm)
  obtain ⟨g2, k2, A2⟩ := ar_ex x y Φ (show x.blocks = G.b ::ₘ c ::ₘ G.a ::ₘ Z2 by
    rw [hxz]; t3dperm)
  have abp : AR x y Φ G.a G.b G.p G.p := by
    have := G.ar_ab; rw [hqp] at this; exact this
  rcases cls (push_pb x y Φ pac A1) with e1 | e1
  · rcases AR.inj' (A1.of_peq e1) abp with ⟨-, e⟩ | ⟨e, -⟩
    · exact cb e
    · exact G.hab e
  rcases cls (push_pb x y Φ pbc A2) with e2 | e2
  · rcases AR.inj' (A2.of_peq e2) abp with ⟨e, -⟩ | ⟨-, e⟩
    · exact G.hab e.symm
    · exact ca e
  rcases AR.inj' (A1.of_peq e1) (A2.of_peq e2) with ⟨e, -⟩ | ⟨e, -⟩
  · exact G.hab e
  · exact ca e.symm

include h1 haX hbX mc ca hs in
/-- With `c = a + a`: counting pairs (and `relH` when `c` is repeated). -/
theorem n2_cc (hR : G.RelW) (hk : 5 ≤ x.blocks.card) (hXac : ∀ w ∈ G.X, w = G.a ∨ w = c)
    (hc2 : c = G.a + G.a) {p' q' : Multiset β}
    (hpq' : (p' = G.p ∧ q' = G.q) ∨ (p' = G.q ∧ q' = G.p)) (hq' : q' = G.π G.a + G.π c)
    (hpa : G.π G.a ≠ p') (hpq : p' ≠ q') : False := by
  have cb : c ≠ G.b := fun e => hbX (e ▸ mc)
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (G.t3d_memY h1 haX)
  have hC0 : G.π c ≠ 0 := y.blocks_ne_zero _ (G.t3d_memY h1 mc)
  have cA := cpos hA0
  have cC := cpos hC0
  have hAC : G.π G.a ≠ G.π c := fun e => ca (G.injX mc haX e.symm)
  have hqA : q' ≠ G.π G.a := by rw [hq']; exact GS.ne_self_add hC0
  have hqC : q' ≠ G.π c := by rw [hq', add_comm]; exact GS.ne_self_add hA0
  obtain ⟨Z, hZ⟩ := G.pairX haX mc (Ne.symm ca)
  have hy' : y.blocks = p' ::ₘ q' ::ₘ G.π G.a ::ₘ G.π c ::ₘ Z.map G.π := by
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [G.hy, ← G.t3d_Ym h1, hZ, Multiset.map_cons, Multiset.map_cons]
    · rw [G.hy, ← G.t3d_Ym h1, hZ, Multiset.map_cons, Multiset.map_cons,
        Multiset.cons_swap G.p G.q]
  have hsum : p' + q' = G.p + G.q := by
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hnp := t3d_np_eq x y Φ
  have hxa : ∀ w ∈ G.a ::ₘ G.X, w = G.a ∨ w = c := by
    intro w hw
    rcases Multiset.mem_cons.mp hw with h | h
    · exact Or.inl h
    · exact hXac w h
  have hbn : G.b ∉ G.a ::ₘ G.X := by
    intro h
    rcases Multiset.mem_cons.mp h with h | h
    · exact G.hab h.symm
    · exact hbX h
  have hxb : x.blocks = G.b ::ₘ G.a ::ₘ G.X := by rw [G.hx, Multiset.cons_swap]
  by_cases hpC : p' = G.π c
  · by_cases hcZ : c ∈ Z
    · -- `c` repeated: `a + b = c + c` in `W_α`
      obtain ⟨Z', rfl⟩ := Multiset.exists_cons_of_mem hcZ
      have e := (hR (u := c) (v := c) (w := G.a + G.b) (R := (G.a + G.b) ::ₘ G.a ::ₘ Z')
        (by rw [hZ]; t3dperm) (Multiset.mem_cons_self _ _)).mp (by rw [← hs, hc2]; abel)
      rw [h1, ← hsum, hpC, hq'] at e
      have := congrArg Multiset.card e
      simp only [Multiset.card_add] at this
      omega
    · -- `c` single: `x` has four pairs, `y` at least five
      have hZa : ∀ w ∈ Z, w = G.a := fun w hw =>
        (hXac w (G.memZ2 hZ w hw)).resolve_right (fun e => hcZ (e ▸ hw))
      have hZ0 : Z ≠ 0 := by
        intro h
        have := congrArg Multiset.card G.hx
        rw [hZ, h] at this
        simp only [Multiset.card_cons, Multiset.card_zero] at this
        omega
      obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hZ0
      have haZ : G.a ∈ Z := hZa w hw ▸ hw
      obtain ⟨Z', hZ'⟩ := Multiset.exists_cons_of_mem haZ
      have hx4 : npairs x.blocks ≤ 4 := by
        have e1 : x.blocks = G.b ::ₘ c ::ₘ (G.a ::ₘ G.a ::ₘ Z) := by rw [G.hx, hZ]; t3dperm
        have hall : ∀ w ∈ G.a ::ₘ G.a ::ₘ Z, w = G.a := by
          intro w hw
          rcases Multiset.mem_cons.mp hw with h | h
          · exact h
          rcases Multiset.mem_cons.mp h with h | h
          · exact h
          · exact hZa w h
        have n1 := t3d_np_one hall
        have t1 := t3d_tf_one hall
        have cn : c ∉ G.a ::ₘ G.a ::ₘ Z := fun h => ca (hall c h)
        have bn : G.b ∉ c ::ₘ G.a ::ₘ G.a ::ₘ Z := fun h => by
          rcases Multiset.mem_cons.mp h with h | h
          · exact cb h.symm
          · exact G.hab (hall _ h).symm
        have t2 : (c ::ₘ G.a ::ₘ G.a ::ₘ Z).toFinset.card ≤ 2 := t3d_tf_two (u := c) (v := G.a) (by
          intro w hw
          rcases Multiset.mem_cons.mp hw with h | h
          · exact Or.inl h
          · exact Or.inr (hall w h))
        rw [e1, npairs_cons_out bn, npairs_cons_out cn]
        omega
      have hy5 : 5 ≤ npairs y.blocks := by
        have hle : q' ::ₘ G.π c ::ₘ G.π c ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ 0 ≤ y.blocks := by
          rw [hy', hZ', Multiset.map_cons, hpC]
          calc q' ::ₘ G.π c ::ₘ G.π c ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ 0
              ≤ (q' ::ₘ G.π c ::ₘ G.π c ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ 0) + Z'.map G.π :=
                Multiset.le_add_right _ _
            _ = _ := by t3dperm
        have hqn : q' ∉ G.π c ::ₘ G.π c ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ (0 : Multiset (Multiset β)) := by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, not_or]
          exact ⟨hqC, hqC, hqA, hqA⟩
        have := t3c_np_mono hle
        rw [npairs_cons_out hqn, t3d_tf_uuvv (Ne.symm hAC)] at this
        have := t3d_np_uuvv (Ne.symm hAC)
        omega
      omega
  · -- four different block values in `y`
    have hle : p' ::ₘ q' ::ₘ G.π G.a ::ₘ G.π c ::ₘ 0 ≤ y.blocks := by
      rw [hy']
      calc p' ::ₘ q' ::ₘ G.π G.a ::ₘ G.π c ::ₘ 0
          ≤ (p' ::ₘ q' ::ₘ G.π G.a ::ₘ G.π c ::ₘ 0) + Z.map G.π := Multiset.le_add_right _ _
        _ = _ := by t3dperm
    have h6 := t3c_np_mono hle
    rw [t5_np4d hpq (Ne.symm hpa) hpC hqA hqC hAC] at h6
    have h5 : npairs x.blocks ≤ 5 := by
      rw [hxb, npairs_cons_out hbn]
      have := t3c_np_two hxa
      have := t3d_tf_two hxa
      omega
    omega

include h1 haX hbX mc ca hs in
/-- **New 2.** -/
theorem new2 (hR : G.RelW) (hk : 5 ≤ x.blocks.card) (hXac : ∀ w ∈ G.X, w = G.a ∨ w = c) :
    G.π G.a = G.p ∨ G.π G.a = G.q := by
  by_contra H
  rw [not_or] at H
  obtain ⟨hpa, hqa⟩ := H
  by_cases hpq : G.p = G.q
  · rcases G.n2_ac h1 haX hbX mc ca hs with e | e
    · exact G.n2_ct h1 haX hbX mc ca hs hXac e (hpq.symm.trans e)
    · exact G.n2_ct h1 haX hbX mc ca hs hXac (hpq.trans e) e
  · by_cases hc2 : c = G.a + G.a
    · rcases G.n2_ac h1 haX hbX mc ca hs with e | e
      · exact G.n2_cc h1 haX hbX mc ca hs hR hk hXac hc2 (p' := G.q) (q' := G.p)
          (Or.inr ⟨rfl, rfl⟩) e hqa (Ne.symm hpq)
      · exact G.n2_cc h1 haX hbX mc ca hs hR hk hXac hc2 (p' := G.p) (q' := G.q)
          (Or.inl ⟨rfl, rfl⟩) e hpa hpq
    · exact G.n2_at h1 haX hbX mc ca hs hXac hc2 hpq hpa hqa

end new2

end GS

theorem new2T3 : New2T3 α β := by
  intro s t x y Φ G ht hk hR haX _ hbX h1 c hc hca hs
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hc)
  have hbx : G.b ∈ x.blocks := by rw [G.hx]; simp
  have hty := types3 ht G.a_mem hbx (G.memX hc) G.hab (Ne.symm hca) (Ne.symm hcb)
  have hXac : ∀ w ∈ G.X, w = G.a ∨ w = c := by
    intro w hw
    rcases hty w (G.memX hw) with h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hw) hbX
    · exact Or.inr h
  exact G.new2 h1 haX hbX hc hca hs hR hk hXac

/-- **(A) with three block values, given step 1.** -/
theorem multiA3T_of1 (S1 : Step1T3 α β) (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA3T_of2 S1 new2T3 x y h3 hE Φ

end multiT3d

end OMA.S_oeis_a369713
