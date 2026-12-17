import ClassificationMultiA2

/-!
# Repeated blocks, part 3: case B

Case B: the atom is `{a, b}` with `a` a block of the largest size that occurs at least twice, and `b`
occurs once. Then every atom of `[x, 1̂]` goes to the atom of the images under
`σ = π` (with `σ b = q`).
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiA3

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

theorem page_T1 (h1 : G.π (G.a + G.b) = G.p + G.q) {d : Multiset α} {Z : Multiset (Multiset α)}
    (hX : G.X = d ::ₘ Z) :
    ∃ z : Set.Ici x, z.1.blocks = (G.a + G.b + d) ::ₘ Z ∧
      (Φ z).1.blocks = (G.p + G.q + G.π d) ::ₘ Z.map G.π ∧
      x.blocks = G.a ::ₘ G.b ::ₘ d ::ₘ Z ∧ y.blocks = G.p ::ₘ G.q ::ₘ G.π d ::ₘ Z.map G.π := by
  obtain ⟨z, hz, hz'⟩ := G.page_T hX
  rw [h1] at hz'
  have hY : G.Y = G.π d ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hX, Multiset.map_cons, Multiset.map_cons, h1, Multiset.cons_inj_right] at this
    exact this.symm
  exact ⟨z, hz, hz', by rw [G.hx, hX], by rw [G.hy, hY]⟩

theorem page_P1 (h1 : G.π (G.a + G.b) = G.p + G.q) {c d : Multiset α} {Z : Multiset (Multiset α)}
    (hX : G.X = c ::ₘ d ::ₘ Z) :
    ∃ z : Set.Ici x, z.1.blocks = (G.a + G.b) ::ₘ (c + d) ::ₘ Z ∧
      (Φ z).1.blocks = (G.p + G.q) ::ₘ (G.π c + G.π d) ::ₘ Z.map G.π ∧
      x.blocks = G.a ::ₘ G.b ::ₘ c ::ₘ d ::ₘ Z ∧
      y.blocks = G.p ::ₘ G.q ::ₘ G.π c ::ₘ G.π d ::ₘ Z.map G.π := by
  obtain ⟨z, hz, hz'⟩ := G.page_P hX
  rw [h1] at hz'
  have hY : G.Y = G.π c ::ₘ G.π d ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hX, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, h1,
      Multiset.cons_inj_right] at this
    exact this.symm
  exact ⟨z, by rw [hz, Multiset.cons_swap], by rw [hz', Multiset.cons_swap], by rw [G.hx, hX],
    by rw [G.hy, hY]⟩

theorem t_notin (h1 : G.π (G.a + G.b) = G.p + G.q) {Z : Multiset (Multiset α)}
    (hZ : ∀ u ∈ Z, u ∈ G.X) : G.p + G.q ∉ Z.map G.π := by
  intro h
  obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp h
  exact G.inj_t (hZ u hu) (hue.trans h1.symm)

theorem pairX {c d : Multiset α} (hc : c ∈ G.X) (hd : d ∈ G.X) (hcd : c ≠ d) :
    ∃ Z, G.X = c ::ₘ d ::ₘ Z := by
  obtain ⟨X1, h⟩ := Multiset.exists_cons_of_mem hc
  have : d ∈ X1 := by
    rw [h] at hd
    rcases Multiset.mem_cons.mp hd with e | e
    · exact absurd e.symm hcd
    · exact e
  obtain ⟨Z, h2⟩ := Multiset.exists_cons_of_mem this
  exact ⟨Z, by rw [h, h2]⟩

theorem memZ {d : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = d ::ₘ Z) :
    ∀ u ∈ Z, u ∈ G.X := fun u hu => by rw [hX]; exact Multiset.mem_cons_of_mem hu

theorem memZ2 {c d : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = c ::ₘ d ::ₘ Z) :
    ∀ u ∈ Z, u ∈ G.X := fun u hu => by
  rw [hX]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hu)

theorem mem_x_ne {v : Multiset α} (hv : v ∈ x.blocks) (hva : v ≠ G.a) (hvb : v ≠ G.b) : v ∈ G.X := by
  rw [G.hx] at hv
  rcases Multiset.mem_cons.mp hv with e | hv
  · exact absurd e hva
  rcases Multiset.mem_cons.mp hv with e | hv
  · exact absurd e hvb
  · exact hv

theorem nz {v : Multiset α} (hv : v ∈ G.X) : v ≠ 0 := x.blocks_ne_zero v (G.memX hv)

theorem ne_self_add {u v : Multiset α} (hv : v ≠ 0) : u + v ≠ u := fun h => by
  have := congrArg Multiset.card h
  rw [Multiset.card_add] at this
  have := cpos hv; omega

theorem ne_self_add' {u v : Multiset α} (hv : v ≠ 0) : v + u ≠ u := by
  rw [add_comm]; exact ne_self_add hv

theorem ne_add_self {u v : Multiset β} (hv : v ≠ 0) : u + v ≠ u := fun h => by
  have := congrArg Multiset.card h
  rw [Multiset.card_add] at this
  have := cpos hv; omega

theorem loopX {c : Multiset α} (hca : c ≠ G.a) (hcb : c ≠ G.b) {R : Multiset (Multiset α)}
    (h : x.blocks = c ::ₘ c ::ₘ R) : ∃ Z, G.X = c ::ₘ c ::ₘ Z := by
  have hc : 2 ≤ G.X.count c := by
    have e := congrArg (Multiset.count c) (h.symm.trans G.hx)
    rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_cons_of_ne hca,
      Multiset.count_cons_of_ne hcb] at e
    omega
  have hcX : c ∈ G.X := Multiset.count_pos.mp (by omega)
  obtain ⟨X1, h1⟩ := Multiset.exists_cons_of_mem hcX
  have : c ∈ X1 := by
    rw [h1, Multiset.count_cons_self] at hc
    exact Multiset.count_pos.mp (by omega)
  obtain ⟨Z, h2⟩ := Multiset.exists_cons_of_mem this
  exact ⟨Z, by rw [h1, h2]⟩

section caseB

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.a.card)
  (hbX : G.b ∉ G.X) (haX : G.a ∈ G.X)

include hmax in
theorem big_out {v w : Multiset α} (hv : v ≠ 0) (hw : w ∈ x.blocks) : G.a + v ≠ w := by
  intro h
  have := hmax w hw
  rw [← h, Multiset.card_add] at this
  have := cpos hv
  omega

include hmax in
theorem big_out' {v w : Multiset α} (hv : v ≠ 0) (hw : w ∈ x.blocks) : v + G.a ≠ w := by
  rw [add_comm]; exact G.big_out hmax hv hw

theorem b_mem : G.b ∈ x.blocks := by rw [G.hx]; simp

theorem a_mem : G.a ∈ x.blocks := by rw [G.hx]; exact Multiset.mem_cons_self _ _

include h1 hmax hbX haX in
/-- The pair `a, d` with `d` another block. -/
theorem B_ad {d : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) :
    AR x y Φ G.a d (G.π G.a) (G.π d) := by
  obtain ⟨Z, hZ⟩ := G.pairX haX hd (Ne.symm hda)
  refine G.pure h1 hZ (GS.ne_self_add (G.nz hd)) (G.big_out hmax (G.nz hd) G.b_mem) ?_
  rintro (⟨-, e⟩ | ⟨e, -⟩)
  · exact hbX (e ▸ hd)
  · exact G.hab e

include h1 hmax hbX haX in
theorem B3 {d : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) :
    G.π G.a = G.p ∨ G.π G.a = G.q :=
  G.g3 h1 (Or.inl rfl) haX hd hda (fun e => hbX (e ▸ hd)) (G.B_ad h1 hmax hbX haX hd hda)

include h1 hmax hbX haX in
theorem B_loop (hpa : G.π G.a = G.p) {d : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) :
    G.p ≠ G.q := by
  intro hpq
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  have Aad := G.B_ad h1 hmax hbX haX hd hda
  rw [hpa] at Aad
  obtain ⟨-, -, pbd⟩ := tf_pb hxz hz
  obtain ⟨g, h, Abd⟩ := ar_ex x y Φ (X := G.a ::ₘ Z)
    (show x.blocks = G.b ::ₘ d ::ₘ G.a ::ₘ Z by
      rw [hxz, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a d])
  have P := push_pb x y Φ pbd Abd
  have hdb : d ≠ G.b := fun e => hbX (e ▸ hd)
  -- an extra pair `(e, a)` with `π e = p + π d`
  have extra : ∀ e ∈ Z, G.π e = G.p + G.π d → AR x y Φ G.b d (G.π e) G.p → False := by
    intro e heZ hee A
    have heX := G.memZ hZ e heZ
    have hd0 : G.π d ≠ 0 := y.blocks_ne_zero _ (by rw [hy']; simp)
    have hea : e ≠ G.a := by
      intro h; rw [h, hpa] at hee; exact GS.ne_add_self hd0 hee.symm
    obtain ⟨Z3, hZ3⟩ := G.pairX heX haX hea
    have Aea := G.pure h1 hZ3 (GS.ne_self_add' (G.nz heX)) ?_ ?_
    · rw [hpa] at Aea
      rcases AR.inj' A Aea with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hbX (e1 ▸ heX)
      · exact G.hab e1.symm
    · exact G.big_out' hmax (G.nz heX) G.b_mem
    · rintro (⟨e1, -⟩ | ⟨e1, -⟩)
      · exact hea e1
      · exact hbX (e1 ▸ heX)
  rcases belowT y.blocks_ne_zero hy' hz' P with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases AR.inj' (Abd.of_peq e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact G.hab e1.symm
    · exact hda e2
  · rcases AR.inj' (Abd.of_peq e) Aad with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact G.hab e1.symm
    · exact hdb e1.symm
  · rw [← hpq] at e
    rcases AR.inj' (Abd.of_peq e) Aad with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact G.hab e1.symm
    · exact hdb e1.symm
  · exact G.t_notin h1 (G.memZ hZ) m
  · obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp m
    rw [← hpq] at e
    exact extra u hu hue (Abd.of_peq (e.trans' (by rw [← hue]; exact PEq.refl' _ _)))
  · obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp m
    rw [← hpq] at e hue
    exact extra u hu hue (Abd.of_peq (e.trans' (by rw [← hue]; exact PEq.refl' _ _)))

include h1 hmax haX in
theorem B_aa (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q) : AR x y Φ G.a G.a G.p G.p := by
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem haX
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, P, -⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  rw [hpa] at A'
  have bad : AR x y Φ G.a G.b G.p G.p → False := fun A => by
    rcases AR.fun' A G.ar_ab with ⟨-, e⟩ | ⟨e, -⟩
    · exact hpq e
    · exact hpq e
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exact (bad (A'.of_peql e)).elim
  · exact A'.of_peql e
  · exact (bad ((A'.of_peql e).swl)).elim
  · exact absurd (G.memZ hZ _ m) G.htX
  · exact absurd rfl (G.big_out hmax G.a0 (G.memX (G.memZ hZ _ m)))
  · rw [add_comm] at m; exact absurd (G.memZ hZ _ m) G.htX

include h1 hmax hbX haX in
theorem B_qX (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q)
    (hr2 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∀ c ∈ G.X, G.π c ≠ G.q := by
  intro c hc hcq
  have hca : c ≠ G.a := fun e => hpq (by rw [← hpa, ← e, hcq])
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hc)
  obtain ⟨d, hd, hda, hdc, hs1, hs2⟩ := hr2 c hc hca
  obtain ⟨Z1, hZ1⟩ := G.pairX hc hd (Ne.symm hdc)
  have Acd := G.pure h1 hZ1 hs1 hs2 (by
    rintro (⟨e, -⟩ | ⟨e, -⟩)
    · exact hca e
    · exact hcb e)
  rw [hcq] at Acd
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, -, P⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have e0 : PEq c' d' c d := AR.inj' A' Acd
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hca e1
    · exact hcb e1
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact hca e1
    · exact hda e2
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hcb e1
    · exact hdc e1.symm
  · exact G.htX (G.memZ hZ _ m)
  · exact G.big_out hmax (G.nz hd) (G.memX (G.memZ hZ _ m)) rfl
  · rcases e0.symm'.trans' e with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact hda e2
    · exact hca e1

include h1 hmax hbX haX in
theorem B4 (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q) (hqX : ∀ c ∈ G.X, G.π c ≠ G.q)
    {d : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) : AR x y Φ G.b d G.q (G.π d) := by
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, -, P⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have Aad := G.B_ad h1 hmax hbX haX hd hda
  rw [hpa] at Aad
  have Aaa := G.B_aa h1 hmax haX hpa hpq
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases AR.fun' (A'.of_peql e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1.symm hpq
    · exact absurd (G.injX hd haX (e2.trans hpa.symm)) hda
  · rcases AR.fun' (A'.of_peql e) Aad with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact absurd e1.symm hpq
    · exact absurd (e1.trans e2).symm hpq
  · exact A'.of_peql e
  · exact absurd (G.memZ hZ _ m) G.htX
  · exact absurd rfl (G.big_out hmax (G.nz hd) (G.memX (G.memZ hZ _ m)))
  · have A2 : AR x y Φ (G.b + d) G.a G.q (G.π d) := A'.of_peql e
    have hbdX := G.memZ hZ _ m
    by_cases hbd : G.b + d = G.a
    · rw [hbd] at A2
      rcases AR.fun' A2 Aaa with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact absurd e1.symm hpq
      · exact absurd e1.symm hpq
    · obtain ⟨Z3, hZ3⟩ := G.pairX hbdX haX hbd
      have A3 := G.pure h1 hZ3 (GS.ne_self_add' (G.nz hbdX))
        (G.big_out' hmax (G.nz hbdX) G.b_mem) (by
          rintro (⟨e1, -⟩ | ⟨e1, -⟩)
          · exact hbd e1
          · exact GS.ne_self_add (G.nz hd) e1)
      rw [hpa] at A3
      rcases AR.fun' A2 A3 with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact absurd e1.symm (hqX _ hbdX)
      · exact absurd e1.symm hpq

include h1 hmax hbX haX in
theorem B5a (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q) (hqX : ∀ c ∈ G.X, G.π c ≠ G.q)
    {u v : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = u ::ₘ v ::ₘ Z) (hs : u + v = G.a) :
    AR x y Φ u v (G.π u) (G.π v) := by
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_P1 h1 hX
  have P := (pbP hy' hz').2
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have uX : u ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have vX : v ∈ G.X := by rw [hX]; simp
  have hua : u ≠ G.a := fun e => GS.ne_self_add (G.nz vX) (hs.trans e.symm)
  have hva : v ≠ G.a := fun e => GS.ne_self_add' (G.nz uX) (hs.trans e.symm)
  have hxz' : x.blocks = G.b ::ₘ u ::ₘ v ::ₘ (G.a ::ₘ Z) := by
    rw [hxz]; simp only [← Multiset.singleton_add]; abel
  have hz2 : z.1.blocks = (G.b + u + v) ::ₘ (G.a ::ₘ Z) := by
    rw [hz, ← hs, show u + v + G.b = G.b + u + v by abel]
  have A4 := fun w (hw : w ∈ G.X) (hwa : w ≠ G.a) =>
    G.B4 h1 hmax hbX haX hpa hpq hqX hw hwa
  rcases belowT x.blocks_ne_zero hxz' hz2 pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases AR.fun' (A'.of_peql e) (A4 u uX hua) with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1 (hqX u uX)
    · exact absurd e2 (hqX v vX)
  · rcases AR.fun' (A'.of_peql e) (A4 v vX hva) with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1 (hqX u uX)
    · exact absurd e2 (hqX v vX)
  · exact A'.of_peql e
  · rcases Multiset.mem_cons.mp m with e1 | m'
    · have : G.b = v := by
        have h2 : u + G.b = u + v := by rw [add_comm, e1, hs]
        exact add_left_cancel h2
      exfalso; exact hbX (this ▸ vX)
    · obtain ⟨Z'', hZ''⟩ := Multiset.exists_cons_of_mem m'
      have hX3 : G.X = v ::ₘ (G.b + u) ::ₘ (u ::ₘ Z'') := by
        rw [hX, hZ'']; simp only [← Multiset.singleton_add]; abel
      have hsum : v + (G.b + u) = G.a + G.b := by rw [← hs]; abel
      have A3 := G.pure h1 hX3 (by rw [hsum]; exact GS.ne_self_add G.b0)
        (by rw [hsum]; exact GS.ne_self_add' G.a0) (by
          rintro (⟨e1, -⟩ | ⟨e1, -⟩)
          · exact hva e1
          · exact hbX (e1 ▸ vX))
      have hbuX : G.b + u ∈ G.X := by rw [hX3]; simp
      rcases AR.fun' A3 (A'.of_peql e).swl with ⟨e1, e2⟩ | ⟨-, e2⟩
      · exfalso; exact GS.ne_self_add' G.b0 (G.injX hbuX uX (e2.trans e1))
      · exfalso; exact GS.ne_self_add' G.b0 (G.injX hbuX uX e2)
  · rcases Multiset.mem_cons.mp m with e1 | m'
    · have : G.b = u := by
        have h2 : G.b + v = u + v := by rw [e1, hs]
        exact add_right_cancel h2
      exfalso; exact hbX (this ▸ uX)
    · obtain ⟨Z'', hZ''⟩ := Multiset.exists_cons_of_mem m'
      have hX3 : G.X = u ::ₘ (G.b + v) ::ₘ (v ::ₘ Z'') := by
        rw [hX, hZ'']; simp only [← Multiset.singleton_add]; abel
      have hsum : u + (G.b + v) = G.a + G.b := by rw [← hs]; abel
      have A3 := G.pure h1 hX3 (by rw [hsum]; exact GS.ne_self_add G.b0)
        (by rw [hsum]; exact GS.ne_self_add' G.a0) (by
          rintro (⟨e1, -⟩ | ⟨e1, -⟩)
          · exact hua e1
          · exact hbX (e1 ▸ uX))
      have hbvX : G.b + v ∈ G.X := by rw [hX3]; simp
      rcases AR.fun' A3 (A'.of_peql e).swl with ⟨-, e2⟩ | ⟨e1, e2⟩
      · exfalso; exact GS.ne_self_add' G.b0 (G.injX hbvX vX e2)
      · exfalso; exact GS.ne_self_add' G.b0 (G.injX hbvX vX (e2.trans e1))
  · rw [hs] at e
    rcases AR.fun' (A'.of_peql e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exfalso; exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exfalso; exact hva (G.injX vX haX (e2.trans hpa.symm))

include h1 hmax hbX haX in
theorem B5b (hpa : G.π G.a = G.p) {u v : Multiset α} {Z : Multiset (Multiset α)}
    (hX : G.X = u ::ₘ v ::ₘ Z) (hs : u + v = G.b) : AR x y Φ u v (G.π u) (G.π v) := by
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_P1 h1 hX
  have P := (pbP hy' hz').2
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have uX : u ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have vX : v ∈ G.X := by rw [hX]; simp
  have cb : (u + v).card ≤ G.a.card := hs ▸ hmax G.b G.b_mem
  rw [Multiset.card_add] at cb
  have hua : u ≠ G.a := fun e => by
    have := cpos (G.nz vX); rw [e] at cb; omega
  have hva : v ≠ G.a := fun e => by
    have := cpos (G.nz uX); rw [e] at cb; omega
  have hxz' : x.blocks = G.a ::ₘ u ::ₘ v ::ₘ (G.b ::ₘ Z) := by
    rw [hxz]; simp only [← Multiset.singleton_add]; abel
  have hz2 : z.1.blocks = (G.a + u + v) ::ₘ (G.b ::ₘ Z) := by
    rw [hz, ← hs, add_assoc]
  have Au := G.B_ad h1 hmax hbX haX uX hua
  have Av := G.B_ad h1 hmax hbX haX vX hva
  rw [hpa] at Au Av
  have outW : ∀ w, w ∈ G.b ::ₘ Z → w ∈ x.blocks := fun w hw => by
    rcases Multiset.mem_cons.mp hw with e1 | e1
    · rw [e1]; exact G.b_mem
    · exact G.memX (G.memZ2 hX _ e1)
  rcases belowT x.blocks_ne_zero hxz' hz2 pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases AR.fun' (A'.of_peql e) Au with ⟨e1, -⟩ | ⟨-, e2⟩
    · exfalso; exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exfalso; exact hva (G.injX vX haX (e2.trans hpa.symm))
  · rcases AR.fun' (A'.of_peql e) Av with ⟨e1, -⟩ | ⟨-, e2⟩
    · exfalso; exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exfalso; exact hva (G.injX vX haX (e2.trans hpa.symm))
  · exact A'.of_peql e
  · exfalso; exact G.big_out hmax (G.nz uX) (outW _ m) rfl
  · exfalso; exact G.big_out hmax (G.nz vX) (outW _ m) rfl
  · rw [hs] at e
    rcases AR.fun' (A'.of_peql e).swl G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exfalso; exact hua (G.injX uX haX (e1.trans hpa.symm))
    · exfalso; exact hva (G.injX vX haX (e2.trans hpa.symm))

include h1 hmax hbX haX in
theorem B_pairX (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q) (hqX : ∀ c ∈ G.X, G.π c ≠ G.q)
    {c d : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = c ::ₘ d ::ₘ Z) :
    AR x y Φ c d (G.π c) (G.π d) := by
  by_cases e1 : c + d = G.a
  · exact G.B5a h1 hmax hbX haX hpa hpq hqX hX e1
  by_cases e2 : c + d = G.b
  · exact G.B5b h1 hmax hbX haX hpa hX e2
  have cX : c ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have dX : d ∈ G.X := by rw [hX]; simp
  exact G.pure h1 hX e1 e2 (by
    rintro (⟨-, e⟩ | ⟨e, -⟩)
    · exact hbX (e ▸ dX)
    · exact hbX (e ▸ cX))

include h1 hmax hbX haX in
theorem caseB' (hpa : G.π G.a = G.p) {d0 : Multiset α} (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a)
    (hr2 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  have hpq := G.B_loop h1 hmax hbX haX hpa hd0 hd0a
  have hqX := G.B_qX h1 hmax hbX haX hpa hpq hr2
  let σ : Multiset α → Multiset β := fun c => if c = G.b then G.q else G.π c
  have σb : σ G.b = G.q := if_pos rfl
  have σc : ∀ c, c ≠ G.b → σ c = G.π c := fun c h => if_neg h
  have hY : G.X.map G.π = G.Y := by
    have := G.hπ
    rw [Multiset.map_cons, h1, Multiset.cons_inj_right] at this
    exact this
  have memb : ∀ v ∈ x.blocks, v ≠ G.b → v ∈ G.X := fun v hv hvb => by
    by_cases hva : v = G.a
    · rw [hva]; exact haX
    · exact G.mem_x_ne hv hva hvb
  have hb1 : ∀ d R, x.blocks = G.b ::ₘ d ::ₘ R → AR x y Φ G.b d (σ G.b) (σ d) := by
    intro d R h
    have hdb : d ≠ G.b := by
      intro e
      rw [e] at h
      have := congrArg (Multiset.count G.b) (h.symm.trans G.hx)
      rw [Multiset.count_cons_self, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (Ne.symm G.hab), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr hbX] at this
      omega
    rw [σb, σc d hdb]
    by_cases hda : d = G.a
    · rw [hda, hpa]; exact G.ar_ab.swl.swr
    · exact G.B4 h1 hmax hbX haX hpa hpq hqX (memb d (by rw [h]; simp) hdb) hda
  have allp : ∀ c d R, x.blocks = c ::ₘ d ::ₘ R → AR x y Φ c d (σ c) (σ d) := by
    intro c d R h
    by_cases hcb : c = G.b
    · rw [hcb] at h ⊢; exact hb1 d R h
    by_cases hdb : d = G.b
    · rw [hdb] at h ⊢
      exact (hb1 c R (by rw [h, Multiset.cons_swap])).swl.swr
    rw [σc c hcb, σc d hdb]
    by_cases hcda : c = G.a ∧ d = G.a
    · rw [hcda.1, hcda.2, hpa]; exact G.B_aa h1 hmax haX hpa hpq
    have hcX := memb c (by rw [h]; exact Multiset.mem_cons_self _ _) hcb
    have hdX := memb d (by rw [h]; simp) hdb
    obtain ⟨Z, hZ⟩ : ∃ Z, G.X = c ::ₘ d ::ₘ Z := by
      by_cases hcd : c = d
      · rw [hcd] at h ⊢
        have hda : d ≠ G.a := fun e => hcda ⟨hcd.trans e, e⟩
        exact G.loopX hda hdb h
      · exact G.pairX hcX hdX hcd
    exact G.B_pairX h1 hmax hbX haX hpa hpq hqX hZ
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [G.hx, Multiset.map_cons, Multiset.map_cons, σb, σc G.a G.hab, hpa, G.hy, ← hY]
    congr 2
    exact Multiset.map_congr rfl (fun c hc => σc c (fun e => hbX (e ▸ hc)))
  · intro u hu v hv huv
    by_cases hub : u = G.b <;> by_cases hvb : v = G.b
    · rw [hub, hvb]
    · rw [hub, σb, σc v hvb] at huv; exact absurd huv.symm (hqX v (memb v hv hvb))
    · rw [hvb, σb, σc u hub] at huv; exact absurd huv (hqX u (memb u hu hub))
    · rw [σc u hub, σc v hvb] at huv; exact G.injX (memb u hu hub) (memb v hv hvb) huv
  · intro e c d he
    obtain ⟨R, hR, -⟩ := id he
    obtain ⟨E, i, j⟩ := allp c d R hR
    have : E = e := Subtype.ext (i.eq he)
    rw [← this]; exact j

include h1 hmax hbX haX in
/-- **Case B.** -/
theorem caseB {d0 : Multiset α} (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a)
    (hr2 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ G.a ∧ d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  rcases G.B3 h1 hmax hbX haX hd0 hd0a with hpa | hqa
  · exact G.caseB' h1 hmax hbX haX hpa hd0 hd0a hr2
  · exact G.swap.caseB' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax hbX haX
      hqa hd0 hd0a hr2

end caseB

end GS

end multiA3

end OMA.S_oeis_a369713
