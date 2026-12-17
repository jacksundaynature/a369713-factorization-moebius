import ClassificationMultiA

/-!
# Step 1 with five block values: the sum relation

`GS.l2`: in a step `GS`, suppose the merged block does not go to the merged block, and
`π x0 = p + q` for a block `x0` with `a = x0 + v` (`v` another block). The atom `{b, x0}` lies below
both `T(a, b, x0)` and `T(b, x0, v)` (the latter is `P(ab|x0 v)`, as `x0 + v = a`); their images are
the triangles `T(p, q, π(a+b))` and `T(p, q, π v)`, which share no atom other than `{p, q}` under
the side conditions below.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiS5

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem xc1' {γ : Type*} {a b c : Multiset γ} : a + b = c + a ↔ b = c := by
  rw [add_comm c a]; exact add_right_inj a

theorem xc2' {γ : Type*} {a b c : Multiset γ} : b + a = a + c ↔ b = c := by
  rw [add_comm a c]; exact add_left_inj a

macro "kz5" : tactic => `(tactic| (
  try subst_vars
  try simp only [add_assoc, add_eq_zero, left_eq_add, right_eq_add, add_eq_left, add_eq_right, add_right_inj, add_left_inj, xc1', xc2', ne_eq, not_true_eq_false, false_and, and_false, or_false, false_or] at *
  try subst_vars
  try simp only [add_assoc, add_eq_zero, left_eq_add, right_eq_add, add_eq_left, add_eq_right, add_right_inj, add_left_inj, xc1', xc2', ne_eq, not_true_eq_false, false_and, and_false, or_false, false_or] at *
  try contradiction
  done))

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

/-- **The sum relation refutes a wrong merged block.** -/
theorem l2 {x0 v : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = x0 ::ₘ v ::ₘ Z)
    (hx0 : G.π x0 = G.p + G.q) (ha : G.a = x0 + v)
    (n1 : G.π (G.a + G.b) ≠ G.p) (n2 : G.π (G.a + G.b) ≠ G.q)
    (n3 : G.π v ≠ G.p) (n4 : G.π v ≠ G.q)
    (e1 : G.π (G.a + G.b) ≠ G.p + G.π v) (e2 : G.π (G.a + G.b) ≠ G.q + G.π v)
    (e3 : G.π v ≠ G.p + G.π (G.a + G.b)) (e4 : G.π v ≠ G.q + G.π (G.a + G.b)) : False := by
  have hvX : v ∈ G.X := by rw [hX]; simp
  have hx0X : x0 ∈ G.X := by rw [hX]; simp
  have hv0 : v ≠ 0 := x.blocks_ne_zero _ (G.memX hvX)
  have hyr : G.π (G.a + G.b) ≠ G.π v := (G.inj_t hvX).symm
  have hY : G.Y = G.π (G.a + G.b) ::ₘ G.π v ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hX, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, hx0,
      Multiset.cons_swap (G.π (G.a + G.b)) (G.p + G.q), Multiset.cons_inj_right] at this
    exact this.symm
  have hyb : y.blocks = G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ G.π v ::ₘ Z.map G.π := by
    rw [G.hy, hY]
  have hy00 : G.π (G.a + G.b) ≠ 0 := y.blocks_ne_zero _ (by rw [hyb]; simp)
  have hr0 : G.π v ≠ 0 := y.blocks_ne_zero _ (by rw [hyb]; simp)
  have hp0 := G.p0
  have hq0 := G.q0
  -- the two elements
  obtain ⟨z1, hz1, hz1'⟩ := G.page_T (d := x0) (Z := v ::ₘ Z) (by rw [hX])
  obtain ⟨z2, hz2, hz2'⟩ := G.page_P hX
  have hxa : x.blocks = G.a ::ₘ G.b ::ₘ x0 ::ₘ (v ::ₘ Z) := by rw [G.hx, hX]
  have pb1 := (tf_pb hxa hz1).2.2
  have hW2 : x.blocks = G.b ::ₘ x0 ::ₘ v ::ₘ (G.a ::ₘ Z) := by
    rw [hxa, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a x0, Multiset.cons_swap G.a v]
  have hM2 : z2.1.blocks = (G.b + x0 + v) ::ₘ (G.a ::ₘ Z) := by
    rw [hz2, ← ha, Multiset.cons_swap, add_assoc, ← ha, add_comm G.b G.a]
  have pb2 := (tf_pb hW2 hM2).1
  obtain ⟨g, h, A⟩ := ar_ex x y Φ (X := G.a ::ₘ v ::ₘ Z)
    (show x.blocks = G.b ::ₘ x0 ::ₘ (G.a ::ₘ v ::ₘ Z) by
      rw [hxa, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a x0])
  have P1 := push_pb x y Φ pb1 A
  have P2 := push_pb x y Φ pb2 A
  have B1 := belowT y.blocks_ne_zero
    (show y.blocks = G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ (G.π v ::ₘ Z.map G.π) from hyb)
    (show (Φ z1).1.blocks = (G.p + G.q + G.π (G.a + G.b)) ::ₘ (G.π v ::ₘ Z.map G.π) by
      rw [hz1', hx0, Multiset.map_cons, add_comm]) P1
  have B2 := belowT y.blocks_ne_zero
    (show y.blocks = G.p ::ₘ G.q ::ₘ G.π v ::ₘ (G.π (G.a + G.b) ::ₘ Z.map G.π) by
      rw [hyb, Multiset.cons_swap (G.π (G.a + G.b)) (G.π v)])
    (show (Φ z2).1.blocks = (G.p + G.q + G.π v) ::ₘ (G.π (G.a + G.b) ::ₘ Z.map G.π) by
      rw [hz2', hx0]) P2
  have notβ : ¬ PEq g h G.p G.q := by
    intro e
    rcases AR.inj' (A.of_peq e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact G.hab e1.symm
    · apply hv0
      have : x0 + v = x0 + 0 := by rw [add_zero, ← ha, e2]
      exact add_left_cancel this
  generalize G.π (G.a + G.b) = y0 at *
  generalize G.π v = r at *
  generalize G.p = p at *
  generalize G.q = q at *
  have e1' := Ne.symm e1
  have e2' := Ne.symm e2
  have e3' := Ne.symm e3
  have e4' := Ne.symm e4
  have e1c : y0 ≠ r + p := by rw [add_comm]; exact e1
  have e2c : y0 ≠ r + q := by rw [add_comm]; exact e2
  have e3c : r ≠ y0 + p := by rw [add_comm]; exact e3
  have e4c : r ≠ y0 + q := by rw [add_comm]; exact e4
  have e1c' := Ne.symm e1c
  have e2c' := Ne.symm e2c
  have e3c' := Ne.symm e3c
  have e4c' := Ne.symm e4c
  clear hz1' hz2' P1 P2 hY hyb A pb1 pb2 hM2 hW2 hxa hz1 hz2
  rcases B1 with f | f | f | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩
  · exact notβ f
  all_goals rcases B2 with k | k | k | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
  all_goals first
    | exact notβ k
    | (rcases f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> kz5)

/-- **Rule X.** If `π x0 = p + q` with `p ≠ q`, then every other block `d` (a copy of `x0` included)
with `x0 + d ∉ {a, b}` goes into `{p, q}`. -/
theorem lx {x0 d : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = x0 ::ₘ d ::ₘ Z)
    (hx0 : G.π x0 = G.p + G.q) (hpq : G.p ≠ G.q) (s3 : G.a ≠ x0 + d) (s4 : G.b ≠ x0 + d) :
    G.π d = G.p ∨ G.π d = G.q := by
  have hdX : d ∈ G.X := by rw [hX]; simp
  have hx0X : x0 ∈ G.X := by rw [hX]; simp
  have hY : G.Y = G.π (G.a + G.b) ::ₘ G.π d ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hX, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, hx0,
      Multiset.cons_swap (G.π (G.a + G.b)) (G.p + G.q), Multiset.cons_inj_right] at this
    exact this.symm
  obtain ⟨z2, hz2, hz2'⟩ := G.page_P hX
  have hyT : y.blocks = G.p ::ₘ G.q ::ₘ G.π d ::ₘ (G.π (G.a + G.b) ::ₘ Z.map G.π) := by
    rw [G.hy, hY, Multiset.cons_swap (G.π (G.a + G.b)) (G.π d)]
  have hzT : (Φ z2).1.blocks = (G.p + G.q + G.π d) ::ₘ (G.π (G.a + G.b) ::ₘ Z.map G.π) := by
    rw [hz2', hx0]
  obtain ⟨-, P1, P2⟩ := tf_pb hyT hzT
  have hxP : x.blocks = G.a ::ₘ G.b ::ₘ x0 ::ₘ d ::ₘ Z := by rw [G.hx, hX]
  have hzP : z2.1.blocks = (G.a + G.b) ::ₘ (x0 + d) ::ₘ Z := by rw [hz2, Multiset.cons_swap]
  have back : ∀ {u : Multiset β}, PB y.blocks (Φ z2).1.blocks u (G.π d) →
      AR x y Φ G.a G.b u (G.π d) ∨ AR x y Φ x0 d u (G.π d) := by
    intro u hP
    obtain ⟨c, e, A, hB⟩ := pull_pb x y Φ hP
    rcases belowP x.blocks_ne_zero hxP hzP (G.ne_t hx0X) (G.ne_t hdX) s3 s4 hB with h | h
    · exact Or.inl (A.of_peql h)
    · exact Or.inr (A.of_peql h)
  have fromab : ∀ {u : Multiset β}, AR x y Φ G.a G.b u (G.π d) → G.π d = G.p ∨ G.π d = G.q := by
    intro u A
    rcases AR.fun' A G.ar_ab with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  rcases back P1 with A1 | A1
  · exact fromab A1
  rcases back P2 with A2 | A2
  · exact fromab A2
  rcases AR.fun' A1 A2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h hpq
  · exact Or.inl h.symm

/-- **Rule T** (from `step1`). -/
theorem lt (hne : G.π (G.a + G.b) ≠ G.p + G.q) {x0 : Multiset α} (hx0X : x0 ∈ G.X)
    (hx0e : G.π x0 = G.p + G.q) (d : Multiset α) (hd : d ∈ G.X) (hda : d ≠ G.a) (hdb : d ≠ G.b)
    (hdx : d ≠ x0) : G.π (G.a + G.b) + G.π d = G.p ∨ G.π (G.a + G.b) + G.π d = G.q := by
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  have hx0Z : x0 ∈ Z := by
    rw [hZ] at hx0X
    rcases Multiset.mem_cons.mp hx0X with h | h
    · exact absurd h.symm hdx
    · exact h
  obtain ⟨z, hz, hz'⟩ := G.page_T hZ
  obtain ⟨Z', hZ'⟩ := Multiset.exists_cons_of_mem (Multiset.mem_map_of_mem G.π hx0Z)
  rw [hx0e] at hZ'
  have hY : G.Y = G.π (G.a + G.b) ::ₘ G.π d ::ₘ Z' := by
    have := G.hπ
    rw [hZ, Multiset.map_cons, Multiset.map_cons, hZ',
      Multiset.cons_swap (G.π d) (G.p + G.q), Multiset.cons_swap (G.π (G.a + G.b)) (G.p + G.q),
      Multiset.cons_inj_right] at this
    exact this.symm
  have hy' : y.blocks = G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ G.π d ::ₘ Z' := by rw [G.hy, hY]
  have hz2 : (Φ z).1.blocks = (G.p + G.q) ::ₘ (G.π (G.a + G.b) + G.π d) ::ₘ Z' := by
    rw [hz', hZ', Multiset.cons_swap]
  have hxz : x.blocks = G.a ::ₘ G.b ::ₘ d ::ₘ Z := by rw [G.hx, hZ]
  obtain ⟨-, pad, pbd⟩ := tf_pb hxz hz
  obtain ⟨g1, h1, A1⟩ := ar_ex x y Φ (X := G.b ::ₘ Z)
    (show x.blocks = G.a ::ₘ d ::ₘ G.b ::ₘ Z by rw [hxz, Multiset.cons_swap G.b d])
  obtain ⟨g2, h2, A2⟩ := ar_ex x y Φ (X := G.a ::ₘ Z)
    (show x.blocks = G.b ::ₘ d ::ₘ G.a ::ₘ Z by
      rw [hxz, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a d])
  have P1 := push_pb x y Φ pad A1
  have P2 := push_pb x y Φ pbd A2
  by_contra hcon
  rw [not_or] at hcon
  have s1 : G.π (G.a + G.b) ≠ G.p + G.q := hne
  have s2 : G.π d ≠ G.p + G.q := fun h => hdx (G.injX hd hx0X (h.trans hx0e.symm))
  have B1 := belowP y.blocks_ne_zero hy' hz2 s1 s2 (Ne.symm hcon.1) (Ne.symm hcon.2) P1
  have B2 := belowP y.blocks_ne_zero hy' hz2 s1 s2 (Ne.symm hcon.1) (Ne.symm hcon.2) P2
  have notpq : ∀ {c : Multiset α} {g h : Multiset β}, (c = G.a ∨ c = G.b) →
      AR x y Φ c d g h → PEq g h G.p G.q → False := by
    intro c g h hc A e
    rcases AR.inj' (A.of_peq e) G.ar_ab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hdb e2
    · rcases hc with hc | hc
      · exact G.hab (hc.symm.trans e1)
      · exact hda e2
  rcases B1 with e1 | e1
  · exact notpq (Or.inl rfl) A1 e1
  rcases B2 with e2 | e2
  · exact notpq (Or.inr rfl) A2 e2
  rcases AR.inj' (A1.of_peq e1) (A2.of_peq e2) with ⟨e3, -⟩ | ⟨-, e4⟩
  · exact G.hab e3
  · exact hdb e4

/-- The same data with `a` and `b` exchanged. -/
def flip : GS x y Φ where
  a := G.b
  b := G.a
  X := G.X
  hx := by rw [G.hx, Multiset.cons_swap]
  E := G.E
  hE := by rw [G.hE, add_comm]
  p := G.p
  q := G.q
  Y := G.Y
  hy := G.hy
  hE' := G.hE'
  π := G.π
  hπ := by rw [add_comm, G.hπ]
  inj := by rw [add_comm]; exact G.inj
  hat := G.hat
  hab := G.hab.symm
  htX := by rw [add_comm]; exact G.htX

/-- **The sum relation, other side.** -/
theorem l2b {x0 v : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = x0 ::ₘ v ::ₘ Z)
    (hx0 : G.π x0 = G.p + G.q) (hb : G.b = x0 + v)
    (n1 : G.π (G.a + G.b) ≠ G.p) (n2 : G.π (G.a + G.b) ≠ G.q)
    (n3 : G.π v ≠ G.p) (n4 : G.π v ≠ G.q)
    (e1 : G.π (G.a + G.b) ≠ G.p + G.π v) (e2 : G.π (G.a + G.b) ≠ G.q + G.π v)
    (e3 : G.π v ≠ G.p + G.π (G.a + G.b)) (e4 : G.π v ≠ G.q + G.π (G.a + G.b)) : False := by
  have h : G.flip.π (G.flip.a + G.flip.b) = G.π (G.a + G.b) := by
    show G.π (G.b + G.a) = _; rw [add_comm]
  exact G.flip.l2 hX hx0 hb (h ▸ n1) (h ▸ n2) n3 n4 (h ▸ e1) (h ▸ e2) (h ▸ e3) (h ▸ e4)

/-- `l2` or `l2b`, according to which of `a, b` is `x0 + v`. -/
theorem l2ab {x0 v : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = x0 ::ₘ v ::ₘ Z)
    (hx0 : G.π x0 = G.p + G.q) (hc : x0 + v = G.a ∨ x0 + v = G.b)
    (n1 : G.π (G.a + G.b) ≠ G.p) (n2 : G.π (G.a + G.b) ≠ G.q)
    (n3 : G.π v ≠ G.p) (n4 : G.π v ≠ G.q)
    (e1 : G.π (G.a + G.b) ≠ G.p + G.π v) (e2 : G.π (G.a + G.b) ≠ G.q + G.π v)
    (e3 : G.π v ≠ G.p + G.π (G.a + G.b)) (e4 : G.π v ≠ G.q + G.π (G.a + G.b)) : False := by
  rcases hc with h | h
  · exact G.l2 hX hx0 h.symm n1 n2 n3 n4 e1 e2 e3 e4
  · exact G.l2b hX hx0 h.symm n1 n2 n3 n4 e1 e2 e3 e4

theorem mem_Y_of {u : Multiset α} (hu : u ∈ (G.a + G.b) ::ₘ G.X) (h : G.π u ≠ G.p + G.q) :
    G.π u ∈ y.blocks := by
  have := Multiset.mem_map_of_mem G.π hu
  rw [G.hπ] at this
  rcases Multiset.mem_cons.mp this with e | e
  · exact absurd e h
  · rw [G.hy]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem e)

/-- The core of step 1 with two further values: `y0 + π d1 = p`, `y0 + π d2 = q`. -/
theorem step1_core (hne : G.π (G.a + G.b) ≠ G.p + G.q) {x0 d1 d2 : Multiset α}
    (hx0X : x0 ∈ G.X) (hx0e : G.π x0 = G.p + G.q) (m1 : d1 ∈ G.X) (m2 : d2 ∈ G.X)
    (n12 : d1 ≠ d2) (c1 : d1 ≠ x0) (c2 : d2 ≠ x0)
    (t1 : G.π (G.a + G.b) + G.π d1 = G.p) (t2 : G.π (G.a + G.b) + G.π d2 = G.q) : False := by
  have hy0 : G.π (G.a + G.b) ≠ 0 :=
    y.blocks_ne_zero _ (G.mem_Y_of (Multiset.mem_cons_self _ _) hne)
  have hne1 : G.π d1 ≠ G.p + G.q := fun h => c1 (G.injX m1 hx0X (h.trans hx0e.symm))
  have hne2 : G.π d2 ≠ G.p + G.q := fun h => c2 (G.injX m2 hx0X (h.trans hx0e.symm))
  have hr1 : G.π d1 ≠ 0 := y.blocks_ne_zero _ (G.mem_Y_of (Multiset.mem_cons_of_mem m1) hne1)
  have hr2 : G.π d2 ≠ 0 := y.blocks_ne_zero _ (G.mem_Y_of (Multiset.mem_cons_of_mem m2) hne2)
  have hpq : G.p ≠ G.q := by
    intro h
    exact n12 (G.injX m1 m2 (add_left_cancel (t1.trans (h.trans t2.symm))))
  obtain ⟨Z1, hZ1⟩ := decomp2 hx0X m1 (Ne.symm c1)
  obtain ⟨Z2, hZ2⟩ := decomp2 hx0X m2 (Ne.symm c2)
  -- rule X on d1 and d2
  have X1 : (x0 + d1 = G.a ∨ x0 + d1 = G.b) ∨ G.π d1 = G.q := by
    by_cases h : x0 + d1 = G.a ∨ x0 + d1 = G.b
    · exact Or.inl h
    · push_neg at h
      rcases G.lx hZ1 hx0e hpq (Ne.symm h.1) (Ne.symm h.2) with e | e
      · exfalso; apply hy0
        have : G.π (G.a + G.b) + G.π d1 = 0 + G.π d1 := by rw [zero_add, t1, e]
        exact add_right_cancel this
      · exact Or.inr e
  have X2 : (x0 + d2 = G.a ∨ x0 + d2 = G.b) ∨ G.π d2 = G.p := by
    by_cases h : x0 + d2 = G.a ∨ x0 + d2 = G.b
    · exact Or.inl h
    · push_neg at h
      rcases G.lx hZ2 hx0e hpq (Ne.symm h.1) (Ne.symm h.2) with e | e
      · exact Or.inr e
      · exfalso; apply hy0
        have : G.π (G.a + G.b) + G.π d2 = 0 + G.π d2 := by rw [zero_add, t2, e]
        exact add_right_cancel this
  -- cards
  have k1 := congrArg Multiset.card t1
  have k2 := congrArg Multiset.card t2
  simp only [Multiset.card_add] at k1 k2
  have ky : 0 < Multiset.card (G.π (G.a + G.b)) := Multiset.card_pos.mpr hy0
  have kr1 : 0 < Multiset.card (G.π d1) := Multiset.card_pos.mpr hr1
  have kr2 : 0 < Multiset.card (G.π d2) := Multiset.card_pos.mpr hr2
  have cne : ∀ {u v : Multiset β}, Multiset.card u ≠ Multiset.card v → u ≠ v :=
    fun h e => h (congrArg _ e)
  have cnea : ∀ {u v w : Multiset β}, Multiset.card u ≠ Multiset.card v + Multiset.card w →
      u ≠ v + w := fun h e => h (by rw [e, Multiset.card_add])
  -- try v = d1
  have try1 : (x0 + d1 = G.a ∨ x0 + d1 = G.b) → G.π d1 ≠ G.q →
      G.π d1 ≠ G.q + G.π (G.a + G.b) → False := fun hc b1 b2 =>
    G.l2ab hZ1 hx0e hc (cne (by omega)) (cne (by omega)) (cne (by omega)) b1
      (cnea (by omega)) (cnea (by omega)) (cnea (by omega)) b2
  have try2 : (x0 + d2 = G.a ∨ x0 + d2 = G.b) → G.π d2 ≠ G.p →
      G.π d2 ≠ G.p + G.π (G.a + G.b) → False := fun hc b1 b2 =>
    G.l2ab hZ2 hx0e hc (cne (by omega)) (cne (by omega)) b1 (cne (by omega))
      (cnea (by omega)) (cnea (by omega)) b2 (cnea (by omega))
  have bad1 : ∀ {u : Multiset β}, G.π d1 = u → Multiset.card (G.π d1) = Multiset.card u :=
    fun e => congrArg _ e
  rcases X1 with h1 | h1 <;> rcases X2 with h2 | h2
  · by_cases b1 : G.π d1 = G.q
    · by_cases b2 : G.π d2 = G.p
      · have := congrArg Multiset.card b1; have := congrArg Multiset.card b2; omega
      · by_cases b2' : G.π d2 = G.p + G.π (G.a + G.b)
        · have := congrArg Multiset.card b1; have := congrArg Multiset.card b2'
          simp only [Multiset.card_add] at *; omega
        · exact try2 h2 b2 b2'
    · by_cases b1' : G.π d1 = G.q + G.π (G.a + G.b)
      · by_cases b2 : G.π d2 = G.p
        · have := congrArg Multiset.card b1'; have := congrArg Multiset.card b2
          simp only [Multiset.card_add] at *; omega
        · by_cases b2' : G.π d2 = G.p + G.π (G.a + G.b)
          · have := congrArg Multiset.card b1'; have := congrArg Multiset.card b2'
            simp only [Multiset.card_add] at *; omega
          · exact try2 h2 b2 b2'
      · exact try1 h1 b1 b1'
  · have := congrArg Multiset.card h2
    exact try1 h1 (cne (by omega)) (cnea (by omega))
  · have := congrArg Multiset.card h1
    exact try2 h2 (cne (by omega)) (cnea (by omega))
  · have := congrArg Multiset.card h1; have := congrArg Multiset.card h2; omega

/-- **Step 1 with two further values.** -/
theorem step1two (h2 : ∀ x0 ∈ G.X, ∃ d1 d2, d1 ∈ G.X ∧ d2 ∈ G.X ∧ d1 ≠ d2 ∧
      d1 ≠ G.a ∧ d1 ≠ G.b ∧ d1 ≠ x0 ∧ d2 ≠ G.a ∧ d2 ≠ G.b ∧ d2 ≠ x0) :
    G.π (G.a + G.b) = G.p + G.q := by
  by_contra hne
  have hmem : G.p + G.q ∈ ((G.a + G.b) ::ₘ G.X).map G.π := by
    rw [G.hπ]; exact Multiset.mem_cons_self _ _
  obtain ⟨x0, hx0, hx0e⟩ := Multiset.mem_map.mp hmem
  have hx0X : x0 ∈ G.X := by
    rcases Multiset.mem_cons.mp hx0 with h | h
    · exact absurd (h ▸ hx0e) hne
    · exact h
  obtain ⟨d1, d2, m1, m2, n12, a1, b1, c1, a2, b2, c2⟩ := h2 x0 hx0X
  have T1 := G.lt hne hx0X hx0e d1 m1 a1 b1 c1
  have T2 := G.lt hne hx0X hx0e d2 m2 a2 b2 c2
  have hd : G.π d1 ≠ G.π d2 := fun h => n12 (G.injX m1 m2 h)
  rcases T1 with t1 | t1 <;> rcases T2 with t2 | t2
  · exact hd (add_left_cancel (t1.trans t2.symm))
  · exact G.step1_core hne hx0X hx0e m1 m2 n12 c1 c2 t1 t2
  · exact G.swap.step1_core (show G.π (G.a + G.b) ≠ G.q + G.p from fun h => hne (h.trans (add_comm _ _)))
      hx0X (show G.π x0 = G.q + G.p from hx0e.trans (add_comm _ _)) m1 m2 n12 c1 c2 t1 t2
  · exact hd (add_left_cancel (t1.trans t2.symm))

section caseA5

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.b.card)
  (haX : G.a ∈ G.X)

include h1 hmax haX in
theorem A_qX5 (hpa : G.π G.a = G.p) (hMX : G.b ∉ G.X) (hpq : G.p ≠ G.q)
    (hr3 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∀ c ∈ G.X, G.π c ≠ G.q := by
  intro c hc hcq
  have hca : c ≠ G.a := fun e => hpq (by rw [← hpa, ← e, hcq])
  have hcM : c ≠ G.b := fun e => hMX (e ▸ hc)
  obtain ⟨d, hd, hdc, hs1, hs2⟩ := hr3 c hc hca
  have hdM : d ≠ G.b := fun e => hMX (e ▸ hd)
  obtain ⟨Z1, hZ1⟩ := G.pairX hc hd (Ne.symm hdc)
  have Acd := G.pure h1 hZ1 hs1 hs2 (by
    rintro (⟨e, -⟩ | ⟨e, -⟩)
    · exact hca e
    · exact hcM e)
  rw [hcq] at Acd
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  obtain ⟨-, -, P⟩ := tf_pb hy' hz'
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P
  have e0 : PEq c' d' c d := AR.inj' A' Acd
  rcases belowT x.blocks_ne_zero hxz hz pbx with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hca e1
    · exact hcM e1
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hca e1
    · exact hdc e1.symm
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hcM e1
    · exact hdc e1.symm
  · exact G.htX (G.memZ hZ _ m)
  · rcases e0.symm'.trans' e with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact hdM e2
    · exact hcM e1
  · exact G.bigM hmax (G.nz hd) (G.memX (G.memZ hZ _ m)) rfl

include h1 hmax haX in
theorem caseA5' (hpa : G.π G.a = G.p) {d1 d2 : Multiset α} (m1 : d1 ∈ G.X) (m2 : d2 ∈ G.X)
    (n12 : d1 ≠ d2) (a1 : d1 ≠ G.a) (a2 : d2 ≠ G.a) (b1 : d1 ≠ G.b) (s1 : G.a + d1 ≠ G.b)
    (s2 : G.a + d2 ≠ G.b)
    (hr3 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  by_cases hMX : G.b ∈ G.X
  · have hMq := G.A_Mq h1 hmax haX hpa hMX m1 a1 b1
    have hpq : G.p ≠ G.q := fun e => G.hab (G.injX haX hMX (hpa.trans (e.trans hMq.symm)))
    have hq : ∀ c ∈ G.X, c ≠ G.b → G.π c ≠ G.q := fun c hc hcM e =>
      hcM (G.injX hc hMX (e.trans hMq.symm))
    have hMd : ∀ d ∈ G.X, d ≠ G.a → d ≠ G.b → AR x y Φ G.b d G.q (G.π d) := by
      intro d hd hda hdM
      obtain ⟨Z, hZ⟩ := G.pairX hMX hd (Ne.symm hdM)
      have A := G.pure h1 hZ (G.bigM hmax (G.nz hd) G.a_mem) (GS.ne_self_add (G.nz hd)) (by
        rintro (⟨e, -⟩ | ⟨-, e⟩)
        · exact G.hab e.symm
        · exact hda e)
      rw [hMq] at A
      exact A
    exact G.caseA_fin h1 hmax haX hpa hpq hq hMd (fun _ => G.A_MM h1 hmax hMX hpq hMq)
      (fun _ => hMq)
  · have hpq := G.A_loop h1 hmax haX hpa hMX m1 m2 n12 a1 a2 s1 s2
    have hqX := G.A_qX5 h1 hmax haX hpa hMX hpq hr3
    exact G.caseA_fin h1 hmax haX hpa hpq (fun c hc _ => hqX c hc)
      (fun d hd hda _ => G.A4 h1 hmax haX hpa hMX hpq hqX d hd hda) (fun h => absurd h hMX)
      (fun h => absurd h hMX)

include h1 hmax haX in
/-- **Case A.** -/
theorem caseA5 {d1 d2 : Multiset α} (m1 : d1 ∈ G.X) (m2 : d2 ∈ G.X)
    (n12 : d1 ≠ d2) (a1 : d1 ≠ G.a) (a2 : d2 ≠ G.a) (b1 : d1 ≠ G.b) (s1 : G.a + d1 ≠ G.b)
    (s2 : G.a + d2 ≠ G.b)
    (hr3 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  rcases G.A3 h1 haX m1 a1 b1 s1 with hpa | hqa
  · exact G.caseA5' h1 hmax haX hpa m1 m2 n12 a1 a2 b1 s1 s2 hr3
  · exact G.swap.caseA5' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax haX hqa
      m1 m2 n12 a1 a2 b1 s1 s2 hr3

end caseA5

section caseB5

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.a.card)
  (hbX : G.b ∉ G.X) (haX : G.a ∈ G.X)

include h1 hmax hbX haX in
theorem B_qX5 (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q)
    (hr2 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∀ c ∈ G.X, G.π c ≠ G.q := by
  intro c hc hcq
  have hca : c ≠ G.a := fun e => hpq (by rw [← hpa, ← e, hcq])
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hc)
  obtain ⟨d, hd, hdc, hs1, hs2⟩ := hr2 c hc hca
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
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hca e1
    · exact hdc e1.symm
  · rcases e0.symm'.trans' e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hcb e1
    · exact hdc e1.symm
  · exact G.htX (G.memZ hZ _ m)
  · exact G.big_out hmax (G.nz hd) (G.memX (G.memZ hZ _ m)) rfl
  · rcases e0.symm'.trans' e with ⟨e1, e2⟩ | ⟨e1, -⟩
    · exact G.htX (by rw [show G.a + G.b = c by rw [e1, e2, add_comm]]; exact hc)
    · exact hca e1

include h1 hmax hbX haX in
theorem caseB5' (hpa : G.π G.a = G.p) {d0 : Multiset α} (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a)
    (hr2 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  have hpq := G.B_loop h1 hmax hbX haX hpa hd0 hd0a
  have hqX := G.B_qX5 h1 hmax hbX haX hpa hpq hr2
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
theorem caseB5 {d0 : Multiset α} (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a)
    (hr2 : ∀ c ∈ G.X, c ≠ G.a → ∃ d ∈ G.X, d ≠ c ∧ c + d ≠ G.a ∧ c + d ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  rcases G.B3 h1 hmax hbX haX hd0 hd0a with hpa | hqa
  · exact G.caseB5' h1 hmax hbX haX hpa hd0 hd0a hr2
  · exact G.swap.caseB5' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax hbX haX
      hqa hd0 hd0a hr2

end caseB5

end GS

end multiS5

end OMA.S_oeis_a369713
