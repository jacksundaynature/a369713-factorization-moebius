import ClassificationMultiA1

/-!
# Repeated blocks, part 2: one step of the induction

`GS x y Φ` holds the data of one step: an atom `{a,b}` of `[x, 1̂]` with image `{p,q}`, and a map of
blocks `π` that describes `Φ` on the interval above the atom (from the induction hypothesis).

* `step1`: `π (a + b) = p + q` as soon as there are three further block values.
* `pure`: a pair `c, d` of the other blocks with `c + d ∉ {a, b}` goes to `π c, π d`.
* `g3`: a block `c ∈ {a, b}` that is also among the other blocks has `π c ∈ {p, q}`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiA2

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem AR.of_peql {x : MultisetPartition s} {y : MultisetPartition t}
    {Φ : Set.Ici x ≃o Set.Ici y} {a b c d : Multiset α} {u v : Multiset β}
    (h : AR x y Φ a b u v) (hp : PEq a b c d) : AR x y Φ c d u v := by
  obtain ⟨E, i, j⟩ := h
  exact ⟨E, i.of_peq hp, j⟩

theorem pigA3 {A B C P Q : Multiset β} (hA : A = P ∨ A = Q) (hB : B = P ∨ B = Q)
    (hC : C = P ∨ C = Q) : A = B ∨ A = C ∨ B = C := by
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
  first
  | exact Or.inl (hA.trans hB.symm)
  | exact Or.inr (Or.inl (hA.trans hC.symm))
  | exact Or.inr (Or.inr (hB.trans hC.symm))

/-- Data of one step of the induction. -/
structure GS (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y) where
  a : Multiset α
  b : Multiset α
  X : Multiset (Multiset α)
  hx : x.blocks = a ::ₘ b ::ₘ X
  E : Set.Ici x
  hE : E.1.blocks = (a + b) ::ₘ X
  p : Multiset β
  q : Multiset β
  Y : Multiset (Multiset β)
  hy : y.blocks = p ::ₘ q ::ₘ Y
  hE' : (Φ E).1.blocks = (p + q) ::ₘ Y
  π : Multiset α → Multiset β
  hπ : ((a + b) ::ₘ X).map π = (p + q) ::ₘ Y
  inj : ∀ u ∈ (a + b) ::ₘ X, ∀ v ∈ (a + b) ::ₘ X, π u = π v → u = v
  hat : ∀ Z : Set.Ici x, E ≤ Z → ∀ u v, IsAt E.1 Z.1 u v → IsAt (Φ E).1 (Φ Z).1 (π u) (π v)
  hab : a ≠ b
  htX : a + b ∉ X

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}

/-- The same data with `p` and `q` exchanged. -/
def swap (G : GS x y Φ) : GS x y Φ where
  a := G.a
  b := G.b
  X := G.X
  hx := G.hx
  E := G.E
  hE := G.hE
  p := G.q
  q := G.p
  Y := G.Y
  hy := by rw [G.hy, Multiset.cons_swap]
  hE' := by rw [G.hE', add_comm]
  π := G.π
  hπ := by rw [G.hπ, add_comm]
  inj := G.inj
  hat := G.hat
  hab := G.hab
  htX := G.htX

variable (G : GS x y Φ)

theorem ar_ab : AR x y Φ G.a G.b G.p G.q := ⟨G.E, ⟨G.X, G.hx, G.hE⟩, ⟨G.Y, G.hy, G.hE'⟩⟩

theorem a0 : G.a ≠ 0 := x.blocks_ne_zero _ (by rw [G.hx]; exact Multiset.mem_cons_self _ _)

theorem b0 : G.b ≠ 0 := x.blocks_ne_zero _ (by rw [G.hx]; simp)

theorem p0 : G.p ≠ 0 := y.blocks_ne_zero _ (by rw [G.hy]; exact Multiset.mem_cons_self _ _)

theorem q0 : G.q ≠ 0 := y.blocks_ne_zero _ (by rw [G.hy]; simp)

theorem memX {u : Multiset α} (h : u ∈ G.X) : u ∈ x.blocks := by
  rw [G.hx]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)

theorem injX {u v : Multiset α} (hu : u ∈ G.X) (hv : v ∈ G.X) (h : G.π u = G.π v) : u = v :=
  G.inj u (Multiset.mem_cons_of_mem hu) v (Multiset.mem_cons_of_mem hv) h

theorem inj_t {u : Multiset α} (hu : u ∈ G.X) : G.π u ≠ G.π (G.a + G.b) := fun h =>
  G.htX (G.inj u (Multiset.mem_cons_of_mem hu) _ (Multiset.mem_cons_self _ _) h ▸ hu)

theorem ne_t {u : Multiset α} (hu : u ∈ G.X) : u ≠ G.a + G.b := fun h => G.htX (h ▸ hu)

/-- The triangle `T(a,b,d)` as an element above the atom, and its image. -/
theorem page_T {d : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = d ::ₘ Z) :
    ∃ z : Set.Ici x, z.1.blocks = (G.a + G.b + d) ::ₘ Z ∧
      (Φ z).1.blocks = (G.π (G.a + G.b) + G.π d) ::ₘ Z.map G.π := by
  have hE2 : G.E.1.blocks = (G.a + G.b) ::ₘ d ::ₘ Z := by rw [G.hE, hX]
  obtain ⟨e, he, heb⟩ := isAt_exists G.E.1 hE2
  let z : Set.Ici x := ⟨e, le_trans G.E.2 he.cov.le⟩
  have hEz : G.E ≤ z := show G.E.1 ≤ e from he.cov.le
  obtain ⟨Y2, h3, h4⟩ := G.hat z hEz _ _ he
  have hm := h3.symm.trans (G.hE'.trans G.hπ.symm)
  rw [hX, Multiset.map_cons, Multiset.map_cons, Multiset.cons_inj_right,
    Multiset.cons_inj_right] at hm
  exact ⟨z, heb, by rw [h4, hm]⟩

/-- The two-pair element `P(ab|cd)` as an element above the atom, and its image. -/
theorem page_P {c d : Multiset α} {Z : Multiset (Multiset α)} (hX : G.X = c ::ₘ d ::ₘ Z) :
    ∃ z : Set.Ici x, z.1.blocks = (c + d) ::ₘ (G.a + G.b) ::ₘ Z ∧
      (Φ z).1.blocks = (G.π c + G.π d) ::ₘ G.π (G.a + G.b) ::ₘ Z.map G.π := by
  have hE2 : G.E.1.blocks = c ::ₘ d ::ₘ (G.a + G.b) ::ₘ Z := by
    rw [G.hE, hX, Multiset.cons_swap (G.a + G.b) c, Multiset.cons_swap (G.a + G.b) d]
  obtain ⟨e, he, heb⟩ := isAt_exists G.E.1 hE2
  let z : Set.Ici x := ⟨e, le_trans G.E.2 he.cov.le⟩
  have hEz : G.E ≤ z := show G.E.1 ≤ e from he.cov.le
  obtain ⟨Y2, h3, h4⟩ := G.hat z hEz _ _ he
  have hm := h3.symm.trans (G.hE'.trans G.hπ.symm)
  rw [hX, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.cons_swap (G.π (G.a + G.b)) (G.π c), Multiset.cons_swap (G.π (G.a + G.b)) (G.π d),
    Multiset.cons_inj_right, Multiset.cons_inj_right] at hm
  exact ⟨z, heb, by rw [h4, hm]⟩

/-- **Step 1.** The merged block goes to the merged block. -/
theorem step1 (h3 : ∀ x0 ∈ G.X, ∃ d1 d2 d3, d1 ∈ G.X ∧ d2 ∈ G.X ∧ d3 ∈ G.X ∧ d1 ≠ d2 ∧
      d1 ≠ d3 ∧ d2 ≠ d3 ∧
      ∀ d, (d = d1 ∨ d = d2 ∨ d = d3) → d ≠ G.a ∧ d ≠ G.b ∧ d ≠ x0) :
    G.π (G.a + G.b) = G.p + G.q := by
  by_contra hne
  have hmem : G.p + G.q ∈ ((G.a + G.b) ::ₘ G.X).map G.π := by
    rw [G.hπ]; exact Multiset.mem_cons_self _ _
  obtain ⟨x0, hx0, hx0e⟩ := Multiset.mem_map.mp hmem
  have hx0X : x0 ∈ G.X := by
    rcases Multiset.mem_cons.mp hx0 with h | h
    · exact absurd (h ▸ hx0e) hne
    · exact h
  have key : ∀ d, d ∈ G.X → d ≠ G.a → d ≠ G.b → d ≠ x0 →
      G.π (G.a + G.b) + G.π d = G.p ∨ G.π (G.a + G.b) + G.π d = G.q := by
    intro d hd hda hdb hdx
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
  obtain ⟨d1, d2, d3, m1, m2, m3, n12, n13, n23, hd⟩ := h3 x0 hx0X
  obtain ⟨a1, b1, c1⟩ := hd d1 (Or.inl rfl)
  obtain ⟨a2, b2, c2⟩ := hd d2 (Or.inr (Or.inl rfl))
  obtain ⟨a3, b3, c3⟩ := hd d3 (Or.inr (Or.inr rfl))
  rcases pigA3 (key d1 m1 a1 b1 c1) (key d2 m2 a2 b2 c2) (key d3 m3 a3 b3 c3) with e | e | e
  · exact n12 (G.injX m1 m2 (add_left_cancel e))
  · exact n13 (G.injX m1 m3 (add_left_cancel e))
  · exact n23 (G.injX m2 m3 (add_left_cancel e))

/-- **Step 2.** Pure pairs. -/
theorem pure (h1 : G.π (G.a + G.b) = G.p + G.q) {c d : Multiset α} {Z : Multiset (Multiset α)}
    (hX : G.X = c ::ₘ d ::ₘ Z) (hca : c + d ≠ G.a) (hcb : c + d ≠ G.b)
    (hn : ¬ PEq c d G.a G.b) : AR x y Φ c d (G.π c) (G.π d) := by
  obtain ⟨z, hz, hz'⟩ := G.page_P hX
  rw [h1] at hz'
  have hY : G.Y = G.π c ::ₘ G.π d ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hX, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, h1,
      Multiset.cons_inj_right] at this
    exact this.symm
  have hy' : y.blocks = G.π c ::ₘ G.π d ::ₘ G.p ::ₘ G.q ::ₘ Z.map G.π := by
    rw [G.hy, hY]
    simp only [← Multiset.singleton_add]; abel
  have pb : PB y.blocks (Φ z).1.blocks (G.π c) (G.π d) := (pbP hy' hz').1
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ pb
  have hxz : x.blocks = G.a ::ₘ G.b ::ₘ c ::ₘ d ::ₘ Z := by rw [G.hx, hX]
  have hz2 : z.1.blocks = (G.a + G.b) ::ₘ (c + d) ::ₘ Z := by rw [hz, Multiset.cons_swap]
  have cX : c ∈ G.X := by rw [hX]; exact Multiset.mem_cons_self _ _
  have dX : d ∈ G.X := by rw [hX]; simp
  rcases belowP x.blocks_ne_zero hxz hz2 (G.ne_t cX) (G.ne_t dX) (fun h => hca h.symm)
      (fun h => hcb h.symm) pbx with e | e
  · have A2 : AR x y Φ G.a G.b (G.π c) (G.π d) := A'.of_peql e
    have e2 : PEq (G.π c) (G.π d) G.p G.q := AR.fun' A2 G.ar_ab
    have hsum : G.π c + G.π d = G.p + G.q := by
      rcases e2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4]
      · rw [h3, h4, add_comm]
    obtain ⟨g, h, Ag⟩ := ar_ex x y Φ (X := G.a ::ₘ G.b ::ₘ Z)
      (show x.blocks = c ::ₘ d ::ₘ G.a ::ₘ G.b ::ₘ Z by
        rw [hxz]; simp only [← Multiset.singleton_add]; abel)
    have P' := push_pb x y Φ (pbP hxz hz2).2 Ag
    have hp0 := G.p0; have hq0 := G.q0
    have s1 : G.p ≠ G.π c + G.π d := by
      rw [hsum]; intro h
      have := congrArg Multiset.card h
      rw [Multiset.card_add] at this
      have := cpos hq0; omega
    have s2 : G.q ≠ G.π c + G.π d := by
      rw [hsum]; intro h
      have := congrArg Multiset.card h
      rw [Multiset.card_add] at this
      have := cpos hp0; omega
    have s3 : G.π c ≠ G.p + G.q := h1 ▸ G.inj_t cX
    have s4 : G.π d ≠ G.p + G.q := h1 ▸ G.inj_t dX
    have hz3 : (Φ z).1.blocks = (G.π c + G.π d) ::ₘ (G.p + G.q) ::ₘ Z.map G.π := hz'
    rcases belowP y.blocks_ne_zero hy' hz3 s1 s2 s3 s4 P' with e3 | e3
    · exact absurd (AR.inj' (Ag.of_peq (e3.trans' e2)) G.ar_ab) hn
    · exact absurd (AR.inj' (Ag.of_peq e3) G.ar_ab) hn
  · exact A'.of_peql e

/-- **Step 3 (first half).** A block `c ∈ {a, b}` among the other blocks goes into `{p, q}`. -/
theorem g3 (h1 : G.π (G.a + G.b) = G.p + G.q) {c d : Multiset α} (hc : c = G.a ∨ c = G.b)
    (hcX : c ∈ G.X) (hd : d ∈ G.X) (hda : d ≠ G.a) (hdb : d ≠ G.b)
    (hA : AR x y Φ c d (G.π c) (G.π d)) : G.π c = G.p ∨ G.π c = G.q := by
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz'⟩ := G.page_T hZ
  rw [h1] at hz'
  have hY : G.Y = G.π d ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hZ, Multiset.map_cons, Multiset.map_cons, h1, Multiset.cons_inj_right] at this
    exact this.symm
  have hy' : y.blocks = G.p ::ₘ G.q ::ₘ G.π d ::ₘ Z.map G.π := by rw [G.hy, hY]
  have hxz : x.blocks = G.a ::ₘ G.b ::ₘ d ::ₘ Z := by rw [G.hx, hZ]
  obtain ⟨-, pad, pbd⟩ := tf_pb hxz hz
  have pcd : PB x.blocks z.1.blocks c d := by
    rcases hc with rfl | rfl
    · exact pad
    · exact pbd
  have P := push_pb x y Φ pcd hA
  have tZ : G.p + G.q ∉ Z.map G.π := by
    intro h
    obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp h
    have huX : u ∈ G.X := by rw [hZ]; exact Multiset.mem_cons_of_mem hu
    exact G.inj_t huX (hue.trans h1.symm)
  have ct : G.π c ≠ G.p + G.q := h1 ▸ G.inj_t hcX
  rcases belowT y.blocks_ne_zero hy' hz' P with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exfalso
    rcases AR.inj' (hA.of_peq e) G.ar_ab with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact hdb e2
    · exact hda e2
  · rcases e with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact Or.inl e1
    · exact Or.inl (e1.trans e2)
  · rcases e with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact Or.inr e1
    · exact Or.inr (e1.trans e2)
  · exact absurd m tZ
  · rcases e with ⟨e1, e2⟩ | ⟨e1, -⟩
    · exact absurd (by rw [e1, e2]) ct
    · exact Or.inr e1
  · rcases e with ⟨e1, e2⟩ | ⟨e1, -⟩
    · exact absurd (by rw [e1, e2, add_comm]) ct
    · exact Or.inl e1

end GS

end multiA2

end OMA.S_oeis_a369713
