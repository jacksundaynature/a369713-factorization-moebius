import ClassificationMultiA5

/-!
# Repeated blocks with at least four block values

The induction of `multiA` with `4 ≤` block values.

* `GS.s4_step1`: step 1 (`π(a+b) = p+q`). With `x0 ∈ {a, b}` two further values remain
  (`GS.step1_core`). Otherwise one further value `o` suffices (`GS.s4_core`): the common atoms
  `{q, π(a+b)}` (E1) and `{q, π o}` (E2) give relations of `x`, the sum relation `GS.l2ab`
  refutes `p = q`, rule X puts `π a` into `{p, q}`, and the atom `{a, a}` below `T(a,b,a)` closes.
* `GS.s4_qX`: if `π a = p` with `a` among the other blocks and `b` not, then no other block goes to
  `q` (the element `P(ab|ac)` goes to `P(pq|pq)`, below which `{p, q}` is the only atom).
* `GS.s4_loop`: the loop `p = q` with one partner `d` (`a + d ≠ b`) and `a + c = b`.
* `multiA4T`: the statement of `multiA` for at least four block values.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section multiS4

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem s4_ne_add {u v : Multiset β} (hu : u ≠ 0) : v ≠ u + v := fun h => by
  have := congrArg Multiset.card h
  rw [Multiset.card_add] at this
  have := cpos hu; omega

theorem s4_ne_add' {u v : Multiset β} (hu : u ≠ 0) : v ≠ v + u := by
  rw [add_comm]; exact s4_ne_add hu


macro "s4c" : tactic => `(tactic| (
  try subst_vars
  try simp only [PEq, add_assoc, add_eq_zero, left_eq_add, right_eq_add, add_eq_left, add_eq_right,
    add_right_inj, add_left_inj, xc1', xc2', ne_eq, not_true_eq_false, false_and, and_false,
    or_false, false_or, true_or, or_true, and_true, true_and, not_false_eq_true, not_or] at *
  try subst_vars
  try simp only [PEq, add_assoc, add_eq_zero, left_eq_add, right_eq_add, add_eq_left, add_eq_right,
    add_right_inj, add_left_inj, xc1', xc2', ne_eq, not_true_eq_false, false_and, and_false,
    or_false, false_or, true_or, or_true, and_true, true_and, not_false_eq_true, not_or] at *
  try contradiction
  try tauto
  done))

/-- The atoms below `T(u, v, w)` (with the extra pairs, memberships dropped). -/
def T6 (c d u v w : Multiset α) : Prop :=
  PEq c d u v ∨ PEq c d u w ∨ PEq c d v w ∨ PEq c d (u + v) w ∨ PEq c d (u + w) v ∨
    PEq c d (v + w) u

theorem T6.of {W M R : Multiset (Multiset α)} {u v w c d : Multiset α}
    (h0 : ∀ x ∈ W, x ≠ 0) (hW : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R)
    (h : PB W M c d) : T6 c d u v w := by
  rcases belowT h0 hW hM h with e | e | e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))

/-- **E1**: a second common atom of `T(a,b,x0)` and `T(a,b,o)`. -/
theorem s4_E1 {a b x0 o c d : Multiset α} (hab : a ≠ b) (hxa : x0 ≠ a) (hxb : x0 ≠ b)
    (hoa : o ≠ a) (hob : o ≠ b) (hox : o ≠ x0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hx0 : x0 ≠ 0)
    (ho0 : o ≠ 0) (h1 : T6 c d a b x0) (h2 : T6 c d a b o) (hn : ¬ PEq c d a b) :
    x0 = a + o ∨ x0 = b + o ∨ o = a + x0 ∨ o = b + x0 := by
  unfold T6 at h1 h2
  rcases h1 with e | e | e | e | e | e <;> rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with f | f | f | f | f | f <;> rcases f with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> s4c

/-- **E2**: no second common atom of `T(a,b,o)` and the pure `P(ab|o x0)`. -/
theorem s4_E2 {a b x0 o c d : Multiset α} (hab : a ≠ b) (hxa : x0 ≠ a) (hxb : x0 ≠ b)
    (hoa : o ≠ a) (hob : o ≠ b) (hox : o ≠ x0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hx0 : x0 ≠ 0)
    (ho0 : o ≠ 0) (hxt : x0 ≠ a + b) (h1 : T6 c d a b o) (h2 : PEq c d o x0 ∨ PEq c d a b)
    (hn : ¬ PEq c d a b) : False := by
  unfold T6 at h1
  rcases h1 with e | e | e | e | e | e <;> rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with f | f <;> rcases f with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> s4c

/-- **E3**: the atom `{a, a}` below `T(a,b,x0)`. -/
theorem s4_E3 {a b x0 : Multiset α} (hab : a ≠ b) (hxa : x0 ≠ a) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x0 ≠ 0) (h : T6 a a a b x0) : a = b + x0 := by
  unfold T6 at h
  rcases h with f | f | f | f | f | f <;> rcases f with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> s4c

theorem T6.peq {c d c' d' u v w : Multiset α} (e : PEq c d c' d') (h : T6 c' d' u v w) :
    T6 c d u v w := by
  rcases h with f | f | f | f | f | f
  · exact Or.inl (e.trans' f)
  · exact Or.inr (Or.inl (e.trans' f))
  · exact Or.inr (Or.inr (Or.inl (e.trans' f)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (e.trans' f))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e.trans' f)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e.trans' f)))))

theorem s4_cne {γ : Type*} {u v : Multiset γ} (h : u.card ≠ v.card) : u ≠ v := fun e => h (congrArg _ e)

theorem s4_cnea {γ : Type*} {u v w : Multiset γ} (h : u.card ≠ v.card + w.card) : u ≠ v + w :=
  fun e => h (by rw [e, Multiset.card_add])

theorem s4_card_add {γ : Type*} {u v w : Multiset γ} (h : u = v + w) : u.card = v.card + w.card := by
  rw [h, Multiset.card_add]

/-- The relations of step 1: `b ≠ x0 + a` and `a ≠ b + x0`. -/
theorem s4_rel {a b x0 o : Multiset α} (hoa : o ≠ a) (hob : o ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x0 ≠ 0) (ho0 : o ≠ 0)
    (R1 : x0 = a + o ∨ x0 = b + o ∨ o = a + x0 ∨ o = b + x0) (R2 : a = o + x0 ∨ b = o + x0) :
    b ≠ x0 + a ∧ a ≠ b + x0 := by
  have := cpos ha0; have := cpos hb0; have := cpos hx0; have := cpos ho0
  constructor
  · intro h
    rcases R2 with h2 | h2
    · have k := s4_card_add h; have k2 := s4_card_add h2
      rcases R1 with h3 | h3 | h3 | h3 <;> (have k3 := s4_card_add h3; omega)
    · exact hoa (add_left_cancel ((add_comm x0 o).trans (h2.symm.trans h)))
  · intro h
    rcases R2 with h2 | h2
    · exact hob (add_right_cancel (h2.symm.trans h))
    · have k := s4_card_add h; have k2 := s4_card_add h2
      rcases R1 with h3 | h3 | h3 | h3 <;> (have k3 := s4_card_add h3; omega)

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

/-- **No other block goes to `q`.** -/
theorem s4_qX (h1 : G.π (G.a + G.b) = G.p + G.q) (haX : G.a ∈ G.X) (hbX : G.b ∉ G.X)
    (hpa : G.π G.a = G.p) (hpq : G.p ≠ G.q) : ∀ c ∈ G.X, G.π c ≠ G.q := by
  intro c hc hcq
  have hca : c ≠ G.a := fun e => hpq (by rw [← hpa, ← e, hcq])
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hc)
  obtain ⟨Z, hZ⟩ := G.pairX haX hc (Ne.symm hca)
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_P1 h1 hZ
  have pb : PB x.blocks z.1.blocks G.a c :=
    (pbP (show x.blocks = G.a ::ₘ c ::ₘ G.a ::ₘ G.b ::ₘ Z by
        rw [hxz]; simp only [← Multiset.singleton_add]; abel)
      (show z.1.blocks = (G.a + c) ::ₘ (G.a + G.b) ::ₘ Z by rw [hz, Multiset.cons_swap])).1
  obtain ⟨g, h, A⟩ := ar_ex x y Φ (X := G.b ::ₘ G.a ::ₘ Z)
    (show x.blocks = G.a ::ₘ c ::ₘ G.b ::ₘ G.a ::ₘ Z by
      rw [hxz]; simp only [← Multiset.singleton_add]; abel)
  have P := push_pb x y Φ pb A
  rw [hpa, hcq] at hz' hy'
  have hp0 := G.p0
  have hq0 := G.q0
  have B := belowP y.blocks_ne_zero hy' hz' (s4_ne_add' hq0) (s4_ne_add hp0) (s4_ne_add' hq0)
    (s4_ne_add hp0) P
  rcases B with e | e <;> rcases AR.inj' (A.of_peq e) G.ar_ab with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hcb e2
  · exact G.hab e1
  · exact hcb e2
  · exact G.hab e1

/-- **The loop with one partner.** -/
theorem s4_loop (h1 : G.π (G.a + G.b) = G.p + G.q) (haX : G.a ∈ G.X) (hpa : G.π G.a = G.p)
    (hMX : G.b ∉ G.X) {d c : Multiset α} (hd : d ∈ G.X) (hda : d ≠ G.a) (hs : G.a + d ≠ G.b)
    (hc : c ∈ G.X) (hca : c ≠ G.a) (hac : G.a + c = G.b) : G.p ≠ G.q := by
  intro hpq
  have hdM : d ≠ G.b := fun e => hMX (e ▸ hd)
  have hcb : c ≠ G.b := fun e => GS.ne_self_add' G.a0 (hac.trans e.symm)
  -- the image of the atom `{b, d}`
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨z, hz, hz', hxz, hy'⟩ := G.page_T1 h1 hZ
  have Aad := G.A_ad h1 haX hd hda hdM hs
  rw [hpa] at Aad
  obtain ⟨-, -, pbd⟩ := tf_pb hxz hz
  obtain ⟨g, h, Abd⟩ := ar_ex x y Φ (X := G.a ::ₘ Z)
    (show x.blocks = G.b ::ₘ d ::ₘ G.a ::ₘ Z by
      rw [hxz, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a d])
  have P := push_pb x y Φ pbd Abd
  have toc : ∀ u ∈ Z, AR x y Φ G.b d (G.π u) G.p → AR x y Φ G.b d (G.π c) G.p := by
    intro u hu A
    have huX := G.memZ hZ u hu
    by_cases hau : G.a + u = G.b
    · rw [show u = c from add_left_cancel (hau.trans hac.symm)] at A; exact A
    have hua : u ≠ G.a := by
      intro e
      rw [e, hpa] at A
      have Aab : AR x y Φ G.a G.b G.p G.p := by have := G.ar_ab; rw [← hpq] at this; exact this
      rcases AR.inj' A Aab with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact G.hab e1.symm
      · exact hda e2
    have Aau := G.A_ad h1 haX huX hua (fun e => hMX (e ▸ huX)) hau
    rw [hpa] at Aau
    rcases AR.inj' A.swr Aau with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact (G.hab e1.symm).elim
    · exact (hda e2).elim
  have Abc : AR x y Φ G.b d (G.π c) G.p := by
    rcases belowT y.blocks_ne_zero hy' hz' P with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
    · exfalso
      rcases AR.inj' (Abd.of_peq e) G.ar_ab with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact G.hab e1.symm
      · exact hda e2
    · exfalso
      rcases AR.inj' (Abd.of_peq e) Aad with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact G.hab e1.symm
      · exact hdM e1.symm
    · exfalso
      rw [← hpq] at e
      rcases AR.inj' (Abd.of_peq e) Aad with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact G.hab e1.symm
      · exact hdM e1.symm
    · exact absurd m (G.t_notin h1 (G.memZ hZ))
    · obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp m
      rw [← hpq] at e
      exact toc u hu (Abd.of_peq (e.trans' (by rw [← hue]; exact PEq.refl' _ _)))
    · obtain ⟨u, hu, hue⟩ := Multiset.mem_map.mp m
      rw [← hpq] at e hue
      exact toc u hu (Abd.of_peq (e.trans' (by rw [← hue]; exact PEq.refl' _ _)))
  -- the element `P(ab|ac) = T(a,a,c)`
  obtain ⟨Z2, hZ2⟩ := G.pairX haX hc (Ne.symm hca)
  obtain ⟨z2, hz2, hz2', hxz2, hy2⟩ := G.page_P1 h1 hZ2
  have P2 : PB y.blocks (Φ z2).1.blocks (G.π G.a) (G.π c) :=
    (pbP (show y.blocks = G.π G.a ::ₘ G.π c ::ₘ G.p ::ₘ G.q ::ₘ Z2.map G.π by
        rw [hy2]; simp only [← Multiset.singleton_add]; abel)
      (show (Φ z2).1.blocks = (G.π G.a + G.π c) ::ₘ (G.p + G.q) ::ₘ Z2.map G.π by
        rw [hz2', Multiset.cons_swap])).1
  obtain ⟨c', d', A', pbx⟩ := pull_pb x y Φ P2
  rw [hpa] at A'
  have e0 : PEq c' d' G.b d := AR.inj' A' Abc.swr
  have hW : x.blocks = G.a ::ₘ G.a ::ₘ c ::ₘ (G.b ::ₘ Z2) := by
    rw [hxz2]; simp only [← Multiset.singleton_add]; abel
  have hM : z2.1.blocks = (G.a + G.a + c) ::ₘ (G.b ::ₘ Z2) := by
    rw [hz2, add_assoc, hac]
  rcases belowT x.blocks_ne_zero hW hM pbx with e | e | e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases e0.symm'.trans' e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact G.hab e1.symm
  · exact G.hab e1.symm
  · exact G.hab e1.symm
  · exact hcb e1.symm
  · exact G.hab e1.symm
  · exact hcb e1.symm
  · exact hs (by rw [e2, hac])
  · exact hcb e1.symm
  · exact hda e2
  · exact G.hab e1.symm
  · exact hda e2
  · exact G.hab e1.symm

/-- **Step 1 with one further value** (the core, `π(a+b) + π o = p`). -/
theorem s4_core (hne : G.π (G.a + G.b) ≠ G.p + G.q) (haX : G.a ∈ G.X) {x0 o : Multiset α}
    (hx0X : x0 ∈ G.X) (hx0e : G.π x0 = G.p + G.q) (hx0a : x0 ≠ G.a) (hx0b : x0 ≠ G.b)
    (hoX : o ∈ G.X) (hoa : o ≠ G.a) (hob : o ≠ G.b) (hox : o ≠ x0)
    (t1 : G.π (G.a + G.b) + G.π o = G.p) : False := by
  have ha0 := G.a0
  have hb0 := G.b0
  have hp0 := G.p0
  have hq0 := G.q0
  have hx00 := G.nz hx0X
  have ho0 := G.nz hoX
  have hxt := G.ne_t hx0X
  have hy0 : G.π (G.a + G.b) ≠ 0 :=
    y.blocks_ne_zero _ (G.mem_Y_of (Multiset.mem_cons_self _ _) hne)
  have hne_o : G.π o ≠ G.p + G.q := fun h => hox (G.injX hoX hx0X (h.trans hx0e.symm))
  have hr0 : G.π o ≠ 0 := y.blocks_ne_zero _ (G.mem_Y_of (Multiset.mem_cons_of_mem hoX) hne_o)
  obtain ⟨Z, hZ⟩ := decomp2 hx0X hoX (Ne.symm hox)
  have hZ' : G.X = o ::ₘ x0 ::ₘ Z := by rw [hZ, Multiset.cons_swap]
  have hY : G.Y = G.π (G.a + G.b) ::ₘ G.π o ::ₘ Z.map G.π := by
    have := G.hπ
    rw [hZ, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, hx0e,
      Multiset.cons_swap (G.π (G.a + G.b)) (G.p + G.q), Multiset.cons_inj_right] at this
    exact this.symm
  have hyb : y.blocks = G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ G.π o ::ₘ Z.map G.π := by
    rw [G.hy, hY]
  have hxb : x.blocks = G.a ::ₘ G.b ::ₘ x0 ::ₘ o ::ₘ Z := by rw [G.hx, hZ]
  obtain ⟨z1, hz1, hz1'⟩ := G.page_T hZ
  obtain ⟨z2, hz2, hz2'⟩ := G.page_T hZ'
  obtain ⟨z3, hz3, hz3'⟩ := G.page_P hZ'
  rw [Multiset.map_cons, hx0e] at hz1' hz2'
  rw [hx0e] at hz3'
  -- the relations of `x` found below
  have R : (x0 = G.a + o ∨ x0 = G.b + o ∨ o = G.a + x0 ∨ o = G.b + x0) ∧
      (G.a = o + x0 ∨ G.b = o + x0) := by
    set y0 := G.π (G.a + G.b) with hy0d
    set r := G.π o with hrd
    have kt := s4_card_add t1.symm
    have := cpos hy0; have := cpos hr0
    have Y1 := tf_pb (show y.blocks = G.p ::ₘ G.q ::ₘ y0 ::ₘ (r ::ₘ Z.map G.π) from hyb)
      (show (Φ z1).1.blocks = (G.p + G.q + y0) ::ₘ (r ::ₘ Z.map G.π) by rw [hz1', add_comm y0])
    have Y2 := tf_pb (show y.blocks = G.q ::ₘ y0 ::ₘ r ::ₘ (G.p ::ₘ Z.map G.π) by
        rw [hyb]; simp only [← Multiset.singleton_add]; abel)
      (show (Φ z2).1.blocks = (G.q + y0 + r) ::ₘ (G.p ::ₘ Z.map G.π) by
        rw [hz2', add_assoc G.q, t1, add_comm G.q G.p, Multiset.cons_swap])
    have Y3 := tf_pb (show y.blocks = G.p ::ₘ G.q ::ₘ r ::ₘ (y0 ::ₘ Z.map G.π) by
        rw [hyb, Multiset.cons_swap y0 r])
      (show (Φ z3).1.blocks = (G.p + G.q + r) ::ₘ (y0 ::ₘ Z.map G.π) by rw [hz3', add_comm r])
    have X1 : ∀ {c d : Multiset α}, PB x.blocks z1.1.blocks c d → T6 c d G.a G.b x0 := fun h =>
      T6.of x.blocks_ne_zero (show x.blocks = G.a ::ₘ G.b ::ₘ x0 ::ₘ (o ::ₘ Z) from hxb) hz1 h
    have X2 : ∀ {c d : Multiset α}, PB x.blocks z2.1.blocks c d → T6 c d G.a G.b o := fun h =>
      T6.of x.blocks_ne_zero (show x.blocks = G.a ::ₘ G.b ::ₘ o ::ₘ (x0 ::ₘ Z) by
        rw [hxb, Multiset.cons_swap x0 o]) hz2 h
    -- E1
    obtain ⟨c1, d1, A1, pb1⟩ := pull_pb x y Φ Y1.2.2
    obtain ⟨c2, d2, A2, pb2⟩ := pull_pb x y Φ Y2.1
    have n1 : ¬ PEq c1 d1 G.a G.b := fun e => by
      rcases AR.fun' (A1.of_peql e) G.ar_ab with ⟨e1, e2⟩ | ⟨-, e2⟩
      · have := s4_card_add (show y0 = G.p + 0 by rw [add_zero, e2, e1])
        simp at this; omega
      · have := congrArg Multiset.card e2; omega
    have R1 := s4_E1 G.hab hx0a hx0b hoa hob hox ha0 hb0 hx00 ho0 (X1 pb1)
      (T6.peq (AR.inj' A1 A2) (X2 pb2)) n1
    -- E2
    obtain ⟨c3, d3, A3, pb3⟩ := pull_pb x y Φ Y2.2.1
    obtain ⟨c4, d4, A4, pb4⟩ := pull_pb x y Φ Y3.2.2
    have n3 : ¬ PEq c3 d3 G.a G.b := fun e => by
      rcases AR.fun' (A3.of_peql e) G.ar_ab with ⟨e1, e2⟩ | ⟨-, e2⟩
      · have := s4_card_add (show r = G.p + 0 by rw [add_zero, e2, e1])
        simp at this; omega
      · have := congrArg Multiset.card e2; omega
    refine ⟨R1, ?_⟩
    by_contra hc
    push Not at hc
    have B := belowP x.blocks_ne_zero (show x.blocks = o ::ₘ x0 ::ₘ G.a ::ₘ G.b ::ₘ Z by
        rw [hxb]; simp only [← Multiset.singleton_add]; abel) hz3 hc.1 hc.2 (G.ne_t hoX) hxt pb4
    have e34 := AR.inj' A3 A4
    refine s4_E2 G.hab hx0a hx0b hoa hob hox ha0 hb0 hx00 ho0 hxt (X2 pb3) ?_ n3
    rcases B with f | f
    · exact Or.inl (e34.trans' f)
    · exact Or.inr (e34.trans' f)
  obtain ⟨R1, R2⟩ := R
  obtain ⟨rel1, rel2⟩ := s4_rel hoa hob ha0 hb0 hx00 ho0 R1 R2
  have R2' : x0 + o = G.a ∨ x0 + o = G.b := by
    rcases R2 with h | h
    · exact Or.inl (by rw [h, add_comm])
    · exact Or.inr (by rw [h, add_comm])
  have kt := s4_card_add t1.symm
  have := cpos hy0
  have := cpos hr0
  have := cpos hp0
  have := cpos hq0
  -- the loop and the sum relation
  have hpq : G.p ≠ G.q := by
    intro hpq
    have kq := congrArg Multiset.card hpq
    exact G.l2ab hZ hx0e R2' (s4_cne (by omega)) (s4_cne (by omega)) (s4_cne (by omega))
      (s4_cne (by omega)) (s4_cnea (by omega)) (s4_cnea (by omega)) (s4_cnea (by omega))
      (s4_cnea (by omega))
  have br : G.π (G.a + G.b) = G.q ∨ G.π o = G.q ∨ G.π (G.a + G.b) = G.q + G.π o ∨
      G.π o = G.q + G.π (G.a + G.b) := by
    by_contra hc
    push Not at hc
    exact G.l2ab hZ hx0e R2' (s4_cne (by omega)) hc.1 (s4_cne (by omega)) hc.2.1
      (s4_cnea (by omega)) hc.2.2.1 (s4_cnea (by omega)) hc.2.2.2
  -- rule X for `a`
  obtain ⟨Z6, hZ6⟩ := decomp2 hx0X haX hx0a
  have hA := G.lx hZ6 hx0e hpq (fun h => GS.ne_self_add' hx00 h.symm) rel1
  -- the element `T(a,b,a)`
  obtain ⟨Z4, hZ4⟩ := decomp2 haX hx0X (Ne.symm hx0a)
  have hY4 : G.Y = G.π (G.a + G.b) ::ₘ G.π G.a ::ₘ Z4.map G.π := by
    have := G.hπ
    rw [hZ4, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, hx0e,
      Multiset.cons_swap (G.π G.a) (G.p + G.q),
      Multiset.cons_swap (G.π (G.a + G.b)) (G.p + G.q), Multiset.cons_inj_right] at this
    exact this.symm
  obtain ⟨z4, hz4, hz4'⟩ := G.page_T (show G.X = G.a ::ₘ (x0 ::ₘ Z4) from hZ4)
  rw [Multiset.map_cons, hx0e] at hz4'
  have pbaa := (tf_pb (show x.blocks = G.a ::ₘ G.b ::ₘ G.a ::ₘ (x0 ::ₘ Z4) by rw [G.hx, hZ4])
    hz4).2.1
  obtain ⟨g, h, Aaa⟩ := ar_ex x y Φ (X := G.b ::ₘ x0 ::ₘ Z4)
    (show x.blocks = G.a ::ₘ G.a ::ₘ G.b ::ₘ x0 ::ₘ Z4 by
      rw [G.hx, hZ4, Multiset.cons_swap G.b G.a])
  have P := push_pb x y Φ pbaa Aaa
  have s4' : G.π G.a ≠ G.p + G.q := fun h =>
    hx0a (G.injX hx0X haX (hx0e.trans h.symm))
  have pur : G.p ≠ G.π (G.a + G.b) + G.π G.a ∧ G.q ≠ G.π (G.a + G.b) + G.π G.a := by
    rcases hA with e | e
    · rw [e]
      refine ⟨s4_cnea (by omega), ?_⟩
      intro h
      have kh := s4_card_add h
      rcases br with b1 | b1 | b1 | b1 <;>
        (have kb := congrArg Multiset.card b1; (try simp only [Multiset.card_add] at kb); omega)
    · rw [e]
      refine ⟨?_, s4_cnea (by omega)⟩
      intro h
      have : G.π o = G.π G.a := by
        rw [e]; exact add_left_cancel (t1.trans h)
      exact hoa (G.injX hoX haX this)
  have B := belowP y.blocks_ne_zero
    (show y.blocks = G.π (G.a + G.b) ::ₘ G.π G.a ::ₘ G.p ::ₘ G.q ::ₘ Z4.map G.π by
      rw [G.hy, hY4]; simp only [← Multiset.singleton_add]; abel)
    (show (Φ z4).1.blocks = (G.π (G.a + G.b) + G.π G.a) ::ₘ (G.p + G.q) ::ₘ Z4.map G.π from hz4')
    pur.1 pur.2 hne s4' P
  have Aaa' : AR x y Φ G.a G.a (G.π (G.a + G.b)) (G.π G.a) := by
    rcases B with e | e
    · exact Aaa.of_peq e
    · exfalso
      rcases AR.inj' (Aaa.of_peq e) G.ar_ab with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact G.hab e2
      · exact G.hab e1
  have Y1 := tf_pb (show y.blocks = G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ (G.π o ::ₘ Z.map G.π)
      from hyb)
    (show (Φ z1).1.blocks = (G.p + G.q + G.π (G.a + G.b)) ::ₘ (G.π o ::ₘ Z.map G.π) by
      rw [hz1', add_comm (G.π (G.a + G.b))])
  have X1 : ∀ {c d : Multiset α}, PB x.blocks z1.1.blocks c d → T6 c d G.a G.b x0 := fun h =>
    T6.of x.blocks_ne_zero (show x.blocks = G.a ::ₘ G.b ::ₘ x0 ::ₘ (o ::ₘ Z) from hxb) hz1 h
  have fin : ∀ {c d : Multiset α}, PB x.blocks z1.1.blocks c d →
      AR x y Φ c d (G.π (G.a + G.b)) (G.π G.a) → False := fun pb A =>
    rel2 (s4_E3 G.hab hx0a ha0 hb0 hx00 (T6.peq (AR.inj' Aaa' A) (X1 pb)))
  rcases hA with e | e
  · obtain ⟨c5, d5, A5, pb5⟩ := pull_pb x y Φ Y1.2.1
    rw [← e] at A5
    exact fin pb5 A5.swr
  · obtain ⟨c5, d5, A5, pb5⟩ := pull_pb x y Φ Y1.2.2
    rw [← e] at A5
    exact fin pb5 A5.swr

/-- **Step 1 with four block values.** -/
theorem s4_step1 (haX : G.a ∈ G.X) (h4 : 4 ≤ x.blocks.toFinset.card) :
    G.π (G.a + G.b) = G.p + G.q := by
  by_contra hne
  have hmem : G.p + G.q ∈ ((G.a + G.b) ::ₘ G.X).map G.π := by
    rw [G.hπ]; exact Multiset.mem_cons_self _ _
  obtain ⟨x0, hx0, hx0e⟩ := Multiset.mem_map.mp hmem
  have hx0X : x0 ∈ G.X := by
    rcases Multiset.mem_cons.mp hx0 with h | h
    · exact absurd (h ▸ hx0e) hne
    · exact h
  have c1 := Finset.card_le_card_sdiff_add_card (s := x.blocks.toFinset) (t := {G.a, G.b, x0})
  have c2 : ({G.a, G.b, x0} : Finset (Multiset α)).card ≤ 3 := Finset.card_le_three
  have key : ∀ d ∈ x.blocks.toFinset \ {G.a, G.b, x0}, d ∈ G.X ∧ d ≠ G.a ∧ d ≠ G.b ∧ d ≠ x0 := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact ⟨G.memX_of_fin h1 h2.1 h2.2.1, h2⟩
  by_cases hab : x0 = G.a ∨ x0 = G.b
  · have e3 : ({G.a, G.b, x0} : Finset (Multiset α)) = {G.a, G.b} := by
      rcases hab with h | h
      · rw [h]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [h]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have c3 : ({G.a, G.b} : Finset (Multiset α)).card ≤ 2 := Finset.card_le_two
    rw [e3] at c1 key
    obtain ⟨d1, m1, d2, m2, n12⟩ := Finset.one_lt_card.mp (by omega :
      1 < (x.blocks.toFinset \ {G.a, G.b}).card)
    have key2 : ∀ d ∈ x.blocks.toFinset \ {G.a, G.b}, d ∈ G.X ∧ d ≠ G.a ∧ d ≠ G.b ∧ d ≠ x0 := by
      intro d hd
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      refine ⟨G.memX_of_fin h1 h2.1 h2.2, h2.1, h2.2, ?_⟩
      rcases hab with h | h
      · rw [h]; exact h2.1
      · rw [h]; exact h2.2
    obtain ⟨x1, a1, b1, c1'⟩ := key2 d1 m1
    obtain ⟨x2, a2, b2, c2'⟩ := key2 d2 m2
    have T1 := G.lt hne hx0X hx0e d1 x1 a1 b1 c1'
    have T2 := G.lt hne hx0X hx0e d2 x2 a2 b2 c2'
    have hd : G.π d1 ≠ G.π d2 := fun h => n12 (G.injX x1 x2 h)
    rcases T1 with t1 | t1 <;> rcases T2 with t2 | t2
    · exact hd (add_left_cancel (t1.trans t2.symm))
    · exact G.step1_core hne hx0X hx0e x1 x2 n12 c1' c2' t1 t2
    · exact G.swap.step1_core
        (show G.π (G.a + G.b) ≠ G.q + G.p from fun h => hne (h.trans (add_comm _ _)))
        hx0X (show G.π x0 = G.q + G.p from hx0e.trans (add_comm _ _)) x1 x2 n12 c1' c2' t1 t2
    · exact hd (add_left_cancel (t1.trans t2.symm))
  · push Not at hab
    obtain ⟨o, mo⟩ := Finset.card_pos.mp (by omega :
      0 < (x.blocks.toFinset \ {G.a, G.b, x0}).card)
    obtain ⟨xo, ao, bo, co⟩ := key o mo
    rcases G.lt hne hx0X hx0e o xo ao bo co with t1 | t1
    · exact G.s4_core hne haX hx0X hx0e hab.1 hab.2 xo ao bo co t1
    · exact G.swap.s4_core
        (show G.π (G.a + G.b) ≠ G.q + G.p from fun h => hne (h.trans (add_comm _ _))) haX
        hx0X (show G.π x0 = G.q + G.p from hx0e.trans (add_comm _ _)) hab.1 hab.2 xo ao bo co t1

theorem s4_two (h4 : 4 ≤ x.blocks.toFinset.card) :
    ∃ d1 c, d1 ∈ G.X ∧ c ∈ G.X ∧ d1 ≠ c ∧ d1 ≠ G.a ∧ d1 ≠ G.b ∧ c ≠ G.a ∧ c ≠ G.b ∧
      G.a + d1 ≠ G.b := by
  have c1 := Finset.card_le_card_sdiff_add_card (s := x.blocks.toFinset) (t := {G.a, G.b})
  have c2 : ({G.a, G.b} : Finset (Multiset α)).card ≤ 2 := Finset.card_le_two
  obtain ⟨u, mu, v, mv, nuv⟩ := Finset.one_lt_card.mp (by omega :
    1 < (x.blocks.toFinset \ {G.a, G.b}).card)
  have key : ∀ d ∈ x.blocks.toFinset \ {G.a, G.b}, d ∈ G.X ∧ d ≠ G.a ∧ d ≠ G.b := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact ⟨G.memX_of_fin h1 h2.1 h2.2, h2⟩
  obtain ⟨xu, au, bu⟩ := key u mu
  obtain ⟨xv, av, bv⟩ := key v mv
  by_cases hu : G.a + u = G.b
  · refine ⟨v, u, xv, xu, Ne.symm nuv, av, bv, au, bu, fun h => nuv ?_⟩
    exact add_left_cancel (hu.trans h.symm)
  · exact ⟨u, v, xu, xv, nuv, au, bu, av, bv, hu⟩

section caseA4T

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.b.card)
  (haX : G.a ∈ G.X)

include h1 hmax haX in
theorem caseA4T' (hpa : G.π G.a = G.p) {d1 c : Multiset α} (m1 : d1 ∈ G.X) (mc : c ∈ G.X)
    (n1c : d1 ≠ c) (a1 : d1 ≠ G.a) (b1 : d1 ≠ G.b) (ca : c ≠ G.a) (s1 : G.a + d1 ≠ G.b) :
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
  · have hpq : G.p ≠ G.q := by
      by_cases hc : G.a + c = G.b
      · exact G.s4_loop h1 haX hpa hMX m1 a1 s1 mc ca hc
      · exact G.A_loop h1 hmax haX hpa hMX m1 mc n1c a1 ca s1 hc
    have hqX := G.s4_qX h1 haX hMX hpa hpq
    exact G.caseA_fin h1 hmax haX hpa hpq (fun c hc _ => hqX c hc)
      (fun d hd hda _ => G.A4 h1 hmax haX hpa hMX hpq hqX d hd hda) (fun h => absurd h hMX)
      (fun h => absurd h hMX)

include h1 hmax haX in
/-- **Case A with four block values.** -/
theorem caseA4T {d1 c : Multiset α} (m1 : d1 ∈ G.X) (mc : c ∈ G.X)
    (n1c : d1 ≠ c) (a1 : d1 ≠ G.a) (b1 : d1 ≠ G.b) (ca : c ≠ G.a) (s1 : G.a + d1 ≠ G.b) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  rcases G.A3 h1 haX m1 a1 b1 s1 with hpa | hqa
  · exact G.caseA4T' h1 hmax haX hpa m1 mc n1c a1 b1 ca s1
  · exact G.swap.caseA4T' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax haX hqa
      m1 mc n1c a1 b1 ca s1

end caseA4T

section caseB4T

variable (h1 : G.π (G.a + G.b) = G.p + G.q) (hmax : ∀ w ∈ x.blocks, w.card ≤ G.a.card)
  (hbX : G.b ∉ G.X) (haX : G.a ∈ G.X)

include h1 hmax hbX haX in
theorem caseB4T' (hpa : G.π G.a = G.p) {d0 : Multiset α} (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  have hpq := G.B_loop h1 hmax hbX haX hpa hd0 hd0a
  have hqX := G.s4_qX h1 haX hbX hpa hpq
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
/-- **Case B with four block values.** -/
theorem caseB4T {d0 : Multiset α} (hd0 : d0 ∈ G.X) (hd0a : d0 ≠ G.a) :
    ∃ σ : Multiset α → Multiset β, x.blocks.map σ = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, σ u = σ v → u = v) ∧
      ∀ (e : Set.Ici x) (c d : Multiset α), IsAt x e.1 c d → IsAt y (Φ e).1 (σ c) (σ d) := by
  rcases G.B3 h1 hmax hbX haX hd0 hd0a with hpa | hqa
  · exact G.caseB4T' h1 hmax hbX haX hpa hd0 hd0a
  · exact G.swap.caseB4T' (show G.π (G.a + G.b) = G.q + G.p by rw [h1, add_comm]) hmax hbX haX
      hqa hd0 hd0a

end caseB4T

end GS

/-- The step of the induction: the data `GS` for an atom `{a, b}` from the induction hypothesis. -/
theorem build4T (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {a b : Multiset α} {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ b ::ₘ X) (hab : a ≠ b)
    (htX : a + b ∉ X) (hrep : a ∈ X ∨ b ∈ X)
    (IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
      x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
      4 ≤ x'.blocks.toFinset.card → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
      ∃ π : Multiset α → Multiset β, x'.blocks.map π = y'.blocks ∧
        (∀ u ∈ x'.blocks, ∀ v ∈ x'.blocks, π u = π v → u = v) ∧
        ∀ (e : Set.Ici x') (a b : Multiset α), IsAt x' e.1 a b → IsAt y' (Φ' e).1 (π a) (π b))
    (h4 : 4 ≤ x.blocks.toFinset.card) (hlt : x.blocks.toFinset.card < x.blocks.card) :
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

theorem multiA4T_aux : ∀ n (x : MultisetPartition s) (y : MultisetPartition t),
    x.blocks.card - x.blocks.toFinset.card = n → 4 ≤ x.blocks.toFinset.card →
    ∀ Φ : Set.Ici x ≃o Set.Ici y,
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h4 Φ
    have hle := Multiset.toFinset_card_le x.blocks
    by_cases hnd : x.blocks.Nodup
    · obtain ⟨π, hπ, hat⟩ := thm_distinct x y hnd (by omega) Φ
      have hny := nodup_of_ici_iso x y Φ hnd (by omega)
      exact ⟨π, hπ, Multiset.inj_on_of_nodup_map (by rw [hπ]; exact hny), hat⟩
    have hlt : x.blocks.toFinset.card < x.blocks.card := lt_of_le_of_ne hle
      (fun h => hnd (Multiset.toFinset_card_eq_card_iff_nodup.mp h))
    have IH : ∀ (x' : MultisetPartition s) (y' : MultisetPartition t),
        x'.blocks.card - x'.blocks.toFinset.card < x.blocks.card - x.blocks.toFinset.card →
        4 ≤ x'.blocks.toFinset.card → ∀ Φ' : Set.Ici x' ≃o Set.Ici y',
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
      obtain ⟨G, rfl, rfl, rfl⟩ := build4T x y Φ hX haM htX (Or.inl haX) IH h4 hlt
      have h1 := G.s4_step1 haX h4
      obtain ⟨d1, c, m1, mc, n1c, a1, b1, ca, -, s1⟩ := G.s4_two h4
      exact G.caseA4T h1 hmax haX m1 mc n1c a1 b1 ca s1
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
      obtain ⟨G, rfl, rfl, rfl⟩ := build4T x y Φ hX (Ne.symm hbM) htX (Or.inl hMX) IH h4 hlt
      have h1 := G.s4_step1 hMX h4
      obtain ⟨d1, -, m1, -, -, a1, -, -, -, -⟩ := G.s4_two h4
      exact G.caseB4T h1 hmax hbX hMX m1 a1

/-- **Repeated blocks, at least four block values.** Every isomorphism of the upper intervals comes
with an injective map of the blocks that carries the blocks of `x` to those of `y` (with
multiplicities) and the atom of `a, b` to the atom of `π a, π b`. -/
theorem multiA4T (x : MultisetPartition s) (y : MultisetPartition t)
    (h4 : 4 ≤ x.blocks.toFinset.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA4T_aux _ x y rfl h4 Φ


end multiS4

end OMA.S_oeis_a369713
