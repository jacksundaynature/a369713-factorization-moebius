import ClassificationMultiT3d

/-!
# Three block values: step 1, and `(A)` without hypotheses

`step1T3` proves the hypothesis `Step1T3` of `multiA3T_of1`; `multiA3T` is the final statement.

Part 1: the number of pairs `npairs W = C(n, 2) + ℓ` (`n` block values, `ℓ` of them repeated), and
its consequence: with three block values and at least five blocks, `y` also has three block values
and the same number of repeated values.  Part 2: the remaining false images of the merged block are
excluded by comparing the atoms below one or two elements of rank two.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

set_option hygiene false in
local macro "t3eperm" : tactic =>
  `(tactic| first | done | rfl | (simp only [← Multiset.singleton_add]; abel))

section multiT3e

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The number of repeated values. -/
def nrep {γ : Type*} [DecidableEq γ] (W : Multiset γ) : ℕ :=
  (W.toFinset.filter (fun u => 2 ≤ W.count u)).card

theorem nrep_cons_out {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ} (hz : z ∉ X) :
    nrep (z ::ₘ X) = nrep X := by
  unfold nrep
  congr 1
  ext u
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons, Multiset.count_cons]
  by_cases hu : u = z
  · subst hu
    simp [Multiset.count_eq_zero.mpr hz, hz]
  · simp [hu]

theorem nrep_cons_two {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ}
    (hz : 2 ≤ X.count z) : nrep (z ::ₘ X) = nrep X := by
  have mz : z ∈ X := Multiset.count_pos.mp (by omega)
  unfold nrep
  congr 1
  ext u
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons, Multiset.count_cons]
  by_cases hu : u = z
  · subst hu
    simp only [true_or, true_and, ↓reduceIte, mz]
    omega
  · simp [hu]

theorem nrep_cons_one {γ : Type*} [DecidableEq γ] {X : Multiset γ} {z : γ}
    (hz : X.count z = 1) : nrep (z ::ₘ X) = nrep X + 1 := by
  have mz : z ∈ X := Multiset.count_pos.mp (by omega)
  unfold nrep
  have e : (z ::ₘ X).toFinset.filter (fun u => 2 ≤ (z ::ₘ X).count u) =
      insert z (X.toFinset.filter (fun u => 2 ≤ X.count u)) := by
    ext u
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons, Multiset.count_cons,
      Finset.mem_insert]
    by_cases hu : u = z
    · subst hu
      simp only [true_or, true_and, ↓reduceIte, iff_true]
      omega
    · simp [hu]
  rw [e, Finset.card_insert_of_notMem]
  simp [hz]

theorem t3e_choose_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have := Nat.choose_succ_succ' n 1
  simpa [Nat.choose_one_right, add_comm] using this

/-- **`npairs W = C(n, 2) + ℓ`.** -/
theorem np_formula {γ : Type*} [DecidableEq γ] (W : Multiset γ) :
    npairs W = W.toFinset.card.choose 2 + nrep W := by
  induction W using Multiset.induction_on with
  | empty =>
    unfold npairs nrep
    rw [Multiset.powersetCard_eq_empty _ (by simp)]
    simp
  | cons z X ih =>
    by_cases hz : z ∈ X
    · have hf : (z ::ₘ X).toFinset = X.toFinset := by
        rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr hz)]
      rw [hf]
      by_cases h2 : 2 ≤ X.count z
      · rw [npairs_cons_two h2, nrep_cons_two h2, ih]
      · have h1 : X.count z = 1 := by
          have := Multiset.count_pos.mpr hz
          omega
        rw [t3_npairs_cons_one hz h1, nrep_cons_one h1, ih]
        omega
    · rw [npairs_cons_out hz, nrep_cons_out hz, ih, Multiset.toFinset_cons,
        Finset.card_insert_of_notMem (by simpa using hz), t3e_choose_succ]
      omega

theorem nrep_le {γ : Type*} [DecidableEq γ] (W : Multiset γ) : nrep W ≤ W.toFinset.card :=
  Finset.card_filter_le _ _

theorem nodup_of_nrep {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : nrep W = 0) : W.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro u
  by_contra hu
  push Not at hu
  have : u ∈ W.toFinset.filter (fun u => 2 ≤ W.count u) := by
    simp only [Finset.mem_filter, Multiset.mem_toFinset]
    exact ⟨Multiset.count_pos.mp (by omega), by omega⟩
  unfold nrep at h
  rw [Finset.card_eq_zero] at h
  rw [h] at this
  exact Finset.notMem_empty _ this

/-- **`y` has three block values, with as many repeated values as `x`.** -/
theorem t3e_y3 (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (h3 : x.blocks.toFinset.card = 3) (hk : 5 ≤ x.blocks.card) :
    y.blocks.toFinset.card = 3 ∧ nrep y.blocks = nrep x.blocks := by
  have hnp := t3d_np_eq x y Φ
  obtain ⟨-, hcard⟩ := card_le_of_ici_iso x y Φ (by omega)
  have hndx : ¬ x.blocks.Nodup := by
    intro h; rw [Multiset.toFinset_card_of_nodup h] at h3; omega
  have h4 := t3c_np_ge4 (show 3 ≤ x.blocks.toFinset.card by omega) hndx
  rw [np_formula x.blocks, h3] at hnp h4
  rw [np_formula y.blocks] at hnp
  have lx := nrep_le x.blocks
  have ly := nrep_le y.blocks
  rw [h3] at lx
  have c3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [c3] at hnp h4
  set n := y.blocks.toFinset.card with hn
  rcases Nat.lt_or_ge n 3 with h | h
  · have : n.choose 2 ≤ 1 := by
      interval_cases n <;> decide
    omega
  rcases Nat.lt_or_ge n 4 with h' | h'
  · have : n = 3 := by omega
    rw [this, c3] at hnp
    exact ⟨this, by omega⟩
  rcases Nat.lt_or_ge n 5 with h'' | h''
  · exfalso
    have e4 : n = 4 := by omega
    rw [e4] at hnp
    have : (4 : ℕ).choose 2 = 6 := by decide
    rw [this] at hnp
    have hy0 : nrep y.blocks = 0 := by omega
    have := Multiset.toFinset_card_of_nodup (nodup_of_nrep hy0)
    omega
  · exfalso
    have := Nat.choose_le_choose 2 h''
    have : (5 : ℕ).choose 2 = 10 := by decide
    omega


theorem t3e_four {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : W.toFinset.card = 3)
    {u v w r : γ} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W) (hr : r ∈ W) (uv : u ≠ v) (uw : u ≠ w)
    (ur : u ≠ r) (vw : v ≠ w) (vr : v ≠ r) (wr : w ≠ r) : False := by
  have := t3c_four_le hu hv hw hr uv uw ur vw vr wr
  omega

theorem nrep_ge2 {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u v : γ} (h : u ≠ v)
    (hu : 2 ≤ W.count u) (hv : 2 ≤ W.count v) : 2 ≤ nrep W := by
  unfold nrep
  have sub : ({u, v} : Finset γ) ⊆ W.toFinset.filter (fun w => 2 ≤ W.count w) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter, Multiset.mem_toFinset]
    rcases hw with rfl | rfl
    · exact ⟨Multiset.count_pos.mp (by omega), hu⟩
    · exact ⟨Multiset.count_pos.mp (by omega), hv⟩
  have := Finset.card_le_card sub
  rw [Finset.card_pair h] at this
  exact this

theorem nrep_le1 {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u : γ}
    (h : ∀ w, w ≠ u → W.count w ≤ 1) : nrep W ≤ 1 := by
  unfold nrep
  have sub : W.toFinset.filter (fun w => 2 ≤ W.count w) ⊆ {u} := by
    intro w hw
    simp only [Finset.mem_filter] at hw
    by_contra hwu
    have := h w (by simpa using hwu)
    omega
  exact (Finset.card_le_card sub).trans (by simp)

theorem count2_of_le {γ : Type*} [DecidableEq γ] {W R : Multiset γ} {u : γ}
    (h : W = u ::ₘ u ::ₘ R) : 2 ≤ W.count u := by
  rw [h, Multiset.count_cons_self, Multiset.count_cons_self]
  omega

theorem t3e_in3 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : W.toFinset.card = 3)
    {u v w r : γ} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W) (hr : r ∈ W) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) : r = u ∨ r = v ∨ r = w := by
  by_contra h
  push_neg at h
  exact t3e_four h3 hu hv hw hr uv uw (Ne.symm h.1) vw (Ne.symm h.2.1) (Ne.symm h.2.2)

theorem t3e_two {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : W.toFinset.card = 3)
    {u v : γ} (h : ∀ r ∈ W, r = u ∨ r = v) : False := by
  have sub : W.toFinset ⊆ {u, v} := fun r hr => by
    rcases h r (Multiset.mem_toFinset.mp hr) with e | e <;> simp [e]
  have := (Finset.card_le_card sub).trans Finset.card_le_two
  omega

theorem ne_of_card_lt {γ : Type*} {u v : Multiset γ} (h : Multiset.card u < Multiset.card v) :
    u ≠ v := fun e => by rw [e] at h; exact lt_irrefl _ h

theorem cpos' {γ : Type*} {u : Multiset γ} (h : u ≠ 0) : 0 < Multiset.card u :=
  Multiset.card_pos.mpr h

/-! ### Pigeonholes on atom images -/

section pig

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}

/-- Three atoms of `x` with different pairs going into two classes of `y`. -/
theorem pig_push3 {c1 d1 c2 d2 c3 d3 : Multiset α} {U1 V1 U2 V2 : Multiset β}
    (B1 : AR x y Φ c1 d1 U1 V1 ∨ AR x y Φ c1 d1 U2 V2)
    (B2 : AR x y Φ c2 d2 U1 V1 ∨ AR x y Φ c2 d2 U2 V2)
    (B3 : AR x y Φ c3 d3 U1 V1 ∨ AR x y Φ c3 d3 U2 V2)
    (n12 : ¬ PEq c1 d1 c2 d2) (n13 : ¬ PEq c1 d1 c3 d3) (n23 : ¬ PEq c2 d2 c3 d3) : False := by
  rcases B1 with A1 | A1 <;> rcases B2 with A2 | A2 <;> rcases B3 with A3 | A3 <;>
  first
    | exact n12 (AR.inj' A1 A2)
    | exact n13 (AR.inj' A1 A3)
    | exact n23 (AR.inj' A2 A3)

/-- Three atoms of `y` with different pairs coming from two classes of `x`. -/
theorem pig_pull3 {c1 d1 c2 d2 : Multiset α} {u1 v1 u2 v2 u3 v3 : Multiset β}
    (B1 : AR x y Φ c1 d1 u1 v1 ∨ AR x y Φ c2 d2 u1 v1)
    (B2 : AR x y Φ c1 d1 u2 v2 ∨ AR x y Φ c2 d2 u2 v2)
    (B3 : AR x y Φ c1 d1 u3 v3 ∨ AR x y Φ c2 d2 u3 v3)
    (n12 : ¬ PEq u1 v1 u2 v2) (n13 : ¬ PEq u1 v1 u3 v3) (n23 : ¬ PEq u2 v2 u3 v3) : False := by
  rcases B1 with A1 | A1 <;> rcases B2 with A2 | A2 <;> rcases B3 with A3 | A3 <;>
  first
    | exact n12 (AR.fun' A1 A2)
    | exact n13 (AR.fun' A1 A3)
    | exact n23 (AR.fun' A2 A3)

/-- Four atoms of `y` with different pairs coming from three classes of `x`. -/
theorem pig_pull4 {c1 d1 c2 d2 c3 d3 : Multiset α} {u1 v1 u2 v2 u3 v3 u4 v4 : Multiset β}
    (B1 : AR x y Φ c1 d1 u1 v1 ∨ AR x y Φ c2 d2 u1 v1 ∨ AR x y Φ c3 d3 u1 v1)
    (B2 : AR x y Φ c1 d1 u2 v2 ∨ AR x y Φ c2 d2 u2 v2 ∨ AR x y Φ c3 d3 u2 v2)
    (B3 : AR x y Φ c1 d1 u3 v3 ∨ AR x y Φ c2 d2 u3 v3 ∨ AR x y Φ c3 d3 u3 v3)
    (B4 : AR x y Φ c1 d1 u4 v4 ∨ AR x y Φ c2 d2 u4 v4 ∨ AR x y Φ c3 d3 u4 v4)
    (n12 : ¬ PEq u1 v1 u2 v2) (n13 : ¬ PEq u1 v1 u3 v3) (n14 : ¬ PEq u1 v1 u4 v4)
    (n23 : ¬ PEq u2 v2 u3 v3) (n24 : ¬ PEq u2 v2 u4 v4) (n34 : ¬ PEq u3 v3 u4 v4) : False := by
  rcases B1 with A1 | A1 | A1 <;> rcases B2 with A2 | A2 | A2 <;>
    rcases B3 with A3 | A3 | A3 <;> rcases B4 with A4 | A4 | A4 <;>
  first
    | exact n12 (AR.fun' A1 A2)
    | exact n13 (AR.fun' A1 A3)
    | exact n14 (AR.fun' A1 A4)
    | exact n23 (AR.fun' A2 A3)
    | exact n24 (AR.fun' A2 A4)
    | exact n34 (AR.fun' A3 A4)

end pig

theorem peq_ne {γ : Type*} {a b c d : Multiset γ} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    ¬ PEq a b c d := by
  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
  · rcases h1 with h | h
    · exact h e1
    · exact h e2
  · rcases h2 with h | h
    · exact h e1
    · exact h e2

/-- A value that occurs once and is not a sum of two values survives only if it is not touched:
if an atom below `M` contains it, `M` does not contain it. -/
theorem pb_keep {γ : Type*} [DecidableEq γ] {W M : Multiset (Multiset γ)} {g k T : Multiset γ}
    (h : PB W M g k) (hg : g = T ∨ k = T) (h0 : ∀ u ∈ W, u ≠ 0) (h1 : W.count T = 1)
    (hsum : ∀ u ∈ W, ∀ v ∈ W, u + v ≠ T) : M.count T = 0 := by
  obtain ⟨X', hW, c, d, R, e1, e2⟩ := h
  have hg0 : g ≠ 0 := h0 g (by rw [hW]; simp)
  have hk0 : k ≠ 0 := h0 k (by rw [hW]; simp)
  have cgk : Multiset.card T < Multiset.card (g + k) := by
    rw [Multiset.card_add]
    rcases hg with rfl | rfl
    · have := cpos' hk0; omega
    · have := cpos' hg0; omega
  have hX0 : X'.count T = 0 := by
    rw [hW, Multiset.count_cons, Multiset.count_cons] at h1
    rcases hg with rfl | rfl <;> split_ifs at h1 <;> first | omega | (exfalso; tauto)
  have hgkT : g + k ≠ T := fun e => by rw [e] at cgk; exact lt_irrefl _ cgk
  have hcnt : ((g + k) ::ₘ X').count T = 0 := by
    rw [Multiset.count_cons_of_ne hgkT.symm]; exact hX0
  have hc : c ∈ (g + k) ::ₘ X' := by rw [e1]; simp
  have hd : d ∈ (g + k) ::ₘ X' := by rw [e1]; simp
  have inW : ∀ {u}, u ∈ X' → u ∈ W := fun hu => by
    rw [hW]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hu)
  have hcd : c + d ≠ T := by
    intro e
    have ce := congrArg Multiset.card e
    rw [Multiset.card_add] at ce
    rcases Multiset.mem_cons.mp hc with hc | hc
    · rw [hc] at ce; omega
    rcases Multiset.mem_cons.mp hd with hd | hd
    · rw [hd] at ce; omega
    exact hsum c (inW hc) d (inW hd) e
  rw [e1, Multiset.count_cons, Multiset.count_cons] at hcnt
  rw [e2, Multiset.count_cons_of_ne hcd.symm]
  omega

namespace GS

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (G : GS x y Φ)

/-- `relH` for three different values of `W_α`. -/
theorem relD (hR : G.RelW) {u v w : Multiset α} (hu : u ∈ (G.a + G.b) ::ₘ G.X)
    (hv : v ∈ (G.a + G.b) ::ₘ G.X) (hw : w ∈ (G.a + G.b) ::ₘ G.X) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) (h : G.π w = G.π u + G.π v) : w = u + v := by
  obtain ⟨R, hRd⟩ := decomp2 hu hv uv
  have hwR : w ∈ R := by
    rw [hRd] at hw
    rcases Multiset.mem_cons.mp hw with e | hw
    · exact absurd e.symm uw
    rcases Multiset.mem_cons.mp hw with e | hw
    · exact absurd e.symm vw
    · exact hw
  exact (hR hRd hwR).mpr h

section step1

variable (hne : G.π (G.a + G.b) ≠ G.p + G.q) {x0 : Multiset α} {Z : Multiset (Multiset α)}
  (hZ : G.X = x0 ::ₘ Z) (hx0e : G.π x0 = G.p + G.q)

include hZ hx0e in
theorem s1_Y : G.Y = G.π (G.a + G.b) ::ₘ Z.map G.π := by
  have := G.hπ
  rw [hZ, Multiset.map_cons, Multiset.map_cons, hx0e,
    Multiset.cons_swap (G.π (G.a + G.b)) (G.p + G.q), Multiset.cons_inj_right] at this
  exact this.symm

include hZ hx0e in
theorem s1_y : y.blocks = G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ Z.map G.π := by
  rw [G.hy, G.s1_Y hZ hx0e]

include hne hZ hx0e in
/-- Below `z(t, x0) = T(a, b, x0)` with `p = q`: the three atoms `{a,b}, {a,x0}, {b,x0}` go into
the classes `{p, p}` and `{p, y0}` (or `{p+p, y0}` when `p = y0`). -/
theorem s1_tc (hx0a : x0 ≠ G.a) (hx0b : x0 ≠ G.b) (hpq : G.p = G.q)
    (hcl : G.p = G.π (G.a + G.b) ∨
      (G.p + G.p ∉ Z.map G.π ∧ G.p + G.π (G.a + G.b) ∉ Z.map G.π)) : False := by
  obtain ⟨z, hz, hz'⟩ := G.page_T hZ
  have hxz : x.blocks = G.a ::ₘ G.b ::ₘ x0 ::ₘ Z := by rw [G.hx, hZ]
  have hy := G.s1_y hZ hx0e
  have hz2 : (Φ z).1.blocks = (G.p + G.q + G.π (G.a + G.b)) ::ₘ Z.map G.π := by
    rw [hz', hx0e, add_comm]
  obtain ⟨-, pa, pb⟩ := tf_pb hxz hz
  obtain ⟨g1, k1, A1⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ x0 ::ₘ G.b ::ₘ Z by
    rw [hxz, Multiset.cons_swap G.b x0])
  obtain ⟨g2, k2, A2⟩ := ar_ex x y Φ (show x.blocks = G.b ::ₘ x0 ::ₘ G.a ::ₘ Z by
    rw [hxz, Multiset.cons_swap G.a G.b, Multiset.cons_swap G.a x0])
  set y0 := G.π (G.a + G.b) with hy0
  set P := G.p with hP
  have cls : ∀ {c d : Multiset α} {g k : Multiset β}, AR x y Φ c d g k →
      PB y.blocks (Φ z).1.blocks g k →
      AR x y Φ c d P P ∨ AR x y Φ c d (if P = y0 then P + P else P) y0 := by
    intro c d g k A pb
    rw [← hpq] at hy hz2
    rcases belowT y.blocks_ne_zero hy hz2 pb with e | e | e | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
    · exact Or.inl (A.of_peq e)
    · by_cases h : P = y0
      · left; rw [← h] at e; exact A.of_peq e
      · right; rw [if_neg h]; exact A.of_peq e
    · by_cases h : P = y0
      · left; rw [← h] at e; exact A.of_peq e
      · right; rw [if_neg h]; exact A.of_peq e
    · rcases hcl with h | h
      · right; rw [if_pos h]; rw [← h] at e ⊢; exact A.of_peq e
      · exact absurd m h.1
    · rcases hcl with h | h
      · right; rw [if_pos h]; rw [← h] at e ⊢; exact A.of_peq e
      · exact absurd m h.2
    · rcases hcl with h | h
      · right; rw [if_pos h]; rw [← h] at e ⊢; exact A.of_peq e
      · exact absurd m h.2
  have Aab : AR x y Φ G.a G.b P P := by have := G.ar_ab; rw [← hpq] at this; exact this
  exact pig_push3 (Or.inl Aab) (cls A1 (push_pb x y Φ pa A1)) (cls A2 (push_pb x y Φ pb A2))
    (peq_ne (Or.inr (Ne.symm hx0b)) (Or.inl (Ne.symm hx0a)))
    (peq_ne (Or.inl G.hab) (Or.inl (Ne.symm hx0a)))
    (peq_ne (Or.inl G.hab) (Or.inl (Ne.symm hx0a)))

include hne in
/-- **R4 with `a` repeated in `X`**: below `z(a,a) = P(ab|aa)`, `y` has only the class `{A, A}`. -/
theorem s1_aa {x0 : Multiset α} (hx0X : x0 ∈ G.X) (hx0e : G.π x0 = G.p + G.q) (hx0a : x0 ≠ G.a)
    {W : Multiset (Multiset α)} (hW : G.X = G.a ::ₘ G.a ::ₘ W) (hp : G.p = G.π G.a)
    (hq : G.q = G.π G.a) : False := by
  have hx0W : x0 ∈ W := by
    rw [hW] at hx0X
    rcases Multiset.mem_cons.mp hx0X with e | h
    · exact absurd e hx0a
    rcases Multiset.mem_cons.mp h with e | h
    · exact absurd e hx0a
    · exact h
  obtain ⟨W', rfl⟩ := Multiset.exists_cons_of_mem hx0W
  have hZ : G.X = x0 ::ₘ (G.a ::ₘ G.a ::ₘ W') := by rw [hW]; t3eperm
  have hy := G.s1_y hZ hx0e
  obtain ⟨z, hz, hz'⟩ := G.page_P hW
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hy2 : y.blocks = G.π G.a ::ₘ G.π G.a ::ₘ G.p ::ₘ G.q ::ₘ
      (G.π (G.a + G.b) ::ₘ W'.map G.π) := by
    rw [hy, Multiset.map_cons, Multiset.map_cons]; t3eperm
  have hz2 : (Φ z).1.blocks = (G.π G.a + G.π G.a) ::ₘ (G.p + G.q) ::ₘ
      (G.π (G.a + G.b) ::ₘ W'.map G.π) := by
    rw [hz', Multiset.map_cons, hx0e]; t3eperm
  have nA : G.π G.a ≠ G.π G.a + G.π G.a := fun e => GS.ne_self_add hA0 e.symm
  have B := fun {g k : Multiset β} (P : PB y.blocks (Φ z).1.blocks g k) =>
    belowP y.blocks_ne_zero hy2 hz2 (by rw [hp]; exact nA) (by rw [hq]; exact nA)
      (by rw [hp, hq]; exact nA) (by rw [hp, hq]; exact nA) P
  have pab : PB x.blocks z.1.blocks G.a G.a :=
    (pbP (show x.blocks = G.a ::ₘ G.a ::ₘ G.a ::ₘ G.b ::ₘ (x0 ::ₘ W') by rw [G.hx, hW]; t3eperm)
      (show z.1.blocks = (G.a + G.a) ::ₘ (G.a + G.b) ::ₘ (x0 ::ₘ W') from hz)).1
  obtain ⟨g, k, A⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ G.a ::ₘ (G.a ::ₘ G.b ::ₘ x0 ::ₘ W') by
    rw [G.hx, hW]; t3eperm)
  have Aab : AR x y Φ G.a G.b (G.π G.a) (G.π G.a) := by
    have := G.ar_ab; rw [hp, hq] at this; exact this
  have e : PEq g k (G.π G.a) (G.π G.a) := by
    rcases B (push_pb x y Φ pab A) with e | e
    · exact e
    · rw [hp, hq] at e; exact e
  rcases AR.inj' (A.of_peq e) Aab with ⟨-, h⟩ | ⟨h, -⟩
  · exact G.hab h
  · exact G.hab h

include hne in
/-- **R2**: `x0 = a`, `X = a :: c^l` (`l ≥ 2`), `p = q = π t + π c`; below `z(t,c) = T(a,b,c)`, four
atoms of `y` come from three atoms of `x`. -/
theorem s1_R2 {c : Multiset α} {Z1 : Multiset (Multiset α)}
    (hX : G.X = G.a ::ₘ c ::ₘ Z1) (hca : c ≠ G.a) (hXac : ∀ w ∈ G.X, w = G.a ∨ w = c)
    (hbX : G.b ∉ G.X) (hbca : G.b + c ≠ G.a) (hx0e : G.π G.a = G.p + G.q)
    (hp : G.p = G.π (G.a + G.b) + G.π c) (hq : G.q = G.π (G.a + G.b) + G.π c) : False := by
  have hcX : c ∈ G.X := by rw [hX]; simp
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hcX)
  have hy := G.s1_y hX hx0e
  have hX2 : G.X = c ::ₘ (G.a ::ₘ Z1) := by rw [hX, Multiset.cons_swap]
  obtain ⟨z, hz, hz'⟩ := G.page_T hX2
  have hC0 : G.π c ≠ 0 := y.blocks_ne_zero _ (by
    rw [hy]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _)))))
  have hy00 : G.π (G.a + G.b) ≠ 0 := y.blocks_ne_zero _ (by
    rw [hy]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  set y0 := G.π (G.a + G.b) with hy0d
  set C := G.π c with hCd
  set P := G.p with hPd
  have hPy : P ≠ y0 := by rw [hp]; exact GS.ne_self_add hC0
  have hPC : P ≠ C := by rw [hp, add_comm]; exact GS.ne_self_add hy00
  have hyC : y0 ≠ C := fun e => G.inj_t hcX e.symm
  have hz2 : (Φ z).1.blocks = (y0 + C) ::ₘ (P + P) ::ₘ Z1.map G.π := by
    rw [hz', Multiset.map_cons, hx0e, hq, hp]
  -- the four atoms of `y`
  have hyA : y.blocks = y0 ::ₘ C ::ₘ P ::ₘ P ::ₘ Z1.map G.π := by
    rw [hy, Multiset.map_cons, show G.q = P from hq.trans hp.symm]; t3eperm
  obtain ⟨Y1, Y2⟩ := pbP hyA hz2
  have hyB : y.blocks = P ::ₘ y0 ::ₘ C ::ₘ (P ::ₘ Z1.map G.π) := by rw [hyA]; t3eperm
  have hzB : (Φ z).1.blocks = (P + y0 + C) ::ₘ (P ::ₘ Z1.map G.π) := by
    rw [hz2, add_assoc, ← hp]; t3eperm
  obtain ⟨Y3, Y4, -⟩ := tf_pb hyB hzB
  -- the three atoms of `x`
  have hxz : x.blocks = G.a ::ₘ G.b ::ₘ c ::ₘ (G.a ::ₘ Z1) := by rw [G.hx, hX2]
  have back : ∀ {u v : Multiset β}, PB y.blocks (Φ z).1.blocks u v →
      AR x y Φ G.a G.b u v ∨ AR x y Φ G.a c u v ∨ AR x y Φ G.b c u v := by
    intro u v P'
    obtain ⟨g, k, A, pb⟩ := pull_pb x y Φ P'
    have inZ : ∀ w ∈ G.a ::ₘ Z1, w = G.a ∨ w = c := fun w hw => hXac w (by rw [hX2]; simp [hw])
    rcases belowT x.blocks_ne_zero hxz hz pb with e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · exact Or.inl (A.of_peql e)
    · exact Or.inr (Or.inl (A.of_peql e))
    · exact Or.inr (Or.inr (A.of_peql e))
    · exact absurd (by rw [hX2]; exact Multiset.mem_cons_of_mem m) G.htX
    · exfalso
      rcases inZ _ m with h | h
      · exact GS.ne_self_add (G.nz hcX) h
      · rw [add_comm] at h; exact GS.ne_self_add G.a0 h
    · exfalso
      rcases inZ _ m with h | h
      · exact hbca h
      · rw [add_comm] at h; exact GS.ne_self_add G.b0 h
  exact pig_pull4 (back Y2) (back Y1) (back Y3) (back Y4)
    (peq_ne (Or.inl hPy) (Or.inl hPC)) (peq_ne (Or.inr hPy) (Or.inl hPy))
    (peq_ne (Or.inr hPC) (Or.inl hPC)) (peq_ne (Or.inl hPy.symm) (Or.inr hPC.symm))
    (peq_ne (Or.inl hPy.symm) (Or.inl hyC)) (peq_ne (Or.inr hyC) (Or.inl hPC))

include hne in
/-- **R1**: `x0 = a`, `X = a :: c^l` (`l ≥ 2`), `{p, q} = {π t + π c, π t}`. -/
theorem s1_R1 (hR : G.RelW) {c : Multiset α} {Z1 : Multiset (Multiset α)}
    (hX : G.X = G.a ::ₘ c ::ₘ c ::ₘ Z1) (hZ1 : ∀ w ∈ Z1, w = c) (hca : c ≠ G.a)
    (hx0e : G.π G.a = G.p + G.q)
    (hpq : PEq G.p G.q (G.π (G.a + G.b) + G.π c) (G.π (G.a + G.b))) : False := by
  have hcX : c ∈ G.X := by rw [hX]; simp
  have haX : G.a ∈ G.X := by rw [hX]; simp
  have hc0 := G.nz hcX
  have hy := G.s1_y hX hx0e
  have hC0 : G.π c ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hT0 : G.π (G.a + G.b) ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hPT : G.π (G.a + G.b) + G.π c ≠ G.π (G.a + G.b) := GS.ne_self_add hC0
  have hTC : G.π (G.a + G.b) ≠ G.π c := fun e => G.inj_t hcX e.symm
  have Aab : AR x y Φ G.a G.b (G.π (G.a + G.b) + G.π c) (G.π (G.a + G.b)) := G.ar_ab.of_peq hpq
  have Sv : G.π G.a = G.π (G.a + G.b) + G.π c + G.π (G.a + G.b) := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx0e, h1, h2]
    · rw [hx0e, h1, h2, add_comm]
  have hZm : ∀ r ∈ (c ::ₘ c ::ₘ Z1).map G.π, r = G.π c := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
    simp only [Multiset.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · rfl
    · rfl
    · rw [hZ1 w hw]
  have hyT : y.blocks = (G.π (G.a + G.b) + G.π c) ::ₘ G.π (G.a + G.b) ::ₘ G.π (G.a + G.b) ::ₘ
      (c ::ₘ c ::ₘ Z1).map G.π := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hy, h1, h2]
    · rw [hy, h1, h2]; t3eperm
  -- Rule X unless `b = a + c`
  by_cases hbac : G.b = G.a + c
  swap
  · have hpqne : G.p ≠ G.q := by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hPT
      · exact hPT.symm
    have s3 : G.a ≠ G.a + c := fun e => GS.ne_self_add hc0 e.symm
    have L := G.lx hX hx0e hpqne s3 hbac
    have hC : G.π c = G.π (G.a + G.b) + G.π c ∨ G.π c = G.π (G.a + G.b) := by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at L
      · exact L
      · exact L.symm
    rcases hC with e | e
    · rw [add_comm] at e; exact GS.ne_self_add hT0 e.symm
    · exact hTC e.symm
  -- `b = a + c`: the triangle `T(a, b, a)`
  have hXa : G.X = G.a ::ₘ (c ::ₘ c ::ₘ Z1) := hX
  obtain ⟨z2, hz2, hz2'⟩ := G.page_T hXa
  have hxT : x.blocks = G.a ::ₘ G.b ::ₘ G.a ::ₘ (c ::ₘ c ::ₘ Z1) := by rw [G.hx, hX]
  have hzT : (Φ z2).1.blocks = ((G.π (G.a + G.b) + G.π c) + G.π (G.a + G.b) + G.π (G.a + G.b)) ::ₘ
      (c ::ₘ c ::ₘ Z1).map G.π := by
    rw [hz2', Sv, add_comm (G.π (G.a + G.b))]
  have mT : ∀ {u : Multiset β}, u ∈ (c ::ₘ c ::ₘ Z1).map G.π → u = G.π c := fun h => hZm _ h
  by_cases hC2 : G.π c = G.π (G.a + G.b) + G.π (G.a + G.b)
  · -- `C = 2 y0`: then `a = c + c`, and four atoms of `y` vs two of `x` below `T(a,b,a)`
    have hac2 : G.a = c + c := by
      have dec : (G.a + G.b) ::ₘ G.X = c ::ₘ c ::ₘ ((G.a + G.b) ::ₘ G.a ::ₘ Z1) := by
        rw [hX]; t3eperm
      refine (hR dec (by simp)).mpr ?_
      rw [Sv, hC2]; abel
    have hx2 : x.blocks = G.a ::ₘ G.b ::ₘ G.a ::ₘ (c ::ₘ c ::ₘ Z1) := hxT
    have back : ∀ {u v : Multiset β}, PB y.blocks (Φ z2).1.blocks u v →
        AR x y Φ G.a G.b u v ∨ AR x y Φ G.a G.a u v := by
      intro u v P'
      obtain ⟨g, k, A, pb⟩ := pull_pb x y Φ P'
      have inR : ∀ {w}, w ∈ c ::ₘ c ::ₘ Z1 → w = c := fun {w} hw => by
        simp only [Multiset.mem_cons] at hw
        rcases hw with h | h | h
        · exact h
        · exact h
        · exact hZ1 w h
      rcases belowT x.blocks_ne_zero hx2 hz2 pb with e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
      · exact Or.inl (A.of_peql e)
      · exact Or.inr (A.of_peql e)
      · exact Or.inl ((A.of_peql e).swl)
      · exact absurd (by rw [hX, ← inR m]; simp) G.htX
      · exfalso
        have e := inR m
        rw [hac2] at e
        have := congrArg Multiset.card e
        simp only [Multiset.card_add] at this
        have := cpos' hc0
        omega
      · exact absurd (by rw [hX, add_comm, ← inR m]; simp) G.htX
    have hyT' : y.blocks = G.π (G.a + G.b) ::ₘ G.π (G.a + G.b) ::ₘ
        (G.π (G.a + G.b) + G.π c) ::ₘ (c ::ₘ c ::ₘ Z1).map G.π := by rw [hyT]; t3eperm
    have hzT' : (Φ z2).1.blocks = (G.π (G.a + G.b) + G.π (G.a + G.b) + (G.π (G.a + G.b) + G.π c)) ::ₘ
        (c ::ₘ c ::ₘ Z1).map G.π := by rw [hzT]; congr 1; abel
    obtain ⟨Y1, -, Y2⟩ := tf_pb hyT hzT
    have Y3 := pbT_ex hyT' hzT' (by rw [← hC2]; simp)
    have hTT : G.π (G.a + G.b) ≠ G.π (G.a + G.b) + G.π (G.a + G.b) := fun e =>
      GS.ne_self_add hT0 e.symm
    exact pig_pull3 (back Y1) (back Y2) (back Y3)
      (peq_ne (Or.inl hPT) (Or.inl hPT)) (peq_ne (Or.inr hPT.symm) (Or.inr hTT))
      (peq_ne (Or.inl hTT) (Or.inl hPT.symm))
  -- `C ≠ 2 y0`: the atom `{a, a}` has no possible image
  obtain ⟨-, paa2, -⟩ := tf_pb hxT hz2
  obtain ⟨g, k, A⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ G.a ::ₘ (G.b ::ₘ c ::ₘ c ::ₘ Z1) by
    rw [G.hx, hX]; t3eperm)
  have e2 : PEq g k (G.π (G.a + G.b) + G.π c) (G.π (G.a + G.b)) ∨
      PEq g k (G.π (G.a + G.b)) (G.π (G.a + G.b)) := by
    rcases belowT y.blocks_ne_zero hyT hzT (push_pb x y Φ paa2 A) with e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · exact Or.inl e
    · exact Or.inl e
    · exact Or.inr e
    · exfalso
      have e := mT m
      have := congrArg Multiset.card e
      simp only [Multiset.card_add] at this
      have := cpos' hT0
      omega
    · exfalso
      have e := mT m
      have := congrArg Multiset.card e
      simp only [Multiset.card_add] at this
      have := cpos' hT0
      omega
    · exact absurd (mT m).symm hC2
  -- the two-pair element `P(ab | ca)`
  have hXc : G.X = c ::ₘ G.a ::ₘ (c ::ₘ Z1) := by rw [hX]; t3eperm
  obtain ⟨z1, hz1, hz1'⟩ := G.page_P hXc
  have paa1 : PB x.blocks z1.1.blocks G.a G.a := by
    refine ⟨G.b ::ₘ c ::ₘ c ::ₘ Z1, by rw [G.hx, hX]; t3eperm, G.a + G.a, c, G.b ::ₘ c ::ₘ Z1,
      by t3eperm, ?_⟩
    rw [hz1, hbac, add_comm c G.a, ← add_assoc, Multiset.cons_swap]
  have hyP : y.blocks = (G.π (G.a + G.b) + G.π c) ::ₘ G.π (G.a + G.b) ::ₘ G.π c ::ₘ
      (G.π (G.a + G.b) ::ₘ (c ::ₘ Z1).map G.π) := by
    rw [hyT, Multiset.map_cons]; t3eperm
  have hzP : (Φ z1).1.blocks = ((G.π (G.a + G.b) + G.π c) + G.π (G.a + G.b) + G.π c) ::ₘ
      (G.π (G.a + G.b) ::ₘ (c ::ₘ Z1).map G.π) := by
    rw [hz1', Sv, add_comm (G.π c)]
  have mR : ∀ {u : Multiset β}, u ∈ G.π (G.a + G.b) ::ₘ (c ::ₘ Z1).map G.π →
      u = G.π (G.a + G.b) ∨ u = G.π c := fun {u} h => by
    rcases Multiset.mem_cons.mp h with e | h
    · exact Or.inl e
    · exact Or.inr (hZm u (by rw [Multiset.map_cons]; exact Multiset.mem_cons_of_mem h))
  have e1 : PEq g k (G.π (G.a + G.b) + G.π c) (G.π (G.a + G.b)) ∨
      PEq g k (G.π (G.a + G.b) + G.π c) (G.π c) ∨ PEq g k (G.π (G.a + G.b)) (G.π c) := by
    have cT := cpos' hT0
    have cC := cpos' hC0
    rcases belowT y.blocks_ne_zero hyP hzP (push_pb x y Φ paa1 A) with
      e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    all_goals
      exfalso
      rcases mR m with e | e <;>
      · have := congrArg Multiset.card e
        simp only [Multiset.card_add] at this
        omega
  have kill : ∀ {u v : Multiset β}, PEq g k u v → AR x y Φ G.a G.a u v := fun e => A.of_peq e
  rcases e2 with e2 | e2
  · rcases AR.inj' (kill e2) Aab with ⟨-, h⟩ | ⟨h, -⟩ <;> exact G.hab h
  rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases e1 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
  first
    | exact hPT h1.symm | exact hPT h2.symm | exact hTC h1 | exact hTC h2

include hne in
/-- **R8** (with `N ≠ 2 π a`): `x0 = c`, `X = c :: a^i` (`i ≥ 2`), `{p, q} = {N, π a}`. -/
theorem s1_R8 (hR : G.RelW) {c : Multiset α} {Z2 : Multiset (Multiset α)}
    (hX : G.X = c ::ₘ G.a ::ₘ G.a ::ₘ Z2) (hZ2 : ∀ w ∈ Z2, w = G.a) (hca : c ≠ G.a)
    (hbX : G.b ∉ G.X) (hx0e : G.π c = G.p + G.q) {N : Multiset β}
    (hpq : PEq G.p G.q N (G.π G.a)) (hN2 : N ≠ G.π G.a + G.π G.a) : False := by
  have hcX : c ∈ G.X := by rw [hX]; simp
  have haX : G.a ∈ G.X := by rw [hX]; simp
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hcX)
  have hy := G.s1_y hX hx0e
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hT0 : G.π (G.a + G.b) ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hN0 : N ≠ 0 := by
    rcases hpq with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [← h1]; exact G.p0
    · rw [← h2]; exact G.q0
  have Aab : AR x y Φ G.a G.b N (G.π G.a) := G.ar_ab.of_peq hpq
  have hCv : G.π c = N + G.π G.a := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx0e, h1, h2]
    · rw [hx0e, h1, h2, add_comm]
  have hTc : G.π (G.a + G.b) ≠ N + G.π G.a := fun e => G.inj_t hcX (hCv.trans e.symm)
  have hT2 : G.π (G.a + G.b) ≠ G.π G.a + G.π G.a := fun e => by
    have dec : (G.a + G.b) ::ₘ G.X = G.a ::ₘ G.a ::ₘ ((G.a + G.b) ::ₘ c ::ₘ Z2) := by
      rw [hX]; t3eperm
    have := (hR dec (by simp)).mpr e
    exact G.hab (add_left_cancel this).symm
  have mZ : ∀ {u : Multiset β}, u ∈ Z2.map G.π → u = G.π G.a := fun {u} h => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp h
    rw [hZ2 w hw]
  have cardne : ∀ {u v : Multiset β}, v ≠ 0 → u + v ≠ u := fun h => GS.ne_self_add h
  -- `P(ab | ac)`: the atom `{a, c}` goes to `{A, A}`
  obtain ⟨z1, hz1, hz1'⟩ := G.page_P (show G.X = G.a ::ₘ c ::ₘ (G.a ::ₘ Z2) by rw [hX]; t3eperm)
  have pac : PB x.blocks z1.1.blocks G.a c :=
    (pbP (show x.blocks = G.a ::ₘ c ::ₘ G.a ::ₘ G.b ::ₘ (G.a ::ₘ Z2) by rw [G.hx, hX]; t3eperm)
      (show z1.1.blocks = (G.a + c) ::ₘ (G.a + G.b) ::ₘ (G.a ::ₘ Z2) from hz1)).1
  obtain ⟨g, k, Ac⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ c ::ₘ (G.b ::ₘ G.a ::ₘ G.a ::ₘ Z2) by
    rw [G.hx, hX]; t3eperm)
  have hy1 : y.blocks = N ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ (G.π (G.a + G.b) ::ₘ (G.a ::ₘ Z2).map G.π) := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hy, h1, h2, Multiset.map_cons, Multiset.map_cons]; t3eperm
    · rw [hy, h1, h2, Multiset.map_cons, Multiset.map_cons]; t3eperm
  have hz1y : (Φ z1).1.blocks = (N + G.π G.a + G.π G.a) ::ₘ
      (G.π (G.a + G.b) ::ₘ (G.a ::ₘ Z2).map G.π) := by
    rw [hz1', hCv, add_comm (G.π G.a)]
  have mR1 : ∀ {u : Multiset β}, u ∈ G.π (G.a + G.b) ::ₘ (G.a ::ₘ Z2).map G.π →
      u = G.π (G.a + G.b) ∨ u = G.π G.a := fun {u} h => by
    rcases Multiset.mem_cons.mp h with e | h
    · exact Or.inl e
    · rw [Multiset.map_cons] at h
      rcases Multiset.mem_cons.mp h with e | h
      · exact Or.inr e
      · exact Or.inr (mZ h)
  have eAA : PEq g k (G.π G.a) (G.π G.a) := by
    rcases belowT y.blocks_ne_zero hy1 hz1y (push_pb x y Φ pac Ac) with
      e | e | e | ⟨-, m⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · rcases AR.inj' (Ac.of_peq e) Aab with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hcb
      · exact absurd h G.hab
    · rcases AR.inj' (Ac.of_peq e) Aab with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hcb
      · exact absurd h G.hab
    · exact e
    · rcases mR1 m with h | h
      · exact absurd h.symm hTc
      · exact absurd (by rw [add_comm]; exact h) (cardne hN0)
    · rcases mR1 m with h | h
      · exact absurd h.symm hTc
      · exact absurd (by rw [add_comm]; exact h) (cardne hN0)
    · rcases mR1 m with h | h
      · exact absurd h.symm hT2
      · exact absurd h (cardne hA0)
  -- `P(ab | aa)`: the atom `{a, a}` has no free image
  obtain ⟨z2, hz2, hz2'⟩ := G.page_P (show G.X = G.a ::ₘ G.a ::ₘ (c ::ₘ Z2) by rw [hX]; t3eperm)
  have paa : PB x.blocks z2.1.blocks G.a G.a :=
    (pbP (show x.blocks = G.a ::ₘ G.a ::ₘ G.a ::ₘ G.b ::ₘ (c ::ₘ Z2) by rw [G.hx, hX]; t3eperm)
      (show z2.1.blocks = (G.a + G.a) ::ₘ (G.a + G.b) ::ₘ (c ::ₘ Z2) from hz2)).1
  obtain ⟨g', k', Aa⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ G.a ::ₘ (G.b ::ₘ c ::ₘ G.a ::ₘ Z2) by
    rw [G.hx, hX]; t3eperm)
  have hy2 : y.blocks = G.π G.a ::ₘ G.π G.a ::ₘ N ::ₘ G.π G.a ::ₘ
      (G.π (G.a + G.b) ::ₘ Z2.map G.π) := by
    rw [hy1, Multiset.map_cons]; t3eperm
  have hz2y : (Φ z2).1.blocks = (G.π G.a + G.π G.a) ::ₘ (N + G.π G.a) ::ₘ
      (G.π (G.a + G.b) ::ₘ Z2.map G.π) := by
    rw [hz2', Multiset.map_cons, hCv]; t3eperm
  have nA : G.π G.a ≠ N + G.π G.a := fun e => cardne hN0 (by rw [add_comm] at e; exact e.symm)
  rcases belowP y.blocks_ne_zero hy2 hz2y hN2 (fun e => cardne hA0 e.symm) nA nA
      (push_pb x y Φ paa Aa) with e | e
  · rcases AR.inj' (Aa.of_peq e) (Ac.of_peq eAA) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hca h.symm
    · exact hca h.symm
  · rcases AR.inj' (Aa.of_peq e) Aab with ⟨-, h⟩ | ⟨h, -⟩
    · exact G.hab h
    · exact G.hab h

include hne in
/-- **R4a** (with `b ≠ c + c`): `x0 = c`, `X = c :: a :: c^(l-1)`, `p = q = π a`. -/
theorem s1_R4a (hR : G.RelW) (hnr : nrep y.blocks = nrep x.blocks) {c : Multiset α}
    {Zc : Multiset (Multiset α)} (hX : G.X = c ::ₘ G.a ::ₘ c ::ₘ Zc) (hZc : ∀ w ∈ Zc, w = c)
    (hca : c ≠ G.a) (hx0e : G.π c = G.p + G.q) (hp : G.p = G.π G.a) (hq : G.q = G.π G.a)
    (hb2 : G.b ≠ c + c) : False := by
  have hcX : c ∈ G.X := by rw [hX]; simp
  have haX : G.a ∈ G.X := by rw [hX]; simp
  have hy := G.s1_y hX hx0e
  rw [hp, hq] at hy
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hC : G.π c = G.π G.a + G.π G.a := by rw [hx0e, hp, hq]
  have hAC : G.π G.a ≠ G.π c := by rw [hC]; exact fun e => GS.ne_self_add hA0 e.symm
  have hTC : G.π (G.a + G.b) ≠ G.π c := fun e => G.inj_t hcX e.symm
  have hTA : G.π (G.a + G.b) ≠ G.π G.a := fun e => G.inj_t haX e.symm
  by_cases hZ0 : Zc = 0
  · -- `l = 2`: `ℓ(x) = 2 > 1 ≥ ℓ(y)`
    subst hZ0
    have hx2 : 2 ≤ nrep x.blocks := by
      apply nrep_ge2 hca.symm
      · exact count2_of_le (R := G.b ::ₘ c ::ₘ c ::ₘ 0) (by rw [G.hx, hX]; t3eperm)
      · exact count2_of_le (R := G.a ::ₘ G.b ::ₘ G.a ::ₘ 0) (by rw [G.hx, hX]; t3eperm)
    have hy1 : nrep y.blocks ≤ 1 := by
      apply nrep_le1 (u := G.π G.a)
      intro w hw
      rw [hy]
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.count_cons, Multiset.count_zero,
        if_neg hw]
      split_ifs with h1 h2 <;>
        first
          | omega
          | exact absurd (h1.symm.trans h2) hTC
          | exact absurd (h1.symm.trans h2) hTC.symm
          | exact absurd (h2.symm.trans h1) hTC
          | exact absurd (h2.symm.trans h1) hTC.symm
    omega
  obtain ⟨c', hc'm⟩ := Multiset.exists_mem_of_ne_zero hZ0
  obtain ⟨Z3, hZ3⟩ := Multiset.exists_cons_of_mem hc'm
  have hc' : c' = c := hZc c' (by rw [hZ3]; simp)
  rw [hc'] at hZ3
  rw [hZ3] at hX hy
  -- `P(ab | cc)`
  obtain ⟨z, hz, hz'⟩ := G.page_P (show G.X = c ::ₘ c ::ₘ (G.a ::ₘ c ::ₘ Z3) by rw [hX]; t3eperm)
  have hyT : y.blocks = G.π G.a ::ₘ G.π c ::ₘ G.π G.a ::ₘ
      (G.π G.a ::ₘ G.π (G.a + G.b) ::ₘ G.π c ::ₘ Z3.map G.π) := by
    rw [hy, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons]; t3eperm
  have hzT : (Φ z).1.blocks = (G.π G.a + G.π c + G.π G.a) ::ₘ
      (G.π G.a ::ₘ G.π (G.a + G.b) ::ₘ G.π c ::ₘ Z3.map G.π) := by
    rw [hz', Multiset.map_cons, Multiset.map_cons]
    have : G.π c + G.π c = G.π G.a + G.π c + G.π G.a := by
      rw [hC]; abel
    rw [this]; t3eperm
  obtain ⟨Y1, Y2, -⟩ := tf_pb hyT hzT
  have Y3 : PB y.blocks (Φ z).1.blocks (G.π c) (G.π c) :=
    (pbP (show y.blocks = G.π c ::ₘ G.π c ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ
        (G.π G.a ::ₘ G.π (G.a + G.b) ::ₘ Z3.map G.π) by rw [hyT]; t3eperm)
      (show (Φ z).1.blocks = (G.π c + G.π c) ::ₘ (G.π G.a + G.π G.a) ::ₘ
        (G.π G.a ::ₘ G.π (G.a + G.b) ::ₘ Z3.map G.π) by
          rw [hz', Multiset.map_cons, Multiset.map_cons, ← hC]; t3eperm)).1
  have hxP : x.blocks = c ::ₘ c ::ₘ G.a ::ₘ G.b ::ₘ (G.a ::ₘ c ::ₘ Z3) := by rw [G.hx, hX]; t3eperm
  have hzP : z.1.blocks = (c + c) ::ₘ (G.a + G.b) ::ₘ (G.a ::ₘ c ::ₘ Z3) := hz
  have s1 : G.a ≠ c + c := fun e => by
    have dec : (G.a + G.b) ::ₘ G.X = c ::ₘ c ::ₘ ((G.a + G.b) ::ₘ G.a ::ₘ c ::ₘ Z3) := by
      rw [hX]; t3eperm
    have h := (hR dec (by simp)).mp e
    rw [hC] at h
    have := congrArg Multiset.card h
    simp only [Multiset.card_add] at this
    have := cpos' hA0
    omega
  have s3 : c ≠ G.a + G.b := G.ne_t hcX
  have back : ∀ {u v : Multiset β}, PB y.blocks (Φ z).1.blocks u v →
      AR x y Φ c c u v ∨ AR x y Φ G.a G.b u v := by
    intro u v P'
    obtain ⟨g, k, A, pb⟩ := pull_pb x y Φ P'
    rcases belowP x.blocks_ne_zero hxP hzP s1 hb2 s3 s3 pb with e | e
    · exact Or.inl (A.of_peql e)
    · exact Or.inr (A.of_peql e)
  exact pig_pull3 (back Y1) (back Y2) (back Y3)
    (peq_ne (Or.inr hAC.symm) (Or.inr hAC.symm)) (peq_ne (Or.inl hAC) (Or.inl hAC))
    (peq_ne (Or.inl hAC) (Or.inl hAC))

include hne in
/-- **R8** with `N = π a + π a`: the atom `{a, a}` goes to `{π t, π a}` (below `T(a,b,a)`), but
`π t` is untouched below the image of `P(ab | aa)`. -/
theorem s1_R8b (hR : G.RelW) {c : Multiset α} {Z2 : Multiset (Multiset α)}
    (hX : G.X = c ::ₘ G.a ::ₘ G.a ::ₘ Z2) (hZ2 : ∀ w ∈ Z2, w = G.a) (hca : c ≠ G.a)
    (hbX : G.b ∉ G.X) (hx0e : G.π c = G.p + G.q) {N : Multiset β}
    (hpq : PEq G.p G.q N (G.π G.a)) (hN2 : N = G.π G.a + G.π G.a) : False := by
  have hcX : c ∈ G.X := by rw [hX]; simp
  have haX : G.a ∈ G.X := by rw [hX]; simp
  have hcb : c ≠ G.b := fun e => hbX (e ▸ hcX)
  have hy := G.s1_y hX hx0e
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hT0 : G.π (G.a + G.b) ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hN0 : N ≠ 0 := by
    rcases hpq with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [← h1]; exact G.p0
    · rw [← h2]; exact G.q0
  have Aab : AR x y Φ G.a G.b N (G.π G.a) := G.ar_ab.of_peq hpq
  have hCv : G.π c = N + G.π G.a := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx0e, h1, h2]
    · rw [hx0e, h1, h2, add_comm]
  have hTc : G.π (G.a + G.b) ≠ N + G.π G.a := fun e => G.inj_t hcX (hCv.trans e.symm)
  have hTA : G.π (G.a + G.b) ≠ G.π G.a := fun e => G.inj_t haX e.symm
  have hT2 : G.π (G.a + G.b) ≠ G.π G.a + G.π G.a := fun e => by
    have dec : (G.a + G.b) ::ₘ G.X = G.a ::ₘ G.a ::ₘ ((G.a + G.b) ::ₘ c ::ₘ Z2) := by
      rw [hX]; t3eperm
    have := (hR dec (by simp)).mpr e
    exact G.hab (add_left_cancel this).symm
  have hT4 : G.π (G.a + G.b) ≠ N + N := fun e => by
    have dec : (G.a + G.b) ::ₘ G.X = c ::ₘ G.a ::ₘ ((G.a + G.b) ::ₘ G.a ::ₘ Z2) := by
      rw [hX]; t3eperm
    have := (hR (w := G.a + G.b) dec (by simp)).mpr (by rw [e, hCv, hN2]; abel)
    rw [add_comm c] at this
    exact hcb (add_left_cancel this).symm
  have hy1 : y.blocks = G.π (G.a + G.b) ::ₘ (N ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ
      Z2.map G.π) := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hy, h1, h2, Multiset.map_cons, Multiset.map_cons]; t3eperm
    · rw [hy, h1, h2, Multiset.map_cons, Multiset.map_cons]; t3eperm
  have memy : ∀ r ∈ y.blocks, r = G.π (G.a + G.b) ∨ r = G.π G.a ∨ r = N := by
    intro r hr
    rw [hy1] at hr
    simp only [Multiset.mem_cons] at hr
    rcases hr with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp h
      rw [hZ2 w hw]; exact Or.inr (Or.inl rfl)
  have hNT : N ≠ G.π (G.a + G.b) := by rw [hN2]; exact hT2.symm
  have h1 : y.blocks.count (G.π (G.a + G.b)) = 1 := by
    rw [hy1, Multiset.count_cons_self, Multiset.count_eq_zero.mpr]
    intro hm
    simp only [Multiset.mem_cons] at hm
    rcases hm with h | h | h | h | h
    · exact hNT h.symm
    · exact hTA h
    · exact hTA h
    · exact hTA h
    · obtain ⟨w, hw, e'⟩ := Multiset.mem_map.mp h
      rw [hZ2 w hw] at e'; exact hTA e'.symm
  have hsum : ∀ u ∈ y.blocks, ∀ v ∈ y.blocks, u + v ≠ G.π (G.a + G.b) := by
    intro u hu v hv
    have hu0 := y.blocks_ne_zero u hu
    have hv0 := y.blocks_ne_zero v hv
    rcases memy u hu with rfl | rfl | rfl
    · exact GS.ne_self_add hv0
    · rcases memy v hv with rfl | rfl | rfl
      · exact GS.ne_self_add' hu0
      · exact fun e => hT2 e.symm
      · rw [add_comm]; exact fun e => hTc e.symm
    · rcases memy v hv with rfl | rfl | rfl
      · exact GS.ne_self_add' hu0
      · exact fun e => hTc e.symm
      · exact fun e => hT4 e.symm
  -- `T(a, b, a)`
  obtain ⟨z, hz, hz'⟩ := G.page_T (show G.X = G.a ::ₘ (c ::ₘ G.a ::ₘ Z2) by rw [hX]; t3eperm)
  obtain ⟨-, paa, -⟩ := tf_pb (show x.blocks = G.a ::ₘ G.b ::ₘ G.a ::ₘ (c ::ₘ G.a ::ₘ Z2) by
    rw [G.hx, hX]; t3eperm) hz
  obtain ⟨g, k, Aa⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ G.a ::ₘ (G.b ::ₘ c ::ₘ G.a ::ₘ Z2) by
    rw [G.hx, hX]; t3eperm)
  have hyP : y.blocks = G.π (G.a + G.b) ::ₘ G.π G.a ::ₘ N ::ₘ G.π G.a ::ₘ
      (G.π G.a ::ₘ Z2.map G.π) := by rw [hy1]; t3eperm
  have hzP : (Φ z).1.blocks = (G.π (G.a + G.b) + G.π G.a) ::ₘ (N + G.π G.a) ::ₘ
      (G.π G.a ::ₘ Z2.map G.π) := by
    rw [hz', Multiset.map_cons, Multiset.map_cons, hCv]
  have s1 : N ≠ G.π (G.a + G.b) + G.π G.a := fun e => by
    rw [hN2] at e; exact hTA (add_right_cancel e).symm
  have eT : PEq g k (G.π (G.a + G.b)) (G.π G.a) := by
    rcases belowP y.blocks_ne_zero hyP hzP s1 (fun e => GS.ne_self_add' hT0 e.symm) hTc
        (fun e => GS.ne_self_add' hN0 e.symm) (push_pb x y Φ paa Aa) with e | e
    · exact e
    · rcases AR.inj' (Aa.of_peq e) Aab with ⟨-, h⟩ | ⟨h, -⟩ <;> exact absurd h G.hab
  -- `P(ab | aa)`
  obtain ⟨z2, hz2, hz2'⟩ := G.page_P (show G.X = G.a ::ₘ G.a ::ₘ (c ::ₘ Z2) by rw [hX]; t3eperm)
  have paa2 : PB x.blocks z2.1.blocks G.a G.a :=
    (pbP (show x.blocks = G.a ::ₘ G.a ::ₘ G.a ::ₘ G.b ::ₘ (c ::ₘ Z2) by rw [G.hx, hX]; t3eperm)
      (show z2.1.blocks = (G.a + G.a) ::ₘ (G.a + G.b) ::ₘ (c ::ₘ Z2) from hz2)).1
  have hg : g = G.π (G.a + G.b) ∨ k = G.π (G.a + G.b) := by
    rcases eT with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have := pb_keep (push_pb x y Φ paa2 Aa) hg y.blocks_ne_zero h1 hsum
  rw [hz2'] at this
  simp at this

include hne in
/-- **R4a** with `b = c + c`: the atom `{a, c}` goes to a pair containing `π t` (below `T(a,b,c)`),
but `π t` is untouched below the image of `P(ab | cc)`. -/
theorem s1_R4b (hR : G.RelW) {c : Multiset α} {Zc : Multiset (Multiset α)}
    (hX : G.X = c ::ₘ G.a ::ₘ c ::ₘ Zc) (hZc : ∀ w ∈ Zc, w = c)
    (hca : c ≠ G.a) (hx0e : G.π c = G.p + G.q) (hp : G.p = G.π G.a) (hq : G.q = G.π G.a)
    (hb2 : G.b = c + c) : False := by
  have hcX : c ∈ G.X := by rw [hX]; simp
  have haX : G.a ∈ G.X := by rw [hX]; simp
  have hc0 := G.nz hcX
  have hy := G.s1_y hX hx0e
  rw [hp, hq] at hy
  have hA0 : G.π G.a ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hT0 : G.π (G.a + G.b) ≠ 0 := y.blocks_ne_zero _ (by rw [hy]; simp)
  have hC : G.π c = G.π G.a + G.π G.a := by rw [hx0e, hp, hq]
  have hTC : G.π (G.a + G.b) ≠ G.π c := fun e => G.inj_t hcX e.symm
  have hTA : G.π (G.a + G.b) ≠ G.π G.a := fun e => G.inj_t haX e.symm
  have hcb : c ≠ G.b := by rw [hb2]; exact fun e => GS.ne_self_add hc0 e.symm
  have hTAC : G.π (G.a + G.b) ≠ G.π G.a + G.π c := fun e => by
    have dec : (G.a + G.b) ::ₘ G.X = G.a ::ₘ c ::ₘ ((G.a + G.b) ::ₘ c ::ₘ Zc) := by
      rw [hX]; t3eperm
    have := (hR dec (by simp)).mpr e
    exact hcb (add_left_cancel this).symm
  have hTCC : G.π (G.a + G.b) ≠ G.π c + G.π c := fun e => by
    have dec : (G.a + G.b) ::ₘ G.X = c ::ₘ c ::ₘ ((G.a + G.b) ::ₘ G.a ::ₘ Zc) := by
      rw [hX]; t3eperm
    have := (hR dec (by simp)).mpr e
    rw [← hb2] at this
    have := congrArg Multiset.card this
    rw [Multiset.card_add] at this
    have := cpos G.a0
    omega
  have memy : ∀ r ∈ y.blocks, r = G.π (G.a + G.b) ∨ r = G.π G.a ∨ r = G.π c := by
    intro r hr
    rw [hy] at hr
    simp only [Multiset.mem_cons, Multiset.map_cons] at hr
    rcases hr with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp h
      rw [hZc w hw]; exact Or.inr (Or.inr rfl)
  have h1 : y.blocks.count (G.π (G.a + G.b)) = 1 := by
    have hy' : y.blocks = G.π (G.a + G.b) ::ₘ (G.π G.a ::ₘ G.π G.a ::ₘ G.π G.a ::ₘ G.π c ::ₘ
        Zc.map G.π) := by rw [hy, Multiset.map_cons, Multiset.map_cons]; t3eperm
    rw [hy', Multiset.count_cons_self, Multiset.count_eq_zero.mpr]
    intro hm
    simp only [Multiset.mem_cons] at hm
    rcases hm with h | h | h | h | h
    · exact hTA h
    · exact hTA h
    · exact hTA h
    · exact hTC h
    · obtain ⟨w, hw, e'⟩ := Multiset.mem_map.mp h
      rw [hZc w hw] at e'; exact hTC e'.symm
  have hsum : ∀ u ∈ y.blocks, ∀ v ∈ y.blocks, u + v ≠ G.π (G.a + G.b) := by
    intro u hu v hv
    have hu0 := y.blocks_ne_zero u hu
    have hv0 := y.blocks_ne_zero v hv
    rcases memy u hu with rfl | rfl | rfl
    · exact GS.ne_self_add hv0
    · rcases memy v hv with rfl | rfl | rfl
      · exact GS.ne_self_add' hu0
      · rw [← hC]; exact fun e => hTC e.symm
      · exact fun e => hTAC e.symm
    · rcases memy v hv with rfl | rfl | rfl
      · exact GS.ne_self_add' hu0
      · rw [add_comm]; exact fun e => hTAC e.symm
      · exact fun e => hTCC e.symm
  -- `T(a, b, c)`
  obtain ⟨z, hz, hz'⟩ := G.page_T (show G.X = c ::ₘ (G.a ::ₘ c ::ₘ Zc) from hX)
  obtain ⟨-, pac, -⟩ := tf_pb (show x.blocks = G.a ::ₘ G.b ::ₘ c ::ₘ (G.a ::ₘ c ::ₘ Zc) by
    rw [G.hx, hX]) hz
  obtain ⟨g, k, Ac⟩ := ar_ex x y Φ (show x.blocks = G.a ::ₘ c ::ₘ (G.b ::ₘ G.a ::ₘ c ::ₘ Zc) by
    rw [G.hx, hX]; t3eperm)
  have Aab : AR x y Φ G.a G.b (G.π G.a) (G.π G.a) := by
    have := G.ar_ab; rw [hp, hq] at this; exact this
  have hzT : (Φ z).1.blocks = (G.π G.a + G.π G.a + G.π (G.a + G.b)) ::ₘ
      (G.a ::ₘ c ::ₘ Zc).map G.π := by
    rw [hz', hC, add_comm]
  have mR : ∀ {u : Multiset β}, u ∈ (G.a ::ₘ c ::ₘ Zc).map G.π → u = G.π G.a ∨ u = G.π c :=
    fun {u} h => by
      simp only [Multiset.map_cons, Multiset.mem_cons] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp h
        rw [hZc w hw]; exact Or.inr rfl
  have hg : g = G.π (G.a + G.b) ∨ k = G.π (G.a + G.b) := by
    rcases belowT y.blocks_ne_zero hy hzT (push_pb x y Φ pac Ac) with
      e | e | e | ⟨e, -⟩ | ⟨-, m⟩ | ⟨-, m⟩
    · rcases AR.inj' (Ac.of_peq e) Aab with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hcb
      · exact absurd h G.hab
    · rcases e with ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    · rcases e with ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    · rcases e with ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    all_goals
      exfalso
      rcases mR m with h | h
      · exact GS.ne_self_add hT0 h
      · rw [hC] at h; exact hTA (add_left_cancel h)
  -- `P(ab | cc)`
  obtain ⟨z2, hz2, hz2'⟩ := G.page_P (show G.X = c ::ₘ c ::ₘ (G.a ::ₘ Zc) by rw [hX]; t3eperm)
  have pac2 : PB x.blocks z2.1.blocks G.a c := by
    refine ⟨G.b ::ₘ G.a ::ₘ c ::ₘ Zc, by rw [G.hx, hX]; t3eperm, G.a + c, c, G.b ::ₘ G.a ::ₘ Zc,
      by t3eperm, ?_⟩
    rw [hz2, hb2, add_assoc]
    t3eperm
  have := pb_keep (push_pb x y Φ pac2 Ac) hg y.blocks_ne_zero h1 hsum
  rw [hz2'] at this
  simp at this

end step1

/-- **Step 1 with three block values.** -/
theorem s1_main (ht : x.blocks.toFinset.card = 3) (hk : 5 ≤ x.blocks.card) (hR : G.RelW)
    (haX : G.a ∈ G.X)
    (hcase : (∀ w ∈ x.blocks, w.card ≤ G.b.card) ∨ ((∀ w ∈ x.blocks, w.card ≤ G.a.card) ∧
      G.b ∉ G.X ∧ ∀ w ∈ G.X, w ≠ G.a → G.X.count w ≤ 1)) :
    G.π (G.a + G.b) = G.p + G.q := by
  by_contra hne
  have hlt : ∀ w ∈ x.blocks, w.card < (G.a + G.b).card := by
    intro w hw
    rw [Multiset.card_add]
    have := cpos G.a0
    have := cpos G.b0
    rcases hcase with h | ⟨h, -⟩ <;> have := h w hw <;> omega
  have tsum : ∀ {w v : Multiset α}, w ∈ x.blocks → w ≠ G.a + G.b + v := by
    intro w v hw e
    have := hlt w hw
    rw [e, Multiset.card_add] at this
    omega
  have hmem : G.p + G.q ∈ ((G.a + G.b) ::ₘ G.X).map G.π := by
    rw [G.hπ]; exact Multiset.mem_cons_self _ _
  obtain ⟨x0, hx0, hx0e⟩ := Multiset.mem_map.mp hmem
  have hx0X : x0 ∈ G.X := by
    rcases Multiset.mem_cons.mp hx0 with h | h
    · exact absurd (h ▸ hx0e) hne
    · exact h
  obtain ⟨Z, hZ⟩ := Multiset.exists_cons_of_mem hx0X
  have hy := G.s1_y hZ hx0e
  obtain ⟨hy3, hnr⟩ := t3e_y3 x y Φ ht hk
  obtain ⟨c, hcx, hca, hcb⟩ := exists_oth3 (show 3 ≤ x.blocks.toFinset.card by omega) G.a G.b
  have hcX : c ∈ G.X := G.mem_x_ne hcx hca hcb
  have hbx : G.b ∈ x.blocks := by rw [G.hx]; simp
  have hty := types3 ht G.a_mem hbx hcx G.hab (Ne.symm hca) (Ne.symm hcb)
  have hXv : ∀ w ∈ G.X, w = G.a ∨ w = G.b ∨ w = c := fun w hw => hty w (G.memX hw)
  have Wt : (G.a + G.b) ∈ (G.a + G.b) ::ₘ G.X := Multiset.mem_cons_self _ _
  have WX : ∀ {w}, w ∈ G.X → w ∈ (G.a + G.b) ::ₘ G.X := fun h => Multiset.mem_cons_of_mem h
  have tne : ∀ {w}, w ∈ G.X → G.a + G.b ≠ w := fun h e => G.htX (e ▸ h)
  -- members of `y`
  have yp : G.p ∈ y.blocks := by rw [hy]; simp
  have yq : G.q ∈ y.blocks := by rw [hy]; simp
  have yt : G.π (G.a + G.b) ∈ y.blocks := by rw [hy]; simp
  have yZ : ∀ {w}, w ∈ Z → G.π w ∈ y.blocks := fun h => by
    rw [hy]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ h)))
  have inZ : ∀ {w}, w ∈ G.X → w ≠ x0 → w ∈ Z := fun h hne' => by
    rw [hZ] at h
    rcases Multiset.mem_cons.mp h with e | h
    · exact absurd e hne'
    · exact h
  have injv : ∀ {u v}, u ∈ G.X → v ∈ G.X → u ≠ v → G.π u ≠ G.π v := fun hu hv h e =>
    h (G.injX hu hv e)
  have tv : ∀ {u}, u ∈ G.X → G.π (G.a + G.b) ≠ G.π u := fun h e => G.inj_t h e.symm
  have nzy : ∀ {u}, u ∈ y.blocks → u ≠ 0 := fun h => y.blocks_ne_zero _ h
  have hy00 := nzy yt
  have hp0 := G.p0
  have hq0 := G.q0
  have Sp : G.p + G.q ≠ G.p := GS.ne_self_add hq0
  have Sq : G.p + G.q ≠ G.q := by rw [add_comm]; exact GS.ne_self_add hp0
  -- the cases of `x0`
  rcases hXv x0 hx0X with rfl | rfl | hx0c
  · -- x0 = a
    have hcZ := inZ hcX hca
    have hC0 := nzy (yZ hcZ)
    have T := G.lt hne hx0X hx0e c hcX hca hcb hca
    set P := G.π (G.a + G.b) + G.π c with hP
    have yP : P ∈ y.blocks := by rcases T with e | e <;> rw [e] <;> assumption
    have Pt : P ≠ G.π (G.a + G.b) := GS.ne_self_add hC0
    have PC : P ≠ G.π c := by rw [hP, add_comm]; exact GS.ne_self_add hy00
    have PS : P ≠ G.p + G.q := by rcases T with e | e <;> rw [e] <;> [exact Sp.symm; exact Sq.symm]
    have tC := tv hcX
    by_cases hbX : G.b ∈ G.X
    · have hbZ := inZ hbX G.hab.symm
      have PB : P ≠ G.π G.b := fun e =>
        tsum hbx (G.relD hR Wt (WX hcX) (WX hbX) (tne hcX) (tne hbX) hcb e.symm)
      exact t3e_four hy3 yt (yZ hbZ) (yZ hcZ) yP (tv hbX) tC Pt.symm (injv hbX hcX (Ne.symm hcb))
        PB.symm PC.symm
    by_cases haZ : G.a ∈ Z
    · have yS : G.p + G.q ∈ y.blocks := by rw [← hx0e]; exact yZ haZ
      exact t3e_four hy3 yt (yZ hcZ) yS yP tC (by rw [← hx0e]; exact tv haX) Pt.symm
        (by rw [← hx0e]; exact injv hcX haX hca) PC.symm PS.symm
    -- `X = a :: c^l`
    have hZc : ∀ w ∈ Z, w = c := by
      intro w hw
      have hwX : w ∈ G.X := by rw [hZ]; exact Multiset.mem_cons_of_mem hw
      rcases hXv w hwX with e | e | e
      · exact absurd (e ▸ hw) haZ
      · exact absurd (e ▸ hwX) hbX
      · exact e
    have hZ2 : 2 ≤ Z.card := by
      have := congrArg Multiset.card G.hx
      rw [hZ] at this
      simp only [Multiset.card_cons] at this
      omega
    have hcase' : ∀ w ∈ x.blocks, w.card ≤ G.b.card := by
      rcases hcase with h | ⟨-, -, h⟩
      · exact h
      · exfalso
        have h1 := h c hcX hca
        have : Z = Multiset.replicate Z.card c := Multiset.eq_replicate_card.mpr hZc
        have h2 : G.X.count c = Z.card := by
          rw [hZ, Multiset.count_cons_of_ne hca, this, Multiset.count_replicate_self,
            Multiset.card_replicate]
        omega
    obtain ⟨q', hpq'⟩ : ∃ q', (G.p = P ∧ G.q = q') ∨ (G.q = P ∧ G.p = q') := by
      rcases T with e | e
      · exact ⟨G.q, Or.inl ⟨e.symm, rfl⟩⟩
      · exact ⟨G.p, Or.inr ⟨e.symm, rfl⟩⟩
    have yq' : q' ∈ y.blocks := by rcases hpq' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [← e] <;> assumption
    have hc0 := G.nz hcX
    by_cases q't : q' = G.π (G.a + G.b)
    · obtain ⟨m, hm⟩ : ∃ m, Z.card = m + 2 := ⟨Z.card - 2, by omega⟩
      have hZ2' : Z = c ::ₘ c ::ₘ Multiset.replicate m c := by
        rw [Multiset.eq_replicate_card.mpr hZc, hm]; simp [Multiset.replicate_succ]
      refine G.s1_R1 hne hR (Z1 := Multiset.replicate m c) (by rw [hZ, hZ2'])
        (fun w hw => Multiset.eq_of_mem_replicate hw) hca hx0e ?_
      rcases hpq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1, e2.trans q't⟩
      · exact Or.inr ⟨e2.trans q't, e1⟩
    by_cases q'P : q' = P
    · obtain ⟨Z1, hZ1⟩ := Multiset.exists_cons_of_mem hcZ
      have hbca : G.b + c ≠ G.a := fun e => by
        have := hcase' G.a G.a_mem
        rw [← e, Multiset.card_add] at this
        have := cpos hc0
        omega
      refine G.s1_R2 hne (Z1 := Z1) (by rw [hZ, hZ1]) hca
        (fun w hw => by
          rcases hXv w hw with e | e | e
          · exact Or.inl e
          · exact absurd (e ▸ hw) hbX
          · exact Or.inr e) hbX hbca hx0e ?_ ?_
      · rcases hpq' with ⟨e1, -⟩ | ⟨-, e2⟩
        · exact e1
        · exact e2.trans q'P
      · rcases hpq' with ⟨-, e2⟩ | ⟨e1, -⟩
        · exact e2.trans q'P
        · exact e1
    by_cases q'C : q' = G.π c
    · -- `nrep y ≤ 1 < 2 ≤ nrep x`
      exfalso
      have hnx : 2 ≤ nrep x.blocks := by
        obtain ⟨Z1, hZ1⟩ := Multiset.exists_cons_of_mem hcZ
        have hcZ1 : c ∈ Z1 := by
          have : 2 ≤ Z.count c := by
            rw [Multiset.eq_replicate_card.mpr hZc, Multiset.count_replicate_self]; exact hZ2
          rw [hZ1, Multiset.count_cons_self] at this
          exact Multiset.count_pos.mp (by omega)
        obtain ⟨Z2, hZ2'⟩ := Multiset.exists_cons_of_mem hcZ1
        apply nrep_ge2 hca.symm
        · exact count2_of_le (R := G.b ::ₘ Z) (by rw [G.hx, hZ]; t3eperm)
        · exact count2_of_le (R := G.a ::ₘ G.b ::ₘ G.a ::ₘ Z2) (by rw [G.hx, hZ, hZ1, hZ2']; t3eperm)
      have hny : nrep y.blocks ≤ 1 := by
        apply nrep_le1 (u := G.π c)
        intro w hw
        have hy' : y.blocks = P ::ₘ G.π c ::ₘ G.π (G.a + G.b) ::ₘ Z.map G.π := by
          rcases hpq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [hy, e1, e2, q'C]
          · rw [hy, e1, e2, q'C, Multiset.cons_swap]
        have hZm : ∀ r ∈ Z.map G.π, r = G.π c := by
          intro r hr
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr
          rw [hZc u hu]
        have hwZ : Multiset.count w (Z.map G.π) = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hw (hZm w h))
        rw [hy', Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, hwZ, if_neg hw]
        by_cases h1 : w = P
        · rw [if_pos h1, if_neg (fun h3 => Pt (h1.symm.trans h3))]
        · rw [if_neg h1]
          split_ifs <;> omega
      omega
    exact t3e_four hy3 yt (yZ hcZ) yP yq' tC Pt.symm (Ne.symm q't) PC.symm (Ne.symm q'C)
      (Ne.symm q'P)
  · -- x0 = b: impossible
    have hcZ := inZ hcX hcb
    have haZ := inZ haX G.hab
    have hC0 := nzy (yZ hcZ)
    have T := G.lt hne hx0X hx0e c hcX hca hcb hcb
    set P := G.π (G.a + G.b) + G.π c with hP
    have yP : P ∈ y.blocks := by rcases T with e | e <;> rw [e] <;> assumption
    have Pt : P ≠ G.π (G.a + G.b) := GS.ne_self_add hC0
    have PC : P ≠ G.π c := by rw [hP, add_comm]; exact GS.ne_self_add hy00
    have PA : P ≠ G.π G.a := fun e =>
      tsum G.a_mem (G.relD hR Wt (WX hcX) (WX haX) (tne hcX) (tne haX) hca e.symm)
    exact t3e_four hy3 yt (yZ haZ) (yZ hcZ) yP (tv haX) (tv hcX) Pt.symm
      (injv haX hcX (Ne.symm hca)) PA.symm PC.symm
  · -- x0 = c
    rw [hx0c] at hZ hx0e
    have hac : G.a ≠ c := Ne.symm hca
    have haZ : G.a ∈ Z := inZ haX (by rw [hx0c]; exact hac)
    have yA := yZ haZ
    have hA0 := nzy yA
    have tA := tv haX
    have mX : ∀ {w}, w ∈ Z → w ∈ G.X := fun h => by rw [hZ]; exact Multiset.mem_cons_of_mem h
    have RA : G.π c ≠ G.π (G.a + G.b) + G.π G.a := fun e =>
      tsum hcx (G.relD hR Wt (WX haX) (WX hcX) (tne haX) (tne hcX) hac e)
    have tc := fun (hpq : G.p = G.q) hcl => G.s1_tc hne hZ hx0e hca hcb hpq hcl
    by_cases hbX : G.b ∈ G.X
    · have hbZ : G.b ∈ Z := inZ hbX (by rw [hx0c]; exact Ne.symm hcb)
      have yB := yZ hbZ
      have hB0 := nzy yB
      have tB := tv hbX
      have AB := injv haX hbX G.hab
      by_cases hcZ : c ∈ Z
      · exact t3e_four hy3 yt yA yB (yZ hcZ) tA tB (tv hcX) AB (injv haX hcX hac)
          (injv hbX hcX (Ne.symm hcb))
      have zab : ∀ w ∈ Z, w = G.a ∨ w = G.b := fun w hw => by
        rcases hXv w (mX hw) with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd (e ▸ hw) hcZ
      have RB : G.π c ≠ G.π (G.a + G.b) + G.π G.b := fun e =>
        tsum hcx (G.relD hR Wt (WX hbX) (WX hcX) (tne hbX) (tne hcX) (Ne.symm hcb) e)
      have RAB : G.π c ≠ G.π G.a + G.π G.b := fun e =>
        G.htX (by rw [← G.relD hR (WX haX) (WX hbX) (WX hcX) G.hab hac (Ne.symm hcb) e]; exact hcX)
      have pin := t3e_in3 hy3 yt yA yB yp tA tB AB
      have qin := t3e_in3 hy3 yt yA yB yq tA tB AB
      rcases pin with hp | hp | hp <;> rcases qin with hq | hq | hq
      · exact tc (hp.trans hq.symm) (Or.inl hp)
      · exact RA (by rw [hx0e, hp, hq])
      · exact RB (by rw [hx0e, hp, hq])
      · exact RA (by rw [hx0e, hp, hq, add_comm])
      · refine tc (hp.trans hq.symm) (Or.inr ⟨fun m => ?_, fun m => ?_⟩) <;>
          obtain ⟨w, hw, e⟩ := Multiset.mem_map.mp m <;> rw [hp] at e
        · rcases zab w hw with rfl | rfl
          · exact GS.ne_self_add hA0 e.symm
          · exact injv hcX hbX hcb (hx0e.trans (by rw [hp, hq]; exact e.symm))
        · rcases zab w hw with rfl | rfl
          · exact GS.ne_self_add hy00 e.symm
          · exact tsum hbx (G.relD hR Wt (WX haX) (WX hbX) (tne haX) (tne hbX) G.hab
              (by rw [e, add_comm]))
      · exact RAB (by rw [hx0e, hp, hq])
      · exact RB (by rw [hx0e, hp, hq, add_comm])
      · exact RAB (by rw [hx0e, hp, hq, add_comm])
      · refine tc (hp.trans hq.symm) (Or.inr ⟨fun m => ?_, fun m => ?_⟩) <;>
          obtain ⟨w, hw, e⟩ := Multiset.mem_map.mp m <;> rw [hp] at e
        · rcases zab w hw with rfl | rfl
          · exact injv haX hcX hac (e.trans (by rw [hx0e, hp, hq]))
          · exact GS.ne_self_add hB0 e.symm
        · rcases zab w hw with rfl | rfl
          · exact tsum G.a_mem (G.relD hR Wt (WX hbX) (WX haX) (tne hbX) (tne haX) G.hab.symm
              (by rw [e, add_comm]))
          · exact GS.ne_self_add hy00 e.symm
    have zac : ∀ w ∈ Z, w = G.a ∨ w = c := fun w hw => by
      rcases hXv w (mX hw) with e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ mX hw) hbX
      · exact Or.inr e
    by_cases hcZ : c ∈ Z
    · have yC := yZ hcZ
      have tC := tv hcX
      have AC := injv haX hcX hac
      have pin := t3e_in3 hy3 yt yA yC yp tA tC AC
      have qin := t3e_in3 hy3 yt yA yC yq tA tC AC
      have pC : G.p ≠ G.π c := fun hp => Sp (hx0e.symm.trans hp.symm)
      have qC : G.q ≠ G.π c := fun hq => Sq (hx0e.symm.trans hq.symm)
      rcases pin with hp | hp | hp <;> rcases qin with hq | hq | hq <;>
        first | exact (pC hp).elim | exact (qC hq).elim | skip
      · exact tc (hp.trans hq.symm) (Or.inl hp)
      · exact RA (by rw [hx0e, hp, hq])
      · exact RA (by rw [hx0e, hp, hq, add_comm])
      · by_cases h2 : 2 ≤ G.X.count G.a
        · obtain ⟨X1, hX1⟩ := Multiset.exists_cons_of_mem haX
          have : G.a ∈ X1 := by
            rw [hX1, Multiset.count_cons_self] at h2
            exact Multiset.count_pos.mp (by omega)
          obtain ⟨W, hW⟩ := Multiset.exists_cons_of_mem this
          exact G.s1_aa hne hcX hx0e hca (by rw [hX1, hW]) hp hq
        · have := Multiset.count_pos.mpr haX
          obtain ⟨Zc, hZc⟩ := Multiset.exists_cons_of_mem haZ
          have zc : ∀ w ∈ Zc, w = c := fun w hw => by
            rcases zac w (by rw [hZc]; exact Multiset.mem_cons_of_mem hw) with e | e
            · exfalso
              rw [e] at hw
              have : 2 ≤ G.X.count G.a := by
                rw [hZ, hZc, Multiset.count_cons_of_ne hac, Multiset.count_cons_self]
                have := Multiset.count_pos.mpr hw
                omega
              omega
            · exact e
          have hcZc : c ∈ Zc := by
            rw [hZc] at hcZ
            rcases Multiset.mem_cons.mp hcZ with e | h
            · exact absurd e hca
            · exact h
          obtain ⟨Zd, hZd⟩ := Multiset.exists_cons_of_mem hcZc
          have hXd : G.X = c ::ₘ G.a ::ₘ c ::ₘ Zd := by rw [hZ, hZc, hZd]
          have zd : ∀ w ∈ Zd, w = c := fun w hw =>
            zc w (by rw [hZd]; exact Multiset.mem_cons_of_mem hw)
          by_cases hb2 : G.b = c + c
          · exact G.s1_R4b hne hR hXd zd hca hx0e hp hq hb2
          exact G.s1_R4a hne hR hnr hXd zd hca hx0e hp hq hb2
    have zA : ∀ w ∈ Z, w = G.a := fun w hw => by
      rcases zac w hw with e | e
      · exact e
      · exact absurd (e ▸ hw) hcZ
    have hZr := Multiset.eq_replicate_card.mpr zA
    have hcard : 2 ≤ Z.card := by
      have := congrArg Multiset.card G.hx
      rw [hZ] at this
      simp only [Multiset.card_cons] at this
      omega
    obtain ⟨m, hm⟩ : ∃ m, Z.card = m + 2 := ⟨Z.card - 2, by omega⟩
    have hZ2 : Z = G.a ::ₘ G.a ::ₘ Multiset.replicate m G.a := by
      rw [hZr, hm]; simp [Multiset.replicate_succ]
    have hxle : nrep x.blocks ≤ 1 := by
      apply nrep_le1 (u := G.a)
      intro w hw
      rw [G.hx, hZ, Multiset.count_cons_of_ne hw, Multiset.count_cons, Multiset.count_cons,
        Multiset.count_eq_zero.mpr (fun h => hw (zA w h))]
      split_ifs with h1 h2 <;>
        first | omega | exact absurd (h1.symm.trans h2) hcb | exact absurd (h2.symm.trans h1) hcb
    have hyAA : 2 ≤ y.blocks.count (G.π G.a) :=
      count2_of_le (R := G.p ::ₘ G.q ::ₘ G.π (G.a + G.b) ::ₘ (Multiset.replicate m G.a).map G.π)
        (by rw [hy, hZ2, Multiset.map_cons, Multiset.map_cons]; t3eperm)
    have yall : ∀ r ∈ y.blocks, r = G.p ∨ r = G.q ∨ r = G.π (G.a + G.b) ∨ r = G.π G.a := by
      intro r hr
      rw [hy] at hr
      rcases Multiset.mem_cons.mp hr with e | hr
      · exact Or.inl e
      rcases Multiset.mem_cons.mp hr with e | hr
      · exact Or.inr (Or.inl e)
      rcases Multiset.mem_cons.mp hr with e | hr
      · exact Or.inr (Or.inr (Or.inl e))
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
      rw [zA w hw]
      exact Or.inr (Or.inr (Or.inr rfl))
    have two : (G.p = G.π (G.a + G.b) ∨ G.p = G.π G.a) →
        (G.q = G.π (G.a + G.b) ∨ G.q = G.π G.a) → False := fun h1 h2 =>
      t3e_two hy3 (u := G.π (G.a + G.b)) (v := G.π G.a) (fun r hr => by
        rcases yall r hr with e | e | e | e
        · rw [e]; exact h1
        · rw [e]; exact h2
        · exact Or.inl e
        · exact Or.inr e)
    have rep2 : ∀ {u}, u ≠ G.π G.a → 2 ≤ y.blocks.count u → False := fun hu h => by
      have := nrep_ge2 hu h hyAA
      omega
    by_cases hpN : G.p = G.π (G.a + G.b) ∨ G.p = G.π G.a
    · by_cases hqN : G.q = G.π (G.a + G.b) ∨ G.q = G.π G.a
      · exact two hpN hqN
      push_neg at hqN
      rcases hpN with hp | hp
      · exact rep2 tA (count2_of_le (R := G.q ::ₘ Z.map G.π) (by rw [hy, hp]; t3eperm))
      · by_cases hN2 : G.q = G.π G.a + G.π G.a
        exact G.s1_R8b hne hR (Z2 := Multiset.replicate m G.a) (by rw [hZ, hZ2])
          (fun w hw => Multiset.eq_of_mem_replicate hw) hca hbX hx0e (N := G.q) (Or.inr ⟨hp, rfl⟩) hN2
        · exact G.s1_R8 hne hR (Z2 := Multiset.replicate m G.a) (by rw [hZ, hZ2])
            (fun w hw => Multiset.eq_of_mem_replicate hw) hca hbX hx0e (N := G.q)
            (Or.inr ⟨hp, rfl⟩) hN2
    push_neg at hpN
    by_cases hq0 : G.q = G.π (G.a + G.b)
    · exact rep2 tA (count2_of_le (R := G.p ::ₘ Z.map G.π) (by rw [hy, hq0]; t3eperm))
    by_cases hqA : G.q = G.π G.a
    · by_cases hN2 : G.p = G.π G.a + G.π G.a
      exact G.s1_R8b hne hR (Z2 := Multiset.replicate m G.a) (by rw [hZ, hZ2])
        (fun w hw => Multiset.eq_of_mem_replicate hw) hca hbX hx0e (N := G.p) (Or.inl ⟨rfl, hqA⟩) hN2
      · exact G.s1_R8 hne hR (Z2 := Multiset.replicate m G.a) (by rw [hZ, hZ2])
          (fun w hw => Multiset.eq_of_mem_replicate hw) hca hbX hx0e (N := G.p)
          (Or.inl ⟨rfl, hqA⟩) hN2
    by_cases hqp : G.q = G.p
    · exact rep2 hpN.2 (count2_of_le (R := G.π (G.a + G.b) ::ₘ Z.map G.π) (by rw [hy, hqp]))
    exact t3e_four hy3 yt yA yp yq tA (Ne.symm hpN.1) (Ne.symm hq0) (Ne.symm hpN.2)
      (Ne.symm hqA) (Ne.symm hqp)

end GS

/-- **Step 1 for type 3** (proved). -/
theorem step1T3 : Step1T3 α β := fun _ _ _ _ _ G ht hk hR haX hcase =>
  G.s1_main ht hk hR haX hcase

/-- **Type 3, case (A)**: no hypotheses left. -/
theorem multiA3T (x : MultisetPartition s) (y : MultisetPartition t)
    (h3 : 3 ≤ x.blocks.toFinset.card) (hE : ¬ Exc x.blocks) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ u ∈ x.blocks, ∀ v ∈ x.blocks, π u = π v → u = v) ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) :=
  multiA3T_of1 step1T3 x y h3 hE Φ

end multiT3e

end OMA.S_oeis_a369713
