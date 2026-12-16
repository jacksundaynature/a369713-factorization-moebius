import ClassificationUpper4

/-!
# Upper intervals for pairwise different blocks: the isomorphism comes from the blocks

`thm_distinct`: if the blocks of `x` are pairwise different and at least four, every
`Φ : [x,1̂] ≅ [y,1̂]` comes from a bijection `π` of the blocks: `x.blocks.map π = y.blocks`, and
`Φ` carries the atom merging `a, b` to the atom merging `π a, π b`.

Only rank-two elements are used:

* `dich`, `x3`, `x2`, `y3`, `y2`: the atoms below a rank-two element; hence
* `tri_push`: a pure triangle of `x` goes to a triangle of `y`;
* `pair_push`: the two pairs of a pure two-pair element go to disjoint pairs.

Proof of `thm_distinct`: let `M1`, `M2` be the two largest blocks and `X` the others. Every
triangle `{M1, M2, w}` (`w ∈ X`) is pure, so these "pages" go to triangles `{P, Q, r w}` on one edge
`PQ`; the pages are oriented alike (`orient_lemma`). An edge `ab` inside `X` avoids `r w` for
every `w ≠ a + b` by a pure two-pair element; the case `w = a + b` is settled by a descending
induction on the size of `a + b`.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section base45a

variable {α : Type*} [DecidableEq α]

/-- Unordered equality of pairs. -/
def PEq (p q a b : Multiset α) : Prop := (p = a ∧ q = b) ∨ (p = b ∧ q = a)

theorem PEq.refl' (p q : Multiset α) : PEq p q p q := Or.inl ⟨rfl, rfl⟩

theorem PEq.swap' (p q : Multiset α) : PEq p q q p := Or.inr ⟨rfl, rfl⟩

theorem PEq.symm' {p q a b : Multiset α} (h : PEq p q a b) : PEq a b p q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem PEq.trans' {p q a b c d : Multiset α} (h : PEq p q a b) (h' : PEq a b c d) : PEq p q c d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Two edges of a triangle with three different vertices are different. -/
theorem PEq.edge_ne {u v w : Multiset α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ¬ PEq u v u w := by
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · exact hvw h
  · exact huw h

theorem nz_card {a : Multiset α} (h : a ≠ 0) : 0 < a.card := Multiset.card_pos.mpr h

/-- `r ≠ r + t + q` for nonzero `t`. -/
theorem ne_add3 {r t q : Multiset α} (ht : t ≠ 0) : r ≠ r + t + q := by
  intro e
  have := congrArg Multiset.card e
  simp only [Multiset.card_add] at this
  have := nz_card ht
  omega

theorem ne_add3' {r t q : Multiset α} (ht : t ≠ 0) : r ≠ q + (r + t) := by
  intro e
  have := congrArg Multiset.card e
  simp only [Multiset.card_add] at this
  have := nz_card ht
  omega

/-- A two-pair value with `r = p + q` is the triangle value of `p, q, t`. -/
theorem tri_of_sum {W M R : Multiset (Multiset α)} {p q r t : Multiset α}
    (hWe : W = p ::ₘ q ::ₘ r ::ₘ t ::ₘ R) (hM : M = (p + q) ::ₘ (r + t) ::ₘ R) (h : r = p + q) :
    W = p ::ₘ q ::ₘ t ::ₘ (r ::ₘ R) ∧ M = (p + q + t) ::ₘ (r ::ₘ R) := by
  refine ⟨by rw [hWe, Multiset.cons_swap r t], ?_⟩
  rw [hM, Multiset.cons_swap, h]

/-- The value of a rank-two element above the atom `{p,q}`. -/
theorem dich {W M : Multiset (Multiset α)} {p q : Multiset α} (h : PB W M p q) :
    (∃ u v w R, W = u ::ₘ v ::ₘ w ::ₘ R ∧ M = (u + v + w) ::ₘ R) ∨
      (∃ r t R, W = p ::ₘ q ::ₘ r ::ₘ t ::ₘ R ∧ M = (p + q) ::ₘ (r + t) ::ₘ R ∧
        r ≠ p + q ∧ t ≠ p + q ∧ p ≠ r + t ∧ q ≠ r + t) := by
  obtain ⟨X, hWe, hMr⟩ := h
  rcases sl hMr with ⟨r, R, hX, hM⟩ | ⟨r, t, R, hX, hM⟩
  · exact Or.inl ⟨p, q, r, R, by rw [hWe, hX], hM⟩
  · rw [hX] at hWe
    by_cases e1 : r = p + q
    · obtain ⟨a, b⟩ := tri_of_sum hWe hM e1
      exact Or.inl ⟨p, q, t, _, a, b⟩
    by_cases e2 : t = p + q
    · have hWe' : W = p ::ₘ q ::ₘ t ::ₘ r ::ₘ R := by rw [hWe, Multiset.cons_swap r t]
      have hM' : M = (p + q) ::ₘ (t + r) ::ₘ R := by rw [hM, add_comm r t]
      obtain ⟨a, b⟩ := tri_of_sum hWe' hM' e2
      exact Or.inl ⟨p, q, r, _, a, b⟩
    by_cases e3 : p = r + t
    · refine Or.inl ⟨q, r, t, p ::ₘ R, ?_, ?_⟩
      · rw [hWe]
        simp only [← Multiset.singleton_add]; abel
      · rw [hM, e3]
        simp only [← Multiset.singleton_add]
        rw [show r + t + q = q + r + t by abel]
    by_cases e4 : q = r + t
    · refine Or.inl ⟨p, r, t, q ::ₘ R, ?_, ?_⟩
      · rw [hWe]
        simp only [← Multiset.singleton_add]; abel
      · rw [hM, e4]
        simp only [← Multiset.singleton_add]
        rw [show p + (r + t) = p + r + t by abel]
    exact Or.inr ⟨r, t, R, hWe, hM, e1, e2, e3, e4⟩

/-- The three edges of a triangle value are atoms below it. -/
theorem tf_pb {W M R : Multiset (Multiset α)} {u v w : Multiset α}
    (hWe : W = u ::ₘ v ::ₘ w ::ₘ R) (hM : M = (u + v + w) ::ₘ R) :
    PB W M u v ∧ PB W M u w ∧ PB W M v w := by
  refine ⟨⟨w ::ₘ R, hWe, u + v, w, R, rfl, hM⟩, ⟨v ::ₘ R, ?_, u + w, v, R, rfl, ?_⟩,
    ⟨u ::ₘ R, ?_, v + w, u, R, rfl, ?_⟩⟩
  · rw [hWe, Multiset.cons_swap v w]
  · rw [hM, add_right_comm]
  · rw [hWe, Multiset.cons_swap u v, Multiset.cons_swap u w]
  · rw [hM, add_comm (u + v) w, add_comm u v, ← add_assoc, add_comm w v]


/-- Below a rank-two value, an atom-block `p` is either missing from the value, or the sum of two
different blocks `r, t` that are both missing. -/
theorem pb_out {W M : Multiset (Multiset α)} {p q : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h : PB W M p q) :
    p ∉ M ∨ ∃ r t, r ∈ W ∧ t ∈ W ∧ r ≠ t ∧ r ∉ M ∧ t ∉ M ∧ p = r + t := by
  obtain ⟨X, hWe, hMr⟩ := h
  rcases sl hMr with ⟨r, R, hX, hM⟩ | ⟨r, t, R, hX, hM⟩
  · rw [hX] at hWe
    exact Or.inl (outT hW h0 hWe hM).1.1
  · rw [hX] at hWe
    have hn := hW
    rw [hWe] at hn
    simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
    obtain ⟨⟨-, -, -, hpR⟩, ⟨-, -, -⟩, ⟨hrt, hrR⟩, htR, -⟩ := hn
    have mem : ∀ v, v = p ∨ v = q ∨ v = r ∨ v = t ∨ v ∈ R → v ∈ W := by
      intro v hv; rw [hWe]; simp only [Multiset.mem_cons]; exact hv
    have q0 : q ≠ 0 := h0 q (mem q (Or.inr (Or.inl rfl)))
    have t0 : t ≠ 0 := h0 t (mem t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have r0 : r ≠ 0 := h0 r (mem r (Or.inr (Or.inr (Or.inl rfl))))
    by_cases e1 : r = p + q
    · obtain ⟨a, b⟩ := tri_of_sum hWe hM e1
      exact Or.inl (outT hW h0 a b).1.1
    by_cases e2 : t = p + q
    · have hWe' : W = p ::ₘ q ::ₘ t ::ₘ r ::ₘ R := by rw [hWe, Multiset.cons_swap r t]
      have hM' : M = (p + q) ::ₘ (t + r) ::ₘ R := by rw [hM, add_comm r t]
      obtain ⟨a, b⟩ := tri_of_sum hWe' hM' e2
      exact Or.inl (outT hW h0 a b).1.1
    by_cases hp : p ∈ M
    · right
      rw [hM] at hp
      simp only [Multiset.mem_cons] at hp
      rcases hp with hp | hp | hp
      · exact absurd hp.symm (add_ne_left' q0)
      · refine ⟨r, t, mem r (Or.inr (Or.inr (Or.inl rfl))),
          mem t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hrt, ?_, ?_, hp⟩
        · rw [hM]; simp only [Multiset.mem_cons, not_or]
          refine ⟨e1, ?_, hrR⟩
          exact fun e => add_ne_left' t0 e.symm
        · rw [hM]; simp only [Multiset.mem_cons, not_or]
          refine ⟨e2, ?_, htR⟩
          intro e; rw [add_comm] at e; exact add_ne_left' r0 e.symm
      · exact absurd hp hpR
    · exact Or.inl hp

/-- **X3.** Below a pure triangle value only the three edges are atoms. -/
theorem x3 {W M X : Multiset (Multiset α)} {a b c p q : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (hWe : W = a ::ₘ b ::ₘ c ::ₘ X) (hM : M = (a + b + c) ::ₘ X)
    (pab : a + b ∉ X) (pac : a + c ∉ X) (pbc : b + c ∉ X) (h : PB W M p q) :
    (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) := by
  have oT := outT hW h0 hWe hM
  have one : ∀ v w, PB W M v w → v = a ∨ v = b ∨ v = c := by
    intro v w hv
    have mv : v ∈ W := hv.mem_left
    by_cases hin : v = a ∨ v = b ∨ v = c
    · exact hin
    exfalso
    have hvX : v ∈ X := by
      rw [hWe] at mv; simp only [Multiset.mem_cons] at mv
      rcases mv with e | e | e | e
      · exact absurd (Or.inl e) hin
      · exact absurd (Or.inr (Or.inl e)) hin
      · exact absurd (Or.inr (Or.inr e)) hin
      · exact e
    rcases pb_out hW h0 hv with hvM | ⟨r, t, hr, ht, hrt, hrM, htM, hrt'⟩
    · exact hin (oT.2 v mv hvM)
    · have ra := oT.2 r hr hrM
      have ta := oT.2 t ht htM
      rw [hrt'] at hvX
      rcases ra with rfl | rfl | rfl <;> rcases ta with rfl | rfl | rfl
      · exact hrt rfl
      · exact pab hvX
      · exact pac hvX
      · exact pab (by rw [add_comm]; exact hvX)
      · exact hrt rfl
      · exact pbc hvX
      · exact pac (by rw [add_comm]; exact hvX)
      · exact pbc (by rw [add_comm]; exact hvX)
      · exact hrt rfl
  exact ⟨one p q h, one q p h.swap⟩

/-- Missing blocks of a pure two-pair value. -/
theorem outP {W M X : Multiset (Multiset α)} {a b c d : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (hWe : W = a ::ₘ b ::ₘ c ::ₘ d ::ₘ X)
    (hM : M = (a + b) ::ₘ (c + d) ::ₘ X) (s1 : a ≠ c + d) (s2 : b ≠ c + d) (s3 : c ≠ a + b)
    (s4 : d ≠ a + b) :
    (a ∉ M ∧ b ∉ M ∧ c ∉ M ∧ d ∉ M) ∧ ∀ v ∈ W, v ∉ M → v = a ∨ v = b ∨ v = c ∨ v = d := by
  have hn := hW
  rw [hWe] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  obtain ⟨⟨-, -, -, haX⟩, ⟨-, -, hbX⟩, ⟨-, hcX⟩, hdX, -⟩ := hn
  have mem : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v ∈ X → v ∈ W := by
    intro v hv; rw [hWe]; simp only [Multiset.mem_cons]; exact hv
  have a0 := h0 a (mem a (Or.inl rfl))
  have b0 := h0 b (mem b (Or.inr (Or.inl rfl)))
  have c0 := h0 c (mem c (Or.inr (Or.inr (Or.inl rfl))))
  have d0 := h0 d (mem d (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hM]; simp only [Multiset.mem_cons, not_or]
    exact ⟨fun e => add_ne_left' b0 e.symm, s1, haX⟩
  · rw [hM]; simp only [Multiset.mem_cons, not_or]
    exact ⟨fun e => by rw [add_comm] at e; exact add_ne_left' a0 e.symm, s2, hbX⟩
  · rw [hM]; simp only [Multiset.mem_cons, not_or]
    exact ⟨s3, fun e => add_ne_left' d0 e.symm, hcX⟩
  · rw [hM]; simp only [Multiset.mem_cons, not_or]
    exact ⟨s4, fun e => by rw [add_comm] at e; exact add_ne_left' c0 e.symm, hdX⟩
  · intro v hv hvM
    rw [hWe] at hv; simp only [Multiset.mem_cons] at hv
    rcases hv with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact absurd (by rw [hM]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem e)) hvM

/-- **X2.** Below a pure two-pair value only the two pairs are atoms. -/
theorem x2 {W M X : Multiset (Multiset α)} {a b c d p q : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (hWe : W = a ::ₘ b ::ₘ c ::ₘ d ::ₘ X)
    (hM : M = (a + b) ::ₘ (c + d) ::ₘ X) (s1 : a ≠ c + d) (s2 : b ≠ c + d) (s3 : c ≠ a + b)
    (s4 : d ≠ a + b) (h : PB W M p q) : PEq p q a b ∨ PEq p q c d := by
  obtain ⟨⟨haM, hbM, hcM, hdM⟩, oP⟩ := outP hW h0 hWe hM s1 s2 s3 s4
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := nodup4 hW hWe
  have memW : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d → v ∈ W := by
    intro v hv; rw [hWe]; simp only [Multiset.mem_cons]
    rcases hv with e | e | e | e <;> simp [e]
  have ma := memW a (Or.inl rfl)
  have mb := memW b (Or.inr (Or.inl rfl))
  have mc := memW c (Or.inr (Or.inr (Or.inl rfl)))
  have md := memW d (Or.inr (Or.inr (Or.inr rfl)))
  -- the four missing blocks are never inside three blocks
  have three : ∀ u v w : Multiset α, (∀ x ∈ W, x ∉ M → x = u ∨ x = v ∨ x = w) → False := by
    intro u v w H
    exact not_four hab hac had hbc hbd hcd (D := u ::ₘ v ::ₘ {w}) rfl (H a ma haM) (H b mb hbM)
      (H c mc hcM) (H d md hdM)
  have noT : ∀ u v w R, W = u ::ₘ v ::ₘ w ::ₘ R → M = (u + v + w) ::ₘ R → False :=
    fun u v w R h1 h2 => three u v w (outT hW h0 h1 h2).2
  obtain ⟨Y, hWY, hMr⟩ := h
  rcases sl hMr with ⟨r, R, hY, hM1⟩ | ⟨r, t, R, hY, hM2⟩
  · exact (noT p q r R (by rw [hWY, hY]) hM1).elim
  rw [hY] at hWY
  by_cases e1 : r = p + q
  · obtain ⟨u1, u2⟩ := tri_of_sum hWY hM2 e1
    exact (noT _ _ _ _ u1 u2).elim
  by_cases e2 : t = p + q
  · have hWe' : W = p ::ₘ q ::ₘ t ::ₘ r ::ₘ R := by rw [hWY, Multiset.cons_swap r t]
    have hM' : M = (p + q) ::ₘ (t + r) ::ₘ R := by rw [hM2, add_comm r t]
    obtain ⟨u1, u2⟩ := tri_of_sum hWe' hM' e2
    exact (noT _ _ _ _ u1 u2).elim
  have inR : ∀ v ∈ R, v ∈ M := fun v hv => by
    rw [hM2]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hv)
  have four : ∀ v ∈ W, v ∉ M → v = p ∨ v = q ∨ v = r ∨ v = t := by
    intro v hv hvM
    rw [hWY] at hv; simp only [Multiset.mem_cons] at hv
    rcases hv with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact absurd (inR v e) hvM
  have drop : ∀ z, z = p ∨ z = q ∨ z = r ∨ z = t → z ∈ M → False := by
    intro z hz hzM
    rcases hz with rfl | rfl | rfl | rfl
    · exact three q r t (fun x hx hxM => by
        rcases four x hx hxM with e | e | e | e
        · exact absurd (e ▸ hzM) hxM
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e))
    · exact three p r t (fun x hx hxM => by
        rcases four x hx hxM with e | e | e | e
        · exact Or.inl e
        · exact absurd (e ▸ hzM) hxM
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e))
    · exact three p q t (fun x hx hxM => by
        rcases four x hx hxM with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact absurd (e ▸ hzM) hxM
        · exact Or.inr (Or.inr e))
    · exact three p q r (fun x hx hxM => by
        rcases four x hx hxM with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
        · exact absurd (e ▸ hzM) hxM)
  have mp : p ∈ W := by rw [hWY]; simp
  have mq : q ∈ W := by rw [hWY]; simp
  have hp := oP p mp (fun hm => drop p (Or.inl rfl) hm)
  have hq := oP q mq (fun hm => drop q (Or.inr (Or.inl rfl)) hm)
  have hpq : p ≠ q := by
    have hn := hW; rw [hWY] at hn
    simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
    exact hn.1.1
  have hs : p + q = a + b ∨ p + q = c + d := by
    by_contra hne
    push Not at hne
    have pqM : p + q ∈ M := by rw [hM2]; simp
    have pqX : p + q ∈ X := by
      rw [hM] at pqM; simp only [Multiset.mem_cons] at pqM
      rcases pqM with e | e | e
      · exact absurd e hne.1
      · exact absurd e hne.2
      · exact e
    have pqW : p + q ∈ W := by rw [hWe]; simp [pqX]
    have q0 : q ≠ 0 := h0 q mq
    have p0 : p ≠ 0 := h0 p mp
    have pqR : p + q ∈ R := by
      rw [hWY] at pqW; simp only [Multiset.mem_cons] at pqW
      rcases pqW with e | e | e | e | e
      · exact absurd e (add_ne_left' q0)
      · exact absurd e (by rw [add_comm]; exact add_ne_left' p0)
      · exact absurd e.symm e1
      · exact absurd e.symm e2
      · exact e
    have hXn : X.Nodup := by
      have hn := hW; rw [hWe] at hn
      simp only [Multiset.nodup_cons] at hn
      exact hn.2.2.2.2
    have c1 : M.count (p + q) ≤ 1 := by
      rw [hM]; simp only [Multiset.count_cons]
      have := Multiset.nodup_iff_count_le_one.mp hXn (p + q)
      simp [hne.1, hne.2]
      exact this
    have c2 : 2 ≤ M.count (p + q) := by
      rw [hM2]; simp only [Multiset.count_cons]
      have := Multiset.count_pos.mpr pqR
      split_ifs <;> omega
    omega
  rcases pc hab hac had hbc hbd hcd hp hq hpq hs with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Three different pairs which contain the three edges of a triangle are those edges. -/
theorem tri_assign {u v w p1 q1 p2 q2 p3 q3 : Multiset α} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w)
    (A : PEq u v p1 q1 ∨ PEq u v p2 q2 ∨ PEq u v p3 q3)
    (B : PEq u w p1 q1 ∨ PEq u w p2 q2 ∨ PEq u w p3 q3)
    (C : PEq v w p1 q1 ∨ PEq v w p2 q2 ∨ PEq v w p3 q3) :
    ∃ g h i, g ≠ h ∧ g ≠ i ∧ h ≠ i ∧ PEq p1 q1 g h ∧ PEq p2 q2 g i ∧ PEq p3 q3 h i := by
  rcases A with a | a | a <;> rcases B with b | b | b <;> rcases C with c | c | c <;>
  first
  | exact (PEq.edge_ne huv huw hvw (a.trans' b.symm')).elim
  | exact (PEq.edge_ne huv.symm hvw huw ((PEq.swap' v u).trans' (a.trans' c.symm'))).elim
  | exact (PEq.edge_ne huw.symm hvw.symm huv
      ((PEq.swap' w u).trans' (b.trans' (c.symm'.trans' (PEq.swap' v w))))).elim
  | exact ⟨u, v, w, huv, huw, hvw, a.symm', b.symm', c.symm'⟩
  | exact ⟨v, u, w, huv.symm, hvw, huw, a.symm'.trans' (PEq.swap' u v), c.symm', b.symm'⟩
  | exact ⟨u, w, v, huw, huv, hvw.symm, b.symm', a.symm', c.symm'.trans' (PEq.swap' v w)⟩
  | exact ⟨v, w, u, hvw, huv.symm, huw.symm, c.symm', a.symm'.trans' (PEq.swap' u v),
      b.symm'.trans' (PEq.swap' u w)⟩
  | exact ⟨w, u, v, huw.symm, hvw.symm, huv, b.symm'.trans' (PEq.swap' u w),
      c.symm'.trans' (PEq.swap' v w), a.symm'⟩
  | exact ⟨w, v, u, hvw.symm, huw.symm, huv.symm, c.symm'.trans' (PEq.swap' v w),
      b.symm'.trans' (PEq.swap' u w), a.symm'.trans' (PEq.swap' u v)⟩

theorem nodup3 {W R : Multiset (Multiset α)} {u v w : Multiset α} (hW : W.Nodup)
    (hWe : W = u ::ₘ v ::ₘ w ::ₘ R) : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hn := hW
  rw [hWe] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  exact ⟨hn.1.1, hn.1.2.1, hn.2.1.1⟩

/-- **Y3.** If three different pairs are all the atoms below a rank-two value, they form a
triangle. -/
theorem y3 {W M : Multiset (Multiset α)} {p1 q1 p2 q2 p3 q3 : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h1 : PB W M p1 q1) (h2 : PB W M p2 q2) (h3 : PB W M p3 q3)
    (n12 : ¬ PEq p1 q1 p2 q2) (n13 : ¬ PEq p1 q1 p3 q3) (n23 : ¬ PEq p2 q2 p3 q3)
    (hall : ∀ p q, PB W M p q → PEq p q p1 q1 ∨ PEq p q p2 q2 ∨ PEq p q p3 q3) :
    ∃ g h i, g ≠ h ∧ g ≠ i ∧ h ≠ i ∧ PEq p1 q1 g h ∧ PEq p2 q2 g i ∧ PEq p3 q3 h i := by
  rcases dich h1 with ⟨u, v, w, R, hWe, hM⟩ | ⟨r, t, R, hWe, hM, e1, e2, e3, e4⟩
  · obtain ⟨huv, huw, hvw⟩ := nodup3 hW hWe
    obtain ⟨b1, b2, b3⟩ := tf_pb hWe hM
    exact tri_assign huv huw hvw (hall u v b1) (hall u w b2) (hall v w b3)
  · exfalso
    have k2 := x2 hW h0 hWe hM e3 e4 e1 e2 h2
    have k3 := x2 hW h0 hWe hM e3 e4 e1 e2 h3
    rcases k2 with k2 | k2
    · exact n12 k2.symm'
    rcases k3 with k3 | k3
    · exact n13 k3.symm'
    · exact n23 (k2.trans' k3.symm')

/-- **Y2.** If two different pairs are all the atoms below a rank-two value, they are disjoint. -/
theorem y2 {W M : Multiset (Multiset α)} {p1 q1 p2 q2 : Multiset α} (hW : W.Nodup)
    (h0 : ∀ w ∈ W, w ≠ 0) (h1 : PB W M p1 q1) (h2 : PB W M p2 q2) (n12 : ¬ PEq p1 q1 p2 q2)
    (hall : ∀ p q, PB W M p q → PEq p q p1 q1 ∨ PEq p q p2 q2) :
    p1 ≠ p2 ∧ p1 ≠ q2 ∧ q1 ≠ p2 ∧ q1 ≠ q2 := by
  rcases dich h1 with ⟨u, v, w, R, hWe, hM⟩ | ⟨r, t, R, hWe, hM, e1, e2, e3, e4⟩
  · exfalso
    obtain ⟨huv, huw, hvw⟩ := nodup3 hW hWe
    obtain ⟨b1, b2, b3⟩ := tf_pb hWe hM
    rcases hall u v b1 with a | a <;> rcases hall u w b2 with b | b <;>
      rcases hall v w b3 with c | c <;>
      first
      | exact PEq.edge_ne huv huw hvw (a.trans' b.symm')
      | exact PEq.edge_ne huv.symm hvw huw ((PEq.swap' v u).trans' (a.trans' c.symm'))
      | exact PEq.edge_ne huw.symm hvw.symm huv
          ((PEq.swap' w u).trans' (b.trans' (c.symm'.trans' (PEq.swap' v w))))
  · obtain ⟨hpq, hpr, hpt, hqr, hqt, hrt⟩ := nodup4 hW hWe
    rcases x2 hW h0 hWe hM e3 e4 e1 e2 h2 with k | k
    · exact (n12 k.symm').elim
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpr, hpt, hqr, hqt⟩
    · exact ⟨hpt, hpr, hqt, hqr⟩

end base45a

section base45b

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem IsAt.of_peq {x e : MultisetPartition s} {a b c d : Multiset α} (h : IsAt x e a b)
    (hp : PEq a b c d) : IsAt x e c d := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.swap

theorem IsAt.ne' {x e : MultisetPartition s} {a b : Multiset α} (hn : x.blocks.Nodup)
    (h : IsAt x e a b) : a ≠ b := by
  obtain ⟨X, h1, -⟩ := h
  rw [h1] at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  exact hn.1.1

theorem IsAt.mem_l {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) :
    a ∈ x.blocks := by
  obtain ⟨X, h1, -⟩ := h; rw [h1]; simp

theorem IsAt.mem_r {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) :
    b ∈ x.blocks := by
  obtain ⟨X, h1, -⟩ := h; rw [h1]; simp

/-- A pair below a rank-two value gives an atom below the element. -/
theorem pb_atom (x z : MultisetPartition s) {a b : Multiset α} (h : PB x.blocks z.blocks a b) :
    ∃ e : MultisetPartition s, IsAt x e a b ∧ e ⋖ z := by
  obtain ⟨X, h1, A, B, R, hN, hM⟩ := h
  obtain ⟨e, he, heb⟩ := isAt_exists x h1
  refine ⟨e, he, (covBy_iff_split e z).mpr ⟨A, B, R, e.blocks_ne_zero A (by rw [heb, hN]; simp),
    e.blocks_ne_zero B (by rw [heb, hN]; simp), by rw [heb, hN], hM⟩⟩

/-- The correspondence of atoms, from `x` to `y`. -/
def AR (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (a b : Multiset α) (u v : Multiset β) : Prop :=
  ∃ e : Set.Ici x, IsAt x e.1 a b ∧ IsAt y (Φ e).1 u v

theorem push_atom (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (E : Set.Ici x) (h : x ⋖ E.1) : y ⋖ (Φ E).1 :=
  (fI_one_iff y _).mp (by rw [fI_iso, (fI_one_iff x E).mpr h])

theorem pull_atom (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (E : Set.Ici y) (h : y ⋖ E.1) : x ⋖ (Φ.symm E).1 := by
  apply (fI_one_iff x _).mp
  have := fI_iso x y Φ (Φ.symm E)
  rw [OrderIso.apply_symm_apply] at this
  rw [← this, (fI_one_iff y E).mpr h]

theorem push_cov (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {E Z : Set.Ici x} (h : E.1 ⋖ Z.1) : (Φ E).1 ⋖ (Φ Z).1 :=
  (covBy_ici_iff y _ _).mp ((apply_covBy_apply_iff Φ).mpr ((covBy_ici_iff x E Z).mpr h))

theorem pull_cov (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {E Z : Set.Ici y} (h : E.1 ⋖ Z.1) : (Φ.symm E).1 ⋖ (Φ.symm Z).1 :=
  (covBy_ici_iff x _ _).mp ((apply_covBy_apply_iff Φ.symm).mpr ((covBy_ici_iff y E Z).mpr h))

/-- The image of an atom `e` of `[x,1̂]` with `IsAt y (Φ e) u v`: another atom of `[y,1̂]` whose
preimage merges the same pair is the same one. -/
theorem back (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {E : Set.Ici x} {a b : Multiset α} {u v : Multiset β} (hE : IsAt x E.1 a b)
    (hE' : IsAt y (Φ E).1 u v) {F : Set.Ici y} {p q : Multiset β} (hF : IsAt y F.1 p q)
    (hF' : IsAt x (Φ.symm F).1 a b) : PEq p q u v := by
  have : Φ.symm F = E := Subtype.ext (hF'.eq hE)
  have hF2 : F = Φ E := by rw [← this, OrderIso.apply_symm_apply]
  rw [hF2] at hF
  exact hF.pair hE'

/-- **(T)** A pure triangle of `x` goes to a triangle of `y`. -/
theorem tri_push (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (hn : x.blocks.Nodup) (hny : y.blocks.Nodup) {a b c : Multiset α} {X : Multiset (Multiset α)}
    (hx : x.blocks = a ::ₘ b ::ₘ c ::ₘ X) (pab : a + b ∉ X) (pac : a + c ∉ X) (pbc : b + c ∉ X) :
    ∃ g h i, g ≠ h ∧ g ≠ i ∧ h ≠ i ∧ AR x y Φ a b g h ∧ AR x y Φ a c g i ∧ AR x y Φ b c h i := by
  have h0x : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have h0y : ∀ w ∈ y.blocks, w ≠ 0 := y.blocks_ne_zero
  obtain ⟨nab, nac, nbc⟩ := nodup3 hn hx
  have a0 : a ≠ 0 := h0x a (by rw [hx]; simp)
  let z : MultisetPartition s := ⟨(a + b + c) ::ₘ X, by rw [← x.sum_blocks, hx]; simp [add_assoc],
    by
      intro G hG
      rw [Multiset.mem_cons] at hG
      rcases hG with rfl | hG
      · intro h0
        have := congrArg Multiset.card h0
        simp only [Multiset.card_add, Multiset.card_zero] at this
        exact a0 (Multiset.card_eq_zero.mp (by omega))
      · exact x.blocks_ne_zero G (by rw [hx]; simp [hG])⟩
  have hz : z.blocks = (a + b + c) ::ₘ X := rfl
  obtain ⟨p1, p2, p3⟩ := tf_pb hx hz
  obtain ⟨e1, i1, c1⟩ := pb_atom x z p1
  obtain ⟨e2, i2, c2⟩ := pb_atom x z p2
  obtain ⟨e3, i3, c3⟩ := pb_atom x z p3
  let Z : Set.Ici x := ⟨z, le_trans i1.cov.le c1.le⟩
  let E1 : Set.Ici x := ⟨e1, i1.cov.le⟩
  let E2 : Set.Ici x := ⟨e2, i2.cov.le⟩
  let E3 : Set.Ici x := ⟨e3, i3.cov.le⟩
  obtain ⟨u1, v1, j1⟩ := isAt_of_cov (push_atom x y Φ E1 i1.cov)
  obtain ⟨u2, v2, j2⟩ := isAt_of_cov (push_atom x y Φ E2 i2.cov)
  obtain ⟨u3, v3, j3⟩ := isAt_of_cov (push_atom x y Φ E3 i3.cov)
  have q1 := pb_of_cov j1 (push_cov x y Φ (E := E1) (Z := Z) c1)
  have q2 := pb_of_cov j2 (push_cov x y Φ (E := E2) (Z := Z) c2)
  have q3 := pb_of_cov j3 (push_cov x y Φ (E := E3) (Z := Z) c3)
  have hall : ∀ p q, PB y.blocks (Φ Z).1.blocks p q →
      PEq p q u1 v1 ∨ PEq p q u2 v2 ∨ PEq p q u3 v3 := by
    intro p q hpq
    obtain ⟨e', ie', ce'⟩ := pb_atom y (Φ Z).1 hpq
    let F : Set.Ici y := ⟨e', ie'.cov.le⟩
    have cF : (Φ.symm F).1 ⋖ Z.1 := by
      have := pull_cov x y Φ (E := F) (Z := Φ Z) ce'
      rwa [OrderIso.symm_apply_apply] at this
    obtain ⟨a', b', ja⟩ := isAt_of_cov (pull_atom x y Φ F ie'.cov)
    have hab' := ja.ne' hn
    obtain ⟨ha', hb'⟩ := x3 hn h0x hx hz pab pac pbc (pb_of_cov ja cF)
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact absurd rfl hab'
    · exact Or.inl (back x y Φ (E := E1) i1 j1 (F := F) ie' ja)
    · exact Or.inr (Or.inl (back x y Φ (E := E2) i2 j2 (F := F) ie' ja))
    · exact Or.inl (back x y Φ (E := E1) i1 j1 (F := F) ie' ja.swap)
    · exact absurd rfl hab'
    · exact Or.inr (Or.inr (back x y Φ (E := E3) i3 j3 (F := F) ie' ja))
    · exact Or.inr (Or.inl (back x y Φ (E := E2) i2 j2 (F := F) ie' ja.swap))
    · exact Or.inr (Or.inr (back x y Φ (E := E3) i3 j3 (F := F) ie' ja.swap))
    · exact absurd rfl hab'
  have dist : ∀ {E E' : Set.Ici x} {p q p' q' : Multiset α} {u v u' v' : Multiset β},
      IsAt x E.1 p q → IsAt x E'.1 p' q' → IsAt y (Φ E).1 u v → IsAt y (Φ E').1 u' v' →
      PEq u v u' v' → PEq p q p' q' := by
    intro E E' p q p' q' u v u' v' k k' l l' hp
    have : (Φ E).1 = (Φ E').1 := l.eq (l'.of_peq hp.symm')
    have hEE : E = E' := Φ.injective (Subtype.ext this)
    rw [hEE] at k
    exact k.pair k'
  have n12 : ¬ PEq u1 v1 u2 v2 := fun hp => by
    rcases dist (E := E1) (E' := E2) i1 i2 j1 j2 hp with ⟨-, e⟩ | ⟨e, -⟩
    · exact nbc e
    · exact nac e
  have n13 : ¬ PEq u1 v1 u3 v3 := fun hp => by
    rcases dist (E := E1) (E' := E3) i1 i3 j1 j3 hp with ⟨e, -⟩ | ⟨e, -⟩
    · exact nab e
    · exact nac e
  have n23 : ¬ PEq u2 v2 u3 v3 := fun hp => by
    rcases dist (E := E2) (E' := E3) i2 i3 j2 j3 hp with ⟨e, -⟩ | ⟨e, -⟩
    · exact nab e
    · exact nac e
  obtain ⟨g, h, i, hgh, hgi, hhi, k1, k2, k3⟩ := y3 hny h0y q1 q2 q3 n12 n13 n23 hall
  exact ⟨g, h, i, hgh, hgi, hhi, ⟨E1, i1, j1.of_peq k1⟩, ⟨E2, i2, j2.of_peq k2⟩,
    ⟨E3, i3, j3.of_peq k3⟩⟩

/-- **(P)** The two pairs of a pure two-pair element of `x` go to disjoint pairs of `y`. -/
theorem pair_push (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (hn : x.blocks.Nodup) (hny : y.blocks.Nodup) {a b c d : Multiset α}
    {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ X) (s1 : a ≠ c + d)
    (s2 : b ≠ c + d) (s3 : c ≠ a + b) (s4 : d ≠ a + b) {u v u' v' : Multiset β}
    (k : AR x y Φ a b u v) (k' : AR x y Φ c d u' v') :
    u ≠ u' ∧ u ≠ v' ∧ v ≠ u' ∧ v ≠ v' := by
  have h0x : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have h0y : ∀ w ∈ y.blocks, w ≠ 0 := y.blocks_ne_zero
  obtain ⟨nab, nac, nad, nbc, nbd, ncd⟩ := nodup4 hn hx
  have a0 : a ≠ 0 := h0x a (by rw [hx]; simp)
  let z : MultisetPartition s := ⟨(a + b) ::ₘ (c + d) ::ₘ X,
    by rw [← x.sum_blocks, hx]; simp [add_assoc],
    by
      intro G hG
      simp only [Multiset.mem_cons] at hG
      rcases hG with rfl | rfl | hG
      · intro h0
        have := congrArg Multiset.card h0
        simp only [Multiset.card_add, Multiset.card_zero] at this
        exact a0 (Multiset.card_eq_zero.mp (by omega))
      · intro h0
        have c0 : c ≠ 0 := h0x c (by rw [hx]; simp)
        have := congrArg Multiset.card h0
        simp only [Multiset.card_add, Multiset.card_zero] at this
        exact c0 (Multiset.card_eq_zero.mp (by omega))
      · exact x.blocks_ne_zero G (by rw [hx]; simp [hG])⟩
  have hz : z.blocks = (a + b) ::ₘ (c + d) ::ₘ X := rfl
  have p1 : PB x.blocks z.blocks a b :=
    ⟨c ::ₘ d ::ₘ X, hx, c, d, (a + b) ::ₘ X, by rw [Multiset.cons_swap (a + b) c,
      Multiset.cons_swap (a + b) d], by rw [hz, Multiset.cons_swap]⟩
  have p2 : PB x.blocks z.blocks c d :=
    ⟨a ::ₘ b ::ₘ X, by rw [hx, Multiset.cons_swap b c, Multiset.cons_swap a c,
      Multiset.cons_swap b d, Multiset.cons_swap a d], a, b, (c + d) ::ₘ X,
      by rw [Multiset.cons_swap (c + d) a, Multiset.cons_swap (c + d) b], by rw [hz]⟩
  obtain ⟨e1, i1, c1⟩ := pb_atom x z p1
  obtain ⟨e2, i2, c2⟩ := pb_atom x z p2
  obtain ⟨E, iE, jE⟩ := k
  obtain ⟨E', iE', jE'⟩ := k'
  have hE1 : E.1 = e1 := iE.eq i1
  have hE2 : E'.1 = e2 := iE'.eq i2
  let Z : Set.Ici x := ⟨z, le_trans i1.cov.le c1.le⟩
  have cE : E.1 ⋖ Z.1 := by rw [hE1]; exact c1
  have cE' : E'.1 ⋖ Z.1 := by rw [hE2]; exact c2
  have q1 := pb_of_cov jE (push_cov x y Φ (E := E) (Z := Z) cE)
  have q2 := pb_of_cov jE' (push_cov x y Φ (E := E') (Z := Z) cE')
  have hall : ∀ p q, PB y.blocks (Φ Z).1.blocks p q → PEq p q u v ∨ PEq p q u' v' := by
    intro p q hpq
    obtain ⟨e', ie', ce'⟩ := pb_atom y (Φ Z).1 hpq
    let F : Set.Ici y := ⟨e', ie'.cov.le⟩
    have cF : (Φ.symm F).1 ⋖ Z.1 := by
      have := pull_cov x y Φ (E := F) (Z := Φ Z) ce'
      rwa [OrderIso.symm_apply_apply] at this
    obtain ⟨a', b', ja⟩ := isAt_of_cov (pull_atom x y Φ F ie'.cov)
    rcases x2 hn h0x hx hz s1 s2 s3 s4 (pb_of_cov ja cF) with h | h
    · exact Or.inl (back x y Φ (E := E) iE jE (F := F) ie' (ja.of_peq h))
    · exact Or.inr (back x y Φ (E := E') iE' jE' (F := F) ie' (ja.of_peq h))
  have n12 : ¬ PEq u v u' v' := by
    intro hp
    have : (Φ E).1 = (Φ E').1 := jE.eq (jE'.of_peq hp.symm')
    have hEE : E = E' := Φ.injective (Subtype.ext this)
    rw [hEE] at iE
    rcases iE.pair iE' with ⟨e, -⟩ | ⟨e, -⟩
    · exact nac e
    · exact nad e
  exact y2 hny h0y q1 q2 n12 hall

theorem ar_ex (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {a b : Multiset α} {X : Multiset (Multiset α)} (hx : x.blocks = a ::ₘ b ::ₘ X) :
    ∃ u v, AR x y Φ a b u v := by
  obtain ⟨e, he, -⟩ := isAt_exists x hx
  let E : Set.Ici x := ⟨e, he.cov.le⟩
  obtain ⟨u, v, j⟩ := isAt_of_cov (push_atom x y Φ E he.cov)
  exact ⟨u, v, E, he, j⟩

theorem ar_ex' (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {a b : Multiset α} (ha : a ∈ x.blocks) (hb : b ∈ x.blocks) (hab : a ≠ b) :
    ∃ u v, AR x y Φ a b u v := by
  have hb' : b ∈ x.blocks.erase a := (Multiset.mem_erase_of_ne (Ne.symm hab)).mpr hb
  exact ar_ex x y Φ (X := (x.blocks.erase a).erase b)
    (by rw [Multiset.cons_erase hb', Multiset.cons_erase ha])

theorem AR.fun' {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
    {a b : Multiset α} {u v u' v' : Multiset β} (h : AR x y Φ a b u v) (h' : AR x y Φ a b u' v') :
    PEq u v u' v' := by
  obtain ⟨E, i, j⟩ := h
  obtain ⟨E', i', j'⟩ := h'
  have : E = E' := Subtype.ext (i.eq i')
  rw [this] at j
  exact j.pair j'

theorem AR.inj' {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
    {a b c d : Multiset α} {u v : Multiset β} (h : AR x y Φ a b u v) (h' : AR x y Φ c d u v) :
    PEq a b c d := by
  obtain ⟨E, i, j⟩ := h
  obtain ⟨E', i', j'⟩ := h'
  have : E = E' := Φ.injective (Subtype.ext (j.eq j'))
  rw [this] at i
  exact i.pair i'

theorem AR.swl {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
    {a b : Multiset α} {u v : Multiset β} (h : AR x y Φ a b u v) : AR x y Φ b a u v := by
  obtain ⟨E, i, j⟩ := h; exact ⟨E, i.swap, j⟩

theorem AR.swr {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
    {a b : Multiset α} {u v : Multiset β} (h : AR x y Φ a b u v) : AR x y Φ a b v u := by
  obtain ⟨E, i, j⟩ := h; exact ⟨E, i, j.swap⟩

theorem AR.of_peq {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
    {a b : Multiset α} {u v u' v' : Multiset β} (h : AR x y Φ a b u v) (hp : PEq u v u' v') :
    AR x y Φ a b u' v' := by
  obtain ⟨E, i, j⟩ := h; exact ⟨E, i, j.of_peq hp⟩

theorem AR.mem' {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
    (hny : y.blocks.Nodup) {a b : Multiset α} {u v : Multiset β} (h : AR x y Φ a b u v) :
    u ∈ y.blocks ∧ v ∈ y.blocks ∧ u ≠ v := by
  obtain ⟨E, -, j⟩ := h; exact ⟨j.mem_l, j.mem_r, j.ne' hny⟩


/-- From a block map carrying every pair to its atom image: the map of blocks and the atoms. -/
theorem assemble (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (hn : x.blocks.Nodup) (hcard : x.blocks.card = y.blocks.card) (σ : Multiset α → Multiset β)
    (hσW : ∀ a ∈ x.blocks, σ a ∈ y.blocks)
    (hσinj : ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, σ a = σ b → a = b)
    (hR : ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, a ≠ b → AR x y Φ a b (σ a) (σ b)) :
    x.blocks.map σ = y.blocks ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (σ a) (σ b) := by
  refine ⟨?_, ?_⟩
  · have hnd : (x.blocks.map σ).Nodup := Multiset.Nodup.map_on (fun a ha b hb h => hσinj a ha b hb h) hn
    have hle : x.blocks.map σ ≤ y.blocks := (Multiset.le_iff_subset hnd).mpr (fun u hu => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu
      exact hσW a ha)
    exact Multiset.eq_of_le_of_card_le hle (by rw [Multiset.card_map]; omega)
  · intro e a b he
    obtain ⟨E, iE, jE⟩ := hR a he.mem_l b he.mem_r (he.ne' hn)
    have : E = e := Subtype.ext (iE.eq he)
    rw [← this]; exact jE


/-- The two largest blocks (by size). -/
theorem two_max {W : Multiset (Multiset α)} (hk : 2 ≤ W.card) :
    ∃ M1 M2 X, W = M1 ::ₘ M2 ::ₘ X ∧ (∀ w ∈ W, w.card ≤ M1.card) ∧
      (∀ w ∈ X, w.card ≤ M2.card) := by
  have hne : W.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < W.card by omega)
    exact ⟨w, Multiset.mem_toFinset.mpr hw⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image W.toFinset Multiset.card hne
  rw [Multiset.mem_toFinset] at ha
  have hcE : 1 ≤ (W.erase a).card := by
    have := Multiset.card_erase_add_one ha; omega
  have hne' : (W.erase a).toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (W.erase a).card by omega)
    exact ⟨w, Multiset.mem_toFinset.mpr hw⟩
  obtain ⟨b, hb, hmax'⟩ := Finset.exists_max_image (W.erase a).toFinset Multiset.card hne'
  rw [Multiset.mem_toFinset] at hb
  refine ⟨a, b, (W.erase a).erase b, by rw [Multiset.cons_erase hb, Multiset.cons_erase ha],
    fun w hw => hmax w (Multiset.mem_toFinset.mpr hw), fun w hw => ?_⟩
  exact hmax' w (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hw))


theorem card_add' (a b : Multiset α) : (a + b).card = a.card + b.card := Multiset.card_add a b

/-- Two pages `{M1,M2,w}`, `{M1,M2,w'}` with the same image edge `PQ` are oriented alike, as soon
as one of the two cross pairs is pure. -/
theorem orient_lemma (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (hn : x.blocks.Nodup) (hny : y.blocks.Nodup)
    {M1 M2 w w' : Multiset α} {RA RB : Multiset (Multiset α)}
    (hA : x.blocks = M1 ::ₘ w ::ₘ M2 ::ₘ w' ::ₘ RA)
    (hB : x.blocks = M2 ::ₘ w ::ₘ M1 ::ₘ w' ::ₘ RB) (hww : w ≠ w')
    (a2 : w ≠ M2 + w') (a3 : M2 ≠ M1 + w) (a4 : w' ≠ M1 + w)
    (b1 : M2 ≠ M1 + w') (b2 : w ≠ M1 + w') (b4 : w' ≠ M2 + w)
    {P Q r g h r' : Multiset β} (R12 : AR x y Φ M1 M2 P Q) (R1 : AR x y Φ M1 w P r)
    (R2 : AR x y Φ M2 w Q r) (S12 : AR x y Φ M1 M2 g h) (S1 : AR x y Φ M1 w' g r')
    (S2 : AR x y Φ M2 w' h r') :
    AR x y Φ M1 w' P r' ∧ AR x y Φ M2 w' Q r' := by
  rcases R12.fun' S12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨S1, S2⟩
  · exfalso
    by_cases e : M1 = M2 + w'
    · have b3 : M1 ≠ M2 + w := fun e' => hww (add_left_cancel (e'.symm.trans e))
      have := pair_push x y Φ hn hny hB b1 b2 b3 b4 R2 S1
      exact this.1 rfl
    · have := pair_push x y Φ hn hny hA e a2 a3 a4 R1 S2
      exact this.1 rfl

omit [DecidableEq β] in
/-- Four different members of a multiset in front. -/
theorem decomp4 {γ : Type*} [DecidableEq γ] {W : Multiset γ} {u1 u2 u3 u4 : γ} (h1 : u1 ∈ W)
    (h2 : u2 ∈ W) (h3 : u3 ∈ W) (h4 : u4 ∈ W) (n12 : u1 ≠ u2) (n13 : u1 ≠ u3) (n14 : u1 ≠ u4)
    (n23 : u2 ≠ u3) (n24 : u2 ≠ u4) (n34 : u3 ≠ u4) :
    ∃ R, W = u1 ::ₘ u2 ::ₘ u3 ::ₘ u4 ::ₘ R := by
  have e2 : u2 ∈ W.erase u1 := (Multiset.mem_erase_of_ne (Ne.symm n12)).mpr h2
  have e3 : u3 ∈ (W.erase u1).erase u2 :=
    (Multiset.mem_erase_of_ne (Ne.symm n23)).mpr ((Multiset.mem_erase_of_ne (Ne.symm n13)).mpr h3)
  have e4 : u4 ∈ ((W.erase u1).erase u2).erase u3 :=
    (Multiset.mem_erase_of_ne (Ne.symm n34)).mpr ((Multiset.mem_erase_of_ne (Ne.symm n24)).mpr
      ((Multiset.mem_erase_of_ne (Ne.symm n14)).mpr h4))
  exact ⟨_, by rw [Multiset.cons_erase e4, Multiset.cons_erase e3, Multiset.cons_erase e2,
    Multiset.cons_erase h1]⟩

/-- **Pairwise different blocks, at least four.** Every isomorphism of the upper intervals comes
from a bijection of the blocks. -/
theorem thm_distinct (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hk : 4 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have hny : y.blocks.Nodup := nodup_of_ici_iso x y Φ hn (by omega)
  have hcard := (card_le_of_ici_iso x y Φ (by omega)).2
  obtain ⟨M1, M2, X, hx, cM1, cM2⟩ := two_max (W := x.blocks) (by omega)
  have h0 := x.blocks_ne_zero
  have hn' := hn
  rw [hx] at hn'
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn'
  obtain ⟨⟨n12, hM1X⟩, hM2X, hXn⟩ := hn'
  have memX : ∀ v ∈ X, v ∈ x.blocks := fun v hv => by rw [hx]; simp [hv]
  have m1 : M1 ∈ x.blocks := by rw [hx]; simp
  have m2 : M2 ∈ x.blocks := by rw [hx]; simp
  have tri : ∀ w ∈ x.blocks, w = M1 ∨ w = M2 ∨ w ∈ X := by
    intro w hw; rw [hx] at hw; simpa using hw
  have nX1 : ∀ v ∈ X, v ≠ M1 := fun v hv e => hM1X (e ▸ hv)
  have nX2 : ∀ v ∈ X, v ≠ M2 := fun v hv e => hM2X (e ▸ hv)
  have pos : ∀ v ∈ x.blocks, 0 < v.card := fun v hv => nz_card (h0 v hv)
  have p1 := pos M1 m1
  have p2 := pos M2 m2
  have k12 := cM1 M2 m2
  have nb : ∀ {v u w : Multiset α}, v.card < u.card + w.card → v ≠ u + w := fun h e => by
    rw [e, card_add'] at h; omega
  have hXc : 2 ≤ X.card := by
    have := congrArg Multiset.card hx; simp at this; omega
  -- the pages
  have page : ∀ w ∈ X, ∃ g h i, g ≠ h ∧ g ≠ i ∧ h ≠ i ∧ AR x y Φ M1 M2 g h ∧
      AR x y Φ M1 w g i ∧ AR x y Φ M2 w h i := by
    intro w hw
    have hxw : x.blocks = M1 ::ₘ M2 ::ₘ w ::ₘ X.erase w := by rw [hx, Multiset.cons_erase hw]
    have pw := pos w (memX w hw)
    have kw := cM2 w hw
    have nX : ∀ z : Multiset α, M2.card < z.card → z ∉ X.erase w := fun z hz hm => by
      have := cM2 z (Multiset.mem_of_mem_erase hm); omega
    exact tri_push x y Φ hn hny hxw (nX _ (by rw [card_add']; omega))
      (nX _ (by rw [card_add']; omega)) (nX _ (by rw [card_add']; omega))
  obtain ⟨x0, hx0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
  obtain ⟨P, Q, r0, nPQ, -, -, R12, R10, R20⟩ := page x0 hx0
  have align : ∀ w ∈ X, ∃ r, AR x y Φ M1 w P r ∧ AR x y Φ M2 w Q r := by
    intro w hw
    by_cases e : w = x0
    · subst e; exact ⟨r0, R10, R20⟩
    obtain ⟨g, h, r, -, -, -, S12, S1, S2⟩ := page w hw
    have q0 := pos x0 (memX x0 hx0)
    have qw := pos w (memX w hw)
    have k0 := cM2 x0 hx0
    have kw := cM2 w hw
    obtain ⟨RA, hA⟩ := decomp4 m1 (memX x0 hx0) m2 (memX w hw) (Ne.symm (nX1 x0 hx0)) n12
      (Ne.symm (nX1 w hw)) (nX2 x0 hx0) (Ne.symm e) (Ne.symm (nX2 w hw))
    obtain ⟨RB, hB⟩ := decomp4 m2 (memX x0 hx0) m1 (memX w hw) (Ne.symm (nX2 x0 hx0))
      (Ne.symm n12) (Ne.symm (nX2 w hw)) (nX1 x0 hx0) (Ne.symm e) (Ne.symm (nX1 w hw))
    exact ⟨r, orient_lemma x y Φ hn hny hA hB (Ne.symm e) (nb (by omega)) (nb (by omega))
      (nb (by omega)) (nb (by omega)) (nb (by omega)) (nb (by omega)) R12 R10 R20 S12 S1 S2⟩
  let rf : Multiset α → Multiset β := fun w =>
    Classical.epsilon (fun r => AR x y Φ M1 w P r ∧ AR x y Φ M2 w Q r)
  have hrf : ∀ w ∈ X, AR x y Φ M1 w P (rf w) ∧ AR x y Φ M2 w Q (rf w) := fun w hw =>
    Classical.epsilon_spec (p := fun r => AR x y Φ M1 w P r ∧ AR x y Φ M2 w Q r) (align w hw)
  have rP : ∀ w ∈ X, P ≠ rf w := fun w hw => ((hrf w hw).1.mem' hny).2.2
  have rQ : ∀ w ∈ X, Q ≠ rf w := fun w hw => ((hrf w hw).2.mem' hny).2.2
  have rinj : ∀ w ∈ X, ∀ w' ∈ X, rf w = rf w' → w = w' := by
    intro w hw w' hw' e
    have A := (hrf w hw).1
    have A' := (hrf w' hw').1
    rw [← e] at A'
    rcases A.inj' A' with ⟨-, e'⟩ | ⟨-, e'⟩
    · exact e'
    · exact absurd e' (nX1 w hw)
  -- the blocks of `y`
  have hyb : y.blocks = P ::ₘ Q ::ₘ X.map rf := by
    have hnd : (P ::ₘ Q ::ₘ X.map rf).Nodup := by
      refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
      · simp only [Multiset.mem_cons, Multiset.mem_map, not_or, not_exists, not_and]
        exact ⟨nPQ, fun w hw e => rP w hw e.symm⟩
      · simp only [Multiset.mem_map, not_exists, not_and]
        exact fun w hw e => rQ w hw e.symm
      · exact Multiset.Nodup.map_on (fun a ha b hb h => rinj a ha b hb h) hXn
    have hle : P ::ₘ Q ::ₘ X.map rf ≤ y.blocks := (Multiset.le_iff_subset hnd).mpr (by
      intro u hu
      simp only [Multiset.mem_cons, Multiset.mem_map] at hu
      rcases hu with rfl | rfl | ⟨w, hw, rfl⟩
      · exact (R12.mem' hny).1
      · exact (R12.mem' hny).2.1
      · exact ((hrf w hw).1.mem' hny).2.1)
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    have := congrArg Multiset.card hx
    simp at this ⊢; omega
  have ymem : ∀ p ∈ y.blocks, p = P ∨ p = Q ∨ ∃ w ∈ X, p = rf w := by
    intro p hp
    rw [hyb] at hp
    simp only [Multiset.mem_cons, Multiset.mem_map] at hp
    rcases hp with h | h | ⟨w, hw, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨w, hw, h.symm⟩)
  -- an edge inside `X` avoids `P`, `Q`
  have noPQ : ∀ a ∈ X, ∀ b ∈ X, ∀ u v, AR x y Φ a b u v → u ≠ P ∧ u ≠ Q := by
    intro a ha b hb u v C
    obtain ⟨-, mv, huv⟩ := C.mem' hny
    constructor
    · rintro rfl
      rcases ymem v mv with rfl | rfl | ⟨w, hw, rfl⟩
      · exact huv rfl
      · rcases C.inj' R12 with ⟨e, -⟩ | ⟨e, -⟩
        · exact nX1 a ha e
        · exact nX2 a ha e
      · rcases C.inj' (hrf w hw).1 with ⟨e, -⟩ | ⟨-, e⟩
        · exact nX1 a ha e
        · exact nX1 b hb e
    · rintro rfl
      rcases ymem v mv with rfl | rfl | ⟨w, hw, rfl⟩
      · rcases C.inj' R12.swr with ⟨e, -⟩ | ⟨e, -⟩
        · exact nX1 a ha e
        · exact nX2 a ha e
      · exact huv rfl
      · rcases C.inj' (hrf w hw).2 with ⟨e, -⟩ | ⟨-, e⟩
        · exact nX2 a ha e
        · exact nX2 b hb e
  -- an edge `ab` inside `X` avoids `r w` when `w ≠ a + b`
  have avoid : ∀ a ∈ X, ∀ b ∈ X, ∀ w ∈ X, a ≠ b → w ≠ a → w ≠ b → w ≠ a + b →
      ∀ p q, AR x y Φ a b p q → p ≠ rf w ∧ q ≠ rf w := by
    intro a ha b hb w hw hab hwa hwb hs p q C
    have ka := cM2 a ha
    have kb := cM2 b hb
    have qw := pos w (memX w hw)
    by_cases e : M2 = a + b
    · have e' : M1 ≠ a + b := fun h => n12 (h.trans e.symm)
      obtain ⟨R, hR⟩ := decomp4 (memX a ha) (memX b hb) (memX w hw) m1 hab (Ne.symm hwa)
        (nX1 a ha) (Ne.symm hwb) (nX1 b hb) (nX1 w hw)
      have := pair_push x y Φ hn hny hR (nb (by omega)) (nb (by omega)) hs e' C
        (hrf w hw).1.swl.swr
      exact ⟨this.1, this.2.2.1⟩
    · obtain ⟨R, hR⟩ := decomp4 (memX a ha) (memX b hb) (memX w hw) m2 hab (Ne.symm hwa)
        (nX2 a ha) (Ne.symm hwb) (nX2 b hb) (nX2 w hw)
      have := pair_push x y Φ hn hny hR (nb (by omega)) (nb (by omega)) hs e C
        (hrf w hw).2.swl.swr
      exact ⟨this.1, this.2.2.1⟩
  -- the edges inside `X`, by descending induction on the size of the sum
  have edges : ∀ n, ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 2 * M1.card - (a + b).card = n →
      AR x y Φ a b (rf a) (rf b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha b hb hab hn0
    obtain ⟨p, q, C⟩ := ar_ex' x y Φ (memX a ha) (memX b hb) hab
    obtain ⟨mp, mq, hpq⟩ := C.mem' hny
    have np := noPQ a ha b hb p q C
    have nq := noPQ a ha b hb q p C.swr
    obtain ⟨w1, hw1, rfl⟩ : ∃ w ∈ X, p = rf w := by
      rcases ymem p mp with h | h | h
      · exact absurd h np.1
      · exact absurd h np.2
      · exact h
    obtain ⟨w2, hw2, rfl⟩ : ∃ w ∈ X, q = rf w := by
      rcases ymem q mq with h | h | h
      · exact absurd h nq.1
      · exact absurd h nq.2
      · exact h
    have w12 : w1 ≠ w2 := fun e => hpq (by rw [e])
    have ka := cM1 a (memX a ha)
    have kb := cM1 b (memX b hb)
    have qa := pos a (memX a ha)
    have qb := pos b (memX b hb)
    -- each `wi` is `a`, `b` or `a + b`
    have where1 : w1 = a ∨ w1 = b ∨ w1 = a + b := by
      by_contra hc; push Not at hc
      exact (avoid a ha b hb w1 hw1 hab hc.1 hc.2.1 hc.2.2 _ _ C).1 rfl
    have where2 : w2 = a ∨ w2 = b ∨ w2 = a + b := by
      by_contra hc; push Not at hc
      exact (avoid a ha b hb w2 hw2 hab hc.1 hc.2.1 hc.2.2 _ _ C).2 rfl
    -- the edges from `a` and `b` to `z = a + b` are already known
    have up : ∀ z ∈ X, z = a + b → AR x y Φ a z (rf a) (rf z) ∧ AR x y Φ b z (rf b) (rf z) := by
      intro z hz ez
      have kz := cM1 z (memX z hz)
      have za : a ≠ z := fun h => by rw [ez] at h; exact add_ne_left' (h0 b (memX b hb)) h.symm
      have zb : b ≠ z := fun h => by
        rw [ez, add_comm] at h; exact add_ne_left' (h0 a (memX a ha)) h.symm
      have cz : z.card = a.card + b.card := by rw [ez, card_add']
      refine ⟨ih _ ?_ a ha z hz za rfl, ih _ ?_ b hb z hz zb rfl⟩
      · rw [← hn0, card_add', card_add']; omega
      · rw [← hn0, card_add', card_add']; omega
    have hp : PEq (rf w1) (rf w2) (rf a) (rf b) := by
      rcases where1 with rfl | rfl | e1 <;> rcases where2 with rfl | rfl | e2
      · exact absurd rfl w12
      · exact PEq.refl' _ _
      · exfalso
        obtain ⟨Ua, -⟩ := up w2 hw2 e2
        rcases C.inj' Ua with ⟨-, e⟩ | ⟨e, -⟩
        · exact absurd e (by rw [e2, add_comm]; exact (add_ne_left' (h0 w1 (memX w1 hw1))).symm)
        · exact w12 e
      · exact PEq.swap' _ _
      · exact absurd rfl w12
      · exfalso
        obtain ⟨-, Ub⟩ := up w2 hw2 e2
        rcases C.inj' Ub with ⟨e, -⟩ | ⟨e, -⟩
        · exact hab e
        · exact absurd e (by rw [e2]; exact (add_ne_left' (h0 w1 (memX w1 hw1))).symm)
      · exfalso
        obtain ⟨Ua, -⟩ := up w1 hw1 e1
        rcases C.swr.inj' Ua with ⟨-, e⟩ | ⟨e, -⟩
        · exact absurd e (by rw [e1, add_comm]; exact (add_ne_left' (h0 w2 (memX w2 hw2))).symm)
        · exact w12 e.symm
      · exfalso
        obtain ⟨-, Ub⟩ := up w1 hw1 e1
        rcases C.swr.inj' Ub with ⟨e, -⟩ | ⟨e, -⟩
        · exact hab e
        · exact absurd e (by rw [e1]; exact (add_ne_left' (h0 w2 (memX w2 hw2))).symm)
      · exact absurd (e1.trans e2.symm) w12
    exact C.of_peq hp
  have E : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → AR x y Φ a b (rf a) (rf b) :=
    fun a ha b hb hab => edges _ a ha b hb hab rfl
  -- the block map
  let σ : Multiset α → Multiset β := fun w => if w = M1 then P else if w = M2 then Q else rf w
  have s1 : σ M1 = P := by simp [σ]
  have s2 : σ M2 = Q := by simp [σ, Ne.symm n12]
  have sX : ∀ w ∈ X, σ w = rf w := fun w hw => by simp [σ, nX1 w hw, nX2 w hw]
  refine ⟨σ, assemble x y Φ hn hcard σ ?_ ?_ ?_⟩
  · intro w hw
    rcases tri w hw with rfl | rfl | hw'
    · rw [s1]; exact (R12.mem' hny).1
    · rw [s2]; exact (R12.mem' hny).2.1
    · rw [sX w hw']; exact ((hrf w hw').1.mem' hny).2.1
  · intro u hu w hw h
    rcases tri u hu with rfl | rfl | hu' <;> rcases tri w hw with rfl | rfl | hw'
    · rfl
    · rw [s1, s2] at h; exact absurd h nPQ
    · rw [s1, sX w hw'] at h; exact absurd h (rP w hw')
    · rw [s1, s2] at h; exact absurd h.symm nPQ
    · rfl
    · rw [s2, sX w hw'] at h; exact absurd h (rQ w hw')
    · rw [s1, sX u hu'] at h; exact absurd h.symm (rP u hu')
    · rw [s2, sX u hu'] at h; exact absurd h.symm (rQ u hu')
    · rw [sX u hu', sX w hw'] at h; exact rinj u hu' w hw' h
  · intro u hu w hw huw
    rcases tri u hu with rfl | rfl | hu' <;> rcases tri w hw with rfl | rfl | hw'
    · exact absurd rfl huw
    · rw [s1, s2]; exact R12
    · rw [s1, sX w hw']; exact (hrf w hw').1
    · rw [s1, s2]; exact R12.swl.swr
    · exact absurd rfl huw
    · rw [s2, sX w hw']; exact (hrf w hw').2
    · rw [s1, sX u hu']; exact (hrf u hu').1.swl.swr
    · rw [s2, sX u hu']; exact (hrf u hu').2.swl.swr
    · rw [sX u hu', sX w hw']; exact E u hu' w hw' huw

end base45b

end OMA.S_oeis_a369713
