import ClassificationUpper4

/-!
# Upper intervals, distinct blocks: the induction `Thm(k−1) → Thm(k)` for `k ≥ 6`

`Thm α β m`: if the blocks of `x` and of `y` are pairwise different, `m` blocks in `x`, then every
`Φ : [x,1̂] ≃o [y,1̂]` acts on the atoms along a bijection `π` of the blocks.

* `RelF`, `relF_*`: the relation "`Φ` sends the atom merging `u, v` to the atom merging `a, b`".
* `restr`: `[e, 1̂] ≃o [Φ e, 1̂]`.
* `pure_atoms` (`c + d ∉ {a, b}`: only two atoms below), `impure_unique` (`c + d = a`: one common
  upper cover), `exists_other` (another common upper cover on the image side).
* `merged_big`, `pure_small`: the two halves of the degree count in `[ab, 1̂]`.
* `merged_fixed`: `ρ (a + b) = a' + b'` (at least six blocks).
* `local_of_fixed`: given `ρ (a + b) = a' + b'`, the local step for any number of blocks.
* `atoms_of_local6`: assembly through a block `M` of largest size (`k ≥ 6`).
* `thm_step6`: `Thm(k−1) → Thm(k)` for `k ≥ 6`; `thm_all5`: `Thm(5) → ∀ k ≥ 5, Thm(k)`.
* `final_of_thm5`: with `transfer_rel`, assuming `Thm(5)`.
-/


namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5pre

variable {α : Type*} [DecidableEq α]

theorem exists_max_card (R : Multiset (Multiset α)) (h : R ≠ 0) :
    ∃ q ∈ R, ∀ r ∈ R, r.card ≤ q.card := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image R.toFinset Multiset.card
    (by obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h; exact ⟨a, Multiset.mem_toFinset.mpr ha⟩)
  exact ⟨q, Multiset.mem_toFinset.mp hq, fun r hr => hmax r (Multiset.mem_toFinset.mpr hr)⟩

end upper5pre

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5c

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- `Φ` sends the atom merging `u, v` to the atom merging `a, b`. -/
def RelF (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    (u v : Multiset α) (a b : Multiset β) : Prop :=
  ∃ e : Set.Ici x, IsAt x e.1 u v ∧ IsAt y (Φ e).1 a b

theorem atom_image (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)
    {e : Set.Ici x} {u v : Multiset α} (h : IsAt x e.1 u v) : ∃ a b, IsAt y (Φ e).1 a b := by
  have h1 : fI x e = 1 := (fI_one_iff x e).mpr h.cov
  have h2 : fI y (Φ e) = 1 := by rw [fI_iso]; exact h1
  exact isAt_of_cov ((fI_one_iff y _).mp h2)

theorem IsAt.ne_of_nodup {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b)
    (hn : x.blocks.Nodup) : a ≠ b := by
  obtain ⟨X, h1, -⟩ := h
  rw [h1] at hn
  intro e; rw [e] at hn; simp at hn

theorem IsAt.mem1 {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) :
    a ∈ x.blocks := by
  obtain ⟨X, h1, -⟩ := h; rw [h1]; simp

theorem IsAt.mem2 {x e : MultisetPartition s} {a b : Multiset α} (h : IsAt x e a b) :
    b ∈ x.blocks := h.swap.mem1

theorem atom_exists (x : MultisetPartition s) (hn : x.blocks.Nodup) {u v : Multiset α}
    (hu : u ∈ x.blocks) (hv : v ∈ x.blocks) (huv : u ≠ v) : ∃ e : Set.Ici x, IsAt x e.1 u v := by
  have hv' : v ∈ x.blocks.erase u := (hn.mem_erase_iff).mpr ⟨Ne.symm huv, hv⟩
  have hTe : x.blocks = u ::ₘ v ::ₘ (x.blocks.erase u).erase v := by
    rw [Multiset.cons_erase hv', Multiset.cons_erase hu]
  obtain ⟨e, he, -⟩ := isAt_exists x hTe
  exact ⟨⟨e, he.cov.le⟩, he⟩

section relF
variable (x : MultisetPartition s) (y : MultisetPartition t) (Φ : Set.Ici x ≃o Set.Ici y)

theorem relF_fun : ∀ u v a b c d, RelF x y Φ u v a b → RelF x y Φ u v c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rintro u v a b c d ⟨e, he, ha⟩ ⟨e', he', hc⟩
  have : e = e' := Subtype.ext (he.eq he')
  subst this
  exact ha.pair hc

theorem relF_inj : ∀ u v u' v' a b, RelF x y Φ u v a b → RelF x y Φ u' v' a b →
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rintro u v u' v' a b ⟨e, he, ha⟩ ⟨e', he', ha'⟩
  have h1 : Φ e = Φ e' := Subtype.ext (ha.eq ha')
  have : e = e' := Φ.injective h1
  subst this
  exact he.pair he'

theorem relF_sw : ∀ u v a b, RelF x y Φ u v a b → RelF x y Φ u v b a := by
  rintro u v a b ⟨e, he, ha⟩; exact ⟨e, he, ha.swap⟩

theorem relF_sym : ∀ u v a b, RelF x y Φ u v a b → RelF x y Φ v u a b := by
  rintro u v a b ⟨e, he, ha⟩; exact ⟨e, he.swap, ha⟩

theorem relF_ne (hny : y.blocks.Nodup) : ∀ u v a b, RelF x y Φ u v a b → a ≠ b := by
  rintro u v a b ⟨e, -, ha⟩; exact ha.ne_of_nodup hny

theorem relF_mem : ∀ u v a b, RelF x y Φ u v a b → a ∈ y.blocks := by
  rintro u v a b ⟨e, -, ha⟩; exact ha.mem1

theorem relF_ex (hn : x.blocks.Nodup) : ∀ u ∈ x.blocks, ∀ v ∈ x.blocks, u ≠ v →
    ∃ a b, RelF x y Φ u v a b := by
  intro u hu v hv huv
  obtain ⟨e, he⟩ := atom_exists x hn hu hv huv
  obtain ⟨a, b, hab⟩ := atom_image x y Φ he
  exact ⟨a, b, e, he, hab⟩

end relF

end upper5c

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5d

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem drop4 {v p q r t : Multiset α} (h : v = p ∨ v = q ∨ v = r ∨ v = t) :
    (v ≠ p → v = q ∨ v = r ∨ v = t) ∧ (v ≠ q → v = p ∨ v = r ∨ v = t) ∧
      (v ≠ r → v = p ∨ v = q ∨ v = t) ∧ (v ≠ t → v = p ∨ v = q ∨ v = r) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;>
    rcases h with h | h | h | h <;>
    first
    | exact absurd h n
    | exact Or.inl h
    | exact Or.inr (Or.inl h)
    | exact Or.inr (Or.inr h)

/-- Four different points inside four points: the two sets agree. -/
theorem sub4 {a b c d p q r t : Multiset α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a = p ∨ a = q ∨ a = r ∨ a = t) (hb : b = p ∨ b = q ∨ b = r ∨ b = t)
    (hc : c = p ∨ c = q ∨ c = r ∨ c = t) (hd : d = p ∨ d = q ∨ d = r ∨ d = t) :
    (p = a ∨ p = b ∨ p = c ∨ p = d) ∧ (q = a ∨ q = b ∨ q = c ∨ q = d) ∧
      (r = a ∨ r = b ∨ r = c ∨ r = d) ∧ (t = a ∨ t = b ∨ t = c ∨ t = d) := by
  obtain ⟨a1, a2, a3, a4⟩ := drop4 ha
  obtain ⟨b1, b2, b3, b4⟩ := drop4 hb
  obtain ⟨c1, c2, c3, c4⟩ := drop4 hc
  obtain ⟨d1, d2, d3, d4⟩ := drop4 hd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hn <;> push Not at hn <;>
    obtain ⟨n1, n2, n3, n4⟩ := hn
  · exact not_four hab hac had hbc hbd hcd rfl (a1 (Ne.symm n1)) (b1 (Ne.symm n2))
      (c1 (Ne.symm n3)) (d1 (Ne.symm n4))
  · exact not_four hab hac had hbc hbd hcd rfl (a2 (Ne.symm n1)) (b2 (Ne.symm n2))
      (c2 (Ne.symm n3)) (d2 (Ne.symm n4))
  · exact not_four hab hac had hbc hbd hcd rfl (a3 (Ne.symm n1)) (b3 (Ne.symm n2))
      (c3 (Ne.symm n3)) (d3 (Ne.symm n4))
  · exact not_four hab hac had hbc hbd hcd rfl (a4 (Ne.symm n1)) (b4 (Ne.symm n2))
      (c4 (Ne.symm n3)) (d4 (Ne.symm n4))

theorem two_of {p q c d : Multiset α} (hp : p = c ∨ p = d) (hq : q = c ∨ q = d) (hpq : p ≠ q) :
    (p = c ∧ q = d) ∨ (p = d ∧ q = c) := by
  rcases hp with h | h <;> rcases hq with h' | h'
  · exact absurd (h.trans h'.symm) hpq
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) hpq

theorem red4 {p a b c d : Multiset α} (h : p = a ∨ p = b ∨ p = c ∨ p = d) :
    (p ≠ a → p ≠ b → p = c ∨ p = d) ∧ (p ≠ c → p ≠ d → p = a ∨ p = b) := by
  refine ⟨fun n1 n2 => ?_, fun n1 n2 => ?_⟩ <;> rcases h with h | h | h | h <;>
    first
    | exact absurd h n1
    | exact absurd h n2
    | exact Or.inl h
    | exact Or.inr h

/-- The common shape: merging `a, b` and then `c, d`. -/
theorem split_ab {x e z : MultisetPartition s} {a b c d : Multiset α}
    (he : IsAt x e a b) (hz : IsAt e z c d) (hc : c ≠ a + b) (hd : d ≠ a + b) :
    ∃ R, x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R ∧ e.blocks = (a + b) ::ₘ c ::ₘ d ::ₘ R ∧
      z.blocks = (c + d) ::ₘ (a + b) ::ₘ R := by
  obtain ⟨X, hW, heb⟩ := he
  obtain ⟨Z, heZ, hzb⟩ := hz
  rw [heb] at heZ
  rcases Multiset.cons_eq_cons.mp heZ with ⟨h1, -⟩ | ⟨-, cs, hX1, hZ1⟩
  · exact absurd h1.symm hc
  rcases Multiset.cons_eq_cons.mp hZ1.symm with ⟨h1, -⟩ | ⟨-, cs', hcs, hZ2⟩
  · exact absurd h1.symm hd
  refine ⟨cs', ?_, ?_, ?_⟩
  · rw [hW, hX1, hcs]
  · rw [heb, hX1, hcs]
  · rw [hzb, hZ2]

/-- **Pure pairs (L1).** Merging `a, b` (with `a + b` not a block) and then `c, d` with
`c + d ∉ {a, b}`: the only atoms below are the two merges. -/
theorem pure_atoms {x e z γ : MultisetPartition s} {a b c d p q : Multiset α}
    (hn : x.blocks.Nodup) (he : IsAt x e a b) (hz : IsAt e z c d) (hab : a + b ∉ x.blocks)
    (hc : c ∈ x.blocks) (hd : d ∈ x.blocks) (hca : c + d ≠ a) (hcb : c + d ≠ b)
    (hγ : IsAt x γ p q) (hγz : γ ⋖ z) :
    ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∨ ((p = c ∧ q = d) ∨ (p = d ∧ q = c)) := by
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  have cab : c ≠ a + b := fun h => hab (h ▸ hc)
  have dab : d ≠ a + b := fun h => hab (h ▸ hd)
  have hPB := pb_of_cov hγ hγz
  obtain ⟨R, hW, -, hzb⟩ := split_ab he hz cab dab
  obtain ⟨n_ab, n_ac, n_ad, n_bc, n_bd, n_cd⟩ := nodup4 hn hW
  have hn' := hn
  rw [hW] at hn'
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn'
  obtain ⟨⟨-, -, -, haR⟩, ⟨-, -, hbR⟩, ⟨-, hcR⟩, hdR, -⟩ := hn'
  have ma : a ∈ x.blocks := by rw [hW]; simp
  have mb : b ∈ x.blocks := by rw [hW]; simp
  have a0 := h0 a ma
  have b0 := h0 b mb
  have c0 := h0 c hc
  have d0 := h0 d hd
  have outz : a ∉ z.blocks ∧ b ∉ z.blocks ∧ c ∉ z.blocks ∧ d ∉ z.blocks := by
    rw [hzb]
    simp only [Multiset.mem_cons, not_or]
    exact ⟨⟨Ne.symm hca, Ne.symm (add_ne_left' b0), haR⟩,
      ⟨Ne.symm hcb, fun h => add_ne_left' a0 (by rw [add_comm]; exact h.symm), hbR⟩,
      ⟨Ne.symm (add_ne_left' d0), cab, hcR⟩,
      ⟨fun h => add_ne_left' c0 (by rw [add_comm]; exact h.symm), dab, hdR⟩⟩
  obtain ⟨oa, ob, oc, od⟩ := outz
  obtain ⟨X', hW', hM'⟩ := hPB
  rcases sl hM' with ⟨r, R', hX', hM''⟩ | ⟨r, t, R', hX', hM''⟩
  · exfalso
    rw [hX'] at hW'
    have o := (outT hn h0 hW' hM'').2
    exact not_four n_ab n_ac n_ad n_bc n_bd n_cd rfl (o a ma oa) (o b mb ob) (o c hc oc)
      (o d hd od)
  · rw [hX'] at hW'
    have out : ∀ v ∈ x.blocks, v ∉ z.blocks → v = p ∨ v = q ∨ v = r ∨ v = t := by
      intro v hv hvz
      rw [hW'] at hv
      simp only [Multiset.mem_cons] at hv
      rcases hv with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (by rw [hM'']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
          hvz
    obtain ⟨hpq, hpr, hpt, hqr, hqt, hrt⟩ := nodup4 hn hW'
    obtain ⟨sp, sq, sr, st⟩ := sub4 n_ab n_ac n_ad n_bc n_bd n_cd (out a ma oa) (out b mb ob)
      (out c hc oc) (out d hd od)
    have habz : a + b ∈ z.blocks := by rw [hzb]; simp
    rw [hM''] at habz
    simp only [Multiset.mem_cons] at habz
    rcases habz with h | h | h
    · rcases pc n_ab n_ac n_ad n_bc n_bd n_cd sp sq hpq (Or.inl h.symm) with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases pc n_ab n_ac n_ad n_bc n_bd n_cd sr st hrt (Or.inl h.symm) with h | h | h | h
      · right
        exact two_of ((red4 sp).1 (h.1 ▸ hpr) (h.2 ▸ hpt)) ((red4 sq).1 (h.1 ▸ hqr) (h.2 ▸ hqt))
          hpq
      · right
        exact two_of ((red4 sp).1 (h.2 ▸ hpt) (h.1 ▸ hpr)) ((red4 sq).1 (h.2 ▸ hqt) (h.1 ▸ hqr))
          hpq
      · left
        exact two_of ((red4 sp).2 (h.1 ▸ hpr) (h.2 ▸ hpt)) ((red4 sq).2 (h.1 ▸ hqr) (h.2 ▸ hqt))
          hpq
      · left
        exact two_of ((red4 sp).2 (h.2 ▸ hpt) (h.1 ▸ hpr)) ((red4 sq).2 (h.2 ▸ hqt) (h.1 ▸ hqr))
          hpq
    · exact absurd (by rw [hW']; simp [h]) hab

/-- In the impure case `c + d = a`, the block `c` is not a block of a common upper cover. -/
theorem impure_out {x e A M : MultisetPartition s} {a b c d u v p q : Multiset α}
    (hn : x.blocks.Nodup) (he : IsAt x e a b) (hA : IsAt x A c d) (_hab : a + b ∉ x.blocks)
    (hca : c ≠ a) (hda : d ≠ a) (hsum : c + d = a) (hM1 : IsAt e M u v) (hM2 : IsAt A M p q) :
    c ∉ M.blocks := by
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  obtain ⟨X, hW, heb⟩ := he
  obtain ⟨XA, hWA, hAb⟩ := hA
  obtain ⟨ZE, heZ, hMZ⟩ := hM1
  obtain ⟨ZA, hAZ, hMA⟩ := hM2
  have d0 : d ≠ 0 := h0 d (by rw [hWA]; simp)
  have hnA := hn
  rw [hWA] at hnA
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hnA
  obtain ⟨⟨-, hcXA⟩, -, -⟩ := hnA
  have cA : c ∉ A.blocks := by
    rw [hAb, Multiset.mem_cons, not_or]
    exact ⟨Ne.symm (add_ne_left' d0), hcXA⟩
  intro hcM
  rw [hMA, Multiset.mem_cons] at hcM
  rcases hcM with h | h
  · -- `c = p + q`
    have ccard : c.card < a.card := by
      rw [← hsum, Multiset.card_add]; have := Multiset.card_pos.mpr d0; omega
    have pa : p ≠ a := by
      intro e; rw [e] at h
      have := congrArg Multiset.card h; rw [Multiset.card_add] at this; omega
    have qa : q ≠ a := by
      intro e; rw [e] at h
      have := congrArg Multiset.card h; rw [Multiset.card_add] at this; omega
    have aXA : a ∈ XA := by
      have : a ∈ x.blocks := by rw [hW]; simp
      rw [hWA] at this
      simp only [Multiset.mem_cons] at this
      rcases this with e | e | e
      · exact absurd e.symm hca
      · exact absurd e.symm hda
      · exact e
    have c2 : 2 ≤ A.blocks.count a := by
      rw [hAb, hsum, Multiset.count_cons_self]
      have := Multiset.count_pos.mpr aXA
      omega
    have cZA : 2 ≤ ZA.count a := by
      rw [hAZ, Multiset.count_cons_of_ne (Ne.symm pa), Multiset.count_cons_of_ne (Ne.symm qa)] at c2
      exact c2
    have cM : 2 ≤ M.blocks.count a := by
      rw [hMA]; have := Multiset.count_le_count_cons a (p + q) ZA; omega
    have hnW := hn
    rw [hW] at hnW
    simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hnW
    obtain ⟨⟨-, haX⟩, -, -⟩ := hnW
    have b0 : b ≠ 0 := h0 b (by rw [hW]; simp)
    have ce : e.blocks.count a = 0 := by
      rw [heb, Multiset.count_cons_of_ne (add_ne_left' b0).symm]
      exact Multiset.count_eq_zero.mpr haX
    have cZE : ZE.count a = 0 := by
      rw [heZ] at ce
      have h1 := Multiset.count_le_count_cons a u (v ::ₘ ZE)
      have h2 := Multiset.count_le_count_cons a v ZE
      omega
    have cM' : M.blocks.count a ≤ 1 := by
      rw [hMZ, Multiset.count_cons]
      split_ifs <;> omega
    omega
  · exact cA (by rw [hAZ]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))

/-- **Impure pairs.** If `c + d = a`, the element merging `a, b` and then `c, d` is the only
common upper cover of the two atoms. -/
theorem impure_unique {x e A M z : MultisetPartition s} {a b c d u v p q : Multiset α}
    (hn : x.blocks.Nodup) (he : IsAt x e a b) (hA : IsAt x A c d) (hab : a + b ∉ x.blocks)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hsum : c + d = a)
    (hz : IsAt e z c d) (hM1 : IsAt e M u v) (hM2 : IsAt A M p q) : M = z := by
  have oc := impure_out hn he hA hab hca hda hsum hM1 hM2
  have od := impure_out hn he hA.swap hab hda hca (by rw [add_comm]; exact hsum) hM1 hM2
  have hcd : c ≠ d := hA.ne_of_nodup hn
  obtain ⟨X, hW, heb⟩ := he
  obtain ⟨ZE, heZ, hMZ⟩ := hM1
  have memX : ∀ w, w ∈ x.blocks → w ≠ a → w ≠ b → w ∈ e.blocks := by
    intro w hw hwa hwb
    rw [hW] at hw
    simp only [Multiset.mem_cons] at hw
    rcases hw with h | h | h
    · exact absurd h hwa
    · exact absurd h hwb
    · rw [heb]; exact Multiset.mem_cons_of_mem h
  have uv : ∀ w, w ∈ e.blocks → w ∉ M.blocks → w = u ∨ w = v := by
    intro w hw hwM
    rw [heZ] at hw
    simp only [Multiset.mem_cons] at hw
    rcases hw with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by rw [hMZ]; exact Multiset.mem_cons_of_mem h) hwM
  have hc' := uv c (memX c hA.mem1 hca hcb) oc
  have hd' := uv d (memX d hA.mem2 hda hdb) od
  have hM : IsAt e M u v := ⟨ZE, heZ, hMZ⟩
  rcases two_of hc' hd' hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2] at hM; exact hM.eq hz
  · rw [← h1, ← h2] at hM; exact hM.swap.eq hz

end upper5d

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5e

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem add_ne_zero' {p q : Multiset α} (hp : p ≠ 0) : p + q ≠ 0 := by
  intro h0
  have := congrArg Multiset.card h0
  rw [Multiset.card_add, Multiset.card_zero] at this
  exact hp (Multiset.card_eq_zero.mp (by omega))

/-- A common upper cover through `a'` (the case `p = a'`). -/
theorem other_a {y e' γ Z : MultisetPartition t} {a' b' u v q : Multiset β}
    (hny : y.blocks.Nodup) (he' : IsAt y e' a' b') (hZ : IsAt e' Z u v) (hu : u ≠ a' + b')
    (hv : v ≠ a' + b') (hγ : IsAt y γ a' q) (hqb : q ≠ b') :
    ∃ M', e' ⋖ M' ∧ γ ⋖ M' ∧ M' ≠ Z := by
  have hqa : q ≠ a' := (hγ.ne_of_nodup hny).symm
  have hq := hγ.mem2
  obtain ⟨Y, hy, he'b⟩ := he'
  rw [hy] at hq
  simp only [Multiset.mem_cons] at hq
  have hqY : q ∈ Y := by
    rcases hq with h | h | h
    · exact absurd h hqa
    · exact absurd h hqb
    · exact h
  obtain ⟨R, hYR⟩ := Multiset.exists_cons_of_mem hqY
  have he'b' : e'.blocks = (a' + b') ::ₘ q ::ₘ R := by rw [he'b, hYR]
  obtain ⟨M', hM', hM'b⟩ := isAt_exists e' he'b'
  obtain ⟨Xγ, hyγ, hγb⟩ := hγ
  have hX : Xγ = b' ::ₘ R := by
    rw [hy, hYR, Multiset.cons_swap b' q] at hyγ
    exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hyγ)).symm
  have a0 : a' ≠ 0 := y.blocks_ne_zero a' (by rw [hy]; simp)
  have b0 : b' ≠ 0 := y.blocks_ne_zero b' (by rw [hy]; simp)
  refine ⟨M', hM'.cov, ?_, ?_⟩
  · exact (covBy_iff_split γ M').mpr ⟨a' + q, b', R, add_ne_zero' a0, b0, by rw [hγb, hX],
      by rw [hM'b, add_right_comm]⟩
  · intro h
    rw [h] at hM'
    rcases hM'.pair hZ with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hu h1.symm
    · exact hv h1.symm

/-- A common upper cover when `p, q` avoid `a', b'`. -/
theorem other_n {y e' γ Z : MultisetPartition t} {a' b' u v p q : Multiset β}
    (hny : y.blocks.Nodup) (he' : IsAt y e' a' b') (hZ : IsAt e' Z u v)
    (hγ : IsAt y γ p q) (hpa : p ≠ a') (hpb : p ≠ b') (hqa : q ≠ a') (hqb : q ≠ b')
    (hnot : ¬((p = u ∧ q = v) ∨ (p = v ∧ q = u))) :
    ∃ M', e' ⋖ M' ∧ γ ⋖ M' ∧ M' ≠ Z := by
  have hpq : p ≠ q := hγ.ne_of_nodup hny
  have hp := hγ.mem1
  have hq := hγ.mem2
  obtain ⟨Y, hy, he'b⟩ := he'
  rw [hy] at hp hq
  simp only [Multiset.mem_cons] at hp hq
  have hpY : p ∈ Y := by
    rcases hp with h | h | h
    · exact absurd h hpa
    · exact absurd h hpb
    · exact h
  have hqY : q ∈ Y := by
    rcases hq with h | h | h
    · exact absurd h hqa
    · exact absurd h hqb
    · exact h
  obtain ⟨Y1, hY1⟩ := Multiset.exists_cons_of_mem hpY
  have hqY1 : q ∈ Y1 := by
    rw [hY1, Multiset.mem_cons] at hqY
    rcases hqY with h | h
    · exact absurd h.symm hpq
    · exact h
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hqY1
  have he'b' : e'.blocks = p ::ₘ q ::ₘ (a' + b') ::ₘ R := by
    rw [he'b, hY1, hR, Multiset.cons_swap (a' + b') p, Multiset.cons_swap (a' + b') q]
  obtain ⟨M', hM', hM'b⟩ := isAt_exists e' he'b'
  obtain ⟨Xγ, hyγ, hγb⟩ := hγ
  have hX : Xγ = a' ::ₘ b' ::ₘ R := by
    rw [hy, hY1, hR, Multiset.cons_swap b' p, Multiset.cons_swap a' p, Multiset.cons_swap b' q,
      Multiset.cons_swap a' q] at hyγ
    exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hyγ)).symm
  have a0 : a' ≠ 0 := y.blocks_ne_zero a' (by rw [hy]; simp)
  have b0 : b' ≠ 0 := y.blocks_ne_zero b' (by rw [hy]; simp)
  refine ⟨M', hM'.cov, ?_, ?_⟩
  · exact (covBy_iff_split γ M').mpr ⟨a', b', (p + q) ::ₘ R, a0, b0,
      by rw [hγb, hX, Multiset.cons_swap (p + q) a', Multiset.cons_swap (p + q) b'],
      by rw [hM'b, Multiset.cons_swap]⟩
  · intro h
    rw [h] at hM'
    exact hnot (hM'.pair hZ)

/-- **Another common upper cover.** -/
theorem exists_other {y e' γ Z : MultisetPartition t} {a' b' u v p q : Multiset β}
    (hny : y.blocks.Nodup) (he' : IsAt y e' a' b') (hZ : IsAt e' Z u v) (hu : u ≠ a' + b')
    (hv : v ≠ a' + b') (hγ : IsAt y γ p q)
    (hγe : ¬((p = a' ∧ q = b') ∨ (p = b' ∧ q = a')))
    (hnot : ¬((p = u ∧ q = v) ∨ (p = v ∧ q = u))) :
    ∃ M', e' ⋖ M' ∧ γ ⋖ M' ∧ M' ≠ Z := by
  have hu' : u ≠ b' + a' := by rw [add_comm]; exact hu
  have hv' : v ≠ b' + a' := by rw [add_comm]; exact hv
  by_cases hpa : p = a'
  · subst hpa
    exact other_a hny he' hZ hu hv hγ (fun h => hγe (Or.inl ⟨rfl, h⟩))
  by_cases hpb : p = b'
  · subst hpb
    exact other_a hny he'.swap hZ hu' hv' hγ (fun h => hγe (Or.inr ⟨rfl, h⟩))
  by_cases hqa : q = a'
  · subst hqa
    exact other_a hny he' hZ hu hv hγ.swap (fun h => hγe (Or.inr ⟨h, rfl⟩))
  by_cases hqb : q = b'
  · subst hqb
    exact other_a hny he'.swap hZ hu' hv' hγ.swap (fun h => hγe (Or.inl ⟨h, rfl⟩))
  exact other_n hny he' hZ hγ hpa hpb hqa hqb hnot

/-- The triple `a, b, c`: the merge of `a + b` with `c` covers the three atoms. -/
theorem tri_at (x : MultisetPartition s) {e : MultisetPartition s} {a b c : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ R) (he : IsAt x e a b) :
    ∃ z e2 e3 : MultisetPartition s, IsAt e z (a + b) c ∧ IsAt x e2 a c ∧ IsAt x e3 b c ∧
      e ⋖ z ∧ e2 ⋖ z ∧ e3 ⋖ z := by
  obtain ⟨X, hW', heb⟩ := id he
  have hX : X = c ::ₘ R :=
    ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (hW'.symm.trans hW)))
  rw [hX] at heb
  obtain ⟨z, hz, hzb⟩ := isAt_exists e heb
  have a0 : a ≠ 0 := x.blocks_ne_zero a (by rw [hW]; simp)
  have b0 : b ≠ 0 := x.blocks_ne_zero b (by rw [hW]; simp)
  have c0 : c ≠ 0 := x.blocks_ne_zero c (by rw [hW]; simp)
  have hW2 : x.blocks = a ::ₘ c ::ₘ b ::ₘ R := by rw [hW, Multiset.cons_swap b c]
  obtain ⟨e2, i2, b2⟩ := isAt_exists x hW2
  have hW3 : x.blocks = b ::ₘ c ::ₘ a ::ₘ R := by
    rw [hW, Multiset.cons_swap a b, Multiset.cons_swap a c]
  obtain ⟨e3, i3, b3⟩ := isAt_exists x hW3
  refine ⟨z, e2, e3, hz, i2, i3, hz.cov, ?_, ?_⟩
  · exact (covBy_iff_split e2 z).mpr ⟨a + c, b, R, add_ne_zero' a0, b0, b2,
      by rw [hzb, add_right_comm]⟩
  · exact (covBy_iff_split e3 z).mpr ⟨b + c, a, R, add_ne_zero' b0, a0, b3,
      by rw [hzb]; congr 1; abel⟩

/-- The interval above `e` is carried to the interval above `Φ e`. -/
def restr {x : MultisetPartition s} {y : MultisetPartition t} (Φ : Set.Ici x ≃o Set.Ici y)
    (e : Set.Ici x) : Set.Ici e.1 ≃o Set.Ici (Φ e).1 where
  toFun z := ⟨(Φ ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩).1,
    show Φ e ≤ Φ ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩ from Φ.monotone (show e.1 ≤ z.1 from z.2)⟩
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

theorem restr_apply {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (e : Set.Ici x) (z : Set.Ici e.1) :
    (restr Φ e z).1 = (Φ ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩).1 := rfl

theorem cov_image {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) {A B : Set.Ici x} (h : A.1 ⋖ B.1) : (Φ A).1 ⋖ (Φ B).1 :=
  (covBy_ici_iff y _ _).mp ((apply_covBy_apply_iff Φ).mpr ((covBy_ici_iff x _ _).mpr h))

theorem four_mem {γ : Type*} [DecidableEq γ] {X : Multiset γ} (hX : X.Nodup) (h : 4 ≤ X.card) :
    ∃ c1 c2 c3 c4, c1 ∈ X ∧ c2 ∈ X ∧ c3 ∈ X ∧ c4 ∈ X ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧
      c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4 := by
  obtain ⟨c1, m1⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
  have k1 := Multiset.card_erase_add_one m1
  obtain ⟨c2, m2⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (X.erase c1).card by omega)
  have k2 := Multiset.card_erase_add_one m2
  obtain ⟨c3, m3⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < ((X.erase c1).erase c2).card by omega)
  have k3 := Multiset.card_erase_add_one m3
  obtain ⟨c4, m4⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (((X.erase c1).erase c2).erase c3).card by omega)
  obtain ⟨n43, m4⟩ := (((hX.erase c1).erase c2).mem_erase_iff).mp m4
  obtain ⟨n42, m4⟩ := ((hX.erase c1).mem_erase_iff).mp m4
  obtain ⟨n41, m4⟩ := (hX.mem_erase_iff).mp m4
  obtain ⟨n32, m3⟩ := ((hX.erase c1).mem_erase_iff).mp m3
  obtain ⟨n31, m3⟩ := (hX.mem_erase_iff).mp m3
  obtain ⟨n21, m2⟩ := (hX.mem_erase_iff).mp m2
  exact ⟨c1, c2, c3, c4, m1, m2, m3, m4, Ne.symm n21, Ne.symm n31, Ne.symm n41, Ne.symm n32,
    Ne.symm n42, Ne.symm n43⟩

theorem pig3 {μ a' b' v1 v2 v3 : Multiset β} (h1 : μ + v1 = a' ∨ μ + v1 = b')
    (h2 : μ + v2 = a' ∨ μ + v2 = b') (h3 : μ + v3 = a' ∨ μ + v3 = b') (d12 : v1 ≠ v2)
    (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact d12 (add_left_cancel (h1.trans h2.symm))
    | exact d13 (add_left_cancel (h1.trans h3.symm))
    | exact d23 (add_left_cancel (h2.trans h3.symm))

theorem pig4 {m μ a' b' v1 v2 v3 v4 : Multiset β} (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d14 : v1 ≠ v4)
    (d23 : v2 ≠ v3) (d24 : v2 ≠ v4) (d34 : v3 ≠ v4)
    (h : ∀ v, (v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4) → v ≠ m → μ + v = a' ∨ μ + v = b') : False := by
  by_cases e1 : v1 = m
  · exact pig3 (h v2 (by simp) (fun e => d12 (e1.trans e.symm)))
      (h v3 (by simp) (fun e => d13 (e1.trans e.symm)))
      (h v4 (by simp) (fun e => d14 (e1.trans e.symm))) d23 d24 d34
  by_cases e2 : v2 = m
  · exact pig3 (h v1 (by simp) e1) (h v3 (by simp) (fun e => d23 (e2.trans e.symm)))
      (h v4 (by simp) (fun e => d24 (e2.trans e.symm))) d13 d14 d34
  by_cases e3 : v3 = m
  · exact pig3 (h v1 (by simp) e1) (h v2 (by simp) e2)
      (h v4 (by simp) (fun e => d34 (e3.trans e.symm))) d12 d14 d24
  exact pig3 (h v1 (by simp) e1) (h v2 (by simp) e2) (h v3 (by simp) e3) d12 d13 d23

end upper5e

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5f

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- **The statement `Thm(m)`.** Blocks all different, `m` of them: every isomorphism of the upper
intervals acts on the atoms along a bijection `π` of the blocks. -/
def Thm (α β : Type*) [DecidableEq α] [DecidableEq β] (m : ℕ) : Prop :=
  ∀ (s : Multiset α) (t : Multiset β) (x : MultisetPartition s) (y : MultisetPartition t),
    x.blocks.Nodup → y.blocks.Nodup → x.blocks.card = m → ∀ Φ : Set.Ici x ≃o Set.Ici y,
      ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
        ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)

/-- **The merged block goes to the merged block.** -/
theorem merged_fixed (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (Φ : Set.Ici x ≃o Set.Ici y) {e : Set.Ici x} {a b : Multiset α}
    {a₁ b₁ : Multiset β} (he : IsAt x e.1 a b) (hs : a + b ∉ x.blocks)
    (he' : IsAt y (Φ e).1 a₁ b₁) (hX4 : 6 ≤ x.blocks.card) (ρ : Multiset α → Multiset β)
    (hmap : e.1.blocks.map ρ = (Φ e).1.blocks)
    (hρ : ∀ (z : Set.Ici e.1) (c d : Multiset α), IsAt e.1 z.1 c d →
      IsAt (Φ e).1 (restr Φ e z).1 (ρ c) (ρ d)) :
    ρ (a + b) = a₁ + b₁ := by
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  obtain ⟨X, hWX, heb⟩ := id he
  obtain ⟨Y, hyY, he'b⟩ := id he'
  have hnX : X.Nodup := by
    have := hn; rw [hWX] at this; exact (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp this).2).2
  have hen' : (Φ e).1.blocks.Nodup := by rw [← hmap]; exact (hmap ▸ (show (Φ e).1.blocks.Nodup from
    by
      have hen : e.1.blocks.Nodup := by
        rw [heb]
        exact Multiset.nodup_cons.mpr ⟨fun h => hs (by rw [hWX]; simp [h]), hnX⟩
      exact nodup_of_ici_iso e.1 (Φ e).1 (restr Φ e) hen
        (by rw [heb, Multiset.card_cons]; rw [hWX] at hX4; simp at hX4; omega)))
  have hinj := Multiset.inj_on_of_nodup_map (show (e.1.blocks.map ρ).Nodup by rw [hmap]; exact hen')
  have hmem : ∀ u ∈ e.1.blocks, ρ u ∈ (Φ e).1.blocks := fun u hu => by
    rw [← hmap]; exact Multiset.mem_map_of_mem ρ hu
  have b0' : b₁ ≠ 0 := y.blocks_ne_zero b₁ (by rw [hyY]; simp)
  have a0' : a₁ ≠ 0 := y.blocks_ne_zero a₁ (by rw [hyY]; simp)
  have hnY := hny
  rw [hyY] at hnY
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hnY
  have hm'Y : a₁ + b₁ ∉ Y := by
    have := hen'; rw [he'b] at this; exact (Multiset.nodup_cons.mp this).1
  have hm'y : a₁ + b₁ ∉ y.blocks := by
    rw [hyY]
    simp only [Multiset.mem_cons, not_or]
    exact ⟨add_ne_left' b0', fun h => add_ne_left' a0' (by rw [add_comm]; exact h), hm'Y⟩
  by_contra hμ
  have hmab : a + b ∈ e.1.blocks := by rw [heb]; simp
  have hμY : ρ (a + b) ∈ Y := by
    have := hmem _ hmab
    rw [he'b, Multiset.mem_cons] at this
    rcases this with h | h
    · exact absurd h hμ
    · exact h
  have hμy : ρ (a + b) ∈ y.blocks := by rw [hyY]; simp [hμY]
  -- every other block `c` with `ρ c ≠ a₁ + b₁` sums with `ρ (a + b)` to `a₁` or `b₁`
  have key : ∀ c ∈ X, ρ c ≠ a₁ + b₁ → ρ (a + b) + ρ c = a₁ ∨ ρ (a + b) + ρ c = b₁ := by
    intro c hcX hρc
    by_contra hn2
    push Not at hn2
    obtain ⟨R, hXR⟩ := Multiset.exists_cons_of_mem hcX
    have hW3 : x.blocks = a ::ₘ b ::ₘ c ::ₘ R := by rw [hWX, hXR]
    obtain ⟨hab, hac, -, hbc, -⟩ : a ≠ b ∧ a ≠ c ∧ a ∉ R ∧ b ≠ c ∧ b ∉ R := by
      have := hn; rw [hW3] at this
      simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at this
      exact ⟨this.1.1, this.1.2.1, this.1.2.2, this.2.1.1, this.2.1.2⟩
    obtain ⟨z, e2, e3, hz, h2, h3, c1, c2, c3⟩ := tri_at x hW3 he
    let zi : Set.Ici e.1 := ⟨z, c1.le⟩
    have hΨ := hρ zi (a + b) c hz
    rw [restr_apply] at hΨ
    let zx : Set.Ici x := ⟨z, le_trans e.2 c1.le⟩
    let E2 : Set.Ici x := ⟨e2, h2.cov.le⟩
    let E3 : Set.Ici x := ⟨e3, h3.cov.le⟩
    have k1 : (Φ e).1 ⋖ (Φ zx).1 := cov_image Φ (B := zx) c1
    have k2 : (Φ E2).1 ⋖ (Φ zx).1 := cov_image Φ (A := E2) (B := zx) c2
    have k3 : (Φ E3).1 ⋖ (Φ zx).1 := cov_image Φ (A := E3) (B := zx) c3
    have hρcy : ρ c ∈ y.blocks := by
      have := hmem c (by rw [heb]; simp [hcX])
      rw [he'b, Multiset.mem_cons] at this
      rcases this with h | h
      · exact absurd h hρc
      · rw [hyY]; simp [h]
    have cls : ∀ γ : Set.Ici y, (γ.1 ⋖ (Φ zx).1) → (∃ p q, IsAt y γ.1 p q) →
        γ = Φ e ∨ IsAt y γ.1 (ρ (a + b)) (ρ c) := by
      rintro γ hγ ⟨p, q, hpq⟩
      rcases pure_atoms hny he' hΨ hm'y hμy hρcy hn2.1 hn2.2 hpq hγ with h | h
      · left
        apply Subtype.ext
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq.eq he'
        · exact hpq.swap.eq he'
      · right
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq
        · exact hpq.swap
    have d2 : E2 ≠ e := by
      intro h
      have h' : e2 = e.1 := congrArg Subtype.val h
      rw [h'] at h2
      rcases h2.pair he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hbc h.symm
      · exact hab h
    have d3 : E3 ≠ e := by
      intro h
      have h' : e3 = e.1 := congrArg Subtype.val h
      rw [h'] at h3
      rcases h3.pair he with ⟨h, -⟩ | ⟨-, h⟩
      · exact hab h.symm
      · exact hac h.symm
    have d23 : E2 ≠ E3 := by
      intro h
      have h' : e2 = e3 := congrArg Subtype.val h
      rw [h'] at h2
      rcases h2.pair h3 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hab h
      · exact hac h
    rcases cls (Φ E2) k2 (atom_image x y Φ h2) with g2 | g2
    · exact d2 (Φ.injective g2)
    rcases cls (Φ E3) k3 (atom_image x y Φ h3) with g3 | g3
    · exact d3 (Φ.injective g3)
    exact d23 (Φ.injective (Subtype.ext (g2.eq g3)))
  -- four blocks of `X`
  have hXc : 4 ≤ X.card := by
    rw [hWX] at hX4; simp at hX4; omega
  obtain ⟨c1, c2, c3, c4, m1, m2, m3, m4, d12, d13, d14, d23, d24, d34⟩ := four_mem hnX hXc
  have me : ∀ c ∈ X, c ∈ e.1.blocks := fun c hc => by rw [heb]; simp [hc]
  have dρ : ∀ c ∈ X, ∀ c' ∈ X, c ≠ c' → ρ c ≠ ρ c' := fun c hc c' hc' hne h =>
    hne (hinj c (me c hc) c' (me c' hc') h)
  apply pig4 (m := a₁ + b₁) (μ := ρ (a + b)) (a' := a₁) (b' := b₁)
    (dρ _ m1 _ m2 d12) (dρ _ m1 _ m3 d13) (dρ _ m1 _ m4 d14) (dρ _ m2 _ m3 d23)
    (dρ _ m2 _ m4 d24) (dρ _ m3 _ m4 d34)
  intro v hv hvm
  rcases hv with rfl | rfl | rfl | rfl
  · exact key _ m1 hvm
  · exact key _ m2 hvm
  · exact key _ m3 hvm
  · exact key _ m4 hvm

end upper5f

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5h

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- **The local step, for any number of blocks.** `a + b` is not a block, `e` merges `a, b`, and
`ρ` (from `Thm` on `[e, 1̂] ≃ [Φ e, 1̂]`) sends the merged block `a + b` to the merged block
`a₁ + b₁` of `Φ e`. Then `ρ` avoids `a₁, b₁` on the other blocks, and `Φ` merges `ρ c, ρ d` where
`x` merges `c, d` (`c, d ∉ {a, b}`). -/
theorem local_of_fixed (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (Φ : Set.Ici x ≃o Set.Ici y) {e : Set.Ici x} {a b : Multiset α}
    {a₁ b₁ : Multiset β} (he : IsAt x e.1 a b) (hs : a + b ∉ x.blocks)
    (he' : IsAt y (Φ e).1 a₁ b₁) (hen' : (Φ e).1.blocks.Nodup) (ρ : Multiset α → Multiset β)
    (hmap : e.1.blocks.map ρ = (Φ e).1.blocks)
    (hρ : ∀ (z : Set.Ici e.1) (c d : Multiset α), IsAt e.1 z.1 c d →
      IsAt (Φ e).1 (restr Φ e z).1 (ρ c) (ρ d))
    (hfix : ρ (a + b) = a₁ + b₁) :
    (∀ c ∈ x.blocks, c ≠ a → c ≠ b → ρ c ∈ y.blocks ∧ ρ c ≠ a₁ ∧ ρ c ≠ b₁) ∧
      ∀ c ∈ x.blocks, ∀ d ∈ x.blocks, c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
        RelF x y Φ c d (ρ c) (ρ d) := by
  have h0 : ∀ w ∈ x.blocks, w ≠ 0 := x.blocks_ne_zero
  obtain ⟨X, hWX, heb⟩ := id he
  obtain ⟨Y, hyY, he'b⟩ := id he'
  have hnX : X.Nodup := by
    have := hn; rw [hWX] at this; exact (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp this).2).2
  have hen : e.1.blocks.Nodup := by
    rw [heb]
    exact Multiset.nodup_cons.mpr ⟨fun h => hs (by rw [hWX]; simp [h]), hnX⟩
  have hinj := Multiset.inj_on_of_nodup_map (show (e.1.blocks.map ρ).Nodup by rw [hmap]; exact hen')
  have hmem : ∀ u ∈ e.1.blocks, ρ u ∈ (Φ e).1.blocks := fun u hu => by
    rw [← hmap]; exact Multiset.mem_map_of_mem ρ hu
  have a0 : a ≠ 0 := h0 a he.mem1
  have b0 : b ≠ 0 := h0 b he.mem2
  have hnY := hny
  rw [hyY] at hnY
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hnY
  obtain ⟨⟨-, ha₁Y⟩, hb₁Y, -⟩ := hnY
  have hmX : a + b ∉ X := fun h => hs (by rw [hWX]; simp [h])
  have inX : ∀ c ∈ x.blocks, c ≠ a → c ≠ b → c ∈ X := by
    intro c hc hca hcb
    rw [hWX] at hc
    simp only [Multiset.mem_cons] at hc
    rcases hc with h | h | h
    · exact absurd h hca
    · exact absurd h hcb
    · exact h
  have me : ∀ c ∈ X, c ∈ e.1.blocks := fun c hc => by rw [heb]; simp [hc]
  have inY : ∀ c ∈ X, ρ c ∈ Y := by
    intro c hc
    have := hmem c (me c hc)
    rw [he'b, Multiset.mem_cons] at this
    rcases this with h | h
    · exfalso
      rw [← hfix] at h
      exact hmX (hinj c (me c hc) (a + b) (by rw [heb]; simp) h ▸ hc)
    · exact h
  have ne_m : ∀ c ∈ X, ρ c ≠ a₁ + b₁ := by
    intro c hc h
    exact (Multiset.nodup_cons.mp (by have := hen'; rw [he'b] at this; exact this)).1 (h ▸ inY c hc)
  refine ⟨fun c hc hca hcb => ?_, ?_⟩
  · have hY := inY c (inX c hc hca hcb)
    exact ⟨by rw [hyY]; simp [hY], fun h => ha₁Y (h ▸ hY), fun h => hb₁Y (h ▸ hY)⟩
  intro c hc d hd hca hcb hda hdb hcd
  have cX := inX c hc hca hcb
  have dX := inX d hd hda hdb
  obtain ⟨z, hz⟩ := atom_exists e.1 hen (me c cX) (me d dX) hcd
  obtain ⟨A, hA⟩ := atom_exists x hn hc hd hcd
  let zx : Set.Ici x := ⟨z.1, show x ≤ z.1 from le_trans e.2 z.2⟩
  have cab : c ≠ a + b := fun h => hmX (h ▸ cX)
  have dab : d ≠ a + b := fun h => hmX (h ▸ dX)
  obtain ⟨R, hWR, -, hzb⟩ := split_ab he hz cab dab
  have hAz : A.1 ⋖ zx.1 := by
    obtain ⟨XA, hWA, hAb⟩ := id hA
    have hXA : XA = a ::ₘ b ::ₘ R := by
      rw [hWR, Multiset.cons_swap b c, Multiset.cons_swap a c, Multiset.cons_swap b d,
        Multiset.cons_swap a d] at hWA
      exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hWA)).symm
    exact (covBy_iff_split A.1 z.1).mpr ⟨a, b, (c + d) ::ₘ R, a0, b0,
      by rw [hAb, hXA, Multiset.cons_swap (c + d) a, Multiset.cons_swap (c + d) b],
      by rw [hzb, Multiset.cons_swap]⟩
  have hΨz := hρ z c d hz
  rw [restr_apply] at hΨz
  have hez : e.1 ⋖ zx.1 := hz.cov
  have kA : (Φ A).1 ⋖ (Φ zx).1 := cov_image Φ (B := zx) hAz
  have hρc := inY c cX
  have hρd := inY d dX
  have hρcy : ρ c ∈ y.blocks := by rw [hyY]; simp [hρc]
  have hρdy : ρ d ∈ y.blocks := by rw [hyY]; simp [hρd]
  have hρcd : ρ c ≠ ρ d := fun h => hcd (hinj c (me c cX) d (me d dX) h)
  have notE : ∀ (γ : Set.Ici y), IsAt y γ.1 (ρ c) (ρ d) → γ ≠ Φ e := by
    intro γ hγ h
    rw [h] at hγ
    rcases hγ.pair he' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ha₁Y (h1 ▸ hρc)
    · exact hb₁Y (h1 ▸ hρc)
  refine ⟨A, hA, ?_⟩
  by_cases pure : c + d ≠ a ∧ c + d ≠ b
  · -- pure: the atom merging `ρ c, ρ d` comes back to `A`
    obtain ⟨D, hD⟩ := atom_exists y hny hρcy hρdy hρcd
    have hDz : D.1 ⋖ (Φ zx).1 := by
      obtain ⟨R', hyR, -, hzR⟩ := split_ab he' hΨz (ne_m c cX) (ne_m d dX)
      obtain ⟨XD, hyD, hDb⟩ := id hD
      have hXD : XD = a₁ ::ₘ b₁ ::ₘ R' := by
        rw [hyR, Multiset.cons_swap b₁ (ρ c), Multiset.cons_swap a₁ (ρ c),
          Multiset.cons_swap b₁ (ρ d), Multiset.cons_swap a₁ (ρ d)] at hyD
        exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hyD)).symm
      have a0' : a₁ ≠ 0 := y.blocks_ne_zero a₁ (by rw [hyY]; simp)
      have b0' : b₁ ≠ 0 := y.blocks_ne_zero b₁ (by rw [hyY]; simp)
      exact (covBy_iff_split D.1 _).mpr ⟨a₁, b₁, (ρ c + ρ d) ::ₘ R', a0', b0',
        by rw [hDb, hXD, Multiset.cons_swap (ρ c + ρ d) a₁, Multiset.cons_swap (ρ c + ρ d) b₁],
        by rw [hzR, Multiset.cons_swap]⟩
    have back : (Φ.symm D).1 ⋖ zx.1 := by
      have := cov_image Φ.symm (A := D) (B := Φ zx) hDz
      rwa [Φ.symm_apply_apply] at this
    obtain ⟨p, q, hpq⟩ := atom_image y x Φ.symm hD
    rcases pure_atoms hn he hz hs hc hd pure.1 pure.2 hpq back with h | h
    · exfalso
      have hE : Φ.symm D = e := by
        apply Subtype.ext
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq.eq he
        · exact hpq.swap.eq he
      exact notE D hD (by rw [← hE, Φ.apply_symm_apply])
    · have hE : Φ.symm D = A := by
        apply Subtype.ext
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq.eq hA
        · exact hpq.swap.eq hA
      rw [← hE, Φ.apply_symm_apply]
      exact hD
  · -- impure: the only common upper cover of `e` and `A` is `z`
    push Not at pure
    obtain ⟨p, q, hpq⟩ := atom_image x y Φ hA
    by_contra hnot
    have hnot' : ¬((p = ρ c ∧ q = ρ d) ∨ (p = ρ d ∧ q = ρ c)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot hpq
      · exact hnot hpq.swap
    have hγe : ¬((p = a₁ ∧ q = b₁) ∨ (p = b₁ ∧ q = a₁)) := by
      intro h
      have hAe : Φ A = Φ e := by
        apply Subtype.ext
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq.eq he'
        · exact hpq.swap.eq he'
      have h2 := Φ.injective hAe
      have h3 : IsAt x e.1 c d := h2 ▸ hA
      rcases h3.pair he with ⟨h4, -⟩ | ⟨h4, -⟩
      · exact hca h4
      · exact hcb h4
    obtain ⟨M', hM1, hM2, hM3⟩ := exists_other hny he' hΨz (ne_m c cX) (ne_m d dX) hpq hγe hnot'
    let Mi : Set.Ici y := ⟨M', show y ≤ M' from le_trans (Φ e).2 hM1.le⟩
    have c1 : e.1 ⋖ (Φ.symm Mi).1 := by
      have := cov_image Φ.symm (A := Φ e) (B := Mi) hM1
      rwa [Φ.symm_apply_apply] at this
    have c2 : A.1 ⋖ (Φ.symm Mi).1 := by
      have := cov_image Φ.symm (A := Φ A) (B := Mi) hM2
      rwa [Φ.symm_apply_apply] at this
    obtain ⟨u, v, huv⟩ := isAt_of_cov c1
    obtain ⟨p1, q1, hpq1⟩ := isAt_of_cov c2
    have hN : (Φ.symm Mi).1 = z.1 := by
      by_cases hsa : c + d = a
      · exact impure_unique hn he hA hs hca hcb hda hdb hsa hz huv hpq1
      · have hsb : c + d = b := pure hsa
        exact impure_unique hn he.swap hA (by rw [add_comm]; exact hs) hcb hca hdb hda hsb hz
          huv hpq1
    have : Φ.symm Mi = zx := Subtype.ext hN
    apply hM3
    have h5 : Mi = Φ zx := by rw [← this, Φ.apply_symm_apply]
    exact congrArg Subtype.val h5

end upper5h

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5i

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem many_out {γ : Type*} [DecidableEq γ] {X : Multiset γ} (hX : X.Nodup) (L : List γ)
    (h : L.length + 2 ≤ X.card) : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ u ∉ L ∧ v ∉ L := by
  have h1 : X.toFinset.card = X.card := Multiset.toFinset_card_of_nodup hX
  have h2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have h3 := Finset.le_card_sdiff L.toFinset X.toFinset
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < (X.toFinset \ L.toFinset).card by
    omega)
  simp only [Finset.mem_sdiff, Multiset.mem_toFinset, List.mem_toFinset] at hu hv
  exact ⟨u, hu.1, v, hv.1, huv, hu.2, hv.2⟩

theorem isAt_of_relF {x : MultisetPartition s} {y : MultisetPartition t}
    {Φ : Set.Ici x ≃o Set.Ici y} {e : Set.Ici x} {a b : Multiset α} {p q : Multiset β}
    (hR : RelF x y Φ a b p q) (he : IsAt x e.1 a b) : IsAt y (Φ e).1 p q := by
  obtain ⟨e0, h0, h1⟩ := hR
  have : e0 = e := Subtype.ext (h0.eq he)
  rw [← this]; exact h1

/-- **Assembly through a largest block (`k ≥ 6`).** `M` is a block of largest size, so `M + b` is
never a block. The local maps `f_b` (for the pairs `{M, b}`) agree, give `σ` on the blocks other
than `M`, and `M` goes to the one block of `y` outside the image of `σ`. -/
theorem atoms_of_local6 (x : MultisetPartition s) (y : MultisetPartition t) (hn : x.blocks.Nodup)
    (hny : y.blocks.Nodup) (hk : 6 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y)
    (hloc : ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, a ≠ b → a + b ∉ x.blocks →
      ∃ f : Multiset α → Multiset β,
        (∀ c ∈ x.blocks, c ≠ a → c ≠ b → f c ∈ y.blocks ∧
          ∀ e : Set.Ici x, IsAt x e.1 a b → ∀ p q, IsAt y (Φ e).1 p q → f c ≠ p ∧ f c ≠ q) ∧
        ∀ c ∈ x.blocks, ∀ d ∈ x.blocks, c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
          RelF x y Φ c d (f c) (f d)) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      ∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b) := by
  have hcard : x.blocks.card = y.blocks.card := (card_le_of_ici_iso x y Φ (by omega)).2
  set W := x.blocks with hWdef
  have h0 : ∀ w ∈ W, w ≠ 0 := x.blocks_ne_zero
  obtain ⟨M, hM, hMmax⟩ := exists_max_card W (fun h => by rw [h] at hk; simp at hk)
  have hsum : ∀ b ∈ W, b ≠ M → M + b ∉ W := by
    intro b hb _ h
    have := hMmax _ h
    rw [Multiset.card_add] at this
    have := Multiset.card_pos.mpr (h0 b hb)
    omega
  have F : ∀ b ∈ W, b ≠ M → ∃ f : Multiset α → Multiset β,
      (∀ c ∈ W, c ≠ M → c ≠ b → f c ∈ y.blocks ∧
        ∀ e : Set.Ici x, IsAt x e.1 M b → ∀ p q, IsAt y (Φ e).1 p q → f c ≠ p ∧ f c ≠ q) ∧
      ∀ c ∈ W, ∀ d ∈ W, c ≠ M → c ≠ b → d ≠ M → d ≠ b → c ≠ d → RelF x y Φ c d (f c) (f d) :=
    fun b hb hbM => hloc M hM b hb (Ne.symm hbM) (hsum b hb hbM)
  choose! f hf1 hf2 using F
  -- the local maps agree
  have agree : ∀ z ∈ W, z ≠ M → ∀ b ∈ W, b ≠ M → b ≠ z → ∀ b' ∈ W, b' ≠ M → b' ≠ z →
      f b z = f b' z := by
    intro z hz hzM b hb hbM hbz b' hb' hb'M hb'z
    by_cases hbb : b = b'
    · rw [hbb]
    obtain ⟨u, hu, v, hv, huv, huL, hvL⟩ := many_out hn [M, b, b', z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at huL hvL
    obtain ⟨uM, ub, ub', uz⟩ := huL
    obtain ⟨vM, vb, vb', vz⟩ := hvL
    have R1 := hf2 b hb hbM z hz u hu hzM (Ne.symm hbz) uM ub (Ne.symm uz)
    have R2 := hf2 b' hb' hb'M z hz u hu hzM (Ne.symm hb'z) uM ub' (Ne.symm uz)
    have R3 := hf2 b hb hbM z hz v hv hzM (Ne.symm hbz) vM vb (Ne.symm vz)
    have R4 := hf2 b' hb' hb'M z hz v hv hzM (Ne.symm hb'z) vM vb' (Ne.symm vz)
    have R5 := hf2 b hb hbM u hu v hv uM ub vM vb huv
    by_contra hne
    rcases relF_fun x y Φ _ _ _ _ _ _ R1 R2 with ⟨h, -⟩ | ⟨-, h1⟩
    · exact hne h
    rcases relF_fun x y Φ _ _ _ _ _ _ R3 R4 with ⟨h, -⟩ | ⟨-, h2⟩
    · exact hne h
    exact relF_ne x y Φ hny _ _ _ _ R5 (h1.trans h2.symm)
  have pick : ∀ z ∈ W, z ≠ M → ∃ b, b ∈ W ∧ b ≠ M ∧ b ≠ z := by
    intro z _ _
    obtain ⟨u, hu, -, -, -, huL, -⟩ := many_out hn [M, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at huL
    exact ⟨u, hu, huL.1, huL.2⟩
  choose! bz hbz using pick
  set σ : Multiset α → Multiset β := fun z => f (bz z) z with hσdef
  have hσ : ∀ z ∈ W, z ≠ M → ∀ b ∈ W, b ≠ M → b ≠ z → f b z = σ z := by
    intro z hz hzM b hb hbM hbz'
    obtain ⟨h1, h2, h3⟩ := hbz z hz hzM
    exact agree z hz hzM b hb hbM hbz' (bz z) h1 h2 h3
  have rel : ∀ c ∈ W, ∀ d ∈ W, c ≠ M → d ≠ M → c ≠ d → RelF x y Φ c d (σ c) (σ d) := by
    intro c hc d hd hcM hdM hcd
    obtain ⟨b, hb, -, -, -, hbL, -⟩ := many_out hn [M, c, d] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbL
    obtain ⟨bM, bc, bd⟩ := hbL
    rw [← hσ c hc hcM b hb bM bc, ← hσ d hd hdM b hb bM bd]
    exact hf2 b hb bM c hc d hd hcM (Ne.symm bc) hdM (Ne.symm bd) hcd
  have σmem : ∀ c ∈ W, c ≠ M → σ c ∈ y.blocks := by
    intro c hc hcM
    obtain ⟨h1, h2, h3⟩ := hbz c hc hcM
    exact (hf1 (bz c) h1 h2 c hc hcM (Ne.symm h3)).1
  have σinj : ∀ c ∈ W, ∀ d ∈ W, c ≠ M → d ≠ M → c ≠ d → σ c ≠ σ d := fun c hc d hd hcM hdM hcd =>
    relF_ne x y Φ hny _ _ _ _ (rel c hc d hd hcM hdM hcd)
  have memE : ∀ c, c ∈ W.erase M ↔ c ∈ W ∧ c ≠ M := fun c => by
    rw [hn.mem_erase_iff]; tauto
  set I := (W.erase M).map σ with hIdef
  have hIn : I.Nodup := Multiset.Nodup.map_on (fun c hc d hd h => by
    by_contra hcd
    exact σinj c ((memE c).mp hc).1 d ((memE d).mp hd).1 ((memE c).mp hc).2 ((memE d).mp hd).2
      hcd h) (hn.erase M)
  have hIle : I ≤ y.blocks := (Multiset.le_iff_subset hIn).mpr (fun z hz => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz
    exact σmem c ((memE c).mp hc).1 ((memE c).mp hc).2)
  obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hIle
  have hIc : I.card + 1 = W.card := by
    rw [hIdef, Multiset.card_map]; exact Multiset.card_erase_add_one hM
  have hDc : D.card = 1 := by
    have := congrArg Multiset.card hD
    rw [Multiset.card_add] at this
    omega
  obtain ⟨u', rfl⟩ := Multiset.card_eq_one.mp hDc
  have memy : ∀ z ∈ y.blocks, z = u' ∨ ∃ c ∈ W, c ≠ M ∧ σ c = z := by
    intro z hz
    rw [hD, Multiset.mem_add] at hz
    rcases hz with hz | hz
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz
      exact Or.inr ⟨c, ((memE c).mp hc).1, ((memE c).mp hc).2, rfl⟩
    · exact Or.inl (Multiset.mem_singleton.mp hz)
  have u'y : u' ∈ y.blocks := by rw [hD]; simp
  have notI : ∀ c ∈ W, c ≠ M → σ c ≠ u' := by
    intro c hc hcM h
    have hdis := (Multiset.nodup_add.mp (hD ▸ hny)).2.2
    have hcI : σ c ∈ I := Multiset.mem_map_of_mem σ ((memE c).mpr ⟨hc, hcM⟩)
    exact Multiset.disjoint_left.mp hdis hcI (by rw [h]; simp)
  -- the atoms `{M, b}`
  have Mrel : ∀ b ∈ W, b ≠ M → RelF x y Φ M b u' (σ b) := by
    intro b hb hbM
    obtain ⟨e, he⟩ := atom_exists x hn hM hb (Ne.symm hbM)
    obtain ⟨p, q, hpq⟩ := atom_image x y Φ he
    have side : ∀ r, IsAt y (Φ e).1 r q ∨ IsAt y (Φ e).1 p r → r ∈ y.blocks →
        r = u' ∨ r = σ b := by
      intro r hr hry
      rcases memy r hry with h | ⟨c, hc, hcM, rfl⟩
      · exact Or.inl h
      · by_cases hcb : c = b
        · exact Or.inr (by rw [hcb])
        exfalso
        have hne := ((hf1 b hb hbM c hc hcM hcb).2 e he p q hpq)
        rw [hσ c hc hcM b hb hbM (Ne.symm hcb)] at hne
        rcases hr with hr | hr
        · rcases hr.pair hpq with ⟨h, -⟩ | ⟨h, -⟩
          · exact hne.1 h
          · rw [h] at hr; exact hr.ne_of_nodup hny rfl |>.elim
        · rcases hr.pair hpq with ⟨-, h⟩ | ⟨-, h⟩
          · exact hne.2 h
          · rw [← h] at hr; exact hr.ne_of_nodup hny rfl |>.elim
    have hp := side p (Or.inl hpq) hpq.mem1
    have hq := side q (Or.inr hpq) hpq.mem2
    rcases two_of hp hq (hpq.ne_of_nodup hny) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hpq; exact ⟨e, he, hpq⟩
    · rw [h1, h2] at hpq; exact ⟨e, he, hpq.swap⟩
  -- the bijection
  set π : Multiset α → Multiset β := fun w => if w = M then u' else σ w with hπ
  have πM : π M = u' := by simp [hπ]
  have πo : ∀ w, w ≠ M → π w = σ w := fun w hw => by simp [hπ, hw]
  have hmapπ : W.map π = y.blocks := by
    have hnd : (W.map π).Nodup := Multiset.Nodup.map_on (fun c hc d hd h => by
      by_contra hcd
      by_cases hcM : c = M
      · rw [hcM] at hcd h
        have hdM : d ≠ M := Ne.symm hcd
        rw [πM, πo d hdM] at h
        exact notI d hd hdM h.symm
      by_cases hdM : d = M
      · rw [hdM, πM, πo c hcM] at h
        exact notI c hc hcM h
      rw [πo c hcM, πo d hdM] at h
      exact σinj c hc d hd hcM hdM hcd h) hn
    have hle : W.map π ≤ y.blocks := (Multiset.le_iff_subset hnd).mpr (fun z hz => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz
      by_cases hcM : c = M
      · rw [hcM, πM]; exact u'y
      · rw [πo c hcM]; exact σmem c hc hcM)
    exact Multiset.eq_of_le_of_card_le hle (by rw [Multiset.card_map]; omega)
  refine ⟨π, hmapπ, ?_⟩
  intro e a b he
  have ha := he.mem1
  have hb := he.mem2
  have hab := he.ne_of_nodup hn
  by_cases haM : a = M
  · have hbM : b ≠ M := fun h => hab (haM.trans h.symm)
    rw [haM] at he ⊢
    rw [πM, πo b hbM]
    exact isAt_of_relF (Mrel b hb hbM) he
  by_cases hbM : b = M
  · rw [hbM] at he ⊢
    rw [πM, πo a haM]
    exact (isAt_of_relF (Mrel a ha haM) he.swap).swap
  rw [πo a haM, πo b hbM]
  exact isAt_of_relF (rel a ha b hb haM hbM hab) he

/-- **The local step from `Thm(k−1)`, `k ≥ 6`**, in the form used by `atoms_of_local6`. -/
theorem local_of_thm6 {k : ℕ} (hT : Thm α β (k - 1)) (x : MultisetPartition s)
    (y : MultisetPartition t) (hn : x.blocks.Nodup) (hny : y.blocks.Nodup)
    (hk : x.blocks.card = k) (hk6 : 6 ≤ k) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∀ a ∈ x.blocks, ∀ b ∈ x.blocks, a ≠ b → a + b ∉ x.blocks →
      ∃ f : Multiset α → Multiset β,
        (∀ c ∈ x.blocks, c ≠ a → c ≠ b → f c ∈ y.blocks ∧
          ∀ e : Set.Ici x, IsAt x e.1 a b → ∀ p q, IsAt y (Φ e).1 p q → f c ≠ p ∧ f c ≠ q) ∧
        ∀ c ∈ x.blocks, ∀ d ∈ x.blocks, c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
          RelF x y Φ c d (f c) (f d) := by
  intro a ha b hb hab hs
  obtain ⟨e, he⟩ := atom_exists x hn ha hb hab
  obtain ⟨a₁, b₁, he'⟩ := atom_image x y Φ he
  obtain ⟨X, hWX, heb⟩ := id he
  have hnX : X.Nodup := by
    have := hn; rw [hWX] at this; exact (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp this).2).2
  have hen : e.1.blocks.Nodup := by
    rw [heb]
    exact Multiset.nodup_cons.mpr ⟨fun h => hs (by rw [hWX]; simp [h]), hnX⟩
  have hcard : e.1.blocks.card = k - 1 := by
    rw [heb, Multiset.card_cons]; rw [hWX] at hk; simp at hk; omega
  have hen' : (Φ e).1.blocks.Nodup := nodup_of_ici_iso e.1 (Φ e).1 (restr Φ e) hen (by omega)
  obtain ⟨ρ, hmap, hρ⟩ := hT s t e.1 (Φ e).1 hen hen' hcard (restr Φ e)
  have hfix := merged_fixed x y hn hny Φ he hs he' (by omega) ρ hmap hρ
  obtain ⟨h1, h2⟩ := local_of_fixed x y hn hny Φ he hs he' hen' ρ hmap hρ hfix
  refine ⟨ρ, fun c hc hca hcb => ⟨(h1 c hc hca hcb).1, ?_⟩, h2⟩
  intro e0 he0 p q hpq
  have : e0 = e := Subtype.ext (he0.eq he)
  rw [this] at hpq
  obtain ⟨-, n1, n2⟩ := h1 c hc hca hcb
  rcases hpq.pair he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨n1, n2⟩
  · exact ⟨n2, n1⟩

/-- **The induction step** `Thm(k−1) → Thm(k)` for `k ≥ 6`. -/
theorem thm_step6 {k : ℕ} (hk : 6 ≤ k) (hT : Thm α β (k - 1)) : Thm α β k := by
  intro s t x y hn hny hk' Φ
  exact atoms_of_local6 x y hn hny (by omega) Φ (local_of_thm6 hT x y hn hny hk' hk Φ)

/-- **Corollary.** `Thm(5)` gives `Thm(k)` for every `k ≥ 5`. -/
theorem thm_all5 (h5 : Thm α β 5) : ∀ k, 5 ≤ k → Thm α β k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h5
  | succ n hn ih => exact thm_step6 (by omega) (by simpa using ih)

/-- **Final form (assuming `Thm(5)`).** At least five blocks, all different. Every isomorphism
`Φ : [x, 1̂] ≃ [y, 1̂]` comes from a bijection `π` of the blocks: `x.blocks.map π = y.blocks`, `Φ`
merges `π a, π b` where `x` merges `a, b`, and the relations `Σ S = Σ T` correspond. -/
theorem final_of_thm5 (h5 : Thm α β 5) (x : MultisetPartition s) (y : MultisetPartition t)
    (hn : x.blocks.Nodup) (hk : 5 ≤ x.blocks.card) (Φ : Set.Ici x ≃o Set.Ici y) :
    ∃ π : Multiset α → Multiset β, x.blocks.map π = y.blocks ∧
      (∀ (e : Set.Ici x) (a b : Multiset α), IsAt x e.1 a b → IsAt y (Φ e).1 (π a) (π b)) ∧
      ∀ S T : Multiset (Multiset α), S + T ≤ x.blocks → S ≠ 0 → T ≠ 0 → S + T ≠ x.blocks →
        (S.sum = T.sum ↔ (S.map π).sum = (T.map π).sum) := by
  have hny : y.blocks.Nodup := nodup_of_ici_iso x y Φ hn (by omega)
  obtain ⟨π, hmap, hat⟩ := thm_all5 h5 x.blocks.card hk s t x y hn hny rfl Φ
  exact ⟨π, hmap, hat, transfer_rel x y hn hny Φ π hmap hat⟩

end upper5i

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false
set_option linter.unusedSectionVars false

section upper5j

variable {α : Type*} [DecidableEq α] {s : Multiset α}

/-- **Degree, part 1.** The pair `{a + b, c}` of `[ab, 1̂]`: its merge covers three different atoms
of `[x, 1̂]`. -/
theorem merged_big (x : MultisetPartition s) (hn : x.blocks.Nodup) {e : MultisetPartition s}
    {a b c : Multiset α} {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ R)
    (he : IsAt x e a b) :
    ∃ z e2 e3 : MultisetPartition s, IsAt e z (a + b) c ∧ IsAt x e2 a c ∧ IsAt x e3 b c ∧
      e ⋖ z ∧ e2 ⋖ z ∧ e3 ⋖ z ∧ e ≠ e2 ∧ e ≠ e3 ∧ e2 ≠ e3 := by
  obtain ⟨z, e2, e3, hz, h2, h3, c1, c2, c3⟩ := tri_at x hW he
  have hn' := hn
  rw [hW] at hn'
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn'
  obtain ⟨⟨hab, hac, -⟩, ⟨hbc, -⟩, -⟩ := hn'
  refine ⟨z, e2, e3, hz, h2, h3, c1, c2, c3, ?_, ?_, ?_⟩
  · intro h; rw [← h] at h2
    rcases h2.pair he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hbc h.symm
    · exact hab h
  · intro h; rw [← h] at h3
    rcases h3.pair he with ⟨h, -⟩ | ⟨-, h⟩
    · exact hab h.symm
    · exact hac h.symm
  · intro h; rw [← h] at h3
    rcases h3.pair h2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h.symm
    · exact hbc h

/-- **Degree, part 2.** For a pure pair (`c + d ∉ {a, b}`), any three atoms covered by the merge
are not all different. -/
theorem pure_small {x e z γ1 γ2 γ3 : MultisetPartition s} {a b c d : Multiset α}
    (hn : x.blocks.Nodup) (he : IsAt x e a b) (hz : IsAt e z c d) (hab : a + b ∉ x.blocks)
    (hc : c ∈ x.blocks) (hd : d ∈ x.blocks) (hca : c + d ≠ a) (hcb : c + d ≠ b)
    (h1 : ∃ p q, IsAt x γ1 p q) (h2 : ∃ p q, IsAt x γ2 p q) (h3 : ∃ p q, IsAt x γ3 p q)
    (k1 : γ1 ⋖ z) (k2 : γ2 ⋖ z) (k3 : γ3 ⋖ z) : γ1 = γ2 ∨ γ1 = γ3 ∨ γ2 = γ3 := by
  have cls : ∀ γ, (∃ p q, IsAt x γ p q) → γ ⋖ z → γ = e ∨ IsAt x γ c d := by
    rintro γ ⟨p, q, hpq⟩ hγ
    rcases pure_atoms hn he hz hab hc hd hca hcb hpq hγ with h | h
    · left
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpq.eq he
      · exact hpq.swap.eq he
    · right
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpq
      · exact hpq.swap
  rcases cls γ1 h1 k1 with g1 | g1 <;> rcases cls γ2 h2 k2 with g2 | g2 <;>
    rcases cls γ3 h3 k3 with g3 | g3
  · exact Or.inl (g1.trans g2.symm)
  · exact Or.inl (g1.trans g2.symm)
  · exact Or.inr (Or.inl (g1.trans g3.symm))
  · exact Or.inr (Or.inr (g2.eq g3))
  · exact Or.inr (Or.inr (g2.trans g3.symm))
  · exact Or.inr (Or.inl (g1.eq g3))
  · exact Or.inl (g1.eq g2)
  · exact Or.inl (g1.eq g2)

end upper5j

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.restr
#print axioms OMA.S_oeis_a369713.pure_atoms
#print axioms OMA.S_oeis_a369713.impure_unique
#print axioms OMA.S_oeis_a369713.exists_other
#print axioms OMA.S_oeis_a369713.merged_big
#print axioms OMA.S_oeis_a369713.pure_small
#print axioms OMA.S_oeis_a369713.merged_fixed
#print axioms OMA.S_oeis_a369713.local_of_fixed
#print axioms OMA.S_oeis_a369713.atoms_of_local6
#print axioms OMA.S_oeis_a369713.local_of_thm6
#print axioms OMA.S_oeis_a369713.thm_step6
#print axioms OMA.S_oeis_a369713.thm_all5
#print axioms OMA.S_oeis_a369713.final_of_thm5
