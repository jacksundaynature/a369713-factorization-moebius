import ClassificationMultiB
import ClassificationMultiCov

/-!
# Classification `(B)` with three different blocks

Assuming `(A)` for at least three different blocks outside the exceptions (the hypothesis `HA3`),
`(B)` holds for every `x` with at least three different blocks whose blocks are not an exception
(`multiB3`). The exceptions (`Exc`, defined in `ClassificationMultiCov`) are `{u + v, u + v, u, v}` and `{u, v, v, u + v}` with `u ≠ v`,
and `{w, v, v, 2v}` with `w ≠ v, 2v`.

Parts:
* B3a: the number of upper covers (`npairs`, `ncard_cov`, `npairs_iso`) and the three-term relation
  with exactly three different blocks (`rel_ne3`, `rel_eq3`, `relH`).
* B3b: `(B)` for `exc A ≤ 2` (`good_le23`), copied from `ClassificationMultiB` with `RelH` and
  `HA3` in place of four different blocks and `HA`.
* B3c: the lower-cover lemma with two groups (`lc_C2`), the two-group shapes (`two_groups`: only
  `{m, m, m} | {2m, b}`), the core with three different blocks (`star_core3`, `core3`), the route
  through `K` (`pitilde3`, `croute_T3`, `croute_P3`), `good_all3` and `multiB3`.
-/

-- ===== part B3a =====

open OMA.S_oeis_a369713.MBtac

namespace OMA.S_oeis_a369713

set_option Elab.async false

section b3a

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

/-- The statement `(A)` for at least three different blocks outside the exceptions. -/
def HA3 (α β : Type*) [DecidableEq α] [DecidableEq β] : Prop :=
  ∀ (s' : Multiset α) (t' : Multiset β) (x' : MultisetPartition s') (y' : MultisetPartition t')
    (Φ' : Set.Ici x' ≃o Set.Ici y'), 3 ≤ x'.blocks.toFinset.card → ¬ Exc x'.blocks →
      Nonempty (TB x' y' Φ')

theorem exc_card {W : Multiset (Multiset α)} (h : Exc W) : W.card = 4 := by
  rcases h with ⟨u, v, -, rfl⟩ | ⟨u, v, -, rfl⟩ | ⟨v, w, -, -, rfl⟩ <;> simp

theorem exc_types {W : Multiset (Multiset α)} (h : Exc W) : W.toFinset.card ≤ 3 := by
  have three : ∀ a b c : Multiset α, ∀ W : Multiset (Multiset α),
      (∀ z ∈ W, z = a ∨ z = b ∨ z = c) → W.toFinset.card ≤ 3 := by
    intro a b c W hz
    have : W.toFinset ⊆ {a, b, c} := by
      intro z hz'
      rcases hz z (Multiset.mem_toFinset.mp hz') with rfl | rfl | rfl <;> simp
    exact (Finset.card_le_card this).trans Finset.card_le_three
  rcases h with ⟨u, v, -, rfl⟩ | ⟨u, v, -, rfl⟩ | ⟨v, w, -, -, rfl⟩
  · exact three (u + v) u v _ (by intro z hz; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz; tauto)
  · exact three u v (u + v) _ (by intro z hz; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz; tauto)
  · exact three w v (v + v) _ (by intro z hz; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz; tauto)

theorem not_exc_of_card {W : Multiset (Multiset α)} (h : W.card ≠ 4) : ¬ Exc W :=
  fun e => h (exc_card e)

theorem not_exc_of_types {W : Multiset (Multiset α)} (h : 4 ≤ W.toFinset.card) : ¬ Exc W :=
  fun e => by have := exc_types e; omega

/-- `HA3` contains `HA`. -/
theorem ha_of_ha3 (h : HA3 α β) : HA α β :=
  fun s' t' x' y' Φ' h4 => h s' t' x' y' Φ' (by omega) (not_exc_of_types h4)


/-! ### The three-term relation with three different blocks -/

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- The three-term relation, as a hypothesis on `C`. -/
def RelH : Prop := ∀ {p q c : Multiset α} {X : Multiset (Multiset α)}, x.blocks = p ::ₘ q ::ₘ X →
  c ∈ X → (c = p + q ↔ C.π c = C.π p + C.π q)

theorem npairs_atom {p q : Multiset α} {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ q ::ₘ X) :
    npairs ((p + q) ::ₘ X) = npairs ((C.π p + C.π q) ::ₘ X.map C.π) := by
  obtain ⟨β0, hβ, hβb⟩ := atom_elem x hW
  have hy : y.blocks = C.π p ::ₘ C.π q ::ₘ X.map C.π := by rw [← C.map, hW]; simp
  have h2 := isAt_blocks (C.hat β0 p q hβ) hy
  rw [← hβb, ← h2]; exact npairs_iso Φ β0

theorem inj_rest {p q : Multiset α} {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ q ::ₘ X) :
    ∀ a ∈ X, ∀ b ∈ X, C.π a = C.π b → a = b :=
  fun a ha b hb e => C.inj a (by rw [hW]; simp [ha]) b (by rw [hW]; simp [hb]) e

/-- **Three-term relations with three different blocks, two different blocks.** -/
theorem rel_ne3 (h3 : x.blocks.toFinset.card = 3) (hk : 4 ≤ x.blocks.card) {p q c : Multiset α}
    {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ q ::ₘ X) (hc : c ∈ X) (hpq : p ≠ q) :
    c = p + q ↔ C.π c = C.π p + C.π q := by
  have mp : p ∈ x.blocks := by rw [hW]; simp
  have mq : q ∈ x.blocks := by rw [hW]; simp
  have mc : c ∈ x.blocks := by rw [hW]; simp [hc]
  have np : p ≠ 0 := x.blocks_ne_zero p mp
  have nq : q ≠ 0 := x.blocks_ne_zero q mq
  have np' := C.nz mp
  have nq' := C.nz mq
  by_cases cp : c = p
  · rw [cp]
    constructor
    · intro e; exfalso; mcc
    · intro e; exfalso; mcc
  by_cases cq : c = q
  · rw [cq]
    constructor
    · intro e; exfalso; mcc
    · intro e; exfalso; mcc
  have mX : ∀ w ∈ X, w ∈ x.blocks := fun w hw => by rw [hW]; simp [hw]
  have inj := C.inj_rest hW
  have hn := npairs_map inj
  have ht := types_map inj
  have hk2 : 2 ≤ X.card := by
    have := congrArg Multiset.card hW; simp at this; omega
  have hk2' : 2 ≤ (X.map C.π).card := by rw [Multiset.card_map]; exact hk2
  have he := C.npairs_atom hW
  have all := types3 h3 mp mq mc hpq (Ne.symm cp) (Ne.symm cq)
  constructor
  · intro e
    by_contra hne
    have z' : C.π p + C.π q ∉ X.map C.π := by
      intro hm
      obtain ⟨w, hw, ew⟩ := Multiset.mem_map.mp hm
      rcases all w (mX w hw) with h | h | h <;> rw [h] at ew
      · exact nq' (by mcc)
      · exact np' (by mcc)
      · exact hne ew
    rw [← e] at he
    exact npairs_core hc z' hn.symm ht.symm hk2 he
  · intro e
    by_contra hne
    have z : p + q ∉ X := by
      intro hm
      rcases all (p + q) (mX _ hm) with h | h | h
      · exact nq (by mcc)
      · exact np (by mcc)
      · exact hne h.symm
    rw [← e] at he
    exact npairs_core (Multiset.mem_map_of_mem _ hc) z hn ht hk2' he.symm

/-- **Three-term relations with three different blocks, two copies of one block.** -/
theorem rel_eq3 (h3 : x.blocks.toFinset.card = 3) (hk : 4 ≤ x.blocks.card) {p c : Multiset α}
    {X : Multiset (Multiset α)} (hW : x.blocks = p ::ₘ p ::ₘ X) (hc : c ∈ X) :
    c = p + p ↔ C.π c = C.π p + C.π p := by
  have mp : p ∈ x.blocks := by rw [hW]; simp
  have mc : c ∈ x.blocks := by rw [hW]; simp [hc]
  have np : p ≠ 0 := x.blocks_ne_zero p mp
  have np' := C.nz mp
  by_cases cp : c = p
  · rw [cp]
    constructor
    · intro e; exfalso; mcc
    · intro e; exfalso; mcc
  obtain ⟨r, mr, rp, rc⟩ := exists_oth3 (show 3 ≤ x.blocks.toFinset.card by omega) p c
  have mX : ∀ w ∈ X, w ∈ x.blocks := fun w hw => by rw [hW]; simp [hw]
  have rX : r ∈ X := by rw [hW] at mr; simpa [rp] using mr
  obtain ⟨X1, hX1⟩ := Multiset.exists_cons_of_mem rX
  have cX1 : c ∈ X1 := by rw [hX1] at hc; simpa [Ne.symm rc] using hc
  have hW1 : x.blocks = p ::ₘ p ::ₘ r ::ₘ X1 := by rw [hW, ← hX1]
  have all := types3 h3 mp mc mr (Ne.symm cp) (Ne.symm rp) (Ne.symm rc)
  have inj := C.inj_rest hW
  have hn := npairs_map inj
  have ht := types_map inj
  have hk2 : 2 ≤ X.card := by
    have := congrArg Multiset.card hW; simp at this; omega
  have hk2' : 2 ≤ (X.map C.π).card := by rw [Multiset.card_map]; exact hk2
  have he := C.npairs_atom hW
  have key : p + p ∈ X ↔ C.π p + C.π p ∈ X.map C.π := by
    constructor
    · intro h; by_contra h'; exact npairs_core h h' hn.symm ht.symm hk2 he
    · intro h; by_contra h'; exact npairs_core h h' hn ht hk2' he.symm
  constructor
  · intro e
    by_contra hne
    have m2 : C.π p + C.π p ∈ X.map C.π := key.mp (by rw [← e]; exact hc)
    obtain ⟨w, hw, ew⟩ := Multiset.mem_map.mp m2
    rcases all w (mX w hw) with h | h | h <;> rw [h] at ew
    · exact np' (by mcc)
    · exact hne ew
    · obtain ⟨Z, hZ⟩ := tri_elem x hW1
      obtain ⟨i1, i2, -⟩ := tri_in hW1 hZ
      have i3 : PB x.blocks Z.1.blocks c r := by rw [e] at cX1 ⊢; exact pbT_ex hW1 hZ cX1
      have j := loop1 y.blocks_ne_zero (C.push i1) (C.push i2) (C.push i3) (C.ne mc mp cp) hne
        (C.ne mr mp rp) (C.ne mr mc rc)
      rcases j with j | ⟨r', t', f1, f2, f3, f4⟩
      · exact np' (by mcc)
      · exact np' (by mcc)
  · intro e
    by_contra hne
    have m2 : p + p ∈ X := key.mpr (by rw [← e]; exact Multiset.mem_map_of_mem _ hc)
    rcases all (p + p) (mX _ m2) with h | h | h
    · exact np (by mcc)
    · exact hne h.symm
    · have hy : y.blocks = C.π p ::ₘ C.π p ::ₘ C.π r ::ₘ X1.map C.π := by
        rw [← C.map, hW1]; simp
      obtain ⟨Z, hZ⟩ := tri_elem y hy
      obtain ⟨i1, i2, -⟩ := tri_in hy hZ
      have cX1' : C.π c ∈ X1.map C.π := Multiset.mem_map_of_mem _ cX1
      have i3 : PB y.blocks Z.1.blocks (C.π c) (C.π r) := by
        rw [e] at cX1' ⊢; exact pbT_ex hy hZ cX1'
      have j := loop1 x.blocks_ne_zero (C.pullPB' mp mp i1) (C.pullPB' mp mr i2)
        (C.pullPB' mc mr i3) cp hne rp rc
      rcases j with j | ⟨r', t', f1, f2, f3, f4⟩
      · exact np (by mcc)
      · exact np (by mcc)

/-- **Three-term relations**, at least three different blocks and four blocks. -/
theorem relH (h3 : 3 ≤ x.blocks.toFinset.card) (hk : 4 ≤ x.blocks.card) : C.RelH := by
  intro p q c X hW hc
  by_cases h4 : 4 ≤ x.blocks.toFinset.card
  · exact C.rel h4 hW hc
  have e3 : x.blocks.toFinset.card = 3 := by omega
  by_cases hpq : p = q
  · subst hpq; exact C.rel_eq3 e3 hk hW hc
  · exact C.rel_ne3 e3 hk hW hc hpq

end TB

end b3a

end OMA.S_oeis_a369713

-- ===== part B3b =====

/-!
# `(B2)` with three different blocks

The rank-two lemmas of `ClassificationMultiB` with the three-term relation as a hypothesis
(`RelH`) and `(A)` as `HA3`. In the exceptions of `(B2)` the atom `β0` keeps at least three
different blocks and is not an exception of `(A)` (`beta1`, `beta2`).
-/

open OMA.S_oeis_a369713.MBtac

namespace OMA.S_oeis_a369713

set_option Elab.async false

section b3b

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

theorem card4_of_uuw {γ : Type*} [DecidableEq γ] {W R : Multiset γ} {u w : γ}
    (h3 : 3 ≤ W.toFinset.card) (hW : W = u ::ₘ u ::ₘ w ::ₘ R) : 4 ≤ W.card := by
  by_contra hc
  have hR : R = 0 := by
    have := congrArg Multiset.card hW; simp at this; exact Multiset.card_eq_zero.mp (by omega)
  have := types_le2 (W := W) (a := u) (b := w) (by intro z hz; rw [hW, hR] at hz; simp at hz; tauto)
  omega

theorem exc_cases {W : Multiset (Multiset α)} (h : Exc W) :
    ∃ e f g, W = e ::ₘ e ::ₘ f ::ₘ {g} ∧ (e = f + g ∨ g = f + e ∨ g = e + e) := by
  rcases h with ⟨u, v, -, rfl⟩ | ⟨u, v, -, rfl⟩ | ⟨v, w, -, -, rfl⟩
  · exact ⟨u + v, u, v, by simp [Multiset.insert_eq_cons], Or.inl rfl⟩
  · exact ⟨v, u, u + v, by simp only [Multiset.insert_eq_cons]; mperm, Or.inr (Or.inl rfl)⟩
  · exact ⟨v, w, v + v, by simp only [Multiset.insert_eq_cons]; mperm, Or.inr (Or.inr rfl)⟩

/-- Step 6 with the data at `β0` given, a loop going to a non-loop. -/
theorem ex_loopC {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (β0 Z : Set.Ici x) (C' : TB β0.1 (Φ β0).1 (restr Φ β0))
    {g : Multiset α} {k l : Multiset β} (h1 : IsAt β0.1 Z.1 g g)
    (h2 : IsAt (Φ β0).1 (Φ Z).1 k l) (hkl : k ≠ l) : False := by
  have h3 := C'.hat ⟨Z.1, h1.cov.le⟩ g g h1
  rw [restr_apply] at h3
  rcases h3.pair h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hkl (e1.symm.trans e2)
  · exact hkl (e2.symm.trans e1)

/-- Step 6 with the data at `β0` given, a non-loop going to a loop. -/
theorem ex_nonC {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (β0 Z : Set.Ici x) (C' : TB β0.1 (Φ β0).1 (restr Φ β0))
    {g h : Multiset α} {k : Multiset β} (h1 : IsAt β0.1 Z.1 g h) (hgh : g ≠ h)
    (h2 : IsAt (Φ β0).1 (Φ Z).1 k k) : False := by
  have h3 := C'.hat ⟨Z.1, h1.cov.le⟩ g h h1
  rw [restr_apply] at h3
  have mg : g ∈ β0.1.blocks := by obtain ⟨X, h4, -⟩ := h1; rw [h4]; simp
  have mh : h ∈ β0.1.blocks := by obtain ⟨X, h4, -⟩ := h1; rw [h4]; simp
  rcases h3.pair h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hgh (C'.inj g mg h mh (e1.trans e2.symm))
  · exact hgh (C'.inj g mg h mh (e1.trans e2.symm))

/-- **The atom `β0` of the exceptions `T(aab)`, `P(aa|ab)`** keeps three different blocks and
is not an exception. -/
theorem beta1 (hA3 : HA3 α β) {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (h3 : 3 ≤ x.blocks.toFinset.card) {a b : Multiset α}
    {R : Multiset (Multiset α)} (hx2 : x.blocks = a ::ₘ b ::ₘ (a ::ₘ a ::ₘ R)) (β0 : Set.Ici x)
    (hβb : β0.1.blocks = (a + b) ::ₘ (a ::ₘ a ::ₘ R)) (hn : b ≠ a → a + b ∉ x.blocks) :
    Nonempty (TB β0.1 (Φ β0).1 (restr Φ β0)) ∨
      ∃ r, R = {r} ∧ b ≠ a ∧ (r = a + a ∨ r = a + a + b) := by
  have ma : a ∈ x.blocks := by rw [hx2]; simp
  have mb : b ∈ x.blocks := by rw [hx2]; simp
  have na := x.blocks_ne_zero a ma
  have nb := x.blocks_ne_zero b mb
  have t3 : 3 ≤ β0.1.blocks.toFinset.card := by
    by_cases e : b = a
    · rw [e] at hx2 hβb
      have := card_atom_same (x := x) (e := β0.1) hx2 hβb (by simp); omega
    · have := card_atom0 (x := x) (e := β0.1) hx2 hβb (by simp) (hn e); omega
  by_cases hE : Exc β0.1.blocks
  swap
  · exact Or.inl (hA3 _ _ β0.1 (Φ β0).1 (restr Φ β0) t3 hE)
  right
  have c4 := exc_card hE
  rw [hβb] at c4
  simp at c4
  obtain ⟨r, rfl⟩ := Multiset.card_eq_one.mp (show R.card = 1 by omega)
  have mr : r ∈ x.blocks := by rw [hx2]; simp
  have hba : b ≠ a := by
    intro e
    have := types_le2 (W := x.blocks) (a := a) (b := r)
      (by intro w hw; rw [hx2, e] at hw; simp at hw; tauto)
    omega
  have hra : r ≠ a := by
    intro e
    have := types_le2 (W := x.blocks) (a := a) (b := b)
      (by intro w hw; rw [hx2, e] at hw; simp at hw; tauto)
    omega
  have hbr : b ≠ r := by
    intro e
    have := types_le2 (W := x.blocks) (a := a) (b := b)
      (by intro w hw; rw [hx2, ← e] at hw; simp at hw; tauto)
    omega
  have hsr : a + b ≠ r := fun e => hn hba (e ▸ mr)
  have hsa : a + b ≠ a := fun e => nb (by mcc)
  refine ⟨r, rfl, hba, ?_⟩
  obtain ⟨e, f, g, hW, hc⟩ := exc_cases hE
  rw [hβb] at hW
  have he : e ∈ (a + b) ::ₘ a ::ₘ a ::ₘ ({r} : Multiset (Multiset α)) := by rw [hW]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at he
  rcases he with h | h | h | h <;> rw [h] at hW hc
  · exfalso
    have k := congrArg (Multiset.count (a + b)) hW
    simp [Multiset.count_cons, hsa, hsr] at k <;> omega
  · have hW' : a ::ₘ a ::ₘ (a + b) ::ₘ ({r} : Multiset (Multiset α)) = a ::ₘ a ::ₘ f ::ₘ {g} := by
      rw [← hW]; mperm
    have k := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hW')
    rcases pair_eqG k with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rcases hc with h | h | h
    all_goals first | exact Or.inl (by mcc) | exact Or.inr (by mcc) |
      (exfalso; first | exact nb (by mcc) | exact hba (by mcc) | exact hbr (by mcc) | exact na (by mcc))
  · have hW' : a ::ₘ a ::ₘ (a + b) ::ₘ ({r} : Multiset (Multiset α)) = a ::ₘ a ::ₘ f ::ₘ {g} := by
      rw [← hW]; mperm
    have k := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hW')
    rcases pair_eqG k with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rcases hc with h | h | h
    all_goals first | exact Or.inl (by mcc) | exact Or.inr (by mcc) |
      (exfalso; first | exact nb (by mcc) | exact hba (by mcc) | exact hbr (by mcc) | exact na (by mcc))
  · exfalso
    have k := congrArg (Multiset.count r) hW
    simp [Multiset.count_cons, hsr.symm, hra] at k <;> omega

/-- **The atom `β0` of the exception `T(aaa)`, `P(aa|aa)`** keeps three different blocks and is
not an exception. -/
theorem beta2 (hA3 : HA3 α β) {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Ici x ≃o Set.Ici y) (h3 : 3 ≤ x.blocks.toFinset.card) {u : Multiset α}
    {R0 : Multiset (Multiset α)} (hx2 : x.blocks = u ::ₘ u ::ₘ (u ::ₘ (u + u) ::ₘ R0))
    (β0 : Set.Ici x) (hβb : β0.1.blocks = (u + u) ::ₘ (u ::ₘ (u + u) ::ₘ R0)) :
    Nonempty (TB β0.1 (Φ β0).1 (restr Φ β0)) ∨
      ∃ r, R0 = {r} ∧ (r = u + (u + u) ∨ r = u + u + (u + u)) := by
  have mu : u ∈ x.blocks := by rw [hx2]; simp
  have nu := x.blocks_ne_zero u mu
  have t3 : 3 ≤ β0.1.blocks.toFinset.card := by
    have := card_atom_same (x := x) (e := β0.1) hx2 hβb (by simp); omega
  by_cases hE : Exc β0.1.blocks
  swap
  · exact Or.inl (hA3 _ _ β0.1 (Φ β0).1 (restr Φ β0) t3 hE)
  right
  have c4 := exc_card hE
  rw [hβb] at c4
  simp at c4
  obtain ⟨r, rfl⟩ := Multiset.card_eq_one.mp (show R0.card = 1 by omega)
  have hru : r ≠ u := by
    intro e
    have := types_le2 (W := x.blocks) (a := u) (b := u + u)
      (by intro w hw; rw [hx2, e] at hw; simp at hw; tauto)
    omega
  have hr2 : r ≠ u + u := by
    intro e
    have := types_le2 (W := x.blocks) (a := u) (b := u + u)
      (by intro w hw; rw [hx2, e] at hw; simp at hw; tauto)
    omega
  have h2u : u + u ≠ u := fun e => nu (by mcc)
  refine ⟨r, rfl, ?_⟩
  obtain ⟨e, f, g, hW, hc⟩ := exc_cases hE
  rw [hβb] at hW
  have he : e ∈ (u + u) ::ₘ u ::ₘ (u + u) ::ₘ ({r} : Multiset (Multiset α)) := by rw [hW]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at he
  rcases he with h | h | h | h <;> rw [h] at hW hc
  · have hW' : (u + u) ::ₘ (u + u) ::ₘ u ::ₘ ({r} : Multiset (Multiset α)) =
        (u + u) ::ₘ (u + u) ::ₘ f ::ₘ {g} := by
      rw [← hW]; mperm
    have k := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hW')
    rcases pair_eqG k with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rcases hc with h | h | h
    all_goals first | exact Or.inl (by mcc) | exact Or.inr (by mcc) |
      (exfalso; first | exact nu (by mcc) | exact hru (by mcc))
  · exfalso
    have k := congrArg (Multiset.count u) hW
    simp [Multiset.count_cons, h2u.symm, hru.symm] at k <;> omega
  · have hW' : (u + u) ::ₘ (u + u) ::ₘ u ::ₘ ({r} : Multiset (Multiset α)) =
        (u + u) ::ₘ (u + u) ::ₘ f ::ₘ {g} := by
      rw [← hW]; mperm
    have k := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hW')
    rcases pair_eqG k with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rcases hc with h | h | h
    all_goals first | exact Or.inl (by mcc) | exact Or.inr (by mcc) |
      (exfalso; first | exact nu (by mcc) | exact hru (by mcc))
  · exfalso
    have k := congrArg (Multiset.count r) hW
    simp [Multiset.count_cons, hr2, hru] at k <;> omega

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- The sum of two entries is an entry of the rest iff it is so after renaming. -/
theorem memK3 (hRel : C.RelH) {u v w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) :
    u + v ∈ R ↔ C.π u + C.π v ∈ R.map C.π := by
  constructor
  · intro h
    have e := (hRel hW (Multiset.mem_cons_of_mem h)).mp rfl
    rw [← e]; exact Multiset.mem_map_of_mem _ h
  · intro h
    obtain ⟨g, hg, e⟩ := Multiset.mem_map.mp h
    have := (hRel hW (Multiset.mem_cons_of_mem hg)).mpr e
    rw [← this]; exact hg

/-- A pendant pair of a triangle goes to the renamed pendant pair. -/
theorem pend_push3 (hRel : C.RelH) {u v w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (u + v + w) ::ₘ R) (hm : u + v ∈ R) :
    PB y.blocks (Φ Z).1.blocks (C.π u + C.π v) (C.π w) := by
  have e := (hRel hW (Multiset.mem_cons_of_mem hm)).mp rfl
  rw [← e]
  exact C.push (pbT_ex hW hZ hm)

/-- **Pairs below a triangle go along `π`.** -/
theorem atT3 (hRel : C.RelH) {u v w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) {Z : Set.Ici x} (hZ : Z.1.blocks = (u + v + w) ::ₘ R) :
    AtEq y.blocks (Φ Z).1.blocks ((C.π u + C.π v + C.π w) ::ₘ R.map C.π) := by
  have hy := C.map3 hW
  have hZ' : (C.π u + C.π v + C.π w) ::ₘ R.map C.π = (C.π u + C.π v + C.π w) ::ₘ R.map C.π := rfl
  obtain ⟨hW2, hZ2⟩ := tri_perm2 hW hZ
  obtain ⟨hW3, hZ3⟩ := tri_perm3 hW hZ
  obtain ⟨hy2, hZ2'⟩ := tri_perm2 hy hZ'
  obtain ⟨hy3, hZ3'⟩ := tri_perm3 hy hZ'
  obtain ⟨j1, j2, j3⟩ := tri_in hy hZ'
  obtain ⟨i1, i2, i3⟩ := tri_in hW hZ
  intro p q
  constructor
  · intro h
    obtain ⟨c, d, hp, hpe⟩ := C.pull h
    have b := belowT x.blocks_ne_zero hW hZ hp
    apply pb_of_peq _ hpe
    rcases b with e | e | e | ⟨e, hm⟩ | ⟨e, hm⟩ | ⟨e, hm⟩
    · exact pb_of_peq j1 (peq_map C.π e)
    · exact pb_of_peq j2 (peq_map C.π e)
    · exact pb_of_peq j3 (peq_map C.π e)
    · have k := (hRel hW (Multiset.mem_cons_of_mem hm)).mp rfl
      have := pbT_ex hy hZ' ((C.memK3 hRel hW).mp hm)
      have e' := peq_map C.π e
      rw [k] at e'
      exact pb_of_peq this e'
    · have k := (hRel hW2 (Multiset.mem_cons_of_mem hm)).mp rfl
      have := pbT_ex hy2 hZ2' ((C.memK3 hRel hW2).mp hm)
      have e' := peq_map C.π e
      rw [k] at e'
      exact pb_of_peq this e'
    · have k := (hRel hW3 (Multiset.mem_cons_of_mem hm)).mp rfl
      have := pbT_ex hy3 hZ3' ((C.memK3 hRel hW3).mp hm)
      have e' := peq_map C.π e
      rw [k] at e'
      exact pb_of_peq this e'
  · intro h
    have b := belowT y.blocks_ne_zero hy hZ' h
    rcases b with e | e | e | ⟨e, hm⟩ | ⟨e, hm⟩ | ⟨e, hm⟩
    · exact pb_of_peq (C.push i1) e
    · exact pb_of_peq (C.push i2) e
    · exact pb_of_peq (C.push i3) e
    · exact pb_of_peq (C.pend_push3 hRel hW hZ ((C.memK3 hRel hW).mpr hm)) e
    · exact pb_of_peq (C.pend_push3 hRel hW2 hZ2 ((C.memK3 hRel hW2).mpr hm)) e
    · exact pb_of_peq (C.pend_push3 hRel hW3 hZ3 ((C.memK3 hRel hW3).mpr hm)) e

/-- Purity goes along `π`. -/
theorem pure_map3 (hRel : C.RelH) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (s1 : c ≠ a + b)
    (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) :
    C.π c ≠ C.π a + C.π b ∧ C.π d ≠ C.π a + C.π b ∧ C.π a ≠ C.π c + C.π d ∧
      C.π b ≠ C.π c + C.π d := by
  have w1 : x.blocks = a ::ₘ b ::ₘ (c ::ₘ d ::ₘ R) := hW
  have w2 : x.blocks = c ::ₘ d ::ₘ (a ::ₘ b ::ₘ R) := by
    rw [hW]; simp only [← Multiset.singleton_add]; abel
  refine ⟨fun e => s1 ((hRel w1 (by simp)).mpr e), fun e => s2 ((hRel w1 (by simp)).mpr e),
    fun e => s3 ((hRel w2 (by simp)).mpr e), fun e => s4 ((hRel w2 (by simp)).mpr e)⟩

/-- **Pairs below a pure two-pair value go along `π`.** -/
theorem atP3 (hRel : C.RelH) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (s1 : c ≠ a + b)
    (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    AtEq y.blocks (Φ Z).1.blocks ((C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π) := by
  have hy := C.map4 hW
  obtain ⟨r1, r2, r3, r4⟩ := C.pure_map3 hRel hW s1 s2 s3 s4
  have hZ' : (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π =
      (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π := rfl
  obtain ⟨j1, j2⟩ := pbP hy hZ'
  obtain ⟨i1, i2⟩ := pbP hW hZ
  intro p q
  constructor
  · intro h
    obtain ⟨c0, d0, hp, hpe⟩ := C.pull h
    apply pb_of_peq _ hpe
    rcases belowP x.blocks_ne_zero hW hZ s1 s2 s3 s4 hp with e | e
    · exact pb_of_peq j1 (peq_map C.π e)
    · exact pb_of_peq j2 (peq_map C.π e)
  · intro h
    rcases belowP y.blocks_ne_zero hy hZ' r1 r2 r3 r4 h with e | e
    · exact pb_of_peq (C.push i1) e
    · exact pb_of_peq (C.push i2) e

theorem noPendP3 (hRel : C.RelH) {b d : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = b ::ₘ b ::ₘ b ::ₘ d ::ₘ R) (hd : d ≠ b + b) {M P2 : Multiset (Multiset β)}
    (hE : AtEq y.blocks M P2)
    (hP2 : P2 = (C.π b + C.π b) ::ₘ (C.π b + C.π d) ::ₘ R.map C.π)
    (hM : M = (C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ R.map C.π) : b + d ∉ x.blocks := by
  intro hm
  have mb : b ∈ x.blocks := by rw [hW]; simp
  have md : d ∈ x.blocks := by rw [hW]; simp
  have nb := x.blocks_ne_zero b mb
  have nd := x.blocks_ne_zero d md
  have nb' := C.nz mb
  have nd' := C.nz md
  have hbd : b + d ∈ R := by
    rw [hW] at hm
    simp only [Multiset.mem_cons] at hm
    rcases hm with h | h | h | h | h
    · exact absurd (by mcc) nd
    · exact absurd (by mcc) nd
    · exact absurd (by mcc) nd
    · exact absurd (by mcc) nb
    · exact h
  have w1 : x.blocks = b ::ₘ d ::ₘ (b ::ₘ b ::ₘ R) := by rw [hW]; mperm
  have k := (hRel w1 (by simp [hbd])).mp rfl
  have hy := C.map4 hW
  have mR : C.π b + C.π d ∈ C.π b ::ₘ R.map C.π := by
    rw [← k]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hbd)
  have pb : PB y.blocks M (C.π b + C.π d) (C.π b) :=
    pbT_ex (R := C.π b ::ₘ R.map C.π) (by rw [hy]; mperm) (by rw [hM, add_right_comm]) mR
  have pb2 := (hE _ _).mp pb
  rw [hP2] at pb2
  have w2 : x.blocks = b ::ₘ b ::ₘ (b ::ₘ d ::ₘ R) := hW
  have s2 : C.π d ≠ C.π b + C.π b := fun e => hd ((hRel w2 (by simp)).mpr e)
  have := belowP y.blocks_ne_zero hy rfl (ne_add nb') s2 (ne_add nd') (ne_add nd') pb2
  rcP this
  all_goals first | exact nd' (by mcc) | exact nb' (by mcc)

/-- In the exception of a triangle `u u w`, the sum `u + w` is not a block. -/
theorem noPendT3 (hRel : C.RelH) {u w : Multiset α} {R : Multiset (Multiset α)}
    (hW : x.blocks = u ::ₘ u ::ₘ w ::ₘ R) (hwu : w ≠ u) {M : Multiset (Multiset β)}
    {X : Multiset (Multiset β)}
    (hE : AtEq y.blocks M ((C.π u + C.π u + C.π w) ::ₘ R.map C.π))
    (hR : R.map C.π = C.π u ::ₘ X) (hM : M = (C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ X) :
    u + w ∉ x.blocks := by
  intro hm
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  have nu := x.blocks_ne_zero u mu
  have nw := x.blocks_ne_zero w mw
  have nu' := C.nz mu
  have nw' := C.nz mw
  have huw : u + w ∈ R := by
    rw [hW] at hm
    simp only [Multiset.mem_cons] at hm
    rcases hm with h | h | h | h
    · exact absurd (by mcc) nw
    · exact absurd (by mcc) nw
    · exact absurd (by mcc) nu
    · exact h
  have w1 : x.blocks = u ::ₘ w ::ₘ (u ::ₘ R) := by rw [hW]; mperm
  have k := (hRel w1 (by simp [huw])).mp rfl
  have hy := C.map3 hW
  have mR : C.π u + C.π w ∈ R.map C.π := by
    rw [← k]; exact Multiset.mem_map_of_mem _ huw
  have pb : PB y.blocks ((C.π u + C.π u + C.π w) ::ₘ R.map C.π) (C.π u + C.π w) (C.π u) :=
    pbT_ex (R := R.map C.π) (by rw [hy]; mperm) (by rw [add_right_comm]) mR
  have pb2 := (hE _ _).mpr pb
  rw [hM] at pb2
  rw [hR] at hy
  have w2 : x.blocks = u ::ₘ u ::ₘ (w ::ₘ R) := hW
  by_cases hw2 : w = u + u
  · have e := (hRel w2 (by simp)).mp hw2
    have hy' : y.blocks = C.π u ::ₘ C.π u ::ₘ C.π u ::ₘ (C.π u + C.π u) ::ₘ X := by
      rw [hy, e]; mperm
    have hM' : (C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ X =
        (C.π u + C.π u + C.π u) ::ₘ ((C.π u + C.π u) ::ₘ X) := by
      rw [e, Multiset.cons_swap, ← add_assoc]
    rw [hM'] at pb2
    have := belowT y.blocks_ne_zero hy' rfl pb2
    rcT this
    all_goals first | exact nu' (by mcc) | exact nw' (by mcc)
  · have s2 : C.π w ≠ C.π u + C.π u := fun e => hw2 ((hRel w2 (by simp)).mpr e)
    have hy' : y.blocks = C.π u ::ₘ C.π u ::ₘ C.π u ::ₘ C.π w ::ₘ X := by rw [hy]; mperm
    have := belowP y.blocks_ne_zero hy' rfl (ne_add nu') s2 (ne_add nw') (ne_add nw') pb2
    rcP this
    all_goals first | exact nw' (by mcc) | exact nu' (by mcc)

/-- `(B2)`, `T(uuw)` with `w ≠ u`. -/
theorem b2TpA (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card)
    (hRel0 : 4 ≤ x.blocks.card → C.RelH) {u w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ u ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hwu : w ≠ u) (hZ : Z.1.blocks = (u + u + w) ::ₘ R) :
    (Φ Z).1.blocks = (C.π u + C.π u + C.π w) ::ₘ R.map C.π := by
  have hRel : C.RelH := hRel0 (card4_of_uuw h3 hW)
  have hy := C.map3 hW
  have hE := C.atT3 hRel hW hZ
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  have nu : u ≠ 0 := x.blocks_ne_zero u mu
  have nw : w ≠ 0 := x.blocks_ne_zero w mw
  rcases same_tri y.blocks_ne_zero hy rfl hE with h | ⟨X, hR, hM⟩ | ⟨hq, X, hR, hM⟩
  · exact h
  · exfalso
    have hnp : w ≠ u → u + w ∉ x.blocks := fun wu => C.noPendT3 hRel hW wu hE hR hM
    have hm : C.π u ∈ R.map C.π := by rw [hR]; simp
    obtain ⟨g, hg, eg⟩ := Multiset.mem_map.mp hm
    have gu : g = u := C.inj g (by rw [hW]; simp [hg]) u mu eg
    rw [gu] at hg
    obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hg
    have hX : X = R0.map C.π := by
      rw [hR0, Multiset.map_cons] at hR
      exact ((Multiset.cons_inj_right _).mp hR).symm
    have hx2 : x.blocks = u ::ₘ w ::ₘ (u ::ₘ u ::ₘ R0) := by rw [hW, hR0]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 u (u + w) :=
      ⟨u ::ₘ R0, by rw [hβb]; mperm, by rw [hZ, hR0, add_assoc]⟩
    have hy2 : y.blocks = C.π u ::ₘ C.π w ::ₘ (C.π u ::ₘ C.π u ::ₘ R0.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 u w hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π u) (C.π u) :=
      ⟨(C.π u + C.π w) ::ₘ R0.map C.π, by rw [hΦβ]; mperm, by rw [hM, hX]⟩
    rcases beta1 hA3 Φ h3 hx2 β0 hβb hnp with hC' | ⟨r, hr, hwu', hr2⟩
    · obtain ⟨C'⟩ := hC'
      exact ex_nonC Φ β0 Z C' h1 (ne_add nw) h2
    -- `W_β` an exception: the numbers of upper covers of `Z` and `Φ Z` differ
    subst hr
    have nZ := npairs_iso Φ Z
    rw [hZ, hR0, hM, hX] at nZ
    simp only [Multiset.map_singleton] at nZ
    have mr : r ∈ x.blocks := by rw [hx2]; simp
    have pwu : C.π w ≠ C.π u := fun e => hwu' (C.inj w mw u mu e)
    have nu' := C.nz mu
    have nw' := C.nz mw
    rcases hr2 with e | e
    · have pr : C.π r = C.π u + C.π u :=
        (hRel (show x.blocks = u ::ₘ u ::ₘ (w ::ₘ u ::ₘ {r}) by rw [hx2]; mperm) (by simp)).mp e
      rw [pr] at nZ
      have k1 : npairs ((u + u + w) ::ₘ u ::ₘ ({r} : Multiset (Multiset α))) = 3 := by
        rw [e]
        exact np3 (fun h => nu (by mcc)) (fun h => nw (by mcc)) (fun h => nu (by mcc))
      have k2 : npairs ((C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ ({C.π u + C.π u} : Multiset _)) = 2 := by
        rw [show (C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ ({C.π u + C.π u} : Multiset _) =
          (C.π u + C.π u) ::ₘ (C.π u + C.π u) ::ₘ {C.π u + C.π w} by mperm]
        exact np2 (fun h => pwu (by mcc))
      omega
    · have p1 : C.π r ≠ C.π u + C.π u := fun h =>
        nw (by have := (hRel (show x.blocks = u ::ₘ u ::ₘ (w ::ₘ u ::ₘ {r}) by rw [hx2]; mperm)
          (by simp)).mpr h; mcc)
      have p2 : C.π r ≠ C.π u + C.π w := fun h =>
        nu (by have := (hRel (show x.blocks = u ::ₘ w ::ₘ (u ::ₘ u ::ₘ {r}) by rw [hx2]; mperm)
          (by simp)).mpr h; mcc)
      have k1 : npairs ((u + u + w) ::ₘ u ::ₘ ({r} : Multiset (Multiset α))) = 2 := by
        rw [e]
        rw [show (u + u + w) ::ₘ u ::ₘ ({u + u + w} : Multiset (Multiset α)) =
          (u + u + w) ::ₘ (u + u + w) ::ₘ {u} by mperm]
        exact np2 (fun h => nu (by mcc))
      have k2 : npairs ((C.π u + C.π u) ::ₘ (C.π u + C.π w) ::ₘ ({C.π r} : Multiset _)) = 3 :=
        np3 (fun h => pwu (by mcc)) (Ne.symm p1) (Ne.symm p2)
      omega
  · exact absurd (C.inj w mw u mu hq) hwu

theorem b2Tp3 (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card)
    (hRel0 : 4 ≤ x.blocks.card → C.RelH) {u w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ u ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (u + u + w) ::ₘ R) :
    (Φ Z).1.blocks = (C.π u + C.π u + C.π w) ::ₘ R.map C.π := by
  have hRel : C.RelH := hRel0 (card4_of_uuw h3 hW)
  by_cases hwu : w ≠ u
  · exact C.b2TpA hA3 h3 hRel0 hW hwu hZ
  push Not at hwu
  have hy := C.map3 hW
  have hE := C.atT3 hRel hW hZ
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  have nu : u ≠ 0 := x.blocks_ne_zero u mu
  have nw : w ≠ 0 := x.blocks_ne_zero w mw
  rcases same_tri y.blocks_ne_zero hy rfl hE with h | ⟨X, hR, hM⟩ | ⟨hq, X, hR, hM⟩
  · exact h
  · exfalso
    have hnp : w ≠ u → u + w ∉ x.blocks := fun wu => C.noPendT3 hRel hW wu hE hR hM
    have hm : C.π u ∈ R.map C.π := by rw [hR]; simp
    obtain ⟨g, hg, eg⟩ := Multiset.mem_map.mp hm
    have gu : g = u := C.inj g (by rw [hW]; simp [hg]) u mu eg
    rw [gu] at hg
    obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hg
    have hX : X = R0.map C.π := by
      rw [hR0, Multiset.map_cons] at hR
      exact ((Multiset.cons_inj_right _).mp hR).symm
    have hx2 : x.blocks = u ::ₘ w ::ₘ (u ::ₘ u ::ₘ R0) := by rw [hW, hR0]; mperm
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 u (u + w) :=
      ⟨u ::ₘ R0, by rw [hβb]; mperm, by rw [hZ, hR0, add_assoc]⟩
    have hy2 : y.blocks = C.π u ::ₘ C.π w ::ₘ (C.π u ::ₘ C.π u ::ₘ R0.map C.π) := by
      rw [← C.map, hx2]; simp
    have hΦβ := isAt_blocks (C.hat β0 u w hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π u) (C.π u) :=
      ⟨(C.π u + C.π w) ::ₘ R0.map C.π, by rw [hΦβ]; mperm, by rw [hM, hX]⟩
    rcases beta1 hA3 Φ h3 hx2 β0 hβb hnp with hC' | ⟨r, -, hwu', -⟩
    · obtain ⟨C'⟩ := hC'
      exact ex_nonC Φ β0 Z C' h1 (ne_add nw) h2
    · exact absurd hwu hwu'
  · exfalso
    have wu : w = u := C.inj w mw u mu hq
    have hm : C.π u + C.π u ∈ R.map C.π := by rw [hR]; simp
    obtain ⟨g, hg, eg⟩ := Multiset.mem_map.mp hm
    have hW' : x.blocks = u ::ₘ u ::ₘ (w ::ₘ R) := hW
    have gu : g = u + u := (hRel hW' (Multiset.mem_cons_of_mem hg)).mpr eg
    rw [gu] at hg eg
    obtain ⟨R0, hR0⟩ := Multiset.exists_cons_of_mem hg
    have hX : X = R0.map C.π := by
      rw [hR0, Multiset.map_cons, eg] at hR
      exact ((Multiset.cons_inj_right _).mp hR).symm
    have hx2 : x.blocks = u ::ₘ u ::ₘ (u ::ₘ (u + u) ::ₘ R0) := by rw [hW, hR0, wu]
    obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
    have h1 : IsAt β0.1 Z.1 (u + u) u :=
      ⟨(u + u) ::ₘ R0, by rw [hβb], by rw [hZ, hR0, wu]⟩
    have hy2 : y.blocks = C.π u ::ₘ C.π u ::ₘ (C.π u ::ₘ (C.π u + C.π u) ::ₘ R0.map C.π) := by
      rw [← C.map, hx2]; simp [eg]
    have hΦβ := isAt_blocks (C.hat β0 u u hβ) hy2
    have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π u + C.π u) (C.π u + C.π u) :=
      ⟨C.π u ::ₘ R0.map C.π, by rw [hΦβ]; mperm, by rw [hM, hX]⟩
    rcases beta2 hA3 Φ h3 hx2 β0 hβb with hC' | ⟨r, hr, hr2⟩
    · obtain ⟨C'⟩ := hC'
      exact ex_nonC Φ β0 Z C' h1 (Ne.symm (ne_add nu)) h2
    subst hr
    have nZ := npairs_iso Φ Z
    rw [hZ, hR0, wu, hM, hX] at nZ
    simp only [Multiset.map_singleton] at nZ
    have nu' := C.nz mu
    have m2 : u + u ∈ x.blocks := by rw [hx2]; simp
    rcases hr2 with e | e
    · have pr : C.π r = C.π u + (C.π u + C.π u) := by
        rw [← eg]
        exact (hRel (show x.blocks = u ::ₘ (u + u) ::ₘ (u ::ₘ u ::ₘ {r}) by rw [hx2]; mperm)
          (by simp)).mp e
      rw [pr] at nZ
      have k1 : npairs ((u + u + u) ::ₘ (u + u) ::ₘ ({r} : Multiset (Multiset α))) = 2 := by
        rw [e]
        rw [show u + (u + u) = u + u + u by abel,
          show (u + u + u) ::ₘ (u + u) ::ₘ ({u + u + u} : Multiset (Multiset α)) =
          (u + u + u) ::ₘ (u + u + u) ::ₘ {u + u} by mperm]
        exact np2 (fun h => nu (by mcc))
      have k2 : npairs ((C.π u + C.π u + (C.π u + C.π u)) ::ₘ C.π u ::ₘ
          ({C.π u + (C.π u + C.π u)} : Multiset _)) = 3 :=
        np3 (fun h => nu' (by mcc)) (fun h => nu' (by mcc)) (fun h => nu' (by mcc))
      omega
    · obtain ⟨V, hV⟩ := tri_elem x (show x.blocks = u ::ₘ u ::ₘ (u + u) ::ₘ (u ::ₘ {r}) by
        rw [hx2]; mperm)
      have hΦV := C.b2TpA hA3 h3 hRel0 (show x.blocks = u ::ₘ u ::ₘ (u + u) ::ₘ (u ::ₘ {r}) by
        rw [hx2]; mperm) (fun h => nu (by mcc)) hV
      have nV := npairs_iso Φ V
      rw [hV, hΦV] at nV
      simp only [Multiset.map_cons, Multiset.map_singleton, eg] at nV
      have mr : r ∈ x.blocks := by rw [hx2]; simp
      have pru : C.π r ≠ C.π u := fun h => nu (by have := C.inj r mr u mu h; mcc)
      have pr : C.π r = C.π u + C.π u + (C.π u + C.π u) := by
        by_contra hne
        have k1 : npairs ((u + u + (u + u)) ::ₘ u ::ₘ ({r} : Multiset (Multiset α)))
            = 2 := by
          rw [e]
          rw [show (u + u + (u + u)) ::ₘ u ::ₘ ({u + u + (u + u)} : Multiset (Multiset α)) =
            (u + u + (u + u)) ::ₘ (u + u + (u + u)) ::ₘ {u} by mperm]
          exact np2 (fun h => nu (by mcc))
        have k2 : npairs ((C.π u + C.π u + (C.π u + C.π u)) ::ₘ C.π u ::ₘ
            ({C.π r} : Multiset _)) = 3 :=
          np3 (fun h => nu' (by mcc)) (Ne.symm hne) (Ne.symm pru)
        omega
      rw [pr] at nZ
      have k1 : npairs ((u + u + u) ::ₘ (u + u) ::ₘ ({r} : Multiset (Multiset α)))
          = 3 := by
        rw [e]
        exact np3 (fun h => nu (by mcc)) (fun h => nu (by mcc)) (fun h => nu (by mcc))
      have k2 : npairs ((C.π u + C.π u + (C.π u + C.π u)) ::ₘ C.π u ::ₘ
          ({C.π u + C.π u + (C.π u + C.π u)} : Multiset _)) = 2 := by
        rw [show (C.π u + C.π u + (C.π u + C.π u)) ::ₘ C.π u ::ₘ
            ({C.π u + C.π u + (C.π u + C.π u)} : Multiset _) =
            (C.π u + C.π u + (C.π u + C.π u)) ::ₘ (C.π u + C.π u + (C.π u + C.π u)) ::ₘ {C.π u} by
            mperm]
        exact np2 (fun h => nu' (by mcc))
      omega

/-- **(B2), triangle.** -/
theorem b2T3 (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card)
    (hRel : 4 ≤ x.blocks.card → C.RelH) {u v w : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = u ::ₘ v ::ₘ w ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (u + v + w) ::ₘ R) :
    (Φ Z).1.blocks = (C.π u + C.π v + C.π w) ::ₘ R.map C.π := by
  have mu : u ∈ x.blocks := by rw [hW]; simp
  have mv : v ∈ x.blocks := by rw [hW]; simp
  have mw : w ∈ x.blocks := by rw [hW]; simp
  by_cases e1 : u = v
  · subst e1; exact C.b2Tp3 hA3 h3 hRel hW hZ
  by_cases e2 : u = w
  · subst e2
    have hW' : x.blocks = u ::ₘ u ::ₘ v ::ₘ R := by rw [hW, Multiset.cons_swap v u]
    have hZ' : Z.1.blocks = (u + u + v) ::ₘ R := by rw [hZ, add_right_comm]
    rw [C.b2Tp3 hA3 h3 hRel hW' hZ', add_right_comm]
  by_cases e3 : v = w
  · subst e3
    have hW' : x.blocks = v ::ₘ v ::ₘ u ::ₘ R := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (v + v + u) ::ₘ R := by rw [hZ]; congr 1; abel
    rw [C.b2Tp3 hA3 h3 hRel hW' hZ']; congr 1; abel
  have hy := C.map3 hW
  obtain ⟨i1, i2, i3⟩ := tri_in hW hZ
  exact tri_unique y.blocks_ne_zero hy (C.ne mu mv e1) (C.ne mu mw e2) (C.ne mv mw e3)
    (C.push i1) (C.push i2) (C.push i3)

/-- The exceptions `P(bb|bd)` going to `T(bbd)`, through `β0 = b + d`. -/
theorem siteB (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card) (hRel : C.RelH)
    {b d : Multiset α} {R : Multiset (Multiset α)} (hx2 : x.blocks = b ::ₘ d ::ₘ (b ::ₘ b ::ₘ R))
    (hn : d ≠ b → b + d ∉ x.blocks) {Z : Set.Ici x} (hZ : Z.1.blocks = (b + b) ::ₘ (b + d) ::ₘ R)
    (hM : (Φ Z).1.blocks = (C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ R.map C.π) : False := by
  have mb : b ∈ x.blocks := by rw [hx2]; simp
  have md : d ∈ x.blocks := by rw [hx2]; simp
  have nb := x.blocks_ne_zero b mb
  have nd := x.blocks_ne_zero d md
  have nb' := C.nz mb
  have nd' := C.nz md
  obtain ⟨β0, hβ, hβb⟩ := atom_elem x hx2
  have h1 : IsAt β0.1 Z.1 b b := ⟨(b + d) ::ₘ R, by rw [hβb]; mperm, by rw [hZ]⟩
  have hy2 : y.blocks = C.π b ::ₘ C.π d ::ₘ (C.π b ::ₘ C.π b ::ₘ R.map C.π) := by
    rw [← C.map, hx2]; simp
  have hΦβ := isAt_blocks (C.hat β0 b d hβ) hy2
  have h2 : IsAt (Φ β0).1 (Φ Z).1 (C.π b) (C.π b + C.π d) :=
    ⟨C.π b ::ₘ R.map C.π, by rw [hΦβ]; mperm, by rw [hM, add_assoc]⟩
  rcases beta1 hA3 Φ h3 hx2 β0 hβb hn with hC' | ⟨r, hr, hdb, hr2⟩
  · obtain ⟨C'⟩ := hC'
    exact ex_loopC Φ β0 Z C' h1 h2 (ne_add nd')
  subst hr
  have mr : r ∈ x.blocks := by rw [hx2]; simp
  have pdb : C.π d ≠ C.π b := fun e => hdb (C.inj d md b mb e)
  have nZ := npairs_iso Φ Z
  rw [hZ, hM] at nZ
  simp only [Multiset.map_singleton] at nZ
  rcases hr2 with e | e
  · have pr : C.π r = C.π b + C.π b :=
      (hRel (show x.blocks = b ::ₘ b ::ₘ (d ::ₘ b ::ₘ {r}) by rw [hx2]; mperm) (by simp)).mp e
    rw [pr] at nZ
    have k1 : npairs ((b + b) ::ₘ (b + d) ::ₘ ({r} : Multiset (Multiset α))) = 2 := by
      rw [e]
      rw [show (b + b) ::ₘ (b + d) ::ₘ ({b + b} : Multiset (Multiset α)) =
        (b + b) ::ₘ (b + b) ::ₘ {b + d} by mperm]
      exact np2 (fun h => hdb (by mcc))
    have k2 : npairs ((C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ ({C.π b + C.π b} : Multiset _)) = 3 :=
      np3 (fun h => nb' (by mcc)) (fun h => nd' (by mcc)) (fun h => nb' (by mcc))
    omega
  · obtain ⟨V, hV⟩ := tri_elem x (show x.blocks = b ::ₘ b ::ₘ d ::ₘ (b ::ₘ {r}) by
      rw [hx2]; mperm)
    have hΦV := C.b2TpA hA3 h3 (fun _ => hRel) (show x.blocks = b ::ₘ b ::ₘ d ::ₘ (b ::ₘ {r}) by
      rw [hx2]; mperm) hdb hV
    have nV := npairs_iso Φ V
    rw [hV, hΦV] at nV
    simp only [Multiset.map_cons, Multiset.map_singleton] at nV
    have prb : C.π r ≠ C.π b := fun h => nb (by have := C.inj r mr b mb h; mcc)
    have pr : C.π r = C.π b + C.π b + C.π d := by
      by_contra hne
      have k1 : npairs ((b + b + d) ::ₘ b ::ₘ ({r} : Multiset (Multiset α))) = 2 := by
        rw [e]
        rw [show (b + b + d) ::ₘ b ::ₘ ({b + b + d} : Multiset (Multiset α)) =
          (b + b + d) ::ₘ (b + b + d) ::ₘ {b} by mperm]
        exact np2 (fun h => nb (by mcc))
      have k2 : npairs ((C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ ({C.π r} : Multiset _)) = 3 :=
        np3 (fun h => nb' (by mcc)) (Ne.symm hne) (Ne.symm prb)
      omega
    rw [pr] at nZ
    have k1 : npairs ((b + b) ::ₘ (b + d) ::ₘ ({r} : Multiset (Multiset α))) = 3 := by
      rw [e]
      exact np3 (fun h => hdb (by mcc)) (fun h => nd (by mcc)) (fun h => nb (by mcc))
    have k2 : npairs ((C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ
        ({C.π b + C.π b + C.π d} : Multiset _)) = 2 := by
      rw [show (C.π b + C.π b + C.π d) ::ₘ C.π b ::ₘ ({C.π b + C.π b + C.π d} : Multiset _) =
        (C.π b + C.π b + C.π d) ::ₘ (C.π b + C.π b + C.π d) ::ₘ {C.π b} by mperm]
      exact np2 (fun h => nb' (by mcc))
    omega

/-- **(B2), pure two pairs.** -/
theorem b2P3 (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card) (hRel : C.RelH) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) (s1 : c ≠ a + b)
    (s2 : d ≠ a + b) (s3 : a ≠ c + d) (s4 : b ≠ c + d) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    (Φ Z).1.blocks = (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π := by
  have hy := C.map4 hW
  obtain ⟨r1, r2, r3, r4⟩ := C.pure_map3 hRel hW s1 s2 s3 s4
  have hE := C.atP3 hRel hW s1 s2 s3 s4 hZ
  have ma : a ∈ x.blocks := by rw [hW]; simp
  have mb : b ∈ x.blocks := by rw [hW]; simp
  have mc : c ∈ x.blocks := by rw [hW]; simp
  have md : d ∈ x.blocks := by rw [hW]; simp
  have nb' := C.nz mb
  have nc' := C.nz mc
  have nd' := C.nz md
  have na' := C.nz ma
  rcases same_pair y.blocks_ne_zero hy rfl r1 r2 r3 r4 hE with h | ⟨f1, f2, hM⟩ |
      ⟨f1, f2, hM⟩ | ⟨f1, f2, hM⟩ | ⟨f1, f2, hM⟩
  · exact h
  · exfalso
    have e1 : b = a := C.inj b mb a ma f1.symm
    have e2 : b = c := C.inj b mb c mc (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = b ::ₘ d ::ₘ (b ::ₘ b ::ₘ R) := by rw [hW]; mperm
    exact C.siteB hA3 h3 hRel hx2 (fun _ => (C.noPendP3 hRel (by rw [hW]) s2 hE rfl hM)) hZ hM
  · exfalso
    have e1 : b = a := C.inj b mb a ma f1.symm
    have e2 : b = d := C.inj b mb d md (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = b ::ₘ c ::ₘ (b ::ₘ b ::ₘ R) := by rw [hW]; mperm
    exact C.siteB hA3 h3 hRel hx2 (fun _ => (C.noPendP3 hRel (by rw [hW]; mperm) s1 hE (by rw [add_comm (C.π c) (C.π b)]) hM)) (by rw [hZ, add_comm c b]) hM
  · exfalso
    have e1 : d = c := C.inj d md c mc f1.symm
    have e2 : d = a := C.inj d md a ma (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = d ::ₘ b ::ₘ (d ::ₘ d ::ₘ R) := by rw [hW]; mperm
    exact C.siteB hA3 h3 hRel hx2 (fun _ => (C.noPendP3 hRel (by rw [hW]; mperm) s4 hE (by rw [Multiset.cons_swap]) hM)) (by rw [hZ]; mperm) hM
  · exfalso
    have e1 : d = c := C.inj d md c mc f1.symm
    have e2 : d = b := C.inj d md b mb (f1.symm.trans f2.symm)
    subst e1 e2
    have hx2 : x.blocks = d ::ₘ a ::ₘ (d ::ₘ d ::ₘ R) := by rw [hW]; mperm
    exact C.siteB hA3 h3 hRel hx2 (fun _ => (C.noPendP3 hRel (by rw [hW]; mperm) s3 hE (by rw [Multiset.cons_swap, add_comm (C.π a) (C.π d)]) hM)) (by rw [hZ, add_comm a d]; mperm) hM

/-- **(B2), any two pairs.** -/
theorem b2P_any3 (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card) (hRel : C.RelH) {a b c d : Multiset α}
    {R : Multiset (Multiset α)} (hW : x.blocks = a ::ₘ b ::ₘ c ::ₘ d ::ₘ R) {Z : Set.Ici x}
    (hZ : Z.1.blocks = (a + b) ::ₘ (c + d) ::ₘ R) :
    (Φ Z).1.blocks = (C.π a + C.π b) ::ₘ (C.π c + C.π d) ::ₘ R.map C.π := by
  have w1 : x.blocks = a ::ₘ b ::ₘ (c ::ₘ d ::ₘ R) := hW
  have w2 : x.blocks = c ::ₘ d ::ₘ (a ::ₘ b ::ₘ R) := by rw [hW]; mperm
  by_cases s1 : c = a + b
  · have k := (hRel w1 (by simp)).mp s1
    have hW' : x.blocks = a ::ₘ b ::ₘ d ::ₘ (c ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (a + b + d) ::ₘ (c ::ₘ R) := by rw [hZ, s1]; mperm
    rw [C.b2T3 hA3 h3 (fun _ => hRel) hW' hZ', Multiset.map_cons, k]; mperm
  by_cases s2 : d = a + b
  · have k := (hRel w1 (by simp)).mp s2
    have hW' : x.blocks = a ::ₘ b ::ₘ c ::ₘ (d ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (a + b + c) ::ₘ (d ::ₘ R) := by
      rw [hZ, s2, add_comm c (a + b)]; mperm
    rw [C.b2T3 hA3 h3 (fun _ => hRel) hW' hZ', Multiset.map_cons, k, add_comm (C.π c) (C.π a + C.π b)]; mperm
  by_cases s3 : a = c + d
  · have k := (hRel w2 (by simp)).mp s3
    have hW' : x.blocks = c ::ₘ d ::ₘ b ::ₘ (a ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (c + d + b) ::ₘ (a ::ₘ R) := by rw [hZ, s3]; mperm
    rw [C.b2T3 hA3 h3 (fun _ => hRel) hW' hZ', Multiset.map_cons, k]; mperm
  by_cases s4 : b = c + d
  · have k := (hRel w2 (by simp)).mp s4
    have hW' : x.blocks = c ::ₘ d ::ₘ a ::ₘ (b ::ₘ R) := by rw [hW]; mperm
    have hZ' : Z.1.blocks = (c + d + a) ::ₘ (b ::ₘ R) := by
      rw [hZ, s4, add_comm a (c + d)]; mperm
    rw [C.b2T3 hA3 h3 (fun _ => hRel) hW' hZ', Multiset.map_cons, k, add_comm (C.π a) (C.π c + C.π d)]; mperm
  exact C.b2P3 hA3 h3 hRel hW s1 s2 s3 s4 hZ

/-- **`(B)` for rank at most two.** -/
theorem good_le23 (hA3 : HA3 α β) (h3 : 3 ≤ x.blocks.toFinset.card)
    (hRel : 4 ≤ x.blocks.card → C.RelH) (A : MultisetPartition x.blocks)
    (h : exc A ≤ 2) : C.Good A := by
  apply C.good_of_blocks
  rcases (show exc A = 0 ∨ exc A = 1 ∨ exc A = 2 by omega) with h0 | h1 | h2
  · have hA0 := shape0 A h0
    have e1 : (upMap x A).1.blocks = x.blocks := by
      rw [upMap_blocks, hA0, single_map]
    have hz : upMap x A = ⟨x, le_refl x⟩ := by
      apply fI_zero
      simp only [fI, e1]; omega
    have hz' : Φ (upMap x A) = ⟨y, le_refl y⟩ := by
      apply fI_zero
      rw [fI_iso, hz]; simp [fI]
    rw [hz', hA0, single_map_ren, C.map]
  · obtain ⟨a, b, R, hW, hAb⟩ := shape1 A h1
    have hat : IsAt x (upMap x A).1 a b := ⟨R, hW, by
      rw [upMap_blocks, hAb, Multiset.map_cons, single_map]; simp⟩
    have hy : y.blocks = C.π a ::ₘ C.π b ::ₘ R.map C.π := by rw [← C.map, hW]; simp
    rw [isAt_blocks (C.hat _ a b hat) hy, hAb, Multiset.map_cons, Multiset.map_cons,
      single_map_ren]
    simp
  · rcases shape2 A h2 with ⟨u, v, w, R, hW, hAb⟩ | ⟨a, b, c, d, R, hW, hAb⟩
    · have hZ : (upMap x A).1.blocks = (u + v + w) ::ₘ R := by
        rw [upMap_blocks, hAb, Multiset.map_cons, single_map]; simp [add_assoc]
      rw [C.b2T3 hA3 h3 hRel hW hZ, hAb, Multiset.map_cons, Multiset.map_cons, single_map_ren]
      simp [add_assoc]
    · have hZ : (upMap x A).1.blocks = (a + b) ::ₘ (c + d) ::ₘ R := by
        rw [upMap_blocks, hAb, Multiset.map_cons, Multiset.map_cons, single_map]; simp
      rw [C.b2P_any3 hA3 h3 (hRel (by rw [hW]; simp)) hW hZ, hAb, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.map_cons, single_map_ren]
      simp

end TB

end b3b

end OMA.S_oeis_a369713

-- ===== part B3c =====

/-!
# Three different blocks, part B3c: two groups, the core, and `multiB3`

`two_groups`: an `A` with two groups, whose splits all have a part with sum `u` or `v`
(`u + v` the sum of the two group sums), with three different blocks and at least five blocks,
is `{m, m, m} | {2m, b}`.
-/

set_option Elab.async false

open OMA.S_oeis_a369713.MBtac

/-- `mperm`, also when the rewriting alone closes the goal. -/
macro "mperm2" : tactic => `(tactic| first | done | (simp only [← Multiset.singleton_add]; done) |
  (simp only [← Multiset.singleton_add]; abel))

namespace OMA.S_oeis_a369713

section b3c

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-- Three members taken off the front. -/
theorem ex3 {X : Multiset (Multiset α)} (h : 3 ≤ X.card) :
    ∃ a b c R, X = a ::ₘ b ::ₘ c ::ₘ R ∧ R.card + 3 = X.card := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
  obtain ⟨R1, rfl⟩ := Multiset.exists_cons_of_mem ha
  simp only [Multiset.card_cons] at h
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < R1.card by omega)
  obtain ⟨R2, rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [Multiset.card_cons] at h
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < R2.card by omega)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hc
  exact ⟨a, b, c, R, rfl, by simp⟩

/-- **Only one value, at least four members: impossible.** -/
theorem only4 {X : Multiset (Multiset α)} {w : Multiset α} (h0 : ∀ t ∈ X, t ≠ 0)
    (hc : 4 ≤ X.card)
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q → P.sum = w ∨ Q.sum = w) :
    False := by
  obtain ⟨t1, t2, t3, R, rfl, hR⟩ := ex3 (show 3 ≤ X.card by omega)
  have n2 : t2 ≠ 0 := h0 t2 (by simp)
  have n3 : t3 ≠ 0 := h0 t3 (by simp)
  have R0 : R ≠ 0 := by intro e; rw [e] at hc; simp at hc
  have h1 := hX {t1} (t2 ::ₘ t3 ::ₘ R) (by simp) (by simp) (by mperm2)
  have h2 := hX (t1 ::ₘ {t2}) (t3 ::ₘ R) (by simp) (by simp) (by mperm2)
  have h3 := hX (t1 ::ₘ t2 ::ₘ {t3}) R (by simp) R0 (by mperm2)
  simp only [Multiset.sum_cons, Multiset.sum_singleton] at h1 h2 h3
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;> mcc

/-- **Only one value, three members.** -/
theorem only3 {a b c w : Multiset α} (n1 : a ≠ 0) (n2 : b ≠ 0) (n3 : c ≠ 0)
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → a ::ₘ b ::ₘ {c} = P + Q →
      P.sum = w ∨ Q.sum = w) :
    (a = w ∧ b = w ∧ c = w) ∨ (b = a ∧ c = a ∧ w = a + a) := by
  have h1 := hX {a} (b ::ₘ {c}) (by simp) (by simp) (by mperm2)
  have h2 := hX {b} (a ::ₘ {c}) (by simp) (by simp) (by mperm2)
  have h3 := hX {c} (a ::ₘ {b}) (by simp) (by simp) (by mperm2)
  simp only [Multiset.sum_cons, Multiset.sum_singleton] at h1 h2 h3
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3
  · exact Or.inl ⟨e1, e2, e3⟩
  all_goals first
    | (exfalso; mcc)
    | exact Or.inr ⟨by mcc, by mcc, by mcc⟩

/-- **Only one value, two members.** -/
theorem only2 {a b w : Multiset α}
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → a ::ₘ {b} = P + Q →
      P.sum = w ∨ Q.sum = w) : a = w ∨ b = w := by
  have h := hX {a} {b} (by simp) (by simp) (by mperm2)
  simpa using h

/-- The two values can not come from different groups. -/
theorem cross {X Y P Q P' Q' : Multiset (Multiset α)} {a b : Multiset α}
    (hs : a + b = X.sum + Y.sum) (eX : X = P + Q) (hP : P.sum = a) (hQ : Q.sum ≠ 0)
    (eY : Y = P' + Q') (hP' : P'.sum = b) : False := by
  have e1 : X.sum = P.sum + Q.sum := by rw [eX, Multiset.sum_add]
  have e2 : Y.sum = P'.sum + Q'.sum := by rw [eY, Multiset.sum_add]
  mcc

/-- A group with at least two members reaches `u` or `v`. -/
theorem ach_of {X : Multiset (Multiset α)} {u v : Multiset α} (hc : 2 ≤ X.card)
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v) :
    (∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ X = P + Q ∧ P.sum = u) ∨
    (∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ X = P + Q ∧ P.sum = v) := by
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
  have hPQ : X = {t} + X.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
  have n1 : ({t} : Multiset (Multiset α)) ≠ 0 := by simp
  have n2 := erase_ne_zero ht hc
  rcases hX _ _ n1 n2 hPQ with h | h | h | h
  · exact Or.inl ⟨_, _, n1, n2, hPQ, h⟩
  · exact Or.inr ⟨_, _, n1, n2, hPQ, h⟩
  · exact Or.inl ⟨_, _, n2, n1, hPQ.trans (add_comm _ _), h⟩
  · exact Or.inr ⟨_, _, n2, n1, hPQ.trans (add_comm _ _), h⟩

/-- Without a part of sum `v`, every split has a part of sum `u`. -/
theorem only_of_not {X : Multiset (Multiset α)} {u v : Multiset α}
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)
    (hn : ¬ ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ X = P + Q ∧ P.sum = v) :
    ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q → P.sum = u ∨ Q.sum = u := by
  intro P Q hP hQ e
  rcases hX P Q hP hQ e with h | h | h | h
  · exact Or.inl h
  · exact absurd ⟨P, Q, hP, hQ, e, h⟩ hn
  · exact Or.inr h
  · exact absurd ⟨Q, P, hQ, hP, by rw [e, add_comm], h⟩ hn

theorem swap_uv {X : Multiset (Multiset α)} {u v : Multiset α}
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v) :
    ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q →
      P.sum = v ∨ P.sum = u ∨ Q.sum = v ∨ Q.sum = u := by
  intro P Q hP hQ e
  rcases hX P Q hP hQ e with h | h | h | h <;> simp [h]

theorem sum_ne0 {X P : Multiset (Multiset α)} (h0 : ∀ t ∈ X, t ≠ 0) (hP : P ≠ 0) (hle : P ≤ X) :
    P.sum ≠ 0 :=
  sum_ne_zero_of_ne_zero (fun B hB => h0 B (Multiset.mem_of_le hle hB)) hP

/-- Both groups reach only the same value. -/
theorem same_only {G H : Multiset (Multiset α)} {u v : Multiset α}
    (h0G : ∀ t ∈ G, t ≠ 0) (h0H : ∀ t ∈ H, t ≠ 0) (hs : u + v = G.sum + H.sum)
    (cG : 2 ≤ G.card) (cH : 2 ≤ H.card)
    (hG : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)
    (hH : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → H = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v) :
    ∃ w : Multiset α,
      (∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q → P.sum = w ∨ Q.sum = w) ∧
      (∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → H = P + Q → P.sum = w ∨ Q.sum = w) := by
  have hs' : v + u = G.sum + H.sum := by rw [add_comm]; exact hs
  -- no `G`-part of one value together with an `H`-part of the other
  have cr : ∀ {a b : Multiset α}, a + b = G.sum + H.sum →
      (∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ G = P + Q ∧ P.sum = a) →
      (∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ H = P + Q ∧ P.sum = b) → False := by
    rintro a b hab ⟨P, Q, -, hQ, eG, hP⟩ ⟨P', Q', -, -, eH, hP'⟩
    exact cross hab eG hP (sum_ne0 h0G hQ (by rw [eG]; exact Multiset.le_add_left _ _)) eH hP'
  by_cases aGv : ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ G = P + Q ∧ P.sum = v
  · have nHu : ¬ ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ H = P + Q ∧ P.sum = u :=
      fun h => cr hs' aGv h
    have aHv : ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ H = P + Q ∧ P.sum = v :=
      (ach_of cH hH).resolve_left nHu
    have nGu : ¬ ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ G = P + Q ∧ P.sum = u :=
      fun h => cr hs h aHv
    exact ⟨v, only_of_not (swap_uv hG) nGu, only_of_not (swap_uv hH) nHu⟩
  · have aGu := (ach_of cG hG).resolve_right aGv
    have nHv : ¬ ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ H = P + Q ∧ P.sum = v :=
      fun h => cr hs aGu h
    exact ⟨u, only_of_not hG aGv, only_of_not hH nHv⟩

/-- The shapes of a group with only one value. -/
theorem only_shape {X : Multiset (Multiset α)} {w : Multiset α} (h0 : ∀ t ∈ X, t ≠ 0)
    (hc : 2 ≤ X.card)
    (hX : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → X = P + Q → P.sum = w ∨ Q.sum = w) :
    (∃ b, X = w ::ₘ {b}) ∨ X = w ::ₘ w ::ₘ {w} ∨ (∃ m, w = m + m ∧ X = m ::ₘ m ::ₘ {m}) := by
  have c3 : X.card ≤ 3 := by
    by_contra h; exact only4 h0 (by omega) hX
  rcases (show X.card = 2 ∨ X.card = 3 by omega) with k | k
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp k
    simp only [Multiset.insert_eq_cons] at hX ⊢
    rcases only2 hX with e | e
    · exact Or.inl ⟨b, by rw [e]⟩
    · exact Or.inl ⟨a, by rw [e]; mperm⟩
  · obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp k
    simp only [Multiset.insert_eq_cons] at hX h0 ⊢
    rcases only3 (h0 a (by simp)) (h0 b (by simp)) (h0 c (by simp)) hX with
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact Or.inr (Or.inl (by rw [e1, e2, e3]))
    · exact Or.inr (Or.inr ⟨a, e3, by rw [e1, e2]⟩)


theorem le3 {G3 : Multiset (Multiset α)} (a b c : Multiset α) : G3 ≤ a ::ₘ b ::ₘ c ::ₘ G3 :=
  ((Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)).trans (Multiset.le_cons_self _ _)

theorem types_contra {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h3 : W.toFinset.card = 3)
    {a b : γ} (h : ∀ w ∈ W, w = a ∨ w = b) : False := by
  have := types_le2 h; omega

/-- One group with one member: a member `c + h` forces two values. -/
theorem single_aux {G : Multiset (Multiset α)} {h c c' t : Multiset α} (h0 : ∀ r ∈ G, r ≠ 0)
    (hc : 4 ≤ G.card)
    (hE : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum = c ∨ P.sum = c' ∨ P.sum = c + h ∨ P.sum = c' + h)
    (hS : G.sum = c + c' + h) (ht : t ∈ G) (tE : t = c + h) : ∀ r ∈ G, r = h ∨ r = h + h := by
  obtain ⟨G', eG⟩ := Multiset.exists_cons_of_mem ht
  have sG : G.sum = t + G'.sum := by rw [eG, Multiset.sum_cons]
  have cG' : 3 ≤ G'.card := by rw [eG] at hc; simp at hc; omega
  have key : ∀ r ∈ G', r = c ∧ c = h := by
    intro r hr
    obtain ⟨G2, e2⟩ := Multiset.exists_cons_of_mem hr
    have c2 : 2 ≤ G2.card := by rw [e2] at cG'; simp at cG'; omega
    obtain ⟨r', hr'⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G2.card by omega)
    obtain ⟨G3, e3⟩ := Multiset.exists_cons_of_mem hr'
    have G30 : G3 ≠ 0 := by intro e; rw [e3, e] at c2; simp at c2
    have eGG : G = t ::ₘ r ::ₘ r' ::ₘ G3 := by rw [eG, e2, e3]
    have nr : r ≠ 0 := h0 r (by rw [eGG]; simp)
    have nr' : r' ≠ 0 := h0 r' (by rw [eGG]; simp)
    have ng : G3.sum ≠ 0 := sum_ne0 h0 G30 (by rw [eGG]; exact le3 _ _ _)
    have sG2 : G.sum = t + (r + (r' + G3.sum)) := by rw [eGG]; simp
    have f1 := hE {r} (t ::ₘ r' ::ₘ G3) (by simp) (by simp) (by rw [eGG]; mperm2)
    have f2 := hE {r'} (t ::ₘ r ::ₘ G3) (by simp) (by simp) (by rw [eGG]; mperm2)
    have f3 := hE (r ::ₘ {r'}) (t ::ₘ G3) (by simp) (by simp) (by rw [eGG]; mperm2)
    simp only [Multiset.sum_cons, Multiset.sum_singleton] at f1 f2 f3
    rcases f1 with f1 | f1 | f1 | f1 <;> rcases f2 with f2 | f2 | f2 | f2 <;>
      rcases f3 with f3 | f3 | f3 | f3 <;>
      first
      | exact ⟨f1, by mcc⟩
      | (exfalso; mcc)
  obtain ⟨r0, hr0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G'.card by omega)
  have ch : c = h := (key r0 hr0).2
  intro r hr
  rw [eG, Multiset.mem_cons] at hr
  rcases hr with e | e
  · right; rw [e, tE, ch]
  · left; rw [(key r e).1, ch]

/-- **One group with one member: impossible.** -/
theorem single_case {G : Multiset (Multiset α)} {h u v : Multiset α} (h0 : ∀ r ∈ G, r ≠ 0)
    (hh : h ≠ 0) (hc : 4 ≤ G.card) (hs : u + v = G.sum + h)
    (hG : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)
    (h3 : (G + {h}).toFinset.card = 3) : False := by
  have aGv : ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ G = P + Q ∧ P.sum = v := by
    by_contra n; exact only4 h0 hc (only_of_not hG n)
  have aGu : ∃ P Q : Multiset (Multiset α), P ≠ 0 ∧ Q ≠ 0 ∧ G = P + Q ∧ P.sum = u := by
    by_contra n; exact only4 h0 hc (only_of_not (swap_uv hG) n)
  obtain ⟨P, Q, -, hQ, eG, pv⟩ := aGv
  obtain ⟨P', Q', -, hQ', eG', pu⟩ := aGu
  have s1 : G.sum = P.sum + Q.sum := by rw [eG, Multiset.sum_add]
  have s2 : G.sum = P'.sum + Q'.sum := by rw [eG', Multiset.sum_add]
  obtain ⟨c, hcQ⟩ : ∃ c, Q.sum = c := ⟨_, rfl⟩
  obtain ⟨c', hcQ'⟩ : ∃ c', Q'.sum = c' := ⟨_, rfl⟩
  have hu : u = c + h := by mcc
  have hv : v = c' + h := by mcc
  have hS : G.sum = c + c' + h := by mcc
  have hE : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum = c ∨ P.sum = c' ∨ P.sum = c + h ∨ P.sum = c' + h := by
    intro P Q hP hQ e
    have s : G.sum = P.sum + Q.sum := by rw [e, Multiset.sum_add]
    rcases hG P Q hP hQ e with k | k | k | k
    · exact Or.inr (Or.inr (Or.inl (k.trans hu)))
    · exact Or.inr (Or.inr (Or.inr (k.trans hv)))
    · exact Or.inr (Or.inl (by mcc))
    · exact Or.inl (by mcc)
  have hE' : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum = c' ∨ P.sum = c ∨ P.sum = c' + h ∨ P.sum = c + h := by
    intro P Q hP hQ e
    rcases hE P Q hP hQ e with k | k | k | k <;> simp [k]
  have hS' : G.sum = c' + c + h := by rw [hS, add_comm c c']
  have fin : (∀ r ∈ G, r = h ∨ r = h + h) → False := by
    intro k
    exact types_contra h3 (a := h) (b := h + h) (fun z hz => by
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact k z hz
      · left; simpa using hz)
  by_cases hA : ∃ t ∈ G, t = c + h ∨ t = c' + h
  · obtain ⟨t, ht, e | e⟩ := hA
    · exact fin (single_aux h0 hc hE hS ht e)
    · exact fin (single_aux h0 hc hE' hS' ht e)
  push Not at hA
  have hm : ∀ t ∈ G, t = c ∨ t = c' := by
    intro t ht
    have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
    rcases hE {t} (G.erase t) (by simp) (erase_ne_zero ht (by omega)) hPQ with k | k | k | k <;>
      simp only [Multiset.sum_singleton] at k
    · exact Or.inl k
    · exact Or.inr k
    · exact absurd k (hA t ht).1
    · exact absurd k (hA t ht).2
  have two : ∀ a b : Multiset α, (∀ z ∈ G, z = a ∨ z = b) → (h = a ∨ h = b) → False := by
    intro a b k hb
    exact types_contra h3 (a := a) (b := b) (fun z hz => by
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact k z hz
      · rw [Multiset.mem_singleton] at hz; rw [hz]; exact hb)
  obtain ⟨t1, m1, n1⟩ : ∃ t ∈ G, t ≠ c := by
    by_contra k; push Not at k; exact two c h (fun z hz => Or.inl (k z hz)) (Or.inr rfl)
  obtain ⟨t2, m2, n2⟩ : ∃ t ∈ G, t ≠ c' := by
    by_contra k; push Not at k; exact two c' h (fun z hz => Or.inl (k z hz)) (Or.inr rfl)
  have e1 : t1 = c' := (hm t1 m1).resolve_left n1
  have e2 : t2 = c := (hm t2 m2).resolve_right n2
  rw [e1] at m1 n1
  rw [e2] at m2
  have hc0 : c ≠ 0 := h0 c m2
  have hc0' : c' ≠ 0 := h0 c' m1
  have hhc : h ≠ c := fun e => two c c' hm (Or.inl e)
  have hhc' : h ≠ c' := fun e => two c c' hm (Or.inr e)
  obtain ⟨G1, eG1⟩ := Multiset.exists_cons_of_mem m2
  have m1' : c' ∈ G1 := by rw [eG1, Multiset.mem_cons] at m1; exact m1.resolve_left n1
  obtain ⟨R, eR⟩ := Multiset.exists_cons_of_mem m1'
  have R0 : R ≠ 0 := by intro e; rw [eG1, eR, e] at hc; simp at hc
  rcases hE (c ::ₘ {c'}) R (by simp) R0 (by rw [eG1, eR]; mperm2) with k | k | k | k <;>
    simp only [Multiset.sum_cons, Multiset.sum_singleton] at k <;> mcc

set_option maxHeartbeats 1000000 in
/-- **Two groups.** -/
theorem two_groups {G H : Multiset (Multiset α)} {u v : Multiset α}
    (h0 : ∀ r ∈ G + H, r ≠ 0) (hs : u + v = G.sum + H.sum)
    (hG : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)
    (hH : ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → H = P + Q →
      P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)
    (h3 : (G + H).toFinset.card = 3) (hk : 5 ≤ (G + H).card) (cG : 1 ≤ G.card)
    (cH : 1 ≤ H.card) :
    ∃ m b : Multiset α, m ≠ 0 ∧ b ≠ m ∧ b ≠ m + m ∧
      ((G = m ::ₘ m ::ₘ {m} ∧ H = (m + m) ::ₘ {b}) ∨
        (H = m ::ₘ m ::ₘ {m} ∧ G = (m + m) ::ₘ {b})) := by
  have h0G : ∀ r ∈ G, r ≠ 0 := fun r hr => h0 r (Multiset.mem_add.mpr (Or.inl hr))
  have h0H : ∀ r ∈ H, r ≠ 0 := fun r hr => h0 r (Multiset.mem_add.mpr (Or.inr hr))
  rw [Multiset.card_add] at hk
  by_cases e1 : H.card = 1
  · exfalso
    obtain ⟨h, rfl⟩ := Multiset.card_eq_one.mp e1
    simp only [Multiset.sum_singleton] at hs
    exact single_case h0G (h0H h (by simp)) (by simp at hk; omega) hs hG h3
  by_cases e2 : G.card = 1
  · exfalso
    obtain ⟨g, rfl⟩ := Multiset.card_eq_one.mp e2
    simp only [Multiset.sum_singleton] at hs
    rw [add_comm ({g} : Multiset (Multiset α)) H] at h3
    rw [add_comm g] at hs
    exact single_case h0H (h0G g (by simp)) (by simp at hk; omega) hs hH h3
  obtain ⟨w, oG, oH⟩ := same_only h0G h0H hs (by omega) (by omega) hG hH
  have tc : ∀ a b : Multiset α, (∀ z ∈ G + H, z = a ∨ z = b) → False :=
    fun a b k => types_contra h3 k
  rcases only_shape h0G (by omega) oG with ⟨b, rfl⟩ | rfl | ⟨m, rfl, rfl⟩ <;>
    rcases only_shape h0H (by omega) oH with ⟨b', rfl⟩ | rfl | ⟨m', e', rfl⟩
  · simp at hk
  · exfalso; apply tc w b; intro z hz
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · subst e'
    have m0 : m' ≠ 0 := h0H m' (by simp)
    refine ⟨m', b, m0, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · intro e; apply tc m' (m' + m'); intro z hz
      simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
      rw [e] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro e; apply tc m' (m' + m'); intro z hz
      simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
      rw [e] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; apply tc w b'; intro z hz
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; apply tc w w; intro z hz
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; apply tc w m'; intro z hz
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have m0 : m ≠ 0 := h0G m (by simp)
    refine ⟨m, b', m0, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · intro e; apply tc m (m + m); intro z hz
      simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
      rw [e] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro e; apply tc m (m + m); intro z hz
      simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
      rw [e] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; apply tc m (m + m); intro z hz
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; apply tc m m'; intro z hz
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton, or_assoc] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `{m, 2m, 2m, b}` is not exceptional. -/
theorem not_exc_mbb {m b : Multiset α} (m0 : m ≠ 0) (bm : b ≠ m) (b2 : b ≠ m + m)
    (b3 : b ≠ m + m + m) (b4 : b ≠ m + m + (m + m)) :
    ¬ Exc (m ::ₘ (m + m) ::ₘ (m + m) ::ₘ {b}) := by
  have nm : m ≠ m + m := fun e => m0 (by mcc)
  intro hx
  obtain ⟨e, f, g, hW, hr⟩ := exc_cases hx
  have he : e ∈ m ::ₘ (m + m) ::ₘ (m + m) ::ₘ ({b} : Multiset (Multiset α)) := by rw [hW]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at he
  have big : e = m + m → False := by
    intro ee
    subst ee
    have hW' : (m + m) ::ₘ (m + m) ::ₘ m ::ₘ ({b} : Multiset (Multiset α)) =
        (m + m) ::ₘ (m + m) ::ₘ f ::ₘ {g} := by rw [← hW]; mperm2
    have h2 := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hW')
    rcases pair_eqM h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hr with k | k | k <;> mcc
  rcases he with ee | ee | ee | ee
  · subst ee
    have k := congrArg (Multiset.count e) hW
    simp [Multiset.count_cons, nm, Ne.symm nm, bm, Ne.symm bm] at k <;> (try split_ifs at k) <;> omega
  · exact big ee
  · exact big ee
  · subst ee
    have k := congrArg (Multiset.count e) hW
    simp [Multiset.count_cons, b2, Ne.symm b2, bm, Ne.symm bm] at k <;> (try split_ifs at k) <;> omega

theorem exists_tw3 {γ : Type*} [DecidableEq γ] {W : Multiset γ} (h : 3 ≤ W.toFinset.card) (a : γ) :
    ∃ d1 ∈ W, ∃ d2 ∈ W, d1 ≠ a ∧ d2 ≠ a ∧ d1 ≠ d2 := by
  obtain ⟨d1, m1, e1, -⟩ := exists_oth3 h a a
  obtain ⟨d2, m2, f1, f2⟩ := exists_oth3 h a d1
  exact ⟨d1, m1, d2, m2, e1, f1, Ne.symm f2⟩

/-- **The lower-cover lemma with at most two groups.** -/
theorem lc_C2 {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    (Y : Multiset (Multiset α))
    (hY : ∀ B : MultisetPartition W, B ⋖ A → ∃ t1 t2 R, B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧
      Y = (t1 + t2) ::ₘ R)
    (hcard : Y.card = A.blocks.card) (hsum : Y.sum = W.sum)
    (hne : Y ≠ A.blocks.map Multiset.sum) (hA2 : A.blocks.card ≤ 2) :
    ∃ u v p q : Multiset α, A.blocks.map Multiset.sum = p ::ₘ {q} ∧ u + v = p + q ∧
      ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
        P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v := by
  set M := A.blocks.map Multiset.sum with hM
  have hid := sub_swap_id Y M
  have hcm : (M - Y).card = (Y - M).card := by
    have := congrArg Multiset.card hid
    simp only [Multiset.card_add] at this
    have : M.card = Y.card := by rw [hM, Multiset.card_map, hcard]
    omega
  have hsm : (M - Y).sum = (Y - M).sum := by
    have := congrArg Multiset.sum hid
    simp only [Multiset.sum_add] at this
    have e : M.sum = Y.sum := by rw [hM, sum_map_sum, A.sum_blocks, hsum]
    rw [e] at this
    exact add_left_cancel this
  have hdis : ∀ z, z ∈ Y - M → z ∈ M - Y → False := by
    intro z h1 h2
    rw [← Multiset.count_pos, Multiset.count_sub] at h1 h2
    omega
  have spl : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      P.sum ≠ 0 ∧ Q.sum ≠ 0 ∧ ∃ t1 t2 : Multiset α,
        Y + (t1 ::ₘ t2 ::ₘ {P.sum + Q.sum}) = M + ((t1 + t2) ::ₘ P.sum ::ₘ {Q.sum}) := by
    intro G hG P Q hP hQ hPQ
    have inW : ∀ c ∈ G, c ∈ W := fun c hc => by rw [← A.sum_blocks]; exact mem_sum_of_mem hG hc
    have iP : ∀ B ∈ P, B ≠ 0 := fun B hB => h0 B (inW B (by rw [hPQ]; exact Multiset.mem_add.mpr (Or.inl hB)))
    have iQ : ∀ B ∈ Q, B ≠ 0 := fun B hB => h0 B (inW B (by rw [hPQ]; exact Multiset.mem_add.mpr (Or.inr hB)))
    refine ⟨sum_ne_zero_of_ne_zero iP hP, sum_ne_zero_of_ne_zero iQ hQ, ?_⟩
    obtain ⟨t1, t2, R, -, E⟩ := split_eq A Y hY hG hP hQ hPQ
    exact ⟨t1, t2, E⟩
  have cM : M.card = A.blocks.card := by rw [hM, Multiset.card_map]
  have le2 : (M - Y).card ≤ M.card := Multiset.card_le_card (Multiset.sub_le_self _ _)
  rcases (show (Y - M).card = 0 ∨ (Y - M).card = 1 ∨ (Y - M).card = 2 by omega) with k | k | k
  · exfalso; apply hne
    have a1 : Y - M = 0 := Multiset.card_eq_zero.mp k
    have a2 : M - Y = 0 := Multiset.card_eq_zero.mp (hcm.trans k)
    exact le_antisymm (tsub_eq_zero_iff_le.mp a1) (tsub_eq_zero_iff_le.mp a2)
  · exfalso
    obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp k
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp (hcm.trans k)
    have e : p = r := by have := hsm; rw [hp, hr] at this; simpa using this
    exact hdis r (by rw [hr]; simp) (by rw [hp, e]; simp)
  · obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp k
    obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.mp (hcm.trans k)
    have hs : u + v = p + q := by
      have := hsm; rw [hpq, huv] at this; simpa using this.symm
    have hMY : M - Y = M := Multiset.eq_of_le_of_card_le (Multiset.sub_le_self _ _) (by omega)
    simp only [Multiset.insert_eq_cons] at huv hpq
    refine ⟨u, v, p, q, by rw [← hMY, hpq], hs, fun G hG P Q hP hQ hPQ => ?_⟩
    obtain ⟨nP, nQ, t1, t2, E⟩ := spl G hG P Q hP hQ hPQ
    rcases lcs_two E nP nQ huv hpq with (⟨h, -⟩ | ⟨h, -⟩) | ⟨-, h | h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))


set_option maxHeartbeats 1000000 in
/-- **The star case, three different blocks.** Two leaves out give three different values. -/
theorem star_core3 {W : Multiset (Multiset α)} (A : MultisetPartition W)
    {u : Multiset α}
    (hstar : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → (G.erase t).sum = u)
    (hW3 : W.toFinset.card = 3) (hF3 : (single A).card + 3 ≤ 3) : Out A 3 := by
  have lsum : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → t + u = G.sum := by
    intro G hG h2 t ht tu
    rw [← hstar G hG h2 t ht tu]; exact Multiset.sum_erase ht
  have e1 : ∃ t1 ∈ W, t1 ∉ single A ∧ t1 ≠ u := by
    by_contra hc; push Not at hc
    have := cnt2 A (a := u) (b := u) (fun c cW cS => Or.inl (hc c cW cS)); omega
  obtain ⟨t1, w1, s1, n1⟩ := e1
  obtain ⟨G1, hG1, c1, m1⟩ := group_of A w1 s1
  have e2 : ∃ t2 ∈ W, t2 ∉ single A ∧ t2 ≠ u ∧ t2 ≠ t1 := by
    by_contra hc; push Not at hc
    have := cnt2 A (a := u) (b := t1) (fun c cW cS => by
      by_cases cu : c = u
      · exact Or.inl cu
      · exact Or.inr (hc c cW cS cu)); omega
  obtain ⟨t2, w2, s2, n2, n21⟩ := e2
  obtain ⟨G2, hG2, c2, m2⟩ := group_of A w2 s2
  have G12 : G1 ≠ G2 := by
    intro heq
    subst heq
    apply n21
    have := (lsum G1 hG1 c1 t2 m2 n2).trans (lsum G1 hG1 c1 t1 m1 n1).symm
    exact add_right_cancel this
  obtain ⟨rest, hA⟩ := decompB2 A hG1 hG2 G12
  refine ⟨G1, G2, rest, t1, t2, hA, m1, m2, c1, c2, ?_⟩
  have r1 := hstar G1 hG1 c1 t1 m1 n1
  have sub : ({t1, u, t2} : Finset (Multiset α)) ⊆ outVals A G1 G2 rest t1 t2 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [outVals, r1]
  have k : ({t1, u, t2} : Finset (Multiset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨t1, u, t2, n1, Ne.symm n21, Ne.symm n2, rfl⟩
  calc 3 = _ := k.symm
    _ ≤ _ := Finset.card_le_card sub

set_option maxHeartbeats 1000000 in
/-- **Three different blocks, at least three outside the one-member groups.** -/
theorem core3 {W : Multiset (Multiset α)} (h0 : ∀ w ∈ W, w ≠ 0) (A : MultisetPartition W)
    {u v p q : Multiset α} (hs : u + v = p + q) (hpM : p ∈ A.blocks.map Multiset.sum)
    (hqM : q ∈ A.blocks.map Multiset.sum) (up : u ≠ p) (uq : u ≠ q) (vp : v ≠ p) (vq : v ≠ q)
    (hsp : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
        ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
        ((G.sum = p ∨ G.sum = q) ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)))
    (hW3 : W.toFinset.card = 3) (hF3 : (single A).card + 3 ≤ 3) : Out A 3 := by
  have p0 := gsum_ne_zero h0 A hpM
  have q0 := gsum_ne_zero h0 A hqM
  have f0 : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G,
      ((t = u ∧ (G.erase t).sum = v) ∨ (t = v ∧ (G.erase t).sum = u)) ∨
      ((G.sum = p ∨ G.sum = q) ∧
        (t = u ∨ t = v ∨ (G.erase t).sum = u ∨ (G.erase t).sum = v)) := by
    intro G hG h2 t ht
    have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
    have := hsp G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ
    simpa using this
  have gsum : ∀ G ∈ A.blocks, 2 ≤ G.card → G.sum = p ∨ G.sum = q ∨ G.sum = u + v := by
    intro G hG h2
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
    have e := Multiset.sum_erase ht
    rcases f0 G hG h2 t ht with (⟨h1, h2'⟩ | ⟨h1, h2'⟩) | ⟨h1, -⟩
    · right; right; rw [← e, h2', h1]
    · right; right; rw [← e, h2', h1, add_comm]
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  by_cases sU : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ u → (G.erase t).sum = u
  · exact star_core3 A sU hW3 hF3
  by_cases sV : ∀ G ∈ A.blocks, 2 ≤ G.card → ∀ t ∈ G, t ≠ v → (G.erase t).sum = v
  · exact star_core3 A sV hW3 hF3
  push Not at sU sV
  obtain ⟨G1, hG1, c1, t1, m1, tu1, ru1⟩ := sU
  obtain ⟨G2, hG2, c2, t2, m2, tv2, rv2⟩ := sV
  have nt1 := elem_ne_zero h0 A hG1 m1
  have nr1 := rsum_ne_zero h0 A hG1 m1 c1
  have nt2 := elem_ne_zero h0 A hG2 m2
  have nr2 := rsum_ne_zero h0 A hG2 m2 c2
  have e1 := Multiset.sum_erase m1
  have e2 := Multiset.sum_erase m2
  obtain ⟨s1, w1⟩ : (G1.sum = p ∨ G1.sum = q) ∧ (t1 = v ∨ (G1.erase t1).sum = v) := by
    rcases f0 G1 hG1 c1 t1 m1 with (⟨h, -⟩ | ⟨-, h⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h tu1
    · exact absurd h ru1
    · exact absurd h tu1
    · exact ⟨h1, Or.inl h⟩
    · exact absurd h ru1
    · exact ⟨h1, Or.inr h⟩
  obtain ⟨s2, w2⟩ : (G2.sum = p ∨ G2.sum = q) ∧ (t2 = u ∨ (G2.erase t2).sum = u) := by
    rcases f0 G2 hG2 c2 t2 m2 with (⟨-, h⟩ | ⟨h, -⟩) | ⟨h1, h | h | h | h⟩
    · exact absurd h rv2
    · exact absurd h tv2
    · exact ⟨h1, Or.inl h⟩
    · exact absurd h tv2
    · exact ⟨h1, Or.inr h⟩
    · exact absurd h rv2
  have k1 := card_lt_sum nt1 nr1
  have k2 := card_lt_sum nt2 nr2
  rw [e1] at k1
  rw [e2] at k2
  have cv : Multiset.card v < Multiset.card G1.sum := by
    rcases w1 with h | h <;> rw [← h] <;> omega
  have cu : Multiset.card u < Multiset.card G2.sum := by
    rcases w2 with h | h <;> rw [← h] <;> omega
  have cs : Multiset.card u + Multiset.card v = Multiset.card p + Multiset.card q := by
    rw [← Multiset.card_add, hs, Multiset.card_add]
  -- the common sum `σ0` and the other sum `σ1`
  have same : G1.sum = G2.sum := by
    by_contra hne
    rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1] at cv; rw [h2] at cu; omega
    · rw [h1] at cv; rw [h2] at cu; omega
    · exact hne (h1.trans h2.symm)
  set σ0 := G1.sum with hσ0
  rw [← same] at cu
  obtain ⟨σ1, hs1, hlink⟩ : ∃ σ1, u + v = σ0 + σ1 ∧ ((σ0 = p ∧ σ1 = q) ∨ (σ0 = q ∧ σ1 = p)) := by
    rcases s1 with h | h
    · exact ⟨q, by rw [hs, h], Or.inl ⟨h, rfl⟩⟩
    · exact ⟨p, by rw [hs, h, add_comm], Or.inr ⟨h, rfl⟩⟩
  have hσ01 : σ1 = p ∨ σ1 = q := by rcases hlink with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have pq : ∀ m, (m = p ∨ m = q) → m = σ0 ∨ m = σ1 := by
    intro m hm
    rcases hlink with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hm with h | h
    · exact Or.inl (h.trans a.symm)
    · exact Or.inr (h.trans b.symm)
    · exact Or.inr (h.trans b.symm)
    · exact Or.inl (h.trans a.symm)
  have cs1 : Multiset.card u + Multiset.card v = Multiset.card σ0 + Multiset.card σ1 := by
    rw [← Multiset.card_add, hs1, Multiset.card_add]
  -- no group with at least two members has sum `σ1`, unless `σ1 = σ0`
  have noσ1 : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v) → G.sum = σ1 → G.sum = σ0 := by
    intro G hG P Q hP hQ hPQ hw hG1'
    have iW : ∀ B ∈ G, B ≠ 0 := fun B hB => elem_ne_zero h0 A hG hB
    have nP : P.sum ≠ 0 := sum_ne_zero_of_ne_zero (fun B hB => iW B (by rw [hPQ]; simp [hB])) hP
    have nQ : Q.sum ≠ 0 := sum_ne_zero_of_ne_zero (fun B hB => iW B (by rw [hPQ]; simp [hB])) hQ
    have hs' : G.sum = P.sum + Q.sum := by rw [hPQ, Multiset.sum_add]
    have k := card_lt_sum nP nQ
    rw [← hs', hG1'] at k
    exfalso
    rcases hw with h | h | h | h <;> rw [h] at k <;> omega
  have hfact : ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
      ((P.sum = u ∧ Q.sum = v) ∨ (P.sum = v ∧ Q.sum = u)) ∨
      (G.sum = σ0 ∧ (P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v)) := by
    intro G hG P Q hP hQ hPQ
    rcases hsp G hG P Q hP hQ hPQ with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right; refine ⟨?_, h2⟩
      rcases pq _ h1 with h | h
      · exact h
      · exact noσ1 G hG P Q hP hQ hPQ h2 h
  have hσ1S : σ1 ∈ single A := by
    have hm : σ1 ∈ A.blocks.map Multiset.sum := by rcases hσ01 with h | h <;> rw [h] <;> assumption
    obtain ⟨G, hG, hGs⟩ := Multiset.mem_map.mp hm
    by_cases h2 : 2 ≤ G.card
    · exfalso
      obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < G.card by omega)
      have hPQ : G = {t} + G.erase t := by rw [Multiset.singleton_add, Multiset.cons_erase ht]
      have nt := elem_ne_zero h0 A hG ht
      have nr := rsum_ne_zero h0 A hG ht h2
      have es := Multiset.sum_erase ht
      rcases hsp G hG {t} (G.erase t) (by simp) (erase_ne_zero ht h2) hPQ with
        (⟨a, b⟩ | ⟨a, b⟩) | ⟨-, hw⟩
      · simp only [Multiset.sum_singleton] at a
        have : σ1 = σ0 + σ1 := by rw [← hs1, ← a, ← b, es, hGs]
        apply gsum_ne_zero h0 A (show σ0 ∈ A.blocks.map Multiset.sum from
          Multiset.mem_map.mpr ⟨G1, hG1, rfl⟩); mcc
      · simp only [Multiset.sum_singleton] at a
        have : σ1 = σ0 + σ1 := by rw [← hs1, add_comm, ← a, ← b, es, hGs]
        apply gsum_ne_zero h0 A (show σ0 ∈ A.blocks.map Multiset.sum from
          Multiset.mem_map.mpr ⟨G1, hG1, rfl⟩); mcc
      · have k := card_lt_sum nt nr
        rw [es, hGs] at k
        simp only [Multiset.sum_singleton] at hw
        rcases hw with h | h | h | h <;> rw [h] at k <;> omega
    · have h1 : G.card = 1 := by
        have := Multiset.card_pos.mpr (A.blocks_ne_zero G hG); omega
      obtain ⟨g, rfl⟩ := Multiset.card_eq_one.mp h1
      simp only [Multiset.sum_singleton] at hGs
      exact mem_single hG h1 (by rw [hGs]; simp)
  have := path_core h0 A hs1 hσ1S hfact (by omega)
  rw [hW3] at this
  exact this


end b3c

section b3d

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}

namespace TB

variable {x : MultisetPartition s} {y : MultisetPartition t} {Φ : Set.Ici x ≃o Set.Ici y}
variable (C : TB x y Φ)

/-- The lower-cover lemma with at most two groups (`lc_C2`) for an `A` without `(B)`. -/
theorem lc_orC2 (A : MultisetPartition x.blocks) (hA2 : A.blocks.card ≤ 2)
    (ih : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) :
    C.Good A ∨
      ∃ u v p q : Multiset α, A.blocks.map Multiset.sum = p ::ₘ {q} ∧ u + v = p + q ∧
        ∀ G ∈ A.blocks, ∀ P Q : Multiset (Multiset α), P ≠ 0 → Q ≠ 0 → G = P + Q →
          P.sum = u ∨ P.sum = v ∨ Q.sum = u ∨ Q.sum = v := by
  set w := upMap y (ren C.π C.map A) with hw
  set Yp := Φ.symm w with hYp
  have hwb : w.1.blocks = A.blocks.map (sπ C.π) := C.ren_sum A
  by_cases hY : Yp.1.blocks = A.blocks.map Multiset.sum
  · left
    have e : Yp = upMap x A := Subtype.ext (MultisetPartition.ext hY)
    show Φ (upMap x A) = w
    rw [← e, hYp, OrderIso.apply_symm_apply]
  right
  have hne := hY
  have hYc : ∀ B : MultisetPartition x.blocks, B ⋖ A → ∃ t1 t2 R,
      B.blocks.map Multiset.sum = t1 ::ₘ t2 ::ₘ R ∧ Yp.1.blocks = (t1 + t2) ::ₘ R := by
    intro B hB
    have hcard := ((covBy_iff_card B A).mp hB).2
    have eB : exc B + 1 = exc A := by
      have e1 := card_W A
      have e2 := card_W B
      omega
    have gB := (C.good_iff B).mp (ih B (by omega))
    obtain ⟨P, Q, R, -, -, hBb, hAb⟩ := (covBy_iff_split B A).mp hB
    have hat : IsAt (Φ (upMap x B)).1 w.1 (sπ C.π P) (sπ C.π Q) :=
      ⟨R.map (sπ C.π), by rw [gB, hBb]; simp, by rw [hwb, hAb]; simp [sπ_add]⟩
    have c1 : Φ (upMap x B) ⋖ Φ Yp := by
      rw [hYp, OrderIso.apply_symm_apply]
      exact (covBy_ici_iff y _ _).mpr hat.cov
    rw [apply_covBy_apply_iff] at c1
    obtain ⟨P', Q', R', -, -, h1, h2⟩ := (covBy_iff_split _ _).mp ((covBy_ici_iff x _ _).mp c1)
    exact ⟨P', Q', R', by rw [← upMap_blocks, h1], h2⟩
  have hcard : Yp.1.blocks.card = A.blocks.card := by
    have e := fI_iso x y Φ Yp
    have ew : Φ Yp = w := by rw [hYp]; exact OrderIso.apply_symm_apply Φ w
    rw [ew] at e
    simp only [fI] at e
    have e3 : w.1.blocks.card = A.blocks.card := by rw [hwb, Multiset.card_map]
    have e4 : y.blocks.card = x.blocks.card := by rw [← C.map, Multiset.card_map]
    rw [e3, e4] at e
    have l1 := card_le_of_le (show x ≤ Yp.1 from Yp.2)
    have l2 := card_W A
    omega
  have hsum : Yp.1.blocks.sum = x.blocks.sum := by rw [Yp.1.sum_blocks, x.sum_blocks]
  exact lc_C2 x.blocks_ne_zero A Yp.1.blocks hYc hcard hsum hne hA2

/-- **The renaming on `[u, 1̂]` is the natural one.** -/
theorem pitilde3 (K : MultisetPartition x.blocks) (hK : C.Good K)
    (hKm : ∀ K' : MultisetPartition x.blocks, exc K' = exc K + 1 → C.Good K')
    (C' : TB (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)))
    (h4 : 3 ≤ (upMap x K).1.blocks.toFinset.card) :
    ∀ G ∈ K.blocks, C'.π G.sum = sπ C.π G := by
  intro G hG
  have hu : (upMap x K).1.blocks = K.blocks.map Multiset.sum := upMap_blocks x K
  have hK' := (C.good_iff K).mp hK
  obtain ⟨d1, m1, d2, m2, d1g, d2g, d12⟩ := exists_tw3 h4 G.sum
  -- the image of the merge of `G` and a group `H` with another sum
  have key : ∀ d ∈ (upMap x K).1.blocks, d ≠ G.sum →
      ∃ H ∈ K.blocks, H.sum = d ∧ PEq (C'.π G.sum) (C'.π d) (sπ C.π G) (sπ C.π H) := by
    intro d md dg
    rw [hu] at md
    obtain ⟨H, hH, rfl⟩ := Multiset.mem_map.mp md
    have hHG : H ≠ G := fun e => dg (by rw [e])
    obtain ⟨K1, hK1⟩ := Multiset.exists_cons_of_mem hG
    have hH1 : H ∈ K1 := by
      rw [hK1, Multiset.mem_cons] at hH; exact hH.resolve_left hHG
    obtain ⟨K2, hK2⟩ := Multiset.exists_cons_of_mem hH1
    have hKb : K.blocks = G ::ₘ H ::ₘ K2 := by rw [hK1, hK2]
    obtain ⟨K', hK'b, hK'e⟩ := merge_ex K hKb
    have gK' := (C.good_iff K').mp (hKm K' hK'e)
    have hat : IsAt (upMap x K).1 (upMap x K').1 G.sum H.sum :=
      ⟨K2.map Multiset.sum, by rw [hu, hKb]; simp, by
        rw [upMap_blocks, hK'b]; simp [Multiset.sum_add]⟩
    have h1 := C'.hat ⟨(upMap x K').1, hat.cov.le⟩ G.sum H.sum hat
    rw [restr_apply] at h1
    have h2 : IsAt (Φ (upMap x K)).1 (Φ (upMap x K')).1 (sπ C.π G) (sπ C.π H) :=
      ⟨K2.map (sπ C.π), by rw [hK', hKb]; simp, by rw [gK', hK'b]; simp [sπ_add]⟩
    exact ⟨H, hH, rfl, h1.pair h2⟩
  obtain ⟨H1, -, -, p1⟩ := key d1 m1 d1g
  obtain ⟨H2, -, -, p2⟩ := key d2 m2 d2g
  by_contra hne
  have q1 : C'.π d1 = sπ C.π G := by
    rcases p1 with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1 hne
    · exact e2
  have q2 : C'.π d2 = sπ C.π G := by
    rcases p2 with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd e1 hne
    · exact e2
  exact d12 (C'.inj d1 m1 d2 m2 (q1.trans q2.symm))


/-- **The route through `K`, three groups merged, three different blocks in `u`.** -/
theorem croute_T3 (hA3 : HA3 α β) (K A : MultisetPartition x.blocks) {G1 G2 G3 : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hK : K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ rest)
    (hAb : A.blocks = (G1 + G2 + G3) ::ₘ rest) (gK : C.Good K)
    (hKm : ∀ K' : MultisetPartition x.blocks, exc K' = exc K + 1 → C.Good K')
    (h3K : 3 ≤ (upMap x K).1.blocks.toFinset.card) (hnK : ¬ Exc (upMap x K).1.blocks) :
    C.Good A := by
  obtain ⟨C'⟩ := hA3 _ _ (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)) h3K hnK
  have pt := C.pitilde3 K gK hKm C' h3K
  have hu : (upMap x K).1.blocks = G1.sum ::ₘ G2.sum ::ₘ G3.sum ::ₘ rest.map Multiset.sum := by
    rw [upMap_blocks, hK]; simp
  have hv : (upMap x A).1.blocks = (G1.sum + G2.sum + G3.sum) ::ₘ rest.map Multiset.sum := by
    rw [upMap_blocks, hAb]; simp [Multiset.sum_add]
  let Z : Set.Ici (upMap x K).1 := ⟨(upMap x A).1, le_T _ _ hu hv⟩
  have b := C'.b2T3 hA3 h3K (fun hk => C'.relH h3K hk) hu (Z := Z) hv
  rw [restr_apply] at b
  rw [C.good_iff]
  change (Φ (upMap x A)).1.blocks = _ at b
  have mr : ∀ G ∈ rest, C'.π G.sum = sπ C.π G := fun G hG => pt G (by rw [hK]; simp [hG])
  rw [b, pt G1 (by rw [hK]; simp), pt G2 (by rw [hK]; simp), pt G3 (by rw [hK]; simp),
    C.map_pt mr, hAb, Multiset.map_cons, sπ_add, sπ_add]

/-- **The route through `K`, two pairs of groups merged, three different blocks in `u`.** -/
theorem croute_P3 (hA3 : HA3 α β) (K A : MultisetPartition x.blocks)
    {G1 G2 G3 G4 : Multiset (Multiset α)}
    {rest : Multiset (Multiset (Multiset α))} (hK : K.blocks = G1 ::ₘ G2 ::ₘ G3 ::ₘ G4 ::ₘ rest)
    (hAb : A.blocks = (G1 + G2) ::ₘ (G3 + G4) ::ₘ rest) (gK : C.Good K)
    (hKm : ∀ K' : MultisetPartition x.blocks, exc K' = exc K + 1 → C.Good K')
    (h3K : 3 ≤ (upMap x K).1.blocks.toFinset.card) (hnK : ¬ Exc (upMap x K).1.blocks) :
    C.Good A := by
  obtain ⟨C'⟩ := hA3 _ _ (upMap x K).1 (Φ (upMap x K)).1 (restr Φ (upMap x K)) h3K hnK
  have pt := C.pitilde3 K gK hKm C' h3K
  have hu : (upMap x K).1.blocks =
      G1.sum ::ₘ G2.sum ::ₘ G3.sum ::ₘ G4.sum ::ₘ rest.map Multiset.sum := by
    rw [upMap_blocks, hK]; simp
  have hv : (upMap x A).1.blocks = (G1.sum + G2.sum) ::ₘ (G3.sum + G4.sum) ::ₘ
      rest.map Multiset.sum := by
    rw [upMap_blocks, hAb]; simp [Multiset.sum_add]
  let Z : Set.Ici (upMap x K).1 := ⟨(upMap x A).1, le_P _ _ hu hv⟩
  have b := C'.b2P_any3 hA3 h3K (C'.relH h3K (by rw [hu]; simp only [Multiset.card_cons]; omega))
    hu (Z := Z) hv
  rw [restr_apply] at b
  rw [C.good_iff]
  change (Φ (upMap x A)).1.blocks = _ at b
  have mr : ∀ G ∈ rest, C'.π G.sum = sπ C.π G := fun G hG => pt G (by rw [hK]; simp [hG])
  rw [b, pt G1 (by rw [hK]; simp), pt G2 (by rw [hK]; simp), pt G3 (by rw [hK]; simp),
    pt G4 (by rw [hK]; simp), C.map_pt mr, hAb, Multiset.map_cons, Multiset.map_cons, sπ_add,
    sπ_add]

theorem card_uK (K : MultisetPartition x.blocks) :
    (upMap x K).1.blocks.card = K.blocks.card := by
  rw [upMap_blocks, Multiset.card_map]

/-- **Two groups**: `(B)`, or the shape `{m, m, m} | {2m, b}`. -/
theorem good2 (h3 : x.blocks.toFinset.card = 3) (A : MultisetPartition x.blocks)
    {G H : Multiset (Multiset α)} (hGH : A.blocks = G ::ₘ {H})
    (ih' : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B) (h5 : 5 ≤ x.blocks.card) :
    C.Good A ∨ ∃ m b : Multiset α, m ≠ 0 ∧ b ≠ m ∧ b ≠ m + m ∧
      ((G = m ::ₘ m ::ₘ {m} ∧ H = (m + m) ::ₘ {b}) ∨
        (H = m ::ₘ m ::ₘ {m} ∧ G = (m + m) ::ₘ {b})) := by
  rcases C.lc_orC2 A (by rw [hGH]; simp) ih' with g | ⟨u, v, p, q, hM, hs, hsp⟩
  · exact Or.inl g
  right
  rw [hGH] at hM
  simp only [Multiset.map_cons, Multiset.map_singleton] at hM
  have hs' : u + v = G.sum + H.sum := by
    rcases pair_eqM hM with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [hs, e1, e2]
    · rw [hs, e1, e2, add_comm]
  have hx : x.blocks = G + H := by rw [← A.sum_blocks, hGH]; simp
  have h0 : ∀ r ∈ G + H, r ≠ 0 := fun r hr => x.blocks_ne_zero r (by rw [hx]; exact hr)
  have mG : G ∈ A.blocks := by rw [hGH]; simp
  have mH : H ∈ A.blocks := by rw [hGH]; simp
  have cG : 1 ≤ G.card := Multiset.card_pos.mpr (A.blocks_ne_zero G mG)
  have cH : 1 ≤ H.card := Multiset.card_pos.mpr (A.blocks_ne_zero H mH)
  have h3' : (G + H).toFinset.card = 3 := by rw [← hx]; exact h3
  have hk : 5 ≤ (G + H).card := by rw [← hx]; exact h5
  exact two_groups h0 hs' (hsp G mG) (hsp H mH) h3' hk cG cH

/-- **`(B)` for all partitions, three different blocks.** -/
theorem good_all3 (hA3 : HA3 α β) (h3 : x.blocks.toFinset.card = 3) :
    ∀ A : MultisetPartition x.blocks, C.Good A := by
  suffices h : ∀ n, ∀ A : MultisetPartition x.blocks, exc A = n → C.Good A from
    fun A => h _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn
    have ih' : ∀ B : MultisetPartition x.blocks, exc B < exc A → C.Good B :=
      fun B hB => ih _ (by omega) B rfl
    by_cases hle : exc A ≤ 2
    · exact C.good_le23 hA3 (by omega) (fun hk => C.relH (by omega) hk) A hle
    have cW := card_W A
    by_cases hA2 : A.blocks.card ≤ 2
    · -- two groups
      by_cases c2 : A.blocks.card = 2
      swap
      · rcases C.lc_orC2 A hA2 ih' with g | ⟨u, v, p, q, hM, -, -⟩
        · exact g
        exfalso; apply c2
        have := congrArg Multiset.card hM; simpa using this
      obtain ⟨G, H, hGH⟩ := Multiset.card_eq_two.mp c2
      simp only [Multiset.insert_eq_cons] at hGH
      rcases C.good2 h3 A hGH ih' (by omega) with g | ⟨m, b, m0, bm, b2, sh⟩
      · exact g
      have hAb : A.blocks = (m ::ₘ m ::ₘ {m}) ::ₘ ((m + m) ::ₘ {b}) ::ₘ 0 := by
        rcases sh with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [hGH, e1, e2]; rfl
        · rw [hGH, e1, e2]; exact Multiset.cons_swap _ _ _
      have hx : x.blocks = (m ::ₘ m ::ₘ {m}) + ((m + m) ::ₘ {b}) := by
        rw [← A.sum_blocks, hAb]; simp
      have hRel : C.RelH := C.relH (by omega) (by omega)
      have mm : m ∈ x.blocks := by rw [hx]; simp
      have pm2 : C.π (m + m) = C.π m + C.π m :=
        (hRel (show x.blocks = m ::ₘ m ::ₘ (m ::ₘ (m + m) ::ₘ {b}) by rw [hx]; mperm2)
          (by simp)).mp rfl
      have nm : m ≠ m + m := fun e => m0 (by mcc)
      -- another partition `As` with the same sums
      have other : ∀ (As : MultisetPartition x.blocks) (G' H' : Multiset (Multiset α)),
          As.blocks = G' ::ₘ {H'} →
          As.blocks.map Multiset.sum = A.blocks.map Multiset.sum →
          As.blocks.map (sπ C.π) = A.blocks.map (sπ C.π) →
          (∀ m' b' : Multiset α,
            ¬ ((G' = m' ::ₘ m' ::ₘ {m'} ∧ H' = (m' + m') ::ₘ {b'}) ∨
              (H' = m' ::ₘ m' ::ₘ {m'} ∧ G' = (m' + m') ::ₘ {b'}))) → C.Good A := by
        intro As G' H' hGH' eS eP nsh
        have exA : exc As = exc A := by
          have := card_W As; have := card_W A
          have c2' : As.blocks.card = 2 := by rw [hGH']; simp
          omega
        have gAs : C.Good As := by
          rcases C.good2 h3 As hGH' (fun B hB => ih' B (by omega)) (by omega) with g |
            ⟨m', b', -, -, -, sh'⟩
          · exact g
          · exact absurd sh' (nsh m' b')
        have hup : upMap x A = upMap x As :=
          Subtype.ext (MultisetPartition.ext (by rw [upMap_blocks, upMap_blocks, eS]))
        rw [C.good_iff, hup, (C.good_iff As).mp gAs, eP]
      by_cases hb3 : b = m + m + m
      · subst hb3
        let B : Multiset (Multiset (Multiset α)) := {m + m + m} ::ₘ {m ::ₘ m ::ₘ m ::ₘ {m + m}}
        have hBs : B.sum = x.blocks := by
          rw [hx]; simp only [B, Multiset.sum_cons, Multiset.sum_singleton]; mperm2
        have hBn : ∀ G ∈ B, G ≠ 0 := by
          intro G hG; simp only [B, Multiset.mem_cons, Multiset.mem_singleton] at hG
          rcases hG with rfl | rfl <;> simp
        have pm3 : C.π (m + m + m) = C.π m + C.π (m + m) :=
          (hRel (show x.blocks = m ::ₘ (m + m) ::ₘ (m ::ₘ m ::ₘ {m + m + m}) by rw [hx]; mperm2)
            (by simp)).mp (by abel)
        refine other (mkP B hBs hBn) {m + m + m} (m ::ₘ m ::ₘ m ::ₘ {m + m}) rfl ?_ ?_ ?_
        · show B.map Multiset.sum = _
          rw [hAb]
          simp only [B, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton, Multiset.map_zero, Multiset.cons_zero]
          exact congrArg₂ _ (by abel) (congrArg _ (by abel))
        · show B.map (sπ C.π) = _
          rw [hAb]
          simp only [B, sπ, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton, Multiset.map_zero, Multiset.cons_zero, pm3, pm2]
          exact congrArg₂ _ (by abel) (congrArg _ (by abel))
        · intro m' b' hsh
          rcases hsh with ⟨e1, -⟩ | ⟨-, e2⟩
          · have := congrArg Multiset.card e1; simp at this
          · have := congrArg Multiset.card e2; simp at this
      by_cases hb4 : b = m + m + (m + m)
      · subst hb4
        let B : Multiset (Multiset (Multiset α)) :=
          (m ::ₘ {m + m}) ::ₘ {m ::ₘ m ::ₘ {m + m + (m + m)}}
        have hBs : B.sum = x.blocks := by
          rw [hx]; simp only [B, Multiset.sum_cons, Multiset.sum_singleton]; mperm2
        have hBn : ∀ G ∈ B, G ≠ 0 := by
          intro G hG; simp only [B, Multiset.mem_cons, Multiset.mem_singleton] at hG
          rcases hG with rfl | rfl <;> simp
        refine other (mkP B hBs hBn) (m ::ₘ {m + m}) (m ::ₘ m ::ₘ {m + m + (m + m)}) rfl ?_ ?_ ?_
        · show B.map Multiset.sum = _
          rw [hAb]
          simp only [B, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton, Multiset.map_zero, Multiset.cons_zero]
          exact congrArg₂ _ (by abel) (congrArg _ (by abel))
        · show B.map (sπ C.π) = _
          rw [hAb]
          simp only [B, sπ, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton, Multiset.map_zero, Multiset.cons_zero, pm2]
          exact congrArg₂ _ (by abel) (congrArg _ (by abel))
        · intro m' b' hsh
          rcases hsh with ⟨e1, -⟩ | ⟨e1, -⟩
          · have := congrArg Multiset.card e1; simp at this
          · have k1 : m ∈ m' ::ₘ m' ::ₘ ({m'} : Multiset (Multiset α)) := by rw [← e1]; simp
            have k2 : m + m + (m + m) ∈ m' ::ₘ m' ::ₘ ({m'} : Multiset (Multiset α)) := by
              rw [← e1]; simp
            simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at k1 k2
            exact m0 (by mcc)
      obtain ⟨K, hK, hAb', -⟩ := two_out A hAb (t1 := m) (t2 := m + m) (by simp) (by simp)
        (by simp) (by simp)
      have hu : (upMap x K).1.blocks = m ::ₘ (m + m) ::ₘ (m + m) ::ₘ {b} := by
        rw [upMap_blocks, hK]; simp
      have h3K : 3 ≤ (upMap x K).1.blocks.toFinset.card := by
        rw [hu]
        have sub : ({m, m + m, b} : Finset (Multiset α)) ⊆
            (m ::ₘ (m + m) ::ₘ (m + m) ::ₘ ({b} : Multiset (Multiset α))).toFinset := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp
        have k : ({m, m + m, b} : Finset (Multiset α)).card = 3 :=
          Finset.card_eq_three.mpr ⟨m, m + m, b, nm, Ne.symm bm, Ne.symm b2, rfl⟩
        calc 3 = _ := k.symm
          _ ≤ _ := Finset.card_le_card sub
      have hnK : ¬ Exc (upMap x K).1.blocks := by rw [hu]; exact not_exc_mbb m0 bm b2 hb3 hb4
      have ek : exc K + 2 = exc A := exc_two A K (by rw [hK, hAb]; simp)
      exact C.croute_P3 hA3 K A hK hAb' (ih' K (by omega)) (fun K' hK' => ih' K' (by omega)) h3K
        hnK
    · -- at least three groups: `u` has at least five blocks
      rcases C.lc_orC A ih' with g | hd
      · exact g
      by_cases hs1 : x.blocks.toFinset.card ≤ (single A).card + 2
      · obtain ⟨K, hform, hcnt⟩ := expose A (by omega)
        have h3K : 3 ≤ (upMap x K).1.blocks.toFinset.card :=
          le_trans (by omega) (Finset.card_le_card (single_sub K K (fun G hG _ => hG)))
        rcases hform with ⟨G1, G2, G3, rest, hK, hAb⟩ | ⟨G1, G2, G3, G4, rest, hK, hAb⟩
        · have cK : K.blocks.card = A.blocks.card + 2 := by rw [hK, hAb]; simp
          have ek : exc K + 2 = exc A := exc_two A K cK
          exact C.croute_T3 hA3 K A hK hAb (ih' K (by omega)) (fun K' hK' => ih' K' (by omega)) h3K
            (not_exc_of_card (by rw [card_uK K]; omega))
        · have cK : K.blocks.card = A.blocks.card + 2 := by rw [hK, hAb]; simp
          have ek : exc K + 2 = exc A := exc_two A K cK
          exact C.croute_P3 hA3 K A hK hAb (ih' K (by omega)) (fun K' hK' => ih' K' (by omega)) h3K
            (not_exc_of_card (by rw [card_uK K]; omega))
      rcases hd with ⟨y1, y2, hy⟩ | ⟨u, v, p, q, hs, hp, hq, up, uq, vp, vq, hsp⟩
      · exfalso
        have := cnt2 A (a := y1) (b := y2) (fun c cW cS => by
          obtain ⟨G, hG, h2G, hcG⟩ := group_of A cW cS
          exact hy G hG h2G c hcG)
        omega
      obtain ⟨G1, G2, rest, t1, t2, hAb, m1, m2, c1, c2, hn⟩ :=
        core3 x.blocks_ne_zero A hs hp hq up uq vp vq hsp h3 (by omega)
      obtain ⟨K, hK, hAb', hsub⟩ := two_out A hAb m1 m2 c1 c2
      have h3K : 3 ≤ (upMap x K).1.blocks.toFinset.card := by
        rw [upMap_blocks]; exact hn.trans (Finset.card_le_card hsub)
      have cK : K.blocks.card = A.blocks.card + 2 := by rw [hK, hAb]; simp
      have ek : exc K + 2 = exc A := exc_two A K cK
      exact C.croute_P3 hA3 K A hK hAb' (ih' K (by omega)) (fun K' hK' => ih' K' (by omega)) h3K
        (not_exc_of_card (by rw [card_uK K]; omega))

end TB

/-- **Classification `(B)` with repeated blocks and at least three different blocks**, assuming
`(A)` in the form `HA3`: when the blocks of `x` are not an exception (`Exc`), every
isomorphism of upper intervals is induced by a renaming of the blocks. -/
theorem multiB3 (hA3 : HA3 α β) (x : MultisetPartition s) (y : MultisetPartition t)
    (Φ : Set.Ici x ≃o Set.Ici y) (h3 : 3 ≤ x.blocks.toFinset.card) (hn : ¬ Exc x.blocks) :
    ∃ (π : Multiset α → Multiset β) (hT : x.blocks.map π = y.blocks),
      (∀ a ∈ x.blocks, ∀ b ∈ x.blocks, π a = π b → a = b) ∧
      ∀ A : MultisetPartition x.blocks, Φ (upMap x A) = upMap y (ren π hT A) := by
  obtain ⟨C⟩ := hA3 s t x y Φ h3 hn
  refine ⟨C.π, C.map, C.inj, ?_⟩
  by_cases h4 : 4 ≤ x.blocks.toFinset.card
  · exact C.good_all (ha_of_ha3 hA3) h4
  · exact C.good_all3 hA3 (by omega)

end b3d

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.npairs_iso
#print axioms OMA.S_oeis_a369713.TB.relH
#print axioms OMA.S_oeis_a369713.TB.good_le23
#print axioms OMA.S_oeis_a369713.two_groups
#print axioms OMA.S_oeis_a369713.TB.good_all3
#print axioms OMA.S_oeis_a369713.multiB3
