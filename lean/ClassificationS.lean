import ClassificationB

/-!
# Lemma 6.11 (Lemma S): good isomorphisms are induced by gluings

`Gluing` (Definition 1.0), `Good` (no bad element), `lemmaS` (Lemma 6.11, for arbitrary `x`, `y`),
its converse `iso_of_gluing` (Theorem I) and `gluing_iff_localIso` (Theorem G).
The proof does not use the automorphism classification of the posets `V_B`: for a good `Φ`,
`ψ` is shown to be additive on two-block families (`add_main`, induction on `|P| + |Q|`), which
gives condition (a); then `theoremI` and the rigidity theorem `iic_iso_nonunit_eq` finish.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

/-! ### Gluings and good isomorphisms -/

section gluing

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `D` is a non-unit monomial dividing a member of `Z` (`D ∈ M(Z)`). -/
def InZ (Z : Multiset (Multiset α)) (D : Multiset α) : Prop :=
  2 ≤ D.card ∧ ∃ B ∈ Z, D ≤ B

/-- **Gluing** (Definition 1.0 of the paper) from `Z` to `W` (multisets of non-unit monomials,
e.g. `Z = x̄ = nonunit x.blocks`). `ψ : M(Z) → M(W)` is a bijection with inverse `φ`
(the first four clauses; outside `M(Z)`, `M(W)` the maps are irrelevant), satisfying
* (a) for every `T ∈ M(Z)` and every finite family `G` in `M(Z)`:
  `∑ G ≤ T ↔ ∑ ψ(G) ≤ ψ(T)` (by `theoremG` this is equivalent to: `ψ` induces an isomorphism
  `V_B ≅ V_{ψ B}` on every maximal block `B` of `Z`, and `φ` on every maximal block of `W`;
  on a block of degree two this is any bijection, it need not come from colours);
* (b) `ψ` maps the multiset `Z` onto the multiset `W`.
The clauses are exactly the hypotheses of `theoremI`. -/
def Gluing (Z : Multiset (Multiset α)) (W : Multiset (Multiset β)) (ψ : Multiset α → Multiset β)
    (φ : Multiset β → Multiset α) : Prop :=
  (∀ D, InZ Z D → InZ W (ψ D)) ∧ (∀ E, InZ W E → InZ Z (φ E)) ∧
  (∀ D, InZ Z D → φ (ψ D) = D) ∧ (∀ E, InZ W E → ψ (φ E) = E) ∧
  (∀ T, InZ Z T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InZ Z D) →
    (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T)) ∧
  Z.map ψ = W

theorem inM_iff {s : Multiset α} (x : MultisetPartition s) (D : Multiset α) :
    InM x D ↔ InZ (nonunit x.blocks) D := by
  constructor
  · rintro ⟨h2, B, hB, hDB⟩
    exact ⟨h2, B, Multiset.mem_filter.mpr ⟨hB, h2.trans (Multiset.card_le_card hDB)⟩, hDB⟩
  · rintro ⟨h2, B, hB, hDB⟩
    exact ⟨h2, B, Multiset.mem_of_mem_filter hB, hDB⟩

/-- `Φ` is good: it maps simple elements to simple elements and non-simple to non-simple. -/
def Good {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}
    (Φ : Set.Iic x ≃o Set.Iic y) : Prop :=
  ∀ z : Set.Iic x, IsSimple z.1 ↔ IsSimple (Φ z).1

theorem good_symm {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) : Good Φ.symm := by
  intro z
  have := hg (Φ.symm z)
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

open Classical in
/-- The map `ψ` of a good isomorphism: `Φ⟨D⟩ = ⟨ψ D⟩`. -/
noncomputable def psiOf {s : Multiset α} {t : Multiset β} {x : MultisetPartition s}
    {y : MultisetPartition t} (Φ : Set.Iic x ≃o Set.Iic y) (D : Multiset α) : Multiset β :=
  if h : ∃ e : Set.Iic x, nonunit e.1.blocks = {D} then (nonunit (Φ h.choose).1.blocks).sum
  else 0

theorem elem_of_inM {s : Multiset α} {x : MultisetPartition s} {D : Multiset α} (h : InM x D) :
    ∃ e : Set.Iic x, nonunit e.1.blocks = {D} := by
  obtain ⟨h2, B, hB, hDB⟩ := (inM_iff x D).mp h
  exact exists_below {D} (by simpa using h2) (pack_single_iff.mpr ⟨B, hB, hDB⟩)

variable {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}

theorem psi_spec {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {e : Set.Iic x} {D : Multiset α}
    (he : nonunit e.1.blocks = {D}) : nonunit (Φ e).1.blocks = {psiOf Φ D} := by
  have h : ∃ e : Set.Iic x, nonunit e.1.blocks = {D} := ⟨e, he⟩
  have hc : h.choose = e := iic_eq_of_nonunit (h.choose_spec.trans he.symm)
  have hs : IsSimple (Φ e).1 := (hg e).mp (simple_of_single he)
  obtain ⟨E, hE⟩ := Multiset.card_eq_one.mp hs
  unfold psiOf
  rw [dif_pos h, hc, hE, Multiset.sum_singleton]

omit [DecidableEq α] in
theorem inM_of_elem {e : Set.Iic x} {D : Multiset α} (he : nonunit e.1.blocks = {D}) : InM x D :=
  inM_of_le e.2 (by rw [he]; simp)

theorem psi_card {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {e : Set.Iic x} {D : Multiset α}
    (he : nonunit e.1.blocks = {D}) : (psiOf Φ D).card = D.card := by
  have h1 := psi_spec hg he
  have hr := rk_iso_iic Φ e
  rw [rk_single h1, rk_single he] at hr
  have := two_le_of_nonunit (Φ e).1 (psiOf Φ D) (by rw [h1]; simp)
  have := two_le_of_nonunit e.1 D (by rw [he]; simp)
  omega

theorem psi_inM {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {D : Multiset α} (h : InM x D) :
    InM y (psiOf Φ D) := by
  obtain ⟨e, he⟩ := elem_of_inM h
  exact inM_of_elem (psi_spec hg he)

theorem psi_le_iff {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {D D' : Multiset α} (h : InM x D)
    (h' : InM x D') : psiOf Φ D ≤ psiOf Φ D' ↔ D ≤ D' := by
  obtain ⟨e, he⟩ := elem_of_inM h
  obtain ⟨e', he'⟩ := elem_of_inM h'
  have := Φ.le_iff_le (x := e) (y := e')
  rw [iic_le_iff, iic_le_iff, psi_spec hg he, psi_spec hg he', he, he', pack_singleton_iff,
    pack_singleton_iff, Multiset.sum_singleton, Multiset.sum_singleton] at this
  exact this

theorem phi_psi {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {D : Multiset α} (h : InM x D) :
    psiOf Φ.symm (psiOf Φ D) = D := by
  obtain ⟨e, he⟩ := elem_of_inM h
  have h1 := psi_spec hg he
  have h2 := psi_spec (good_symm hg) h1
  rw [OrderIso.symm_apply_apply, he] at h2
  exact (Multiset.singleton_inj.mp h2).symm

theorem psi_phi {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {E : Multiset β} (h : InM y E) :
    psiOf Φ (psiOf Φ.symm E) = E := by
  have := phi_psi (good_symm hg) h
  rwa [OrderIso.symm_symm] at this

/-- `ψ D ≤ E ↔ D ≤ φ E`. -/
theorem psi_le_iff' {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {D : Multiset α} {E : Multiset β}
    (h : InM x D) (h' : InM y E) : psiOf Φ D ≤ E ↔ D ≤ psiOf Φ.symm E := by
  conv_lhs => rw [← psi_phi hg h']
  exact psi_le_iff hg h (by simpa using psi_inM (good_symm hg) h')

/-- A non-simple element covered by a simple `⟨T⟩` is `⟨T₁, T₂⟩` with `T₁ + T₂ = T`. -/
theorem cover_split {s : Multiset α} {v u : MultisetPartition s} {T : Multiset α} (hvu : v ≤ u)
    (hu : nonunit u.blocks = {T}) (hrk : rk u = rk v + 1) (hv : IsMulti v) :
    ∃ T1 T2, nonunit v.blocks = {T1, T2} ∧ T1 + T2 = T := by
  have hp := (le_iff_pack v u).mp hvu
  rw [hu, pack_singleton_iff] at hp
  have hr := rk_of_nonunit v rfl
  rw [rk_single hu] at hrk
  have h2 := two_mul_card_le_sum (nonunit_two v)
  have hcs := Multiset.card_le_card hp
  unfold IsMulti at hv
  have hc : (nonunit v.blocks).card = 2 := by omega
  have hse : (nonunit v.blocks).sum = T := Multiset.eq_of_le_of_card_le hp (by omega)
  obtain ⟨T1, T2, hT⟩ := Multiset.card_eq_two.mp hc
  refine ⟨T1, T2, hT, ?_⟩
  rw [← hse, hT, sum_pair]

end gluing

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section additivity

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem pack_pair_split {γ : Type*} [DecidableEq γ] {A B F1 F2 : Multiset γ}
    (h : Pack {A, B} {F1, F2}) (hB : ¬ B ≤ F2) (hAB : ¬ A + B ≤ F1) : A ≤ F2 := by
  obtain ⟨Z1, Z2, hZ, h1, h2⟩ := pack_two_inv h
  by_contra hA
  have hZ2 : Z2 = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro m hm
    have : m ∈ ({A, B} : Multiset (Multiset γ)) := by
      rw [hZ]; exact Multiset.mem_add.mpr (Or.inr hm)
    rcases mem_pair2 this with rfl | rfl
    · exact hA ((Multiset.le_sum_of_mem hm).trans h2)
    · exact hB ((Multiset.le_sum_of_mem hm).trans h2)
  rw [hZ2, add_zero] at hZ
  rw [← hZ, sum_pair] at h1
  exact hAB h1

theorem inM_of_le_inM {s : Multiset α} {x : MultisetPartition s} {D D' : Multiset α}
    (h : InM x D') (hle : D ≤ D') (h2 : 2 ≤ D.card) : InM x D := by
  obtain ⟨-, B, hB, hDB⟩ := h
  exact ⟨h2, B, hB, hle.trans hDB⟩

variable {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}

theorem psi_card' {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {D : Multiset α} (h : InM x D) :
    (psiOf Φ D).card = D.card := by
  obtain ⟨e, he⟩ := elem_of_inM h
  exact psi_card hg he

/-- The combinatorial part of the two-block step. -/
theorem pair_cases {P Q R1 R2 : Multiset α} (hPh : P ≤ R1 ∨ P ≤ R2) (hQh : Q ≤ R1 ∨ Q ≤ R2)
    (hR1 : R1 ≤ P ∨ R1 ≤ Q) (hR2 : R2 ≤ P ∨ R2 ≤ Q)
    (hcard : R1.card + R2.card = P.card + Q.card) (hord : ¬ (P ≤ Q ∧ ¬ Q ≤ P)) :
    (R1 = P ∧ R2 = Q) ∨ (R1 = Q ∧ R2 = P) ∨
      (Q ≤ P ∧ Q ≠ P ∧ ((R1 = P ∧ R2 ≤ P ∧ R2.card = Q.card) ∨
        (R2 = P ∧ R1 ≤ P ∧ R1.card = Q.card))) := by
  by_cases hPQ : P ≤ Q
  · have hQP : Q ≤ P := by by_contra h; exact hord ⟨hPQ, h⟩
    have e := le_antisymm hPQ hQP
    subst e
    have hr1 : R1 ≤ P := by rcases hR1 with h | h <;> exact h
    have hr2 : R2 ≤ P := by rcases hR2 with h | h <;> exact h
    have c1 := Multiset.card_le_card hr1
    have c2 := Multiset.card_le_card hr2
    left
    exact ⟨Multiset.eq_of_le_of_card_le hr1 (by omega),
      Multiset.eq_of_le_of_card_le hr2 (by omega)⟩
  · by_cases hQP : Q ≤ P
    · have hne : Q ≠ P := fun h => hPQ (h ▸ le_rfl)
      right; right
      refine ⟨hQP, hne, ?_⟩
      rcases hPh with h | h
      · have hr : R1 ≤ P := by
          rcases hR1 with h' | h'
          · exact h'
          · exact absurd (h.trans h') hPQ
        have e1 := le_antisymm hr h
        have hr2 : R2 ≤ P := by rcases hR2 with h' | h' <;> [exact h'; exact h'.trans hQP]
        left
        refine ⟨e1, hr2, ?_⟩
        rw [e1] at hcard; omega
      · have hr : R2 ≤ P := by
          rcases hR2 with h' | h'
          · exact h'
          · exact absurd (h.trans h') hPQ
        have e2 := le_antisymm hr h
        have hr1 : R1 ≤ P := by rcases hR1 with h' | h' <;> [exact h'; exact h'.trans hQP]
        right
        refine ⟨e2, hr1, ?_⟩
        rw [e2] at hcard; omega
    · have fP : ∀ R, P ≤ R → (R ≤ P ∨ R ≤ Q) → R = P := by
        intro R h h'
        rcases h' with h' | h'
        · exact le_antisymm h' h
        · exact absurd (h.trans h') hPQ
      have fQ : ∀ R, Q ≤ R → (R ≤ P ∨ R ≤ Q) → R = Q := by
        intro R h h'
        rcases h' with h' | h'
        · exact absurd (h.trans h') hQP
        · exact le_antisymm h' h
      rcases hPh with h | h <;> rcases hQh with h' | h'
      · exact absurd ((fP R1 h hR1) ▸ (fQ R1 h' hR1) ▸ le_rfl) hPQ
      · exact Or.inl ⟨fP R1 h hR1, fQ R2 h' hR2⟩
      · exact Or.inr (Or.inl ⟨fQ R1 h' hR1, fP R2 h hR2⟩)
      · exact absurd ((fP R2 h hR2) ▸ (fQ R2 h' hR2) ▸ le_rfl) hPQ

/-- If `P - a = R` for every `a ∈ P`, then `P` is a power of one colour. -/
theorem pure_of_erase_const {P R : Multiset α} {a0 : α} (ha0 : a0 ∈ P)
    (h : ∀ a ∈ P, P.erase a = R) : ∀ b ∈ P, b = a0 := by
  intro b hb
  by_contra hne
  have e := (h b hb).trans (h a0 ha0).symm
  have := congrArg (Multiset.count b) e
  rw [Multiset.count_erase_self, Multiset.count_erase_of_ne hne] at this
  have := Multiset.count_pos.mpr hb
  omega

end additivity

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section step

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}

/-- The strictly comparable case `Q < P` of the two-block step. -/
theorem strict_case {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {P Q Rk : Multiset α}
    (hQP : Q ≤ P) (hne : Q ≠ P) (hRk : Rk ≤ P) (hcard : Rk.card = Q.card) (hQ2 : 2 ≤ Q.card)
    (hPQ : InM x (P + Q)) (hRkM : InM x Rk)
    (IH : ∀ a ∈ P, ∀ v : Set.Iic x, nonunit v.1.blocks = {P.erase a, Q} →
      nonunit (Φ v).1.blocks = {psiOf Φ (P.erase a), psiOf Φ Q})
    (v : Set.Iic x) (hv : nonunit v.1.blocks = {P, Q})
    (hT : nonunit (Φ v).1.blocks = {psiOf Φ P, psiOf Φ Rk}) : Rk = Q := by
  by_contra hRQ
  have hPlt : Q.card < P.card := Multiset.card_lt_card (lt_of_le_of_ne hQP hne)
  have hPM : InM x P := inM_of_le_inM hPQ (Multiset.le_add_right P Q) (by omega)
  have hQM : InM x Q := inM_of_le_inM hPQ (Multiset.le_add_left Q P) hQ2
  have key : ∀ a ∈ P, P.erase a = Rk := by
    intro a ha
    have hcE : (P.erase a).card = P.card - 1 := Multiset.card_erase_of_mem ha
    have hEM : InM x (P.erase a) := inM_of_le_inM hPM (Multiset.erase_le a P) (by omega)
    obtain ⟨va, hva, hnva⟩ := exists_below_of v {P.erase a, Q}
      (by intro E hE; rcases mem_pair2 hE with rfl | rfl <;> omega)
      (by rw [hv]; exact pack_pair' (Multiset.erase_le a P) le_rfl)
    have h1 := (iic_le_iff _ _).mp (Φ.monotone hva)
    rw [IH a ha va hnva, hT] at h1
    have hB : ¬ psiOf Φ Q ≤ psiOf Φ Rk := by
      rw [psi_le_iff hg hQM hRkM]
      intro h; exact hRQ (Multiset.eq_of_le_of_card_le h (by omega)).symm
    have hAB : ¬ psiOf Φ (P.erase a) + psiOf Φ Q ≤ psiOf Φ P := by
      intro h; have := Multiset.card_le_card h
      rw [Multiset.card_add, psi_card' hg hEM, psi_card' hg hQM, psi_card' hg hPM] at this; omega
    have h2 := pack_pair_split h1 hB hAB
    rw [psi_le_iff hg hEM hRkM] at h2
    exact Multiset.eq_of_le_of_card_le h2 (by omega)
  obtain ⟨a0, ha0Q⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.card)
  have ha0 : a0 ∈ P := Multiset.mem_of_le hQP ha0Q
  have hpure := pure_of_erase_const ha0 key
  apply hRQ
  rw [Multiset.eq_replicate.mpr ⟨rfl, fun b hb => hpure b (Multiset.mem_of_le hRk hb)⟩,
    Multiset.eq_replicate.mpr ⟨rfl, fun b hb => hpure b (Multiset.mem_of_le hQP hb)⟩, hcard]

/-- **The two-block step.** For a good `Φ` and `P + Q ∈ M(x)`: `Φ⟨P, Q⟩ = ⟨ψ P, ψ Q⟩` and
`ψ (P + Q) = ψ P + ψ Q`, given the same for smaller pairs. -/
theorem add_step {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {P Q : Multiset α}
    (hP2 : 2 ≤ P.card) (hQ2 : 2 ≤ Q.card) (hPQ : InM x (P + Q)) (hord : ¬ (P ≤ Q ∧ ¬ Q ≤ P))
    (IH : ∀ P' Q' : Multiset α, P'.card + Q'.card < P.card + Q.card → 2 ≤ P'.card →
      2 ≤ Q'.card → InM x (P' + Q') → ∀ v : Set.Iic x, nonunit v.1.blocks = {P', Q'} →
        nonunit (Φ v).1.blocks = {psiOf Φ P', psiOf Φ Q'})
    (v : Set.Iic x) (hv : nonunit v.1.blocks = {P, Q}) :
    nonunit (Φ v).1.blocks = {psiOf Φ P, psiOf Φ Q} ∧
      psiOf Φ (P + Q) = psiOf Φ P + psiOf Φ Q := by
  have hPM : InM x P := inM_of_le_inM hPQ (Multiset.le_add_right P Q) hP2
  have hQM : InM x Q := inM_of_le_inM hPQ (Multiset.le_add_left Q P) hQ2
  obtain ⟨u, hu⟩ := elem_of_inM hPQ
  have hvu : v ≤ u := by
    rw [iic_le_iff, hv, hu, pack_singleton_iff, sum_pair]
  have hrv := rk_of_nonunit v.1 hv
  have hru := rk_single hu
  rw [sum_pair] at hrv
  simp [Multiset.insert_eq_cons] at hrv
  rw [Multiset.card_add] at hru
  have hrk : rk (Φ u).1 = rk (Φ v).1 + 1 := by
    rw [rk_iso_iic, rk_iso_iic, hru, hrv]; omega
  have hvs : ¬ IsSimple v.1 := by unfold IsSimple; rw [hv]; simp [Multiset.insert_eq_cons]
  have hmul : IsMulti (Φ v).1 := by
    rcases simple_or_multi (p := (Φ v).1) (by rw [rk_iso_iic, hrv]; omega) with h | h
    · exact absurd ((hg v).mpr h) hvs
    · exact h
  obtain ⟨T1, T2, hT, hsum⟩ := cover_split (show (Φ v).1 ≤ (Φ u).1 from Φ.monotone hvu)
    (psi_spec hg hu) hrk hmul
  have hTm : ∀ T ∈ nonunit (Φ v).1.blocks, InM y T := fun T hT' => inM_of_le (Φ v).2 hT'
  have below : ∀ T ∈ nonunit (Φ v).1.blocks,
      psiOf Φ.symm T ≤ P ∨ psiOf Φ.symm T ≤ Q := by
    intro T hT'
    obtain ⟨f, hf, hnf⟩ := exists_below_of (Φ v) {T}
      (by simpa using two_le_of_nonunit _ T hT') (pack_single_iff.mpr ⟨T, hT', le_rfl⟩)
    have hfv : Φ.symm f ≤ v := (Φ.symm_apply_le).mpr hf
    have h1 := (iic_le_iff _ _).mp hfv
    rw [psi_spec (good_symm hg) hnf, hv] at h1
    obtain ⟨F, hF, hle⟩ := pack_single_iff.mp h1
    rcases mem_pair2 hF with rfl | rfl
    · exact Or.inl hle
    · exact Or.inr hle
  have m1 : T1 ∈ nonunit (Φ v).1.blocks := by rw [hT]; simp [Multiset.insert_eq_cons]
  have m2 : T2 ∈ nonunit (Φ v).1.blocks := by rw [hT]; simp [Multiset.insert_eq_cons]
  obtain ⟨R1, hR1M, e1, hR1b⟩ : ∃ R, InM x R ∧ psiOf Φ R = T1 ∧ (R ≤ P ∨ R ≤ Q) :=
    ⟨_, psi_inM (good_symm hg) (hTm T1 m1), psi_phi hg (hTm T1 m1), below T1 m1⟩
  obtain ⟨R2, hR2M, e2, hR2b⟩ : ∃ R, InM x R ∧ psiOf Φ R = T2 ∧ (R ≤ P ∨ R ≤ Q) :=
    ⟨_, psi_inM (good_symm hg) (hTm T2 m2), psi_phi hg (hTm T2 m2), below T2 m2⟩
  have host : ∀ D, InM x D → D ∈ ({P, Q} : Multiset (Multiset α)) → D ≤ R1 ∨ D ≤ R2 := by
    intro D hD hmem
    obtain ⟨e, he⟩ := elem_of_inM hD
    have hev : e ≤ v := by
      rw [iic_le_iff, he, hv]; exact pack_single_iff.mpr ⟨D, hmem, le_rfl⟩
    have h1 := (iic_le_iff _ _).mp (Φ.monotone hev)
    rw [psi_spec hg he, hT] at h1
    obtain ⟨F, hF, hle⟩ := pack_single_iff.mp h1
    rcases mem_pair2 hF with rfl | rfl
    · left; rw [← e1, psi_le_iff hg hD hR1M] at hle; exact hle
    · right; rw [← e2, psi_le_iff hg hD hR2M] at hle; exact hle
  have hc : R1.card + R2.card = P.card + Q.card := by
    have := congrArg Multiset.card hsum
    rw [Multiset.card_add, psi_card' hg hPQ, Multiset.card_add, ← e1, ← e2, psi_card' hg hR1M,
      psi_card' hg hR2M] at this
    exact this
  have hPh := host P hPM (by simp [Multiset.insert_eq_cons])
  have hQh := host Q hQM (by simp [Multiset.insert_eq_cons])
  have hfin : (R1 = P ∧ R2 = Q) ∨ (R1 = Q ∧ R2 = P) := by
    rcases pair_cases hPh hQh hR1b hR2b hc hord with h | h | ⟨hQP, hne, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · have hPlt : Q.card < P.card := Multiset.card_lt_card (lt_of_le_of_ne hQP hne)
      have IH' : ∀ a ∈ P, ∀ v : Set.Iic x, nonunit v.1.blocks = {P.erase a, Q} →
          nonunit (Φ v).1.blocks = {psiOf Φ (P.erase a), psiOf Φ Q} := by
        intro a ha va hva
        have hcE : (P.erase a).card = P.card - 1 := Multiset.card_erase_of_mem ha
        exact IH (P.erase a) Q (by omega) (by omega) hQ2
          (inM_of_le_inM hPQ (add_le_add_left (Multiset.erase_le a P) Q) (by
            rw [Multiset.card_add]; omega)) va hva
      rcases h with ⟨h1, hr2, hc2⟩ | ⟨h2, hr1, hc1⟩
      · refine Or.inl ⟨h1, strict_case hg hQP hne hr2 hc2 hQ2 hPQ hR2M IH' v hv ?_⟩
        rw [hT, ← e1, ← e2, h1]
      · refine Or.inr ⟨strict_case hg hQP hne hr1 hc1 hQ2 hPQ hR1M IH' v hv ?_, h2⟩
        rw [hT, ← e1, ← e2, h2, Multiset.pair_comm]
  rcases hfin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [hT, ← e1, ← e2, h1, h2], by rw [← hsum, ← e1, ← e2, h1, h2]⟩
  · exact ⟨by rw [hT, ← e1, ← e2, h1, h2, Multiset.pair_comm],
      by rw [← hsum, ← e1, ← e2, h1, h2, add_comm]⟩

/-- **Additivity of `ψ`** (two blocks), by strong induction on `|P| + |Q|`. -/
theorem add_main {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) : ∀ (n : ℕ) (P Q : Multiset α),
    P.card + Q.card = n → 2 ≤ P.card → 2 ≤ Q.card → InM x (P + Q) →
    ∀ v : Set.Iic x, nonunit v.1.blocks = {P, Q} →
      nonunit (Φ v).1.blocks = {psiOf Φ P, psiOf Φ Q} ∧
        psiOf Φ (P + Q) = psiOf Φ P + psiOf Φ Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q hn hP2 hQ2 hPQ v hv
  have IH : ∀ P' Q' : Multiset α, P'.card + Q'.card < P.card + Q.card → 2 ≤ P'.card →
      2 ≤ Q'.card → InM x (P' + Q') → ∀ v : Set.Iic x, nonunit v.1.blocks = {P', Q'} →
        nonunit (Φ v).1.blocks = {psiOf Φ P', psiOf Φ Q'} :=
    fun P' Q' hlt h1 h2 h3 v' hv' => (ih _ (by omega) P' Q' rfl h1 h2 h3 v' hv').1
  by_cases hsw : P ≤ Q ∧ ¬ Q ≤ P
  · have hord' : ¬ (Q ≤ P ∧ ¬ P ≤ Q) := fun h => hsw.2 h.1
    have IH' : ∀ P' Q' : Multiset α, P'.card + Q'.card < Q.card + P.card → 2 ≤ P'.card →
        2 ≤ Q'.card → InM x (P' + Q') → ∀ v : Set.Iic x, nonunit v.1.blocks = {P', Q'} →
          nonunit (Φ v).1.blocks = {psiOf Φ P', psiOf Φ Q'} :=
      fun P' Q' hlt => IH P' Q' (by omega)
    have := add_step hg hQ2 hP2 (by rwa [add_comm]) hord' IH' v (by rw [hv, Multiset.pair_comm])
    exact ⟨by rw [this.1, Multiset.pair_comm], by rw [add_comm, this.2, add_comm]⟩
  · exact add_step hg hP2 hQ2 hPQ hsw IH v hv

end step

end OMA.S_oeis_a369713

namespace OMA.S_oeis_a369713

set_option Elab.async false

section lemmaS

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {s : Multiset α} {t : Multiset β} {x : MultisetPartition s} {y : MultisetPartition t}

theorem good_iff_noBad (Φ : Set.Iic x ≃o Set.Iic y) : Good Φ ↔ ∀ e, ¬ IsBad Φ e := by
  unfold Good IsBad
  simp only [not_not]

theorem two_le_sum_card {G : Multiset (Multiset α)} (hG0 : G ≠ 0) (hG : ∀ D ∈ G, 2 ≤ D.card) :
    2 ≤ G.sum.card := by
  have := two_mul_card_le_sum hG
  have := Multiset.card_pos.mpr hG0
  omega

/-- `ψ` is additive on families in `M(x)` whose sum is in `M(x)`. -/
theorem sum_hom {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) (G : Multiset (Multiset α))
    (hG0 : G ≠ 0) (hG : ∀ D ∈ G, 2 ≤ D.card) (hS : InM x G.sum) :
    (G.map (psiOf Φ)).sum = psiOf Φ G.sum := by
  induction G using Multiset.induction_on with
  | empty => exact absurd rfl hG0
  | cons D G ih =>
    by_cases h0 : G = 0
    · subst h0; simp
    · have hG' : ∀ E ∈ G, 2 ≤ E.card := fun E hE => hG E (Multiset.mem_cons_of_mem hE)
      have hD2 := hG D (Multiset.mem_cons_self D G)
      have hS2 := two_le_sum_card h0 hG'
      rw [Multiset.sum_cons] at hS
      have hGM : InM x G.sum := inM_of_le_inM hS (Multiset.le_add_left _ _) hS2
      obtain ⟨-, B, hB, hle⟩ := (inM_iff x _).mp hS
      obtain ⟨v, hv⟩ := exists_below {D, G.sum}
        (by intro E hE; rcases mem_pair2 hE with rfl | rfl <;> assumption)
        (pack_into_member hB (by rw [sum_pair]; exact hle))
      have hadd := (add_main hg _ D G.sum rfl hD2 hS2 hS v hv).2
      rw [Multiset.map_cons, Multiset.sum_cons, ih h0 hG' hGM, Multiset.sum_cons, hadd]

theorem condA_fwd {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {T : Multiset α} (hT : InM x T)
    (G : Multiset (Multiset α)) (hG : ∀ D ∈ G, InM x D) (h : G.sum ≤ T) :
    (G.map (psiOf Φ)).sum ≤ psiOf Φ T := by
  by_cases h0 : G = 0
  · subst h0; simp
  · have hG2 : ∀ D ∈ G, 2 ≤ D.card := fun D hD => (hG D hD).1
    have hS : InM x G.sum := inM_of_le_inM hT h (two_le_sum_card h0 hG2)
    rw [sum_hom hg G h0 hG2 hS]
    exact (psi_le_iff hg hS hT).mpr h

/-- **Condition (a)** for the map `ψ` of a good isomorphism. -/
theorem condA {Φ : Set.Iic x ≃o Set.Iic y} (hg : Good Φ) {T : Multiset α} (hT : InM x T)
    (G : Multiset (Multiset α)) (hG : ∀ D ∈ G, InM x D) :
    G.sum ≤ T ↔ (G.map (psiOf Φ)).sum ≤ psiOf Φ T := by
  refine ⟨condA_fwd hg hT G hG, fun h => ?_⟩
  have := condA_fwd (good_symm hg) (psi_inM hg hT) (G.map (psiOf Φ))
    (fun E hE => by
      obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hE
      exact psi_inM hg (hG D hD)) h
  rw [Multiset.map_map, phi_psi hg hT] at this
  have e : G.map (psiOf Φ.symm ∘ psiOf Φ) = G := by
    conv_rhs => rw [← Multiset.map_id G]
    exact Multiset.map_congr rfl (fun D hD => phi_psi hg (hG D hD))
  rwa [e] at this

/-- **Lemma 6.11 (Lemma S).** For arbitrary `x`, `y` (not necessarily in normal form, any colour
types), a good isomorphism `Φ : [0̂,x] ≅ [0̂,y]` is induced by a gluing `ψ` (with inverse `φ`):
`Φ` acts on the non-unit blocks of every element by `ψ`. -/
theorem lemmaS (Φ : Set.Iic x ≃o Set.Iic y) (hg : Good Φ) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
        ∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ := by
  set ψ := psiOf Φ with hψdef
  set φ := psiOf Φ.symm with hφdef
  have hBM : ∀ B ∈ nonunit x.blocks, InM x B := fun B hB => inM_of_le le_rfl hB
  -- the image `x* = ψ(x̄)`
  set Ns := (nonunit x.blocks).map ψ with hNs
  have hNs2 : ∀ E ∈ Ns, 2 ≤ E.card := by
    intro E hE
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hE
    rw [psi_card' hg (hBM B hB)]; exact (hBM B hB).1
  set xs := ofNonunit Ns.sum Ns hNs2 le_rfl with hxs
  have hnxs : nonunit xs.blocks = Ns := nonunit_ofNonunit _ _ _ _
  have inMxs : ∀ E, InM xs E → InM y E := by
    intro E hE
    rw [inM_iff, hnxs] at hE
    obtain ⟨h2, F, hF, hEF⟩ := hE
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hF
    exact inM_of_le_inM (psi_inM hg (hBM B hB)) hEF h2
  have hψ : ∀ D, InM x D → InM xs (ψ D) := by
    intro D hD
    obtain ⟨h2, B, hB, hDB⟩ := (inM_iff x D).mp hD
    rw [inM_iff, hnxs]
    refine ⟨by rw [psi_card' hg hD]; exact h2, ψ B, Multiset.mem_map_of_mem _ hB, ?_⟩
    exact (psi_le_iff hg hD (hBM B hB)).mpr hDB
  have hφ : ∀ E, InM xs E → InM x (φ E) := fun E hE => psi_inM (good_symm hg) (inMxs E hE)
  have hφψ : ∀ D, InM x D → φ (ψ D) = D := fun D hD => phi_psi hg hD
  have hψφ : ∀ E, InM xs E → ψ (φ E) = E := fun E hE => psi_phi hg (inMxs E hE)
  have ha : ∀ T, InM x T → ∀ G : Multiset (Multiset α), (∀ D ∈ G, InM x D) →
      (G.sum ≤ T ↔ (G.map ψ).sum ≤ ψ T) := fun T hT G hG => condA hg hT G hG
  obtain ⟨Ψ, hΨ⟩ := theoremI x xs ψ φ hψ hφ hφψ hψφ ha hnxs.symm
  let Θ : Set.Iic xs ≃o Set.Iic y := Ψ.symm.trans Φ
  have h1 : ∀ z : Set.Iic xs, IsSimple z.1 → nonunit (Θ z).1.blocks = nonunit z.1.blocks := by
    intro z hz
    obtain ⟨E, hE⟩ := Multiset.card_eq_one.mp hz
    have hw := hΨ (Ψ.symm z)
    rw [OrderIso.apply_symm_apply, hE] at hw
    obtain ⟨D, hD, hDE⟩ := Multiset.map_eq_singleton.mp hw.symm
    show nonunit (Φ (Ψ.symm z)).1.blocks = _
    rw [psi_spec hg hD, hE, ← hDE]
  have h2 : ∀ z : Set.Iic y, IsSimple z.1 →
      nonunit (Θ.symm z).1.blocks = nonunit z.1.blocks := by
    intro z hz
    have hs : IsSimple (Φ.symm z).1 := (good_symm hg z).mp hz
    obtain ⟨D, hD⟩ := Multiset.card_eq_one.mp hs
    have e := psi_spec hg hD
    rw [OrderIso.apply_symm_apply] at e
    show nonunit (Ψ (Φ.symm z)).1.blocks = _
    rw [hΨ, hD, e, Multiset.map_singleton]
  obtain ⟨hall, hxy⟩ := iic_iso_nonunit_eq Θ h1 h2
  have hact : ∀ z, nonunit (Φ z).1.blocks = (nonunit z.1.blocks).map ψ := by
    intro z
    have := hall (Ψ z)
    have e : Θ (Ψ z) = Φ z := by simp [Θ]
    rw [e, hΨ] at this
    exact this
  refine ⟨ψ, φ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hact⟩
  · intro D hD
    exact (inM_iff y _).mp (psi_inM hg ((inM_iff x D).mpr hD))
  · intro E hE
    exact (inM_iff x _).mp (psi_inM (good_symm hg) ((inM_iff y E).mpr hE))
  · intro D hD; exact hφψ D ((inM_iff x D).mpr hD)
  · intro E hE; exact psi_phi hg ((inM_iff y E).mpr hE)
  · intro T hT G hG
    exact ha T ((inM_iff x T).mpr hT) G (fun D hD => (inM_iff x D).mpr (hG D hD))
  · rw [← hxy, hnxs]

/-- **Converse of Lemma S** (the direction `⇐` of the main theorem): a gluing from `x̄` to `ȳ`
induces an isomorphism `[0̂,x] ≅ [0̂,y]` acting on non-unit blocks by `ψ` (Theorem I). -/
theorem iso_of_gluing {ψ : Multiset α → Multiset β} {φ : Multiset β → Multiset α}
    (hgl : Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ) :
    ∃ Θ : Set.Iic x ≃o Set.Iic y, ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgl
  exact theoremI x y ψ φ
    (fun D hD => (inM_iff y _).mpr (h1 D ((inM_iff x D).mp hD)))
    (fun E hE => (inM_iff x _).mpr (h2 E ((inM_iff y E).mp hE)))
    (fun D hD => h3 D ((inM_iff x D).mp hD))
    (fun E hE => h4 E ((inM_iff y E).mp hE))
    (fun T hT G hG => h5 T ((inM_iff x T).mp hT) G (fun D hD => (inM_iff x D).mp (hG D hD)))
    h6

/-- **Gluings in terms of local isomorphisms** (Theorem G): for a bijection `ψ : M(x) → M(y)`
with inverse `φ` mapping `x̄` onto `ȳ`, being a gluing is equivalent to `ψ` inducing
`V_B ≅ V_{ψ B}` on every maximal block of `x` and `φ` inducing `V_B ≅ V_{φ B}` on every maximal
block of `y`. -/
theorem gluing_iff_localIso {ψ : Multiset α → Multiset β} {φ : Multiset β → Multiset α}
    (h1 : ∀ D, InZ (nonunit x.blocks) D → InZ (nonunit y.blocks) (ψ D))
    (h2 : ∀ E, InZ (nonunit y.blocks) E → InZ (nonunit x.blocks) (φ E))
    (h3 : ∀ D, InZ (nonunit x.blocks) D → φ (ψ D) = D)
    (h4 : ∀ E, InZ (nonunit y.blocks) E → ψ (φ E) = E)
    (hb : (nonunit x.blocks).map ψ = nonunit y.blocks) :
    Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ↔
      ((∀ B, IsMaxBlock x B → 2 ≤ B.card → LocalIso ψ B) ∧
        (∀ B, IsMaxBlock y B → 2 ≤ B.card → LocalIso φ B)) := by
  have hG := theoremG x y ψ φ
    (fun D hD => (inM_iff y _).mpr (h1 D ((inM_iff x D).mp hD)))
    (fun E hE => (inM_iff x _).mpr (h2 E ((inM_iff y E).mp hE)))
    (fun D hD => h3 D ((inM_iff x D).mp hD))
    (fun E hE => h4 E ((inM_iff y E).mp hE))
  constructor
  · rintro ⟨-, -, -, -, h5, -⟩
    exact hG.mp (fun T hT G hG' =>
      h5 T ((inM_iff x T).mp hT) G (fun D hD => (inM_iff x D).mp (hG' D hD)))
  · intro hl
    refine ⟨h1, h2, h3, h4, fun T hT G hG' => ?_, hb⟩
    exact hG.mpr hl T ((inM_iff x T).mpr hT) G (fun D hD => (inM_iff x D).mpr (hG' D hD))

end lemmaS

end OMA.S_oeis_a369713

/-! ### Proposed final statement of the main theorem (not stated as a theorem here)

```
theorem mainTheorem {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α}
    {t : Multiset β} (x : MultisetPartition s) (y : MultisetPartition t) :
    Nonempty (Set.Iic x ≃o Set.Iic y) ↔
      ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α),
        Gluing (normalForm (nonunit x.blocks)) (normalForm (nonunit y.blocks)) ψ φ
```

The colour types `α`, `β` and the multisets `s`, `t` are arbitrary. Direction `⇐`: realise
`normalForm (nonunit x.blocks)` as the non-unit blocks of some `x'` (`[0̂,x] ≅ [0̂,x']` by the
normal-form section) and apply `iso_of_gluing`. Direction `⇒`: Theorems A and B, Lemma 6.13
(composition with automorphisms of the nine small components) and `lemmaS`.
-/

#print axioms OMA.S_oeis_a369713.inM_iff
#print axioms OMA.S_oeis_a369713.psi_spec
#print axioms OMA.S_oeis_a369713.cover_split
#print axioms OMA.S_oeis_a369713.add_step
#print axioms OMA.S_oeis_a369713.add_main
#print axioms OMA.S_oeis_a369713.sum_hom
#print axioms OMA.S_oeis_a369713.condA
#print axioms OMA.S_oeis_a369713.lemmaS
#print axioms OMA.S_oeis_a369713.iso_of_gluing
#print axioms OMA.S_oeis_a369713.gluing_iff_localIso
