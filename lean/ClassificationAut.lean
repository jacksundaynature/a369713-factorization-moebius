import ClassificationStrong2
import ClassificationLocalIso

/-!
# Automorphisms of lower intervals and the atoms (paper 5, open problem 5)

* `gluing_fix_atoms_eq_refl`: a good automorphism of `↓x` (one induced by a gluing, Lemma S)
  that fixes every atom is the identity (any `x`, not necessarily in normal form).
* `aut_eq_of_atoms`: for `x` in normal form without small components of the nine kinds, an
  automorphism of `↓x` is determined by its action on the atoms.
* `aut_decomp_exists`, `aut_decomp_unique`: for `x` in normal form, every automorphism is
  `Ψ ∘ γ` with `Ψ` induced by a gluing and `γ` fixing every atom, uniquely (uniqueness holds for
  any `x`). For existence, the repair of Theorem 1.2 is rerun (`step_gen_a`, a copy of
  `step_gen_s` with one more conclusion): each automorphism in the nine certificates fixes the
  degree-two models (`fix_U5`, ..., checked by `decide`), so each repair factor fixes the atoms.

An atom of `↓x` is an element with exactly one non-unit block, of degree two.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section autAtoms

variable {α : Type*} [DecidableEq α]

/-- `z` is an atom of `↓x`: one non-unit block, of degree two. -/
def IsAtomZ {s : Multiset α} (z : MultisetPartition s) : Prop :=
  ∃ D, nonunit z.blocks = {D} ∧ D.card = 2

theorem pair_eq_pair {a b c d : α} (h : (a ::ₘ b ::ₘ 0 : Multiset α) = c ::ₘ d ::ₘ 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases Multiset.cons_eq_cons.mp h with ⟨h1, h2⟩ | ⟨h1, cs, h2, h3⟩
  · left
    exact ⟨h1, (Multiset.cons_inj_left _).mp h2⟩
  · right
    have hc : cs = 0 := by
      have := congrArg Multiset.card h2
      simp at this
      exact this
    subst hc
    exact ⟨((Multiset.cons_inj_left _).mp h3).symm, (Multiset.cons_inj_left _).mp h2⟩

/-- A colour map fixing every degree-two divisor of `B` (`|B| ≥ 3`) fixes every colour of `B`. -/
theorem colour_id_of_fix_pairs {B : Multiset α} (σ : α → α) (h3 : 3 ≤ B.card)
    (hfix : ∀ E, E ≤ B → E.card = 2 → E.map σ = E) : ∀ c ∈ B, σ c = c := by
  intro c hc
  have hc1 := Multiset.card_erase_add_one hc
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (B.erase c).card)
  have hd1 := Multiset.card_erase_add_one hd
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by omega : 0 < ((B.erase c).erase d).card)
  have hB : B = c ::ₘ d ::ₘ e ::ₘ ((B.erase c).erase d).erase e := by
    rw [Multiset.cons_erase he, Multiset.cons_erase hd, Multiset.cons_erase hc]
  set R := ((B.erase c).erase d).erase e
  have l1 : c ::ₘ d ::ₘ 0 ≤ B := by
    rw [hB]; exact Multiset.cons_le_cons c (Multiset.cons_le_cons d (Multiset.zero_le _))
  have l2 : c ::ₘ e ::ₘ 0 ≤ B := by
    rw [hB]
    exact Multiset.cons_le_cons c
      ((Multiset.cons_le_cons e (Multiset.zero_le R)).trans (Multiset.le_cons_self _ d))
  have l3 : d ::ₘ e ::ₘ 0 ≤ B := by
    rw [hB]
    exact (Multiset.cons_le_cons d (Multiset.cons_le_cons e (Multiset.zero_le R))).trans
      (Multiset.le_cons_self _ c)
  have p1 := pair_eq_pair (by simpa using hfix _ l1 (by simp))
  have p2 := pair_eq_pair (by simpa using hfix _ l2 (by simp))
  have p3 := pair_eq_pair (by simpa using hfix _ l3 (by simp))
  rcases p1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact a1
  rcases p2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact b1
  have hde : d = e := a1.symm.trans b1
  subst hde
  rcases p3 with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rw [a2] at c1; rw [a1, c1]
  · rw [a2] at c1; rw [a1, c1]

/-- **A gluing fixing the atoms is the identity.** For any `x`, a good automorphism of `↓x`
(equivalently, by Lemma S, one induced by a gluing) that fixes every atom is the identity. -/
theorem gluing_fix_atoms_eq_refl {s : Multiset α} {x : MultisetPartition s}
    (Φ : Set.Iic x ≃o Set.Iic x) (hg : Good Φ)
    (hat : ∀ z : Set.Iic x, IsAtomZ z.1 → Φ z = z) : Φ = OrderIso.refl _ := by
  obtain ⟨ψ, φ, hgl, hΨ⟩ := lemmaS Φ hg
  have hgl' := hgl
  obtain ⟨h1, h2, h3, h4, -, hb⟩ := hgl'
  obtain ⟨lx, -⟩ := (gluing_iff_localIso (x := x) (y := x) h1 h2 h3 h4 hb).mp hgl
  have fix2 : ∀ D, InM x D → D.card = 2 → ψ D = D := by
    intro D hD hD2
    obtain ⟨z, hz, hnz⟩ := exists_single_le x hD
    have := hΨ ⟨z, hz⟩
    rw [hat ⟨z, hz⟩ ⟨D, hnz, hD2⟩, hnz, Multiset.map_singleton] at this
    exact (Multiset.singleton_inj.mp this).symm
  have fixall : ∀ D, InM x D → ψ D = D := by
    intro D hD
    obtain ⟨B, hBmax, hDB⟩ := exists_maxBlock x hD
    have hB2 : 2 ≤ B.card := hD.1.trans (Multiset.card_le_card hDB)
    have toM : ∀ E, E ≤ B → 2 ≤ E.card → InM x E := fun E hE hE2 => ⟨hE2, B, hBmax.1, hE⟩
    rcases (by omega : B.card = 2 ∨ 3 ≤ B.card) with hB2' | hB3
    · have : D = B := Multiset.eq_of_le_of_card_le hDB (by have := hD.1; omega)
      rw [this]
      exact fix2 B (toM B le_rfl hB2) hB2'
    · rcases localIso_deg3 ψ (lx B hBmax hB2) hB3 with ⟨σ, -, hσ⟩ |
        ⟨u, v, a, b, -, hab, hBe, hu, -, -⟩
      · have hσid : ∀ c ∈ B, σ c = c := by
          apply colour_id_of_fix_pairs σ hB3
          intro E hE hE2
          rw [← hσ E hE (by omega)]
          exact fix2 E (toM E hE (by omega)) hE2
        rw [hσ D hDB hD.1]
        conv_rhs => rw [← Multiset.map_id D]
        exact Multiset.map_congr rfl (fun c hc => hσid c (Multiset.mem_of_le hDB hc))
      · exfalso
        have huu : ({u, u} : Multiset α) ≤ B := by
          rw [hBe]
          simp only [Multiset.insert_eq_cons]
          exact Multiset.cons_le_cons u (Multiset.cons_le_cons u (Multiset.zero_le _))
        have := fix2 {u, u} (toM _ huu (by simp)) (by simp)
        rw [hu] at this
        simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at this
        rcases pair_eq_pair this with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hab (e1.trans e2.symm)
        · exact hab (e1.trans e2.symm)
  refine DFunLike.ext _ _ (fun z => ?_)
  apply Subtype.ext
  apply eq_of_nonunit_eq
  rw [hΨ z, OrderIso.refl_apply]
  conv_rhs => rw [← Multiset.map_id (nonunit z.1.blocks)]
  exact Multiset.map_congr rfl (fun D hD => fixall D (inM_of_le z.2 hD))

/-- An automorphism given by a gluing is good. -/
theorem good_of_map {s : Multiset α} {x : MultisetPartition s} (Θ : Set.Iic x ≃o Set.Iic x)
    (ψ : Multiset α → Multiset α) (hΘ : ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ) :
    Good Θ := by
  intro z
  unfold IsSimple
  rw [hΘ z, Multiset.card_map]

/-- **Without small components, an automorphism is determined by the atoms.** If `x` is in
normal form and has no component of the nine kinds, two automorphisms of `↓x` that agree on the
atoms are equal. -/
theorem aut_eq_of_atoms {s : Multiset α} {x : MultisetPartition s}
    (hxN : IsNormal (nonunit x.blocks))
    (hno : ∀ K, NineKind K → ¬ SplitOff (nonunit x.blocks) K)
    (Φ Φ' : Set.Iic x ≃o Set.Iic x) (hag : ∀ z : Set.Iic x, IsAtomZ z.1 → Φ z = Φ' z) :
    Φ = Φ' := by
  set Θ := Φ.trans Φ'.symm with hΘdef
  obtain ⟨ψ, φ, Ψ, L, -, hΨ, hΘ, -, hL, -⟩ := theorem12' hxN hxN Θ
  have hL0 : L = [] := by
    cases L with
    | nil => rfl
    | cons p L =>
      exfalso
      obtain ⟨hNK, hSK, -⟩ := hL p (List.mem_cons_self ..)
      exact hno p.1 hNK hSK
  subst hL0
  have hΘΨ : ∀ z, Θ z = Ψ z := fun z => hΘ z
  have hΘmap : ∀ z, nonunit (Θ z).1.blocks = (nonunit z.1.blocks).map ψ := by
    intro z; rw [hΘΨ z]; exact hΨ z
  have hrefl := gluing_fix_atoms_eq_refl Θ (good_of_map Θ ψ hΘmap) (fun z hz => by
    rw [hΘdef, OrderIso.trans_apply, hag z hz, OrderIso.symm_apply_apply])
  refine DFunLike.ext _ _ (fun z => ?_)
  have := congrArg (fun f : Set.Iic x ≃o Set.Iic x => f z) hrefl
  simp only [hΘdef, OrderIso.trans_apply, OrderIso.refl_apply] at this
  calc Φ z = Φ' (Φ'.symm (Φ z)) := (Φ'.apply_symm_apply _).symm
    _ = Φ' z := by rw [this]

end autAtoms



section stepA

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t} {n : ℕ}
  {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
  {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
  {R : Multiset (Multiset α)}
  (hx : nonunit x.blocks = liftM g (KL : Multiset (Multiset (Fin n))) + R)
  (hKR : ∀ A ∈ R, ∀ B ∈ liftM g (KL : Multiset (Multiset (Fin n))), (A ∩ B).card ≤ 1)

include hhg hcomp hx hKR in
theorem step_gen_a {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hfix : ∀ σ ∈ auts, ∀ N ∈ C, N.card = 1 → (∀ D ∈ N, D.card = 2) → applySw σ N = N)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hext : ∀ c ∈ ext, Realized Φ g pairs c → False)
    (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) (liftM g (KL : Multiset (Multiset (Fin n))))) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard ∧
      ActsOn (liftM g (KL : Multiset (Multiset (Fin n)))) α' ∧ (∀ z, α' (α' z) = z) ∧
      ∀ z : Set.Iic x, IsAtomZ z.1 → α' z = z := by
  obtain ⟨σ, hσ, hloc⟩ := local_good hhg hcomp hx hKR hK hxN hyN Φ hext
  obtain ⟨hK1, -, -, -, hK5, -⟩ := hK
  obtain ⟨hσ0, hσC, hσP⟩ := hK5 σ hσ
  set KK := liftM g (KL : Multiset (Multiset (Fin n))) with hKKdef
  have hKK2 : ∀ D ∈ KK, 2 ≤ D.card := fun D hD =>
    two_le_of_nonunit x D (by rw [hx]; exact Multiset.mem_add.mpr (Or.inl hD))
  have hle : KK ≤ x.blocks :=
    (by rw [hx]; exact Multiset.le_add_right _ _ : KK ≤ nonunit x.blocks).trans
      (Multiset.filter_le _ _)
  let xK := ofBlocks KK (ne_zero_of_two_le_all hKK2)
  let xR := ofBlocks (x.blocks - KK)
    (fun D hD => x.blocks_ne_zero D (Multiset.mem_of_le tsub_le_self hD))
  have hxy : x.blocks = xK.blocks + xR.blocks := (add_tsub_cancel_of_le hle).symm
  have hRn : nonunit xR.blocks = R := by
    show (x.blocks - KK).filter (fun D => 2 ≤ D.card) = R
    rw [Multiset.filter_sub, Multiset.filter_eq_self.mpr hKK2]
    show nonunit x.blocks - KK = R
    rw [hx, add_tsub_cancel_left]
  have hXY : ∀ A ∈ xK.blocks, ∀ B ∈ xR.blocks, (A ∩ B).card ≤ 1 := by
    intro A hA B hB
    by_cases hB2 : 2 ≤ B.card
    · have hBR : B ∈ R := by rw [← hRn]; exact Multiset.mem_filter.mpr ⟨hB, hB2⟩
      rw [Multiset.inter_comm]; exact hKR B hBR A hA
    · exact (Multiset.card_le_card Multiset.inter_le_right).trans (by omega)
  let S := splitIso x xK xR hxy hXY
  have hSb : ∀ p, nonunit (S p).1.blocks = nonunit p.1.1.blocks + nonunit p.2.1.blocks := by
    intro p
    show ((p.1.1.blocks + p.2.1.blocks).filter (fun D => 2 ≤ D.card)) = _
    rw [Multiset.filter_add]; rfl
  have hnK : nonunit xK.blocks = KK := nonunit_ofBlocks hKK2
  -- the automorphism `β` of `↓K`
  let F : Multiset (Multiset α) → Multiset (Multiset α) :=
    fun N => liftM g (applySw σ (N.map (Multiset.map h)))
  have hFl : ∀ N₀, F (liftM g N₀) = liftM g (applySw σ N₀) := by
    intro N₀; simp only [F, liftM_unlift hhg]
  have hlift : ∀ N, NM xK N → ∃ N₀ ∈ C, liftM g N₀ = N := by
    rintro N ⟨h2, hp⟩
    rw [hnK] at hp
    exact lift_mem_C hhg hcomp h2 hp
  have hNM : ∀ N₀ ∈ C, NM xK (liftM g N₀) := by
    intro N₀ hN₀
    refine ⟨fun D hD => ?_, by rw [hnK]; exact pack_K_of_lift hN₀ hcomp⟩
    obtain ⟨D₀, hD₀, rfl⟩ := Multiset.mem_map.mp hD
    rw [Multiset.card_map]; exact hK1 N₀ hN₀ D₀ hD₀
  have hF : ∀ N, NM xK N → NM xK (F N) := by
    intro N hN
    obtain ⟨N₀, hN₀, rfl⟩ := hlift N hN
    rw [hFl]; exact hNM _ (hσC N₀ hN₀).1
  have hFF : ∀ N, NM xK N → F (F N) = N := by
    intro N hN
    obtain ⟨N₀, hN₀, rfl⟩ := hlift N hN
    simp only [F, liftM_unlift hhg, (hσC N₀ hN₀).2]
  have hFm : ∀ N N', NM xK N → NM xK N' → Pack N N' → Pack (F N) (F N') := by
    intro N N' hN hN' hp
    obtain ⟨N₀, hN₀, rfl⟩ := hlift N hN
    obtain ⟨N₀', hN₀', rfl⟩ := hlift N' hN'
    rw [hFl, hFl, pack_liftM_iff hhg]
    exact hσP N₀ hN₀ N₀' hN₀' ((pack_liftM_iff hhg).mp hp)
  obtain ⟨β', hβ'⟩ := iic_iso_of_nm xK xK F F hF hF hFF hFF hFm hFm
  let A := S.symm.trans ((prodIsoLeft β').trans S)
  refine ⟨A, ?_⟩
  have hAe : ∀ e, A e = S (β' (S.symm e).1, (S.symm e).2) := fun e => rfl
  have hAsymm : ∀ e, (S.symm (A e)).2 = (S.symm e).2 := by
    intro e; rw [hAe, OrderIso.symm_apply_apply]
  have hcardβ : ∀ a : Set.Iic xK,
      ((nonunit (β' a).1.blocks).card = 0 ↔ (nonunit a.1.blocks).card = 0) := by
    intro a
    obtain ⟨N₀, hN₀, hN⟩ := hlift _ (nm_nonunit a)
    rw [hβ', ← hN, hFl, liftM_card, liftM_card, Multiset.card_eq_zero, Multiset.card_eq_zero]
    constructor
    · intro h0
      rw [← (hσC N₀ hN₀).2, h0, hσ0]
    · intro h0; rw [h0, hσ0]
  -- outside `↓K` the simplicity is unchanged by `A`
  have hout : ∀ e, nonunit (S.symm e).2.1.blocks ≠ 0 → (IsSimple e.1 ↔ IsSimple (A e).1) := by
    intro e hb
    have he : e = S ((S.symm e).1, (S.symm e).2) := (S.apply_symm_apply e).symm
    have hb' := Multiset.card_pos.mpr hb
    have hc := hcardβ (S.symm e).1
    have e1 : (nonunit e.1.blocks).card = (nonunit (S.symm e).1.1.blocks).card +
        (nonunit (S.symm e).2.1.blocks).card := by
      conv_lhs => rw [he]
      rw [hSb, Multiset.card_add]
    have e2 : (nonunit (A e).1.blocks).card = (nonunit (β' (S.symm e).1).1.blocks).card +
        (nonunit (S.symm e).2.1.blocks).card := by
      rw [hAe, hSb, Multiset.card_add]
    unfold IsSimple
    rw [e1, e2]
    omega
  -- inside `↓K` the composite is good
  have hin : ∀ e, nonunit (S.symm e).2.1.blocks = 0 → (IsSimple e.1 ↔ IsSimple (Φ (A e)).1) := by
    intro e hb
    have he : e = S ((S.symm e).1, (S.symm e).2) := (S.apply_symm_apply e).symm
    obtain ⟨N₀, hN₀, hN⟩ := hlift _ (nm_nonunit (S.symm e).1)
    refine hloc N₀ hN₀ e (A e) ?_ ?_
    · rw [he, hSb, hb, add_zero]; exact hN.symm
    · rw [hAe, hSb, hb, add_zero, hβ', ← hN, hFl]
  -- the bad element `e0` lies in `↓K`
  have he0in : nonunit (S.symm e0).2.1.blocks = 0 := by
    have he : e0 = S ((S.symm e0).1, (S.symm e0).2) := (S.apply_symm_apply e0).symm
    apply Multiset.eq_zero_of_forall_notMem
    intro D hD
    have hDe : D ∈ nonunit e0.1.blocks := by
      rw [he, hSb]; exact Multiset.mem_add.mpr (Or.inr hD)
    obtain ⟨B, hB, hDB⟩ := pack_block_le he0K hDe
    have hpR : Pack (nonunit (S.symm e0).2.1.blocks) R := by
      rw [← hRn]; exact (le_iff_pack _ _).mp (S.symm e0).2.2
    obtain ⟨A', hA', hDA⟩ := pack_block_le hpR hD
    have h1 := hKR A' hA' B hB
    have h2 := two_le_of_nonunit _ D hD
    have h3 : D.card ≤ (A' ∩ B).card := Multiset.card_le_card (Multiset.le_inter hDA hDB)
    omega
  -- counting
  have hsub : A '' {e | IsBad (A.trans Φ) e} ⊆ {e | IsBad Φ e} \ {e0} := by
    rintro _ ⟨e, he, rfl⟩
    replace he : IsBad (A.trans Φ) e := he
    have hb : nonunit (S.symm e).2.1.blocks ≠ 0 := by
      intro hb
      exact he (hin e hb)
    refine ⟨?_, ?_⟩
    · show ¬ (IsSimple (A e).1 ↔ IsSimple (Φ (A e)).1)
      rw [← hout e hb]; exact he
    · intro h0
      rw [Set.mem_singleton_iff] at h0
      apply hb
      rw [← hAsymm e, h0]; exact he0in
  have hlt : {e | IsBad (A.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard :=
    calc {e | IsBad (A.trans Φ) e}.ncard
        = (A '' {e | IsBad (A.trans Φ) e}).ncard :=
          (Set.ncard_image_of_injective _ A.injective).symm
      _ ≤ ({e | IsBad Φ e} \ {e0}).ncard := Set.ncard_le_ncard hsub
      _ < {e | IsBad Φ e}.ncard := Set.ncard_sdiff_singleton_lt_of_mem he0
  -- `A` acts on `↓K` only
  have hparts : ∀ z, kPart KK (nonunit z.1.blocks) = nonunit (S.symm z).1.1.blocks ∧
      rPart KK (nonunit z.1.blocks) = nonunit (S.symm z).2.1.blocks := by
    classical
    intro z
    have he : z = S ((S.symm z).1, (S.symm z).2) := (S.apply_symm_apply z).symm
    have hzs : nonunit z.1.blocks = nonunit (S.symm z).1.1.blocks + nonunit (S.symm z).2.1.blocks := by
      conv_lhs => rw [he]
      rw [hSb]
    have hKin : ∀ D ∈ nonunit (S.symm z).1.1.blocks, ∃ B ∈ KK, D ≤ B := by
      intro D hD
      have hp := (le_iff_pack _ _).mp (S.symm z).1.2
      rw [hnK] at hp
      exact pack_block_le hp hD
    have hRin : ∀ D ∈ nonunit (S.symm z).2.1.blocks, ¬ ∃ B ∈ KK, D ≤ B := by
      rintro D hD ⟨B, hB, hDB⟩
      have hpR : Pack (nonunit (S.symm z).2.1.blocks) R := by
        rw [← hRn]; exact (le_iff_pack _ _).mp (S.symm z).2.2
      obtain ⟨A', hA', hDA⟩ := pack_block_le hpR hD
      have h1 := hKR A' hA' B hB
      have h2 := two_le_of_nonunit _ D hD
      have h3 : D.card ≤ (A' ∩ B).card := Multiset.card_le_card (Multiset.le_inter hDA hDB)
      omega
    unfold kPart rPart
    rw [hzs, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr hKin,
      Multiset.filter_eq_nil.mpr (fun D hD h => hRin D hD h),
      Multiset.filter_eq_nil.mpr (fun D hD h => h (hKin D hD)),
      Multiset.filter_eq_self.mpr hRin]
    simp
  have hacts : ActsOn KK A := by
    refine ⟨F, fun N h2 hp => ?_, fun z => ?_⟩
    · have := hF N ⟨h2, by rw [hnK]; exact hp⟩
      have h3 := this.2
      rw [hnK] at h3
      exact ⟨this.1, h3⟩
    · obtain ⟨h1, h2⟩ := hparts z
      rw [h1, h2, hAe, hSb, hβ']
  have hinv : ∀ z, A (A z) = z := by
    intro z
    have hbb : β' (β' (S.symm z).1) = (S.symm z).1 :=
      iic_eq_of_nonunit (by rw [hβ', hβ', hFF _ (nm_nonunit _)])
    rw [hAe (A z), hAe z, OrderIso.symm_apply_apply]
    show S (β' (β' (S.symm z).1), (S.symm z).2) = z
    rw [hbb, S.apply_symm_apply]
  -- `A` fixes the atoms: the certificate's automorphisms fix the degree-two monomials
  have hatom : ∀ z : Set.Iic x, IsAtomZ z.1 → A z = z := by
    rintro z ⟨D, hzD, hD2⟩
    apply Subtype.ext
    apply eq_of_nonunit_eq
    have he : z = S ((S.symm z).1, (S.symm z).2) := (S.apply_symm_apply z).symm
    have hzs : nonunit z.1.blocks =
        nonunit (S.symm z).1.1.blocks + nonunit (S.symm z).2.1.blocks := by
      conv_lhs => rw [he]
      rw [hSb]
    obtain ⟨N₀, hN₀, hN⟩ := hlift _ (nm_nonunit (S.symm z).1)
    have hfx : applySw σ N₀ = N₀ := by
      have hk : nonunit (S.symm z).1.1.blocks ≤ {D} := by
        rw [← hzD, hzs]; exact Multiset.le_add_right _ _
      rcases Multiset.le_singleton.mp hk with h0 | h1
      · have h00 : N₀ = 0 := by
          rw [← Multiset.card_eq_zero, ← liftM_card g N₀, hN, h0]; rfl
        rw [h00, hσ0]
      · apply hfix σ hσ N₀ hN₀
        · rw [← liftM_card g N₀, hN, h1]; rfl
        · intro D₀ hD₀
          have hm : D₀.map g ∈ liftM g N₀ := Multiset.mem_map_of_mem _ hD₀
          rw [hN, h1, Multiset.mem_singleton] at hm
          rw [← Multiset.card_map g D₀, hm, hD2]
    rw [hAe, hSb, hβ', ← hN, hFl, hfx, hN]
    exact hzs.symm
  exact ⟨hlt, hacts, hinv, hatom⟩

end stepA

/-! ### The certificates' automorphisms fix the atoms -/

theorem fix_U5 : ∀ σ ∈ AU5, ∀ N ∈ CU5, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_U3U2 : ∀ σ ∈ AU3U2, ∀ N ∈ CU3U2, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_U3U3 : ∀ σ ∈ AU3U3, ∀ N ∈ CU3U3, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_U4U2 : ∀ σ ∈ AU4U2, ∀ N ∈ CU4U2, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_UUVU : ∀ σ ∈ AUUVU, ∀ N ∈ CUUVU, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_UUVUV : ∀ σ ∈ AUUVUV, ∀ N ∈ CUUVUV, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_UUVUVV : ∀ σ ∈ AUUVUVV, ∀ N ∈ CUUVUVV, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_UUVUUW : ∀ σ ∈ AUUVUUW, ∀ N ∈ CUUVUUW, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

theorem fix_UUVUUV : ∀ σ ∈ AUUVUUV, ∀ N ∈ CUUVUUV, N.card = 1 → (∀ D ∈ N, D.card = 2) →
    applySw σ N = N := by decide +kernel

section kindsA

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t}

theorem step_of_data_a {n : ℕ} {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
    {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
    {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))} {ext : List (List Bool)}
    (hK : KindOK C pairs auts ext)
    (hfix : ∀ σ ∈ auts, ∀ N ∈ C, N.card = 1 → (∀ D ∈ N, D.card = 2) → applySw σ N = N)
    {K : Multiset (Multiset α)}
    (hKeq : liftM g (KL : Multiset (Multiset (Fin n))) = K)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hSK : SplitOff (nonunit x.blocks) K)
    (hext : ∀ c ∈ ext, Realized Φ g pairs c → False)
    (e0 : Set.Iic x) (he0 : IsBad Φ e0) (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard ∧ ActsOn K α' ∧
        (∀ z, α' (α' z) = z) ∧ ∀ z : Set.Iic x, IsAtomZ z.1 → α' z = z := by
  subst hKeq
  obtain ⟨R, hx, hKR⟩ := hSK
  exact step_gen_a hhg hcomp hx hKR hK hfix hxN hyN Φ hext e0 he0 he0K

/-- The repair step of `step_kind_s`, with the extra information that the automorphism used
fixes every atom. -/
theorem step_kind_a (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {K : Multiset (Multiset α)} (hNK : NineKind K)
    (hSK : SplitOff (nonunit x.blocks) K) (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard ∧ ActsOn K α' ∧
        (∀ z, α' (α' z) = z) ∧ ∀ z : Set.Iic x, IsAtomZ z.1 → α' z = z := by
  rcases hNK with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩ |
    ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, w, huv, huw, hvw, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact step_of_data_a (h1_g1 u) comp_U5 kindOK_U5 fix_U5 (by simp [liftM, KU5, g1] <;> rfl)
      hxN hyN Φ hSK (by simp [EU5]) e0 he0 he0K
  · exact step_of_data_a (h1_g1 u) comp_U3U2 kindOK_U3U2 fix_U3U2
      (by simp [liftM, KU3U2, g1] <;> rfl) hxN hyN Φ hSK (by simp [EU3U2]) e0 he0 he0K
  · exact step_of_data_a (h1_g1 u) comp_U3U3 kindOK_U3U3 fix_U3U3
      (by simp [liftM, KU3U3, g1] <;> rfl) hxN hyN Φ hSK (by simp [EU3U3]) e0 he0 he0K
  · have ⟨R, hx, _⟩ := hSK
    exact step_of_data_a (h1_g1 u) comp_U4U2 kindOK_U4U2 fix_U4U2
      (by simp [liftM, KU4U2, g1] <;> rfl) hxN hyN Φ hSK (ext_U4U2 hxN hyN Φ hx) e0 he0 he0K
  · exact step_of_data_a (h2_g2 huv) comp_UUVU kindOK_UUVU fix_UUVU
      (by simp [liftM, KUUVU, g2] <;> rfl) hxN hyN Φ hSK (by simp [EUUVU]) e0 he0 he0K
  · exact step_of_data_a (h2_g2 huv) comp_UUVUV kindOK_UUVUV fix_UUVUV
      (by simp [liftM, KUUVUV, g2] <;> rfl) hxN hyN Φ hSK (by simp [EUUVUV]) e0 he0 he0K
  · exact step_of_data_a (h2_g2 huv) comp_UUVUVV kindOK_UUVUVV fix_UUVUVV
      (by simp [liftM, KUUVUVV, g2] <;> rfl) hxN hyN Φ hSK (by simp [EUUVUVV]) e0 he0 he0K
  · exact step_of_data_a (h3_g3 huv huw hvw) comp_UUVUUW kindOK_UUVUUW fix_UUVUUW
      (by simp [liftM, KUUVUUW, g3] <;> rfl) hxN hyN Φ hSK (by simp [EUUVUUW]) e0 he0 he0K
  · exact step_of_data_a (h2_g2 huv) comp_UUVUUV kindOK_UUVUUV fix_UUVUUV
      (by simp [liftM, KUUVUUV, g2] <;> rfl) hxN hyN Φ hSK (by simp [EUUVUUV]) e0 he0 he0K

/-- The repair of `strong_repair`, recording that every factor fixes the atoms. -/
theorem strong_repair_a (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks)) :
    ∀ (m : ℕ) (Φ : Set.Iic x ≃o Set.Iic y), {e | IsBad Φ e}.ncard = m →
      ∃ (αs : List (Set.Iic x ≃o Set.Iic x)) (Ψ : Set.Iic x ≃o Set.Iic y), Good Ψ ∧
        (∀ z, Φ z = Ψ (compL αs z)) ∧ ∀ a ∈ αs, ∀ z : Set.Iic x, IsAtomZ z.1 → a z = z := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Φ hm
    by_cases h0 : ∀ e, ¬ IsBad Φ e
    · exact ⟨[], Φ, (good_iff_noBad Φ).mpr h0, fun z => rfl, by simp⟩
    · simp only [not_forall, not_not] at h0
      obtain ⟨e, he⟩ := h0
      obtain ⟨p, q, k, hepq, -, -, K, hNK, hSK, hpK, hqK⟩ := theoremB hxN hyN Φ e he
      have heK : Pack (nonunit e.1.blocks) K := by
        rcases hepq with rfl | rfl
        · exact hpK
        · exact hqK
      obtain ⟨A, hA, -, hinv, hfixA⟩ := step_kind_a hxN hyN Φ hNK hSK e he heK
      obtain ⟨αs, Ψ, hg, hΦ, hαs⟩ := ih _ (hm ▸ hA) (A.trans Φ) rfl
      refine ⟨A :: αs, Ψ, hg, fun z => ?_, ?_⟩
      · calc Φ z = Φ (A (A z)) := by rw [hinv]
          _ = (A.trans Φ) (A z) := rfl
          _ = Ψ (compL αs (A z)) := hΦ (A z)
          _ = Ψ (compL (A :: αs) z) := rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hfixA
        · exact hαs a ha

omit [DecidableEq β] in
theorem compL_fix_atoms (αs : List (Set.Iic x ≃o Set.Iic x))
    (h : ∀ a ∈ αs, ∀ z : Set.Iic x, IsAtomZ z.1 → a z = z) :
    ∀ z : Set.Iic x, IsAtomZ z.1 → compL αs z = z := by
  induction αs with
  | nil => intro z _; rfl
  | cons a l ih =>
    intro z hz
    show compL l (a z) = z
    rw [h a List.mem_cons_self z hz]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) z hz

theorem good_trans {s' : Multiset α} {x' : MultisetPartition s'} {Φ : Set.Iic x ≃o Set.Iic x'}
    {Φ' : Set.Iic x' ≃o Set.Iic y} (hg : Good Φ) (hg' : Good Φ') : Good (Φ.trans Φ') :=
  fun z => (hg z).trans (hg' (Φ z))

end kindsA

section decomp

variable {α : Type*} [DecidableEq α] {s : Multiset α} {x : MultisetPartition s}

/-- **Decomposition, existence.** For `x` in normal form, every automorphism `Φ` of `↓x` is
`Ψ ∘ γ` (`γ` applied first): `Ψ` is induced by a gluing `ψ` of `x̄` with itself, and `γ` fixes
every atom. -/
theorem aut_decomp_exists (hxN : IsNormal (nonunit x.blocks)) (Φ : Set.Iic x ≃o Set.Iic x) :
    ∃ (Ψ γ : Set.Iic x ≃o Set.Iic x) (ψ φ : Multiset α → Multiset α),
      Gluing (nonunit x.blocks) (nonunit x.blocks) ψ φ ∧
      (∀ z, nonunit (Ψ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z) ∧ Φ = γ.trans Ψ := by
  obtain ⟨αs, Ψ, hg, hΦ, hαs⟩ := strong_repair_a hxN hxN _ Φ rfl
  obtain ⟨ψ, φ, hgl, hΨ⟩ := lemmaS Ψ hg
  exact ⟨Ψ, compL αs, ψ, φ, hgl, hΨ, compL_fix_atoms αs hαs,
    DFunLike.ext _ _ (fun z => hΦ z)⟩

/-- **Decomposition, uniqueness** (any `x`). If two factorisations `Φ = Ψ ∘ γ = Ψ' ∘ γ'`
have `Ψ`, `Ψ'` good (induced by gluings) and `γ`, `γ'` fixing the atoms, then `Ψ = Ψ'` and
`γ = γ'`. -/
theorem aut_decomp_unique (Ψ Ψ' γ γ' : Set.Iic x ≃o Set.Iic x) (hg : Good Ψ) (hg' : Good Ψ')
    (hγ : ∀ z : Set.Iic x, IsAtomZ z.1 → γ z = z) (hγ' : ∀ z : Set.Iic x, IsAtomZ z.1 → γ' z = z)
    (h : γ.trans Ψ = γ'.trans Ψ') : Ψ = Ψ' ∧ γ = γ' := by
  have hz : ∀ z, Ψ (γ z) = Ψ' (γ' z) := fun z => congrArg (fun f : Set.Iic x ≃o Set.Iic x => f z) h
  set Θ := Ψ.trans Ψ'.symm with hΘdef
  have hΘ : ∀ w, Θ w = γ' (γ.symm w) := by
    intro w
    have := hz (γ.symm w)
    rw [OrderIso.apply_symm_apply] at this
    rw [hΘdef, OrderIso.trans_apply, this, OrderIso.symm_apply_apply]
  have hrefl := gluing_fix_atoms_eq_refl Θ (good_trans hg (good_symm hg')) (fun w hw => by
    have hγw : γ.symm w = w := by
      conv_lhs => rw [← hγ w hw]
      exact OrderIso.symm_apply_apply γ w
    rw [hΘ, hγw, hγ' w hw])
  have hΨ : Ψ = Ψ' := by
    refine DFunLike.ext _ _ (fun z => ?_)
    have := congrArg (fun f : Set.Iic x ≃o Set.Iic x => f z) hrefl
    simp only [hΘdef, OrderIso.trans_apply, OrderIso.refl_apply] at this
    calc Ψ z = Ψ' (Ψ'.symm (Ψ z)) := (Ψ'.apply_symm_apply _).symm
      _ = Ψ' z := by rw [this]
  subst hΨ
  refine ⟨rfl, DFunLike.ext _ _ (fun z => Ψ.injective (hz z))⟩

end decomp

end OMA.S_oeis_a369713

#print axioms OMA.S_oeis_a369713.gluing_fix_atoms_eq_refl
#print axioms OMA.S_oeis_a369713.aut_eq_of_atoms
#print axioms OMA.S_oeis_a369713.aut_decomp_exists
#print axioms OMA.S_oeis_a369713.aut_decomp_unique
