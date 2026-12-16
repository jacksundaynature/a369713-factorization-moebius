import ClassificationTheorem

/-!
# Theorem 1.2 (paper 5): the full statement

**Paper, Theorem 1.2.** Let `x`, `y` be in normal form and `Φ : ↓x → ↓y` an isomorphism. Then
`Φ = Ψ ∘ α`, where `Ψ` is induced by a gluing from `x̄` to `ȳ` and `α` is an automorphism of `↓x`
that acts by an automorphism `β_K` of `↓K` on each small component `K` (one of the nine kinds)
and as the identity on the other components.

**Here** (`theorem12`): `Φ = (compL αs).trans Ψ`, where
* `Ψ` is induced by a gluing: `Gluing x̄ ȳ ψ φ` and `nonunit (Ψ z) = (nonunit z).map ψ`;
* `αs` is a finite list of automorphisms of `↓x`; each `a ∈ αs` has a kind `K` (`NineKind K`,
  `SplitOff x̄ K`) on which it acts alone (`ActsOn K a`): writing `z̄ = z_K + z_R`
  (`kPart`, `rPart`: the members of `z̄` dividing a member of `K`, and the rest),
  `nonunit (a z) = F (z_K) + z_R` with `F` sending models of `↓K` to models of `↓K`
  (so `F` restricts to an automorphism `β` of `↓K`, and `a = β × id` under `↓x ≅ ↓K × ↓R`);
  each `a` is an involution;
* two such kinds are equal or have no common member (`nineKind_eq_or_disjoint`), so `compL αs`
  is a product over distinct components, as in the paper.

**Difference from the paper.** The paper's `α` has exactly one factor per component; here the
same component may occur several times in `αs` (the factors are produced one repair step at a time).
Grouping them gives the paper's form, since factors on one component compose to a map of the same
shape and factors on different components act on disjoint parts; this regrouping is not formalised.
-/

namespace OMA.S_oeis_a369713

set_option Elab.async false

section actsOn

variable {α : Type*} [DecidableEq α]

open Classical in
/-- The members of `Z` dividing a member of `K`. -/
noncomputable def kPart (K Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  Z.filter (fun D => ∃ B ∈ K, D ≤ B)

open Classical in
/-- The other members of `Z`. -/
noncomputable def rPart (K Z : Multiset (Multiset α)) : Multiset (Multiset α) :=
  Z.filter (fun D => ¬ ∃ B ∈ K, D ≤ B)

/-- `a` acts on `↓K` alone: `nonunit (a z) = F (z_K) + z_R`, `F` preserving models of `↓K`. -/
def ActsOn {s : Multiset α} {x : MultisetPartition s} (K : Multiset (Multiset α))
    (a : Set.Iic x ≃o Set.Iic x) : Prop :=
  ∃ F : Multiset (Multiset α) → Multiset (Multiset α),
    (∀ N, (∀ D ∈ N, 2 ≤ D.card) → Pack N K → (∀ D ∈ F N, 2 ≤ D.card) ∧ Pack (F N) K) ∧
    ∀ z, nonunit (a z).1.blocks = F (kPart K (nonunit z.1.blocks)) + rPart K (nonunit z.1.blocks)

/-- Composition of a list of automorphisms, the head applied first. -/
def compL {P : Type*} [PartialOrder P] : List (P ≃o P) → (P ≃o P)
  | [] => OrderIso.refl P
  | a :: l => a.trans (compL l)

end actsOn

section stepS

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t} {n : ℕ}
  {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
  {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
  {R : Multiset (Multiset α)}
  (hx : nonunit x.blocks = liftM g (KL : Multiset (Multiset (Fin n))) + R)
  (hKR : ∀ A ∈ R, ∀ B ∈ liftM g (KL : Multiset (Multiset (Fin n))), (A ∩ B).card ≤ 1)

include hhg hcomp hx hKR in
/-- One repair step: composing with an automorphism `α` of `↓x` that acts on the small component
`K` and is the identity elsewhere strictly lowers the number of bad elements. -/
theorem step_gen_s {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))}
    {ext : List (List Bool)} (hK : KindOK C pairs auts ext)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hext : ∀ c ∈ ext, Realized Φ g pairs c → False)
    (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) (liftM g (KL : Multiset (Multiset (Fin n))))) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard ∧
      ActsOn (liftM g (KL : Multiset (Multiset (Fin n)))) α' ∧ ∀ z, α' (α' z) = z := by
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
  exact ⟨hlt, hacts, hinv⟩

end stepS

section kindsS

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t}

theorem step_of_data_s {n : ℕ} {g : Fin n → α} {h : α → Fin n} (hhg : ∀ i, h (g i) = i)
    {KL : List (Multiset (Fin n))} {C : Multiset (MM n)} (hcomp : CompOK KL C)
    {pairs : List (MM n × MM n)} {auts : List (List (MM n × MM n))} {ext : List (List Bool)}
    (hK : KindOK C pairs auts ext) {K : Multiset (Multiset α)}
    (hKeq : liftM g (KL : Multiset (Multiset (Fin n))) = K)
    (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) (hSK : SplitOff (nonunit x.blocks) K)
    (hext : ∀ c ∈ ext, Realized Φ g pairs c → False)
    (e0 : Set.Iic x) (he0 : IsBad Φ e0) (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard ∧ ActsOn K α' ∧
        ∀ z, α' (α' z) = z := by
  subst hKeq
  obtain ⟨R, hx, hKR⟩ := hSK
  exact step_gen_s hhg hcomp hx hKR hK hxN hyN Φ hext e0 he0 he0K

theorem step_kind_s (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) {K : Multiset (Multiset α)} (hNK : NineKind K)
    (hSK : SplitOff (nonunit x.blocks) K) (e0 : Set.Iic x) (he0 : IsBad Φ e0)
    (he0K : Pack (nonunit e0.1.blocks) K) :
    ∃ α' : Set.Iic x ≃o Set.Iic x,
      {e | IsBad (α'.trans Φ) e}.ncard < {e | IsBad Φ e}.ncard ∧ ActsOn K α' ∧
        ∀ z, α' (α' z) = z := by
  rcases hNK with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩ |
    ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, w, huv, huw, hvw, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact step_of_data_s (h1_g1 u) comp_U5 kindOK_U5 (by simp [liftM, KU5, g1] <;> rfl) hxN hyN Φ hSK
      (by simp [EU5]) e0 he0 he0K
  · exact step_of_data_s (h1_g1 u) comp_U3U2 kindOK_U3U2 (by simp [liftM, KU3U2, g1] <;> rfl) hxN hyN Φ
      hSK (by simp [EU3U2]) e0 he0 he0K
  · exact step_of_data_s (h1_g1 u) comp_U3U3 kindOK_U3U3 (by simp [liftM, KU3U3, g1] <;> rfl) hxN hyN Φ
      hSK (by simp [EU3U3]) e0 he0 he0K
  · have ⟨R, hx, _⟩ := hSK
    exact step_of_data_s (h1_g1 u) comp_U4U2 kindOK_U4U2 (by simp [liftM, KU4U2, g1] <;> rfl) hxN hyN Φ
      hSK (ext_U4U2 hxN hyN Φ hx) e0 he0 he0K
  · exact step_of_data_s (h2_g2 huv) comp_UUVU kindOK_UUVU (by simp [liftM, KUUVU, g2] <;> rfl) hxN hyN Φ
      hSK (by simp [EUUVU]) e0 he0 he0K
  · exact step_of_data_s (h2_g2 huv) comp_UUVUV kindOK_UUVUV (by simp [liftM, KUUVUV, g2] <;> rfl) hxN hyN
      Φ hSK (by simp [EUUVUV]) e0 he0 he0K
  · exact step_of_data_s (h2_g2 huv) comp_UUVUVV kindOK_UUVUVV (by simp [liftM, KUUVUVV, g2] <;> rfl) hxN
      hyN Φ hSK (by simp [EUUVUVV]) e0 he0 he0K
  · exact step_of_data_s (h3_g3 huv huw hvw) comp_UUVUUW kindOK_UUVUUW
      (by simp [liftM, KUUVUUW, g3] <;> rfl) hxN hyN Φ hSK (by simp [EUUVUUW]) e0 he0 he0K
  · exact step_of_data_s (h2_g2 huv) comp_UUVUUV kindOK_UUVUUV (by simp [liftM, KUUVUUV, g2] <;> rfl) hxN
      hyN Φ hSK (by simp [EUUVUUV]) e0 he0 he0K


end kindsS

section theorem12

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {t : Multiset β}
  {x : MultisetPartition s} {y : MultisetPartition t}

omit [DecidableEq β] in
theorem two_le_inter_via {C B M : Multiset α} (hM : M.card = 2) (h1 : M ≤ C) (h2 : M ≤ B) :
    2 ≤ (C ∩ B).card :=
  hM ▸ Multiset.card_le_card (Multiset.le_inter h1 h2)

omit [DecidableEq β] in
/-- The members of a small component pairwise share a non-unit monomial. -/
theorem nineKind_conn {K : Multiset (Multiset α)} (hK : NineKind K) :
    ∀ C ∈ K, ∀ B ∈ K, 2 ≤ (C ∩ B).card := by
  rcases hK with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩ |
    ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨u, v, w, huv, huw, hvw, rfl⟩ | ⟨u, v, huv, rfl⟩ <;>
  intro C hC B hB <;>
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hC hB
  all_goals first
    | (apply two_le_inter_via (M := {u, u}) rfl <;>
        (rcases hC with rfl | rfl <;> rcases hB with rfl | rfl) <;>
        (rw [Multiset.le_iff_count]; intro a; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega))
    | (apply two_le_inter_via (M := {u, v}) rfl <;>
        (rcases hC with rfl | rfl <;> rcases hB with rfl | rfl) <;>
        (rw [Multiset.le_iff_count]; intro a; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega))

omit [DecidableEq β] in
theorem splitOff_le {Z K K' : Multiset (Multiset α)} (hS : SplitOff Z K) (hS' : SplitOff Z K')
    (h : ∀ C ∈ K, ∃ B ∈ K', 2 ≤ (C ∩ B).card) : K ≤ K' := by
  obtain ⟨R, hZ, -⟩ := hS
  obtain ⟨R', hZ', hKR'⟩ := hS'
  rw [Multiset.le_iff_count]
  intro C
  by_cases hC : C ∈ K
  · have hR : Multiset.count C R' = 0 := by
      rw [Multiset.count_eq_zero]
      intro hCR
      obtain ⟨B, hB, h2⟩ := h C hC
      have := hKR' C hCR B hB
      omega
    have h1 : Multiset.count C K ≤ Multiset.count C Z := by
      rw [hZ, Multiset.count_add]; omega
    rw [hZ', Multiset.count_add, hR] at h1
    omega
  · rw [Multiset.count_eq_zero.mpr hC]; omega

omit [DecidableEq β] in
/-- Two small components of `x̄` are equal or have no common member. -/
theorem nineKind_eq_or_disjoint {Z K K' : Multiset (Multiset α)} (hK : NineKind K)
    (hS : SplitOff Z K) (hK' : NineKind K') (hS' : SplitOff Z K') :
    K = K' ∨ ∀ B ∈ K, B ∉ K' := by
  by_cases h : ∃ B ∈ K, B ∈ K'
  · obtain ⟨B, hB, hB'⟩ := h
    left
    apply le_antisymm
    · exact splitOff_le hS hS' fun C hC => ⟨B, hB', nineKind_conn hK C hC B hB⟩
    · exact splitOff_le hS' hS fun C hC => ⟨B, hB, nineKind_conn hK' C hC B hB'⟩
  · right
    intro B hB hB'
    exact h ⟨B, hB, hB'⟩

/-- The repair, recorded: `Φ = Ψ ∘ α` with `Ψ` good and `α` a composition of involutions, each
acting on one small component. -/
theorem strong_repair (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks)) :
    ∀ (m : ℕ) (Φ : Set.Iic x ≃o Set.Iic y), {e | IsBad Φ e}.ncard = m →
      ∃ (αs : List (Set.Iic x ≃o Set.Iic x)) (Ψ : Set.Iic x ≃o Set.Iic y), Good Ψ ∧
        (∀ z, Φ z = Ψ (compL αs z)) ∧
        ∀ a ∈ αs, (∃ K, NineKind K ∧ SplitOff (nonunit x.blocks) K ∧ ActsOn K a) ∧
          ∀ z, a (a z) = z := by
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
      obtain ⟨A, hA, hact, hinv⟩ := step_kind_s hxN hyN Φ hNK hSK e he heK
      obtain ⟨αs, Ψ, hg, hΦ, hαs⟩ := ih _ (hm ▸ hA) (A.trans Φ) rfl
      refine ⟨A :: αs, Ψ, hg, fun z => ?_, ?_⟩
      · calc Φ z = Φ (A (A z)) := by rw [hinv]
          _ = (A.trans Φ) (A z) := rfl
          _ = Ψ (compL αs (A z)) := hΦ (A z)
          _ = Ψ (compL (A :: αs) z) := rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨⟨K, hNK, hSK, hact⟩, hinv⟩
        · exact hαs a ha

/-- **Theorem 1.2** (paper 5). For `x`, `y` in normal form, every isomorphism `Φ : ↓x ≅ ↓y` is
`Ψ ∘ α`: `Ψ` is induced by a gluing `ψ` from `x̄` to `ȳ`, and `α = compL αs` is a composition of
automorphisms of `↓x`, each acting (as an involution) on one small component `K` of one of the
nine kinds and as the identity on the rest; two such components are equal or disjoint. -/
theorem theorem12 (hxN : IsNormal (nonunit x.blocks)) (hyN : IsNormal (nonunit y.blocks))
    (Φ : Set.Iic x ≃o Set.Iic y) :
    ∃ (ψ : Multiset α → Multiset β) (φ : Multiset β → Multiset α)
      (Ψ : Set.Iic x ≃o Set.Iic y) (αs : List (Set.Iic x ≃o Set.Iic x)),
      Gluing (nonunit x.blocks) (nonunit y.blocks) ψ φ ∧
      (∀ z, nonunit (Ψ z).1.blocks = (nonunit z.1.blocks).map ψ) ∧
      (∀ z, Φ z = Ψ (compL αs z)) ∧
      (∀ a ∈ αs, (∃ K, NineKind K ∧ SplitOff (nonunit x.blocks) K ∧ ActsOn K a) ∧
        ∀ z, a (a z) = z) ∧
      (∀ K K', NineKind K → SplitOff (nonunit x.blocks) K → NineKind K' →
        SplitOff (nonunit x.blocks) K' → K = K' ∨ ∀ B ∈ K, B ∉ K') := by
  obtain ⟨αs, Ψ, hg, hΦ, hαs⟩ := strong_repair hxN hyN _ Φ rfl
  obtain ⟨ψ, φ, hgl, hΨ⟩ := lemmaS Ψ hg
  exact ⟨ψ, φ, Ψ, αs, hgl, hΨ, hΦ, hαs,
    fun K K' hK hS hK' hS' => nineKind_eq_or_disjoint hK hS hK' hS'⟩

end theorem12

end OMA.S_oeis_a369713
